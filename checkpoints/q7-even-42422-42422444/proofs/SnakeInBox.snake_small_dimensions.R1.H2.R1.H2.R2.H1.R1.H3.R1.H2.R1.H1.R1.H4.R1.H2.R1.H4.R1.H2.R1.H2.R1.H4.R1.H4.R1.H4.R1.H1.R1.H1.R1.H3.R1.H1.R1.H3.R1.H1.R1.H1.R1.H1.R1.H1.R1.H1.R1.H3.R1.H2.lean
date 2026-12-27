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
private def s24247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976278525394968) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 126458065109076) (lf 123705863938193) (lf 123705863938193)) (lf 13691871426) (lf 8121139304)) (node (node (lf 81000833945388945089052676) (lf 9150449846254446313516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 123152416637018) (lf 11611234467) (lf 11611234467)) (lf 14564352199) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 8486421107193269551156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 101164465651724) (lf 3557187603) (lf 3557187603)) (lf 140752589619360) (lf 1116987274648551468)) (node (node (lf 1269787) (lf 136347495645238) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 8191246169420499304480) (lf 141300197695665) (lf 141300197695665)) (lf 7584210991) (lf 136347495645191))) (node (node (node (lf 1335431) (lf 10469425180) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 15301689444) (lf 11476983971) (lf 11476983971)) (lf 129756131000460) (lf 7919747166)) (node (node (lf 253963) (lf 954857686116761644) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 9150612004428334268512) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3178833)) (node (node (lf 99516339658901) (lf 8412724202890844700724) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296204436) (lf 6493974571253223391252) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 57181383442468) (lf 131948911968263)) (node (node (lf 88521223397525) (lf 123158187999296) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 891813892429758502) (lf 13624729795) (lf 13624729795)) (lf 62129856716849) (lf 136347495776267))) (node (node (node (lf 9463472261) (lf 1026906483659063324) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 1080976068271882316) (lf 11611185285) (lf 11611185285)) (lf 16040845519) (lf 3293443)) (node (node (lf 1695919) (lf 1116987273641803820) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 5534689829625983565832) (lf 7449600047) (lf 7449600047)) (lf 1117015867454554264) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 954868679756480566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819259563) (lf 999900282278887444) (lf 12819259563) (lf 12819259563)) (lf 131407143526567) (lf 15301640199)) (node (node (lf 6375596059) (lf 8486457142587358347328) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 1071953475720249392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 811091) (lf 8412526029114077249560))) (node (node (node (lf 1368199) (lf 9150395803058917769260) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1117009263874228308) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48933972369477) (lf 3244303)) (node (node (lf 10805715081) (lf 8412580087702768582708) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 7305604284502109274124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123160269275294) (lf 954848891969896476)) (node (node (lf 88520954929301) (lf 1026932871938015286) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228309023) (lf 828753601236353050) (lf 4228309023) (lf 4228309023)) (lf 60480320979018) (lf 1117004865827602443)) (node (node (lf 35736342749209) (lf 8855464081656258527296) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027736546106338197510) (lf 130854232637544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007269) (lf 123155503644696)))) (node (node (node (node (lf 548869) (lf 8855464059666025971736) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 15033172058) (lf 123708011454609) (lf 123708011454609)) (lf 44535388921869) (lf 136905775325369)) (node (node (lf 112711552868493) (lf 123156845821996) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 125351439925338) (lf 26941055131661) (lf 26941055131661)) (lf 14564253847) (lf 3350935)) (node (node (lf 29139004497941) (lf 8265096207105371308084) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 7453367388276404027404) (lf 1466531) (lf 1466531)) (lf 7181492323) (lf 12080021515)) (node (node (lf 10537361555) (lf 1117015860944044086) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119024) (lf 1071944679627227168) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7449927759) (lf 1026943867054456843))) (node (node (node (lf 1597603) (lf 864776896402423836) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 6376005711) (lf 17249018097)) (node (node (lf 647199) (lf 1026915279752085548) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 1117015860944126048) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769369) (lf 3342673)) (node (node (lf 117110136316053) (lf 9150593965840568942644) (lf 117110136316053) (lf 117110136316053)) (node (lf 531454995955236886) (lf 7969714097152671875092) (lf 531454995955236886) (lf 531454995955236886)) (lf 130307497435301) (lf 954868679756480523)) (node (node (lf 720662262378037388) (lf 131954281152576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 999900283486847014) (lf 15235375299) (lf 15235375299)) (lf 62129789599792) (lf 702645111867277336))) (node (node (node (lf 10000375941) (lf 1026906484061798428) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1008918473831350348) (lf 15369281669) (lf 15369281669)) (lf 12396716465226540220432) (lf 3211529)) (node (node (lf 2214731789) (lf 954862082686631988) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 5903633718300100444168) (lf 11745452199) (lf 11745452199)) (lf 51683154083914) (lf 810731504870522904)) (node (node (lf 711652314142883974) (lf 13690830902) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12752142506) (lf 1071938082557263892) (lf 12752142506) (lf 12752142506)) (lf 1108016365720846502) (lf 15435874315)) (node (node (lf 10805829787) (lf 1008911876090445888) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 972881985465417790) (lf 125908377182403) (lf 125908377182403)) (lf 2023669) (lf 83568923951128))) (node (node (node (lf 9739988966106397196292) (lf 94564040228908) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 8855446078252865290324) (lf 12416589989) (lf 12416589989)) (lf 48384216547396) (lf 3227927)) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 828750301761896460) (lf 12953460911) (lf 12953460911)) (lf 53332689952801) (lf 1026906483658555403)) (node (node (lf 119307817394327) (lf 116554273030198) (lf 119307817394327) (lf 119307817394327)) (node (lf 1581121) (lf 7453250305681208459296) (lf 1581121) (lf 1581121)) (lf 16175177957) (lf 116555346771979)) (node (node (lf 53330676293657) (lf 1080969471202246720) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 1071965570348154950) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 991351) (lf 131951596797976)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 16107044954) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 42336164282380) (lf 9445854497302812229816)) (node (node (lf 112711552966797) (lf 131952938975276) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309580) (lf 1080990361923141722) (lf 26391299309580) (lf 26391299309580)) (lf 14966907031) (lf 3162439)) (node (node (lf 46732801187861) (lf 8855392017465150701620) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179428) (lf 8191264172823892541452) (lf 3557179428) (lf 3557179428)) (lf 15369789635) (lf 1080962874132037643)) (node (node (lf 18143888236557) (lf 1117018059967332406) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 972878685588357156) (lf 1597507) (lf 1597507)) (lf 132507192058031) (lf 1080987063388209163))) (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 136355548954736) (lf 55528894275589) (lf 55528894275589)) (lf 6375989319) (lf 17248952513)) (node (node (lf 1302673) (lf 8412724198492798189612) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1117018059967381604) (lf 1433647) (lf 1433647)) (lf 14564368537) (lf 3277145)) (node (node (lf 117110136283269) (lf 9150611980239078457396) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 7305649324896429572116) (lf 12416622745) (lf 12416622745)) (lf 9003074083391570215076) (lf 1080969471201902603)) (node (node (lf 87971467526284) (lf 8265060184905422045248) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 909820588586516522) (lf 55530505150531) (lf 55530505150531)) (lf 1153054011731837104) (lf 774702704831594520))) (node (node (node (lf 13221666949) (lf 1116978477548781596) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 9150611993433217990732) (lf 125906229436549) (lf 125906229436549)) (lf 6107586579) (lf 3178765)) (node (node (lf 3288473609) (lf 1035926877187260468) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 7969714090555602108424) (lf 16040452263) (lf 16040452263)) (lf 1826911) (lf 954846692946640920)) (node (node (lf 48929945346069) (lf 15301640246) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465551409306) (lf 828750302432985110) (lf 104465551409306) (lf 104465551409306)) (lf 62129454243941) (lf 16644104312)) (node (node (lf 10671579287) (lf 1080969471202115648) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 107764488405060) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 105563317338136))) (node (node (node (lf 106507) (lf 1116987273641377836) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 9150611997831264501844) (lf 101166882275492) (lf 101166882275492)) (lf 117112149942421) (lf 3244315)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 828753600296828940) (lf 132504104607917) (lf 132504104607917)) (lf 53332622835744) (lf 810742494416699403)) (node (node (lf 119307817394325) (lf 116555346772022) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738289045536) (lf 972878685319921696) (lf 35738289045536) (lf 35738289045536)) (lf 15906676909) (lf 1117009263874179083)) (node (node (lf 87046201075363972919787536) (lf 125358016593996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 58829979623499) (lf 974903) (lf 954846689926742040)))) (node (node (node (node (lf 1204357) (lf 7822230220953321111580) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 15033253984) (lf 2885984291) (lf 2885984291)) (lf 129756131049668) (lf 2105581)) (node (node (lf 918828892453732493) (lf 918828889097732140) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 1117024657037197402) (lf 97318390292621) (lf 97318390292621)) (lf 1108007568621060246) (lf 3293511)) (node (node (lf 99516339626131) (lf 1035926877187555380) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319140) (lf 5903633724897170210836) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1876069) (lf 442379)) (node (node (lf 17594132414484) (lf 136347495776310) (lf 17594132414484) (lf 17594132414484)) (node (lf 13356277955) (lf 828755801064947750) (lf 13356277955) (lf 13356277955)) (lf 1080995317645164718) (lf 1117018060974129252))) (node (node (node (lf 4630618117) (lf 136349911810076) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 1008918473160212556) (lf 15369281699) (lf 15369281699)) (lf 14966972619) (lf 3195139)) (node (node (lf 1433735) (lf 1026915280154820652) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1117024657037197418) (lf 7449485359) (lf 7449485359)) (lf 136904298930389) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 1080962874132480052) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 7453250299084138692628) (lf 16711688377) (lf 16711688377)) (lf 61029942616103) (lf 14227767307)) (node (node (lf 4228128799) (lf 8855355995265201438784) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 1071950177185366058) (lf 55530505150469) (lf 55530505150469)) (lf 140753663525040) (lf 9150359763266782461976))) (node (node (node (lf 319495) (lf 810742496966901804) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 1008922871206723668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14295916691) (lf 3293453)) (node (node (lf 5436219409) (lf 105565196386356) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 101164197412872) (lf 35737416605713) (lf 35737416605713)) (lf 6376087631) (lf 810733698323546123)) (node (node (lf 18143619751945) (lf 16643981366) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592311) (lf 972878684648833046) (lf 4362592311) (lf 4362592311)) (lf 1621361843598311524) (lf 112159246598220)) (node (node (lf 14966579351) (lf 1008911876761583680) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 12348883024) (lf 1630279) (lf 1630279)) (lf 1859763) (lf 9150449835259330035736))) (node (node (node (lf 1155085) (lf 864785692495446060) (lf 1155085) (lf 1155085)) (node (lf 101166882259080) (lf 1117009263874359380) (lf 101166882259080) (lf 101166882259080)) (lf 9002984002601856041108) (lf 3244321)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 7453250294686092181516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140752589668568) (lf 1008900880973791243)) (node (node (lf 119309428007049) (lf 125351037190198) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691323553) (lf 8191210140623480274976) (lf 106115691323553) (lf 106115691323553)) (lf 7584211051) (lf 9060565082)) (node (node (lf 123708011454623) (lf 136353133035596) (lf 123708011454623) (lf 123708011454623)) (lf 113813212455107) (lf 2023655) (lf 1008889885857890328))))) (node (node (node (node (node (lf 90117) (lf 8412724187497681911832) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 14227947604) (lf 123708011454621) (lf 123708011454621)) (lf 13826089154) (lf 8121139288)) (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95669055742114) (lf 1080987063388209242) (lf 95669055742114) (lf 95669055742114)) (lf 14967054535) (lf 3309867)) (node (node (lf 1220629) (lf 918833287144243252) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 101164465848332) (lf 1482931) (lf 1482931)) (lf 1859683) (lf 1116987273641295883)) (node (node (lf 10404098780955983101962) (lf 1026943867054456886) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197695649) (lf 999887084515360800) (lf 141300197695649) (lf 141300197695649)) (lf 7449960551) (lf 136348502523994))) (node (node (node (lf 1597575) (lf 1026906483658768412) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 131956697071716) (lf 12013887651) (lf 12013887651)) (lf 1695823) (lf 7919747134)) (node (node (lf 385035) (lf 8855392013067104190508) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 8855473106447699329120) (lf 130304007577741) (lf 130304007577741)) (lf 66526963769429) (lf 3211601)) (node (node (lf 117108525703317) (lf 8486511179185817124916) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 828750302298767380) (lf 34638307581975) (lf 34638307581975)) (lf 55531914428452) (lf 131948911968267)) (node (node (lf 88521223397517) (lf 125357211287616) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 909828290939273254) (lf 14161600707) (lf 14161600707)) (lf 62129454063665) (lf 1117024657037197323))) (node (node (node (lf 10000343173) (lf 85769021243420) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 1117004865827717196) (lf 15369347237) (lf 15369347237)) (lf 62128917192781) (lf 3318163)) (node (node (lf 927837191354318982) (lf 9150666019036560490540) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 5903624711100845686792) (lf 11879702699) (lf 11879702699)) (lf 52232909905995) (lf 702645113813434392)) (node (node (lf 10256524826167014998022) (lf 1008911876090232886) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259547) (lf 1071957876316946452) (lf 12819259547) (lf 12819259547)) (lf 135805726941383) (lf 15301927012)) (node (node (lf 4228112407) (lf 954868681233039424) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565911115702276) (lf 891817192172601406) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 811059) (lf 8855247886883911794712))) (node (node (node (lf 1630343) (lf 864785690750533676) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 8412724220483030745172) (lf 11879637157) (lf 11879637157)) (lf 48933972369429) (lf 3293455)) (node (node (lf 11879456905) (lf 864790091615698996) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 7453178237092054122508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1843297) (lf 954848888546885643)) (node (node (lf 84122774184073) (lf 1035940071326974006) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 7453250302382673575962) (lf 12953575599) (lf 12953575599)) (lf 60480320978986) (lf 116554273030155)) (node (node (lf 35736342732825) (lf 9150611986836148224064) (lf 35736342732825) (lf 35736342732825)) (node (lf 13893165251) (lf 999906875724660804) (lf 13893165251) (lf 13893165251)) (lf 2007253) (lf 125354526933016)))) (node (node (node (node (lf 155659) (lf 1080947480969691160) (lf 155659) (lf 155659)) (node (lf 7084274890716363292816) (lf 15301640282) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 44535388872717) (lf 141303956054201)) (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1080989262411497562) (lf 24741897609229) (lf 24741897609229)) (lf 14967005383) (lf 3178821)) (node (node (lf 46731190542357) (lf 8412670159695316156468) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 7453376395475658784780) (lf 1466515) (lf 1466515)) (lf 7181459523) (lf 954862086109429812)) (node (node (lf 86871888846994) (lf 1035953265466703926) (lf 86871888846994) (lf 86871888846994)) (node (lf 1153027620231119008) (lf 828753601907441700) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7449927727) (lf 1035951068658057312))) (node (node (node (lf 873787397950718084) (lf 8265006121918684200988) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 136354877866086) (lf 29140078338083) (lf 29140078338083)) (lf 7449747535) (lf 17249018081)) (node (node (lf 647215) (lf 94565114265644) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 9150666047623862812768) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1549291054346960920) (lf 3342675)) (node (node (lf 99516339626117) (lf 8486529193584326639668) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 8191075026037589147668) (lf 12953526453) (lf 12953526453)) (lf 1099008066820260036) (lf 105559156588555)) (node (node (lf 87971467575444) (lf 136352327729216) (lf 87971467575444) (lf 87971467575444)) (node (lf 8338874188302428700867) (lf 101166210678822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192107185) (lf 774702702415675416))) (node (node (node (lf 11074117765) (lf 8855464061865049227292) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 8855446073854818779212) (lf 99517413499013) (lf 99517413499013)) (lf 12396716473473078771728) (lf 3227913)) (node (node (lf 3288473613) (lf 98962086740020) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 828744803935240200) (lf 12819226795) (lf 12819226795)) (lf 51683154083866) (lf 83571943850008)) (node (node (lf 1253401) (lf 14227767350) (lf 1253401) (lf 1253401)) (node (lf 12752142490) (lf 999880488116797460) (lf 12752142490) (lf 12752142490)) (lf 1071983720075411622) (lf 1106026)) (node (node (lf 10805829783) (lf 1026926274868363328) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 999903583229689918) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 83569997692952))) (node (node (node (lf 1188959098322862084) (lf 1008900880973873196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 9150593983432754987092) (lf 11879620745) (lf 11879620745)) (lf 48384216547348) (lf 3277079)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 7453205258689818394636) (lf 16174686383) (lf 16174686383)) (lf 53332287299617) (lf 85769020735499)) (node (node (lf 101715094462601) (lf 1008922871206674486) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 8191147090228696973344) (lf 35738356162593) (lf 35738356162593)) (lf 16175177933) (lf 1080980466318344199)) (node (node (lf 53330676293649) (lf 1116998268758081600) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 130849266532432) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 136349643374616)))) (node (node (node (node (lf 548899) (lf 774704904928591900) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 16643981402) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 43985633050636) (lf 1121531563521802424)) (node (node (lf 774704907479523460) (lf 136350985551916) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741830492172) (lf 1117019159478976602) (lf 24741830492172) (lf 24741830492172)) (lf 16577716375) (lf 3211591)) (node (node (lf 86321931657363) (lf 9150539922645040398388) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557179412) (lf 909804097522712588) (lf 3557179412) (lf 3557179412)) (lf 15369789603) (lf 1116991672695062580)) (node (node (lf 15944730714125) (lf 126450951569462) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 7305793448880598712356) (lf 4765294659) (lf 4765294659)) (lf 131957436235982) (lf 1117015860944044043))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 8265096220299510841420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 7449731143) (lf 17248821441)) (node (node (lf 1433745) (lf 1008900881645305900) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 9150666049822886068324) (lf 3288719403) (lf 3288719403)) (lf 16711950553) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 1035926877456089140) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 738671708118220820) (lf 16711622837) (lf 16711622837)) (lf 1099008066820014244) (lf 1116998268757737483)) (node (node (lf 1302559) (lf 8412634137495366893632) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 8191264189316566958122) (lf 55531042021443) (lf 55531042021443)) (lf 132507124990128) (lf 8486276976612030644248))) (node (node (node (lf 13221798021) (lf 810742494550982700) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 9150621000632472748108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12470404363979179180050) (lf 3195149)) (node (node (lf 5435957257) (lf 98963160481844) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 828753600028393480) (lf 16040583343) (lf 16040583343)) (lf 6510338139) (lf 1008889885857349643)) (node (node (lf 18143619768329) (lf 15435874358) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 7969714098252183502870) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 1008918475777507404)) (node (node (lf 12819095707) (lf 1116998268757950528) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 1071965575314260038) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023635) (lf 7822284261949826400280))) (node (node (node (lf 221195) (lf 105564659515436) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 1035944469642133588) (lf 96768164659336) (lf 96768164659336)) (lf 119311307415701) (lf 3277083)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 7453232280287582666764) (lf 12953460881) (lf 12953460881)) (lf 53332220182560) (lf 864785690750451723)) (node (node (lf 119307280490633) (lf 1080980466318344246) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362469408) (lf 999900283084193824) (lf 4362469408) (lf 4362469408)) (lf 15906480301) (lf 123151745499143)) (node (node (lf 106113677910173) (lf 126457528238156) (lf 106113677910173) (lf 106113677910173)) (lf 58829979639883) (lf 7986798647) (lf 8412670144302153367576)))) (node (node (node (node (lf 1335429) (lf 8412526031313100505116) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 131956428636256) (lf 11476967587) (lf 11476967587)) (lf 112713499443340) (lf 17181868268)) (node (node (lf 918828892453707908) (lf 9150503889449974857772) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577771) (lf 8486529217773582450784) (lf 130304007577771) (lf 130304007577771)) (lf 1108004269683425430) (lf 3162443)) (node (node (lf 117108525670547) (lf 98963160776756) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319124) (lf 828744804740546580) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 57731139264581) (lf 9060433974)) (node (node (lf 17594132414476) (lf 112163071557696) (lf 17594132414476) (lf 17594132414476)) (node (lf 13624713411) (lf 828759099599880230) (lf 13624713411) (lf 13624713411)) (lf 131407076245678) (lf 1117018059967332363))) (node (node (node (lf 2483200005) (lf 918820093004709916) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 1026932871938129996) (lf 125905692565667) (lf 125905692565667)) (lf 16040714443) (lf 3227907)) (node (node (lf 1695879) (lf 8855473077860397006892) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 134702523793446) (lf 4228243499) (lf 4228243499)) (lf 123709622493337) (lf 3309935)) (node (node (lf 7822230220957683957892) (lf 1116991671688314932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184537) (lf 855785094202769428) (lf 136902151184537) (lf 136902151184537)) (lf 57731273252903) (lf 1106010)) (node (node (lf 6375612447) (lf 9150503900445091135552) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 855785096081817648) (lf 55531042021381) (lf 55531042021381)) (lf 974947) (lf 98966247473176))) (node (node (node (lf 581639) (lf 8264952087519248678956) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 1026937269984641108) (lf 11745419427) (lf 11745419427)) (lf 1728707) (lf 3326221)) (node (node (lf 9731940489) (lf 7527136372163099492404) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 1071957875511640072) (lf 62126769446957) (lf 62126769446957)) (lf 12913153249393756454942) (lf 85765531074571)) (node (node (lf 48930482233365) (lf 954875276826345526) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592303) (lf 101165136936982) (lf 4362592303) (lf 4362592303)) (lf 1621361844068098150) (lf 112157300195339)) (node (node (lf 14966841503) (lf 8855446067257749012544) (lf 14966841503) (lf 14966841503)) (node (lf 1468216364241534982) (lf 130854232637520) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1728691) (lf 112160387203096))) (node (node (node (lf 42334217707533) (lf 8265006130714777223212) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 9150666041026793046100) (lf 1400875) (lf 1400875)) (lf 1098995421161226388) (lf 3277089)) (node (node (lf 12013723795) (lf 918833286070501428) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7453277316283856453644) (lf 1466419) (lf 1466419)) (lf 123709958062240) (lf 1026915279751708683)) (node (node (lf 6789122479188201341064) (lf 126450683035702) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197744817) (lf 882793493264105504) (lf 141300197744817) (lf 141300197744817)) (lf 7584211047) (lf 7114276875)) (node (node (lf 106113677893785) (lf 14227816532) (lf 106113677893785) (lf 106113677893785)) (lf 113263389532354) (lf 2039929) (lf 1026904284635807768))))) (node (node (node (node (node (lf 155653) (lf 1008889886529028120) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 131955623329876) (lf 106113677861009) (lf 106113677861009)) (lf 1679437) (lf 8121024600)) (node (node (lf 81000834017453136398098442) (lf 116559775957036) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1117015860944044122) (lf 1417261) (lf 1417261)) (lf 16577716441) (lf 3178801)) (node (node (lf 29139004465171) (lf 9150503893848021368884) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 1071957875780075532) (lf 12148170915) (lf 12148170915)) (lf 6913040483) (lf 864790088797028363)) (node (node (lf 85232590831888008332066826) (lf 123152416636982) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 999887085186564128) (lf 141300197630113) (lf 141300197630113)) (lf 7449960527) (lf 136347495645195))) (node (node (node (lf 1335443) (lf 85769020948508) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (lf 5436465227) (lf 7919616062)) (node (node (lf 647179) (lf 9150539918246993887276) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 9150621011627589025888) (lf 130303739076749) (lf 130303739076749)) (lf 53332287332377) (lf 3244369)) (node (node (lf 99516071190661) (lf 1008905279691817012) (lf 99516071190661) (lf 99516071190661)) (node (lf 531458844581576742) (lf 7305631310497920057364) (lf 531458844581576742) (lf 531458844581576742)) (lf 57181383196708) (lf 12885426183)) (node (node (lf 86322065875085) (lf 126456722931776) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 101166210482214) (lf 15235342531) (lf 15235342531)) (lf 62129789796432) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 8412724189696705167388) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 8412724216084984234060) (lf 12148056197) (lf 12148056197)) (lf 62127843418129) (lf 3326211)) (node (node (lf 1187857) (lf 12080037940) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 828743704423596040) (lf 12819243183) (lf 12819243183)) (lf 52232909840411) (lf 774702707851493400)) (node (node (lf 10268893331) (lf 1026926274868150326) (lf 10268893331) (lf 10268893331)) (node (lf 12819194011) (lf 855765300040679444) (lf 12819194011) (lf 12819194011)) (lf 135805726941351) (lf 15301640203)) (node (node (lf 6375596055) (lf 8855392024062220468288) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 909831590682116158) (lf 117111747289283) (lf 117111747289283)) (lf 679987) (lf 10200989720))) (node (node (node (lf 1122313) (lf 11543167020) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 8486511196778003169364) (lf 12416508069) (lf 12416508069)) (lf 46734814781461) (lf 3326223)) (node (node (lf 11879587985) (lf 8855301945472603127860) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 693631315408535564) (lf 11879702701) (lf 11879702701)) (lf 53332690018385) (lf 85767946993675)) (node (node (lf 101715094462613) (lf 1080976068271767606) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 828753601639006240) (lf 12953575583) (lf 12953575583)) (lf 60480320782378) (lf 1008922873824018516)) (node (node (lf 53328528777241) (lf 1035933474525855808) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 8191327254005001420868) (lf 15503777987) (lf 15503777987)) (lf 2007221) (lf 126454038577176)))) (node (node (node (node (lf 286731) (lf 1116976278525526040) (lf 286731) (lf 286731)) (node (lf 8264866511433774596240) (lf 15435874394) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 43985633099844) (lf 1153058410315284696)) (node (node (lf 112710479093893) (lf 126455380754476) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 1117018059967332442) (lf 26941055082509) (lf 26941055082509)) (lf 14967005335) (lf 3195205)) (node (node (lf 46732801155093) (lf 8486457135990288580660) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 909804095912099852) (lf 1482805) (lf 1482805)) (lf 7181459491) (lf 1008905281637974068)) (node (node (lf 1286173) (lf 125351439925302) (lf 1286173) (lf 1286173)) (node (lf 1153027620231053472) (lf 7231889378995314442276) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 110620845065368920025317422) (lf 123154362876000))) (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 16107044970) (lf 29140078338053) (lf 29140078338053)) (lf 5302214727) (lf 17249018049)) (node (node (lf 81605370723245044590002182) (lf 1080958476085837868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 8855473108646722584676) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101272277) (lf 3178841)) (node (node (lf 117108525670533) (lf 1026919678201331764) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703129) (lf 8781370836397368541204) (lf 106115288703129) (lf 106115288703129)) (lf 1099008066820260004) (lf 1008911878707740736)) (node (node (lf 87971467575436) (lf 7822338327135587500096) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 1071957877524906022) (lf 1613893) (lf 1613893)) (lf 141303419363505) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 9150611967044938924060) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 9150593979034708475980) (lf 125906229502117) (lf 125906229502117)) (lf 1728595) (lf 3260681)) (node (node (lf 5435957261) (lf 1008905279020384308) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 7969669054559328321544) (lf 16040452267) (lf 16040452267)) (lf 51683154018330) (lf 864774700399067160)) (node (node (lf 18143619768341) (lf 737334) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752076954) (lf 8781650059574266019860) (lf 12752076954) (lf 12752076954)) (lf 1108012517094375590) (lf 868363)) (node (node (lf 12819112095) (lf 1035933474257322048) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 104465953521726) (lf 117111747289221) (lf 117111747289221)) (lf 2007251) (lf 1080947480969265176))) (node (node (node (lf 1188963496839159814) (lf 94565113970732) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 1026937270387376212) (lf 12416491657) (lf 12416491657)) (lf 46734747664404) (lf 3162395)) (node (node (lf 5570207763) (lf 12080332852) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 6272631652368769122316) (lf 12953460909) (lf 12953460909)) (lf 53332622901328) (lf 1080949679992307723)) (node (node (lf 119309428007063) (lf 1026937269984591926) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362584112) (lf 855785095008075808) (lf 4362584112) (lf 4362584112)) (lf 16175177901) (lf 1080980467862077524)) (node (node (lf 87046200935750735069642768) (lf 116561923440716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829174317131) (lf 1071975465952804952) (lf 58829174317131) (lf 58829174317131)) (lf 8121147447) (lf 918817892907712536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733698457960476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 125359358771296) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 112713566560397) (lf 1153058410180837560)) (node (node (lf 918820095555379332) (lf 918828888023990316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26391299260428) (lf 131948912394330) (lf 26391299260428) (lf 26391299260428)) (lf 1108007568621060294) (lf 3227975)) (node (node (lf 99516071190675) (lf 1008905279020679220) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140413874196) (lf 8781559983183671934988) (lf 29140413874196) (lf 29140413874196)) (lf 15504007363) (lf 442375)) (node (node (lf 18143888187405) (lf 1117019159478976566) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 882795692287361060) (lf 5033730115) (lf 5033730115)) (lf 131957436235950) (lf 125351439925259))) (node (node (node (lf 1409392645) (lf 10469851164) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 8855392030659290234956) (lf 11611185315) (lf 11611185315)) (lf 7449862223) (lf 1157561459784024256)) (node (node (lf 1695889) (lf 8855446056262632734764) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1117019159479009382) (lf 3288719399) (lf 3288719399)) (lf 15101272217) (lf 3342687)) (node (node (lf 7822122132367603810436) (lf 8855473082258443518004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136901614280857) (lf 8191093040436098662420) (lf 136901614280857) (lf 136901614280857)) (lf 1892455) (lf 14227767303)) (node (node (lf 2214846491) (lf 8486421113790339317824) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 909820590197129258) (lf 55531042086981) (lf 55531042086981)) (lf 1153054011731837104) (lf 774702705905336344))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1117004865827848268) (lf 1368103) (lf 1368103)) (lf 1745107) (lf 3244301)) (node (node (lf 3288604689) (lf 1080962874132054068) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 7453250292487068925960) (lf 1450033) (lf 1450033)) (lf 6510338127) (lf 774704900767711243)) (node (node (lf 48930482233367) (lf 868406) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211759) (lf 828753600967917590) (lf 35738356211759) (lf 35738356211759)) (lf 66528037642343) (lf 1008918473160097803)) (node (node (lf 14966579355) (lf 8412724209487914467392) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 972888582535184458) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023603) (lf 864774698452910104))) (node (node (node (lf 352267) (lf 7527136367765052981292) (lf 352267) (lf 352267)) (node (lf 101166211170440) (lf 8855473099850629562452) (lf 101166211170440) (lf 101166211170440)) (lf 1098997070630109380) (lf 3326235)) (node (node (lf 12013707411) (lf 12080463924) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 828755799320117260) (lf 16174817457) (lf 16174817457)) (lf 123710025179297) (lf 11543830572)) (node (node (lf 119309428007061) (lf 1117009263874179126) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389089) (lf 101165808025632) (lf 106115691389089) (lf 106115691389089)) (lf 1080994217999302828) (lf 123151745499147)) (node (node (lf 123705863954589) (lf 13691076684) (lf 123705863954589) (lf 123705863954589)) (lf 58829979607107) (lf 16712130791) (lf 954846691000483864)))) (node (node (node (node (lf 1597573) (lf 810733701947621404) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (lf 129756131049612) (lf 7986864223)) (node (node (lf 139275) (lf 954857685043019820) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1026943867457142880) (lf 95119232770189) (lf 95119232770189)) (lf 1108007568620961942) (lf 3195211)) (node (node (lf 117110136283283) (lf 1080962874132348980) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7969669061156398088212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 57731139018789) (lf 123154362794038)) (node (node (lf 15944663597068) (lf 116561118134336) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161584323) (lf 855785095410728998) (lf 14161584323) (lf 14161584323)) (lf 1974385) (lf 131948912394251))) (node (node (node (lf 4630683653) (lf 8412670146501176623132) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 1035940071327088716) (lf 125906229436579) (lf 125906229436579)) (lf 14966972615) (lf 3252619)) (node (node (lf 1433759) (lf 9150620983040286703660) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 6272523563778688778248) (lf 7449468971) (lf 7449468971)) (lf 136903762026649) (lf 3252619)) (node (node (lf 7822230220957885309060) (lf 9150666023434607001652) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 101165002522644) (lf 16711622809) (lf 16711622809)) (lf 61029808136231) (lf 15033171975)) (node (node (lf 2080595991) (lf 954868680159297600) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 972878686393663536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 974931) (lf 7822230218754297856024))) (node (node (node (lf 1122439) (lf 8486313016404165951532) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 1035944469373599828) (lf 15503515811) (lf 15503515811)) (lf 1728659) (lf 3162383)) (node (node (lf 10805715085) (lf 7822284277342989189172) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 1071931485487693832) (lf 62125695672337) (lf 62125695672337)) (lf 15101321423) (lf 864776894657298443)) (node (node (lf 48929945329673) (lf 112156226453558) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 1071957876451164182) (lf 4362592287) (lf 4362592287)) (lf 61030076801099) (lf 1080976069815566412)) (node (node (lf 8191210140627843104918) (lf 9150593972437638709312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106338197510) (lf 118759604682840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1108019663920054450) (lf 116558433779736))) (node (node (node (lf 42334217805837) (lf 864785693569187884) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 1026943867054456922) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1098997070629994644) (lf 3227941)) (node (node (lf 12013756563) (lf 8265060178308352278580) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 855785093665898508) (lf 3691421747) (lf 3691421747)) (lf 1153045214564909216) (lf 94565113888779)) (node (node (lf 7969822190145161576584) (lf 7114276918) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197744801) (lf 7969876233336327274528) (lf 141300197744801) (lf 141300197744801)) (lf 62129856897071) (lf 131950455947354)) (node (node (lf 123705863938201) (lf 123159530176596) (lf 123705863938201) (lf 123705863938201)) (lf 113263389532354) (lf 66528440295513) (lf 83569997987864))))) (node (node (node (node (node (lf 286725) (lf 1026904285038542872) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 136353669906516) (lf 123708011454617) (lf 123708011454617)) (lf 44535388921925) (lf 141303956299961)) (node (node (lf 95118293082253) (lf 11543461932) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 1035953265466703962) (lf 26941055131685) (lf 26941055131685)) (lf 14967054487) (lf 3244337)) (node (node (lf 46732801122323) (lf 954862083089530932) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 7453340366678639755276) (lf 12148170899) (lf 12148170899)) (lf 7181475939) (lf 12080701492)) (node (node (lf 10671595675) (lf 1080987063388209206) (lf 10671595675) (lf 10671595675)) (node (lf 869299194036617376) (lf 8781650066171335786528) (lf 869299194036617376) (lf 869299194036617376)) (lf 7449960495) (lf 1026943867054456839))) (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 15435907174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436465223) (lf 7382745150)) (node (node (lf 385055) (lf 1008900880974168108) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 1080987063388291168) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426865689) (lf 3260753)) (node (node (lf 117108257235077) (lf 8855446060660679245876) (lf 117108257235077) (lf 117108257235077)) (node (lf 531458844581576726) (lf 720657309608706068) (lf 531458844581576726) (lf 531458844581576726)) (lf 125909316706469) (lf 12886007872)) (node (node (lf 88521223348365) (lf 12885770304) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 972878685722574886) (lf 14161633475) (lf 14161633475)) (lf 62129789796400) (lf 8412417942723020161048))) (node (node (node (lf 13221568645) (lf 1008892085552283676) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 8486511192379956658252) (lf 15369412773) (lf 15369412773)) (lf 12396644407632502292496) (lf 3178761)) (node (node (lf 1140957193) (lf 918833285130797108) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 7969660047360073564168) (lf 16040468655) (lf 16040468655)) (lf 50033349713947) (lf 774702701744422923)) (node (node (lf 10671562903) (lf 1116998268757737526) (lf 10671562903) (lf 10671562903)) (node (lf 12013887643) (lf 999880487445594132) (lf 12013887643) (lf 12013887643)) (lf 1108016365720846534) (lf 15436144742)) (node (node (lf 6375858207) (lf 9150539929242110165056) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 104465953325118) (lf 125907840311491) (lf 125907840311491)) (lf 64877763379250) (lf 954846689523843096))) (node (node (node (lf 9739988966106397196292) (lf 954857684640120876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 1008922871877861460) (lf 12416589991) (lf 12416589991)) (lf 48933972254741) (lf 3162391)) (node (node (lf 1204243) (lf 9150449850652492824628) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8781343810401557757964) (lf 132503030849709) (lf 132503030849709)) (lf 53332690018337) (lf 1008892084880637963)) (node (node (lf 101715631349911) (lf 1117004865827602486) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565935485086) (lf 747685504442744864) (lf 105565935485086) (lf 105565935485086)) (lf 58830449360938) (lf 1026937269984591883)) (node (node (lf 53330676293661) (lf 8855473088855513284672) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843527) (lf 1071964470836527172) (lf 15503843527) (lf 15503843527)) (lf 2023543) (lf 10201415704)))) (node (node (node (node (lf 548875) (lf 7084324429206577840156) (lf 548875) (lf 548875)) (node (lf 8265006124671624773784) (lf 868442) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 43985633099788) (lf 1153058410315284664)) (node (node (lf 112711552835717) (lf 11543593004) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299309604) (lf 126450951569498) (lf 26391299309604) (lf 26391299309604)) (lf 16577716423) (lf 3227973)) (node (node (lf 29139004465157) (lf 954862084163272756) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 7969903243938975268876) (lf 29140480991253) (lf 29140480991253)) (lf 15504023779) (lf 98963160465419)) (node (node (lf 18143888236565) (lf 1080989262411497526) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 7453250307880231714852) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 132507192058063) (lf 123152416636939))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 16643981418) (lf 55528894341157) (lf 55528894341157)) (lf 7449731147) (lf 17248952545)) (node (node (lf 1187975) (lf 1116987273641672748) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 9150621013826612281444) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16711885013) (lf 3227993)) (node (node (lf 117110136348821) (lf 8855464075059188760628) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184565) (lf 7231862348601457147924) (lf 136902151184565) (lf 136902151184565)) (lf 1099004218327990436) (lf 1026926274868150283)) (node (node (lf 86321998758028) (lf 918839883140268096) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412128323) (lf 7453367404769078444074) (lf 46734412128323) (lf 46734412128323)) (lf 140753663541484) (lf 7822194189957278826520))) (node (node (node (lf 11074183301) (lf 1080949679992946716) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 8486529206778466173004) (lf 125905692565637) (lf 125905692565637)) (lf 6107603027) (lf 3326217)) (node (node (lf 2214731785) (lf 1026919677798301748) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 828750301493461000) (lf 12819226791) (lf 12819226791)) (lf 50033282596890) (lf 10201653272)) (node (node (lf 13745439023113) (lf 15033172022) (lf 13745439023113) (lf 13745439023113)) (node (lf 11946770586) (lf 1071938082557460500) (lf 11946770586) (lf 11946770586)) (lf 1108016365720617126) (lf 16107233392)) (node (node (lf 14966595743) (lf 105560230543424) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1071961177267748926) (lf 125907840311429) (lf 125907840311429)) (lf 2007219) (lf 1116976278525100056))) (node (node (node (lf 684626317392527492) (lf 1080958476085542956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416589961) (lf 8855464092651374805076) (lf 12416589961) (lf 12416589961)) (lf 48384216432660) (lf 3195163)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (node (lf 16174686381) (lf 7453223273088327909388) (lf 16174686381) (lf 16174686381)) (lf 53332622901280) (lf 1116978477548142603)) (node (node (lf 88520954912905) (lf 1035944469373550646) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362584096) (lf 101165807829024) (lf 4362584096) (lf 4362584096)) (lf 15906676941) (lf 1080980466318344203)) (node (node (lf 87046201075363972919820304) (lf 123158993305676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829040083011) (lf 1071978764487688286) (lf 58829040083011) (lf 58829040083011)) (lf 974951) (lf 8265060162915189489688)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 130305886822541) (lf 2105589)) (node (node (lf 918828891648401540) (lf 8265060173910305767468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 136347495776346) (lf 97318390292645) (lf 97318390292645)) (lf 999917878626533526) (lf 3260743)) (node (node (lf 117108257235091) (lf 1026919677798596660) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557064724) (lf 1071933684510949388) (lf 3557064724) (lf 3557064724)) (lf 15504007331) (lf 1105974)) (node (node (lf 144131132739452940) (lf 131948912394294) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 5033746499) (lf 8781532974780047196196) (lf 5033746499) (lf 5033746499)) (lf 131957436039342) (lf 1080989262411497483))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 9150539935839179931724) (lf 12148056227) (lf 12148056227)) (lf 13893198023) (lf 3187075)) (node (node (lf 1302663) (lf 9150593961442522431532) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 9150666050922397696102) (lf 4228259887) (lf 4228259887)) (lf 16711884953) (lf 3309929)) (node (node (lf 7822230220957885309074) (lf 9150620987438333214772) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 828753600833699860) (lf 12953526425) (lf 12953526425)) (lf 61029942616135) (lf 14228185172)) (node (node (lf 2214846487) (lf 918839884214009920) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 999892582073499690) (lf 46734412128261) (lf 46734412128261)) (lf 140753663541424) (lf 8855211858086892765208))) (node (node (node (lf 188423) (lf 7822230229749414133804) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 9150666036628746534988) (lf 56628540203047) (lf 56628540203047)) (lf 14295916739) (lf 3260685)) (node (node (lf 5436088337) (lf 1116991671687888948) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 972878683709308936) (lf 35737416622125) (lf 35737416622125)) (lf 6510338079) (lf 810733703893778460)) (node (node (lf 48929945346057) (lf 16107044918) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211743) (lf 855785094336987158) (lf 35738356211743) (lf 35738356211743)) (lf 66528037642341) (lf 1026932871938015243)) (node (node (lf 12819095703) (lf 8486511185782886891584) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 122058139484240) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1859795) (lf 8855301930079440338968))) (node (node (node (lf 614411) (lf 7822284272944942678060) (lf 614411) (lf 614411)) (node (lf 101166882275464) (lf 1080980466318524500) (lf 101166882275464) (lf 101166882275464)) (lf 1098997070630109332) (lf 3178785)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 7305676342096147333132) (lf 16174686353) (lf 16174686353)) (lf 141302345441441) (lf 11543085067)) (node (node (lf 119309428072601) (lf 123151745499190) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197744825) (lf 1071957877122252832) (lf 141300197744825) (lf 141300197744825)) (lf 1957999) (lf 125351037190155)) (node (node (lf 123705863954585) (lf 131955086458956) (lf 123705863954585) (lf 123705863954585)) (lf 99739700883462732043010058) (lf 2040055) (lf 8855392002071987912728)))) (node (node (node (node (lf 1204359) (lf 9150395794262824747036) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 126459138850916) (lf 15235063971) (lf 15235063971)) (lf 1062962225558880396) (lf 7449862207)) (node (node (lf 253969) (lf 8265096202707324796972) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 8855464099248444571744) (lf 130303739125901) (lf 130303739125901)) (lf 1108007568218308758) (lf 3342667)) (node (node (lf 86321931657349) (lf 1116991671688183860) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098977826827436180) (lf 6125039689778361270292) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 57181383442500) (lf 123151745204235)) (node (node (lf 17594132365324) (lf 12885639232) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235326147) (lf 882806693175001126) (lf 15235326147) (lf 15235326147)) (lf 62129856913489) (lf 136347495776263))) (node (node (node (lf 4630814725) (lf 954848890023739420) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 112157300310092) (lf 12148121765) (lf 12148121765)) (lf 16040714439) (lf 3260675)) (node (node (lf 1695903) (lf 1080958476085968940) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 7453115184498247565320) (lf 4228243495) (lf 4228243495)) (lf 136904298930329) (lf 3187075)) (node (node (lf 1237015) (lf 12885426230) (lf 1237015) (lf 1237015)) (node (lf 1116998273120764056) (lf 972878684514615316) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 131407143526599) (lf 15033491552)) (node (node (lf 4228112411) (lf 8412670166292385923136) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512599404548) (lf 101166881767472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 974899) (lf 810731501850624024))) (node (node (node (lf 1237127) (lf 8855247897879028072492) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 116555346821204) (lf 15503581351) (lf 15503581351)) (lf 1744981) (lf 3211535)) (node (node (lf 11879456909) (lf 8265006135112823734324) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 7453160222693544607756) (lf 62126769446929) (lf 62126769446929)) (lf 15101321375) (lf 10470088732)) (node (node (lf 48930482233353) (lf 1008918473160097846) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309039) (lf 1071939182069088278) (lf 4228309039) (lf 4228309039)) (lf 61030076604459) (lf 1080976068271767563)) (node (node (lf 1318945) (lf 1026926275271098432) (lf 1318945) (lf 1318945)) (node (lf 1468229558850871302) (lf 1071975470918910040) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 2040053) (lf 10201284632))) (node (node (node (lf 80999653353768227677749252) (lf 8855301941074556616748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1035951066443415642) (lf 11745468587) (lf 11745468587)) (lf 14967054547) (lf 3162407)) (node (node (lf 14161240211) (lf 8412634130898297126964) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 909828289194442764) (lf 3557187619) (lf 3557187619)) (lf 140752589668512) (lf 1080958476085461003)) (node (node (lf 7969822190145161560200) (lf 131948912263222) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288670369) (lf 8191237162221244547104) (lf 106115288670369) (lf 106115288670369)) (lf 7584211023) (lf 131948912263179)) (node (node (lf 106113677893777) (lf 125358553464916) (lf 106113677893777) (lf 106113677893777)) (lf 13826097355) (lf 66528373178456) (lf 1080947480969560088))))))
set_option maxRecDepth 524288 in
private def p24247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x342602f81d70185341e0ec81488cef199c33b4d0585da190a664c05f1991340e063802d00d134061b280c299ff04d409e80f5063133f6275844699f70e4c1ed4cf980a60f4a67bc39d07ad33d6205808099e714ec5894cf189d607b2152c2a50c3533be01483d499db00241ed4ceb8d3619da674c119046e00aa03fc65900fd327664e8ca099cf192c0354c0b887e302a672c0451985338e078814899c306f4077814299bf19a40a1439d873e0e742ee4cbf80960a9420b80969953070434d4ca585a60d9a64ec6470cce050a610c62918311b0612986bf8a2200aa036c05500d91af60388cbe8cc7016433146bb8086330a31bc05b0c6d125e24b84988d7310a464e46b78bbe308235ac1b719510f7621383dc8cbb01c432e406b80aa01aa034c05500d1060e0398182810701c4041418580e6061203fc07100fd0f6e02d83da87c3016c1f043df80b60f7a0a1c0570285050602b814087ef01dc1fb408180e20202042c071010918ee35e863a8d5f1af4357467d8d7a19f234dc6bf19491a2635f869a88a71a2422946b38d121ad2354c6890d511ac635986ba8d571acc35b468d8d721ac233dc6b90cf518e636086388c8b1b0434644538d56114a00ac6450029190632080148c7f18fc00a463b8c76005231cc6390029063e0da818e98cb17dc63246158bbe185260dc5df183530762ef8c1c8a5b1784296431d8bca0c7218fc5e5063d0986030826088ef178c23b43e980c60fa20a4c05f029114ae2f0852a8a671784299452f8bc214ba298c5e10a6111f62f1847c88f3178c23c44758bc611d223dc5e308f50c6e2f2831a8643179419043198bca0c62307c5df0c1d184e2ef86128c23177c3084cdd8bea1832613c5e5184d2fce0308bf299b715bc30d4cd982be07b20b3c05f0396059c0a44c7b8396017c0b08c7a831f01cc075818f030501b6275806c99af13543104cd3841a334c1054cd58ae60aa2669c63317fd33462b98418999f052c037c04100ba036c0374ccd839e13d4106469f8d121a7a336c6bf0cd9332e079802a9993072c0614cc78be2171a662c2cd0b35131e26385c684b3016412c4cc380ba01ba660c5ef0c4132be00a8caf0ca932fe340808285d30ba40614cbd85d6030a65dc5a1089132e627a849a996f1a443234cb58d261a76360869c99670b0c0614cb181ca083233cc04d012901b6036867903e11976016808287bb01541ee40ad815a197435f86a10891199633280ac995f1af431d4cad815a197435f864700d532ae0268092995301540a98142982b13a460a4ca78c961a92652c65d0159198e331825880cf015403346878c961a1a651c0cf1943015403640678062019a64fc055006601a264ec4e9089531be0568c6f03e1197e00a80ad0cbe18e2347c6bd0d1d326e10d82aa990f03c464346818d0202b2337c0ad0cde060a60ac0ad0896305432e4c99858e16ba64bc64b0ca909f603a827c8d071aa4344865a8cb31a0c35986589907037c1508c82992b081c28047a98f520424086883e8f531fd408887a89927113c253846a992305341894c8f86b20db2646c203071931f606e8c7c9917113c2e34c8988821382321c0db0c8531b60588c6c990f017c0eb81488cf319e4325c6bd0c9532161cd842093cf02fc20149e593ca15ec4f34c29808630a2329c6c10ca51a1634282e29907012c0494c8184060e3a45dc579117531fe05680810d03197435f86508cff013404b46438082024a31bc67f0d0218dc32186470d3231fa330c661015931fe63f806a8d2b1af434a48bb9176160c45f46698d7a19a24f3c9e90b06279a63fc00907b931f60d38c6c8ccf1afc33346738d7219ca63bcc770cfd1a4635f86908cdf19bc32fc6c10cbd19de33b81ec98df31bc33b463d815a198431e8669028531ee078814898f3199c63bc6bf0c8d31d6321868098e7141c2b046638d0202b4321866298e30b84342c0ad0d0a31be35f865c98db01240494c6b8bde188a634c247185d319e2f4860098cb178c257861098c70814630c2f3071d317e0f284ee98bb17142654c5b8bd2189262cc2d506d9315e2ef86290c1d18362ef86290c19315610f802a989b177c22a84af1899314e22784ca98a317c4312433582420cd2627c1e906dd31360978476866b177c18183350635312e2f184550962048c23b4c4983ce0dba623c331188b178c18181290635310e2ef860c9883080c2804c3f86960d341848282987b089416682828b97172c30d42c985920a0a61dc56f0796106261cc5e108e930de2f883590649087610e821b069d30d61a5834f043630ce165828298270e846094c31886e0e842014c2f8bca0cac18c46158c561852616c0b5017e0832615c0630bf20fa2614c05d01c205bc037466b8d7219aa613c3030631309605d802a843f087410f85dc892f17e424b8063086e0fa2611c439080530862fb860c983f17442eb8498983b18b430a4c1b8bea184a10ac4d309e1083e10a80b1041d30662ef8614982f1a4460ac6bf0d41304e21b83fa893b12742e98496982317941238532981f082c1068c0d8c66186a605c06307320fa2604c251047a00aa603c5ed0952180a602c3f10991300e1f88564980317345ffc5730c352ff61f884ce97f703fc0c54bf98bda180a5fbc45708b200aa5fac6030b7e0c425f9c221059209825f8c2db051d) (q (ReplayFast.packedGroup 6 0x6dc730c0e90285397e16d83729cbb065406480808d67018c03085f90a990dd6146808284db0dd413646658ad238321c0c3810c35136e33286b309b5396e2968e5980c6017c2eb8e578ba2127a72ac57b06b231aa729c5db1ca3175424f4e4f845e0c5a6bec0611af939362b6861a9c7716fc18946978d2e1a5433586610016050a331c50f0a5907ae0f586629aff175c2e8849a9afb0174139454f8a9e17442a54177816e02bc0bb4d2188aa35f23ccc5e90c4118de2b98d7e842f085c31b417782ee084a389c39707ed1c0622784688daf1c04389822f0f3118267228e3b094218240a5873f0dae13ba003c013000e3482304c6091c752f2e1ac8bca9c9715a429546cd80be01743664e498c8e1a441ed4d239a460202723c5710c3539162fb8e0e9c77018c02f8e3b0939390e2fb8e4085c71a1c1714e4180c6017c22a849a9c7f165c2a74e3d8bde15ec3104e3b817602dc2704e3995ae055456546cd8d961b34562805f00ba38de0a68aca8d9b017c365805d159d1b2e365815302b22c6a365cb23029e2d42304c4b70c1237ec36546098c12383c365c6cd0d9638d61ac8c509c670b5413946d78e7e1b3c0f487268d871b5c3614e3180c60184717c50f0a9938b6326869707b600240344637856a198a12cc63704b1089e2eb85db044d38ae23a813899cf111c67386a49c5330941f44e27887e0fa2712c0b50166166a1fdc39b07f5388e06e81a30125388622d83a90bb916ce2d986190b6d1b8637085dc9c3f082427f47a783c60dba385cd291a4d1b8621d83a907f91b4610084fe8d931b2436887a7021a20f2368c10902221fca364c7c11036042c48546c38d861b4408886c88daf1c2c36b810d0dc11c2e08581090e1538762f585fe9c37155c6334e1988ae0f5270bc5c306293856283851e9b5f07346d74e139c0a17042b04e118bd217fa232c5c108ca148a707c3391bed3836287852a9c17141428f4d858a5a14ac0298d849c1315e46394e07860e047418f4e0589a61322701c57301220aaa700c35906dd37fe08183149bfb08fc19045f38be614242e34dfb8c5a37e62fb860e9bef18b43074c19896630626fac207071d37ce1da84689be315a430d4def85ea16e26f6c10d062537ae08883129bd317b43004de785fa379608483129bc70bf41894de1866e0cac0994ddf820606ba6eec4ad1ad9376e28385209bb3128c6a64dd7894a36f26eac44f094a374e086846a9ba30cf460c4dcf867630626e6c44f1b97134c6024dc98bda0c9a6e3c4d3099537060168069192e19726dcc4a317f131e62ab85fe8c2317dc25b862d0c21050664f8c790281337e2c18c6a8447088c11285dc97cb1774112834e96ff012466f4b7d96fa13942758b7e96fb2f942748b7c99bf037c14c80969783039466f4add81ca1ee60e780c284db36e40e68213041637040e6833f06060d9c05c82cf058a0b2c1a781a10346062418f816704da091411b823f048e00ac56e87b90c5e16da3dcc7b91782319c50f8dc58aae28a25e0c5eb16be18025dcc5eb0c012d7e2aa855314451ee63dc8a2a95bb17e428a85488f731ee4512855114611ee63dc857b14611ee65e08b4f162e2d7c56e8bb90512053c3dc4dc38aaa18026dbc05f1b6d34b625684551a5937060e68ca49b7f141c2914dbd889e11aa6ddc2db06d936e60e682131b5717dc6d54d1d9a3a0f6a6dbc063093936d60168409010136ce02781389b5712cc6d54db1994e11226d7c2cb018536b631c864899bf0734061463d80ae18f20dec1bd19be19c40c1427d84320a2c13e4dab8c56310a04dc5310ade15c404d43e1886614dc1f04da980fa104a6d3c56306a6369613d83489b4716ec3104da18546037c04b44d989b216143104d9f812206c26cec5050a41307619c8c1c9b37048418d4d99847e0c626cbc129065a0c6a09ec62d0c3504de09e8019026d36562bc86229b27175c2954d9186a60e2a6c7c2cb06cd3636314861a9b1701c403a8d89845e0a4a6c3c5690b7136161cd83d29b070bf41884d81849a0c7a6bfc091084135f61e5847a9af718c417a85b09af3128c3014d778bd2351a6bac247064135ce25386029ae318bc30d4d6f85fa0d641934d6d88aa11da6b5c4d118b535a625084f89acf155c3004d658af215926b1c63304060e2a6b0c4a31aa9357e288852a9abb144c0154d5b80e601dc6acc4d30999355e03980771a5535562f486029aa718c46a8c2f5071d336e2f08cda9a9f18c430d4d4d88d616f43014d4b825a11ea35fc5130d7d352625684f8840308040fa80c29a8f12843014d45825e0c7a6a1c2db05213506088819c9a7f178c30d4d3d84360a0a69dc07700e234ca69cc32b184d34de03b80751a5d34d617683889a67110c2074d3180e601c40cdc1e7033534be28385669a5b04bc23b4d2b889e133a63ac0590d321a5463a8661001a0962694c0dd0185349e1ff8d25990a100a691c6530d2534861f08cb7996e01aa68fc03301a201aa68eccb700d114f658a853d1615346e02080948b1b167c29b858c9a3307440b281488d83177410f86c082ff0524243817e9a2f033401c840b0105345604881ac8a8714fc2a185dc85430dfc63e81a700920a8c1508cff0bc6343a689c3a507461772337c075057619ba63bcc7704b134461ce83d29a1f0e1430d4d0d88aa11d2685c4290d35) (ReplayFast.packedGroup 6 0x86c2984b439a5e2d0a747c2ed055d39a67418a2c98f324e463c892c9cbb34bc6b28ab29c87014c2104e2d97f2208a709c1111bc5373e088846a968715942bc892e96830f3c127853096772cec5a1861f1681371620a85329b3b170c1894d758af631aa68fc2f1077d34661e7842099eb08a418b4cf39a5e359454f4ce9953a2aa4673ce1b154d3366697856714c621142e18dea9967140c2b34c7782220c5a63ac5eb0c053066121853297c734bc6b28a6e978320e42ab88369773128c5124bb5894631e25d9c2ed070d2cf612182ae96472cf459184e916812ec6088846e975f079c0cc4b8f8222079c5914b7d8222079c5944b7b81e604ea5b4c9211a5e24925b1c90b1a5e243a5a3c46b162717141894b0b9aaa27aa57dc2cd0b2d2bd62508af509ca13ac5be846716552bd657a8be309ce2dea57bc4a311f12bd62338b4709ce2c9a577c1e709e507660698ce682ff07640bf4aed848a33a2337c1bf0cdd01b6069806c957b154c5dc479781a638b23abc0cf19b11636219858c86eb00dc1ba474d8af2384a384c5531b891bfe0668cf48dfb0b145e041bd81de06f235cc0d70d710b2621282c88df7075473a46f783aa062a0bbc4f702ed1bce01a8e5c8cbb15446ce4611896e373a2dbc0f91a3115d61958d74886f031c32e43dd86060d221ecc4af1c8509663158c18814b0cec30840a383aa2fea025c56d0ad6012c05a86fc809715ac1ff400d8e9a1c243ab84050df600342ba85710f2d0036025807300e201dc21b8ae300ea2be40068b110ada088473480a3068a2c1c052861f1629029603b80710b1e10fc58987490a762c2a051c04b086e00340518071009601d403b843715f215b4110856900e62b8c384861901660a0c10d834515de0bdc57d40a380ee01c4588807100ee2c340518b0b0ada01d457c87090c320294577821b05060b3416185b6814b018c038807500ee2be40398ae30c321bcc58a85b71966074c30f8b06814701c403a807715f215b41108e690ad21c2404e800f014a028405183d904b22bbc10d828304a60b34022853d157e31d41ee425987b239a403b807104b22afc02e86f30a7a153c3a446f38ad215b4039807100ee2b8c03a8af90c3216ac1668345018607243794259813a0294051807700e233cc12c44378e121d3437d8757080a1bfc21b85748a970e6c23d44378a961c24025807100ea1d5c20286f7003a10dc1fe46f7809601c403a87090e9a1bfc3ab84050dee10de21d843715ee2bb455e826f15e92ce61ea847484df09bc2d94aed813a000c59c806a8def01c403a85690e120ff4014825315da1d1411786f69673003c0528e488a971c243a686ff04421bec3ab84051672030416683fd0742152a59cc2210eae1014141802907fa10ec21b854b80ee01d42a78e910e91012e384874d001a1bec3ab8405171e3a3c2ba804b0c32037427f80df0df63a3c03b80750ad2152c5d98bb116d213a469b87888a9702cc11082830436152a56ac5c1099d012e37d8e8f0eae101404b8049008202640c6809d00060284039807700e201d40258bb316c62b5459c81a316d20564034864d0cf607b4274840e8097101404b801b04420a0c1618405012e01040258272971f1c243a68757080a2e3c05a83fe971f1d5c20286ff0dfb1bf404b46ff9d1e1bee03880750df51bf600e8400801b1d34384807100ea003437dc79d0dfa15a46c48794801b1c243a6807100ea1bfc74a800d171e08a414986fa971f01dc03a807115f215a43ab8e8f080a2e3c63b80df176a19fc5d7851d0e8931de03a80770c3216dc2bb8564801b3a54384874d0dfe3a3c110800d01660a0c10d82f70a9715a430c807300ee01c42a58ae315de0d1457dc6f301c209ca2a5c0db04e50036384874d1d1e088474a86ff0ad20034051807700e23a5c734854b15f63a6410d825305062c4c0228053059a2afc5848b151a3e14e463b454b80e601c403b8ae303aa088473485ab05862c4c58a82830a7200841128749196610f42a54e9980e201dc0398ae303aa09cc02e85b30e5f110416680c28de701dc0388b0715f62bac1c6836b0e5e1bca74bc2210eae101404b801b0082012c14182c304e53a563848757080a3a4e21c83fe9d2314242b346ff8eae3a3c20285758dfe15d403b807100ea0a4c208856704520eb4281852e8df73a3c37f85691a6e1bea747c5710ada1e5e69b87968dfb1e742b686fc8e9b3a343a6472f845e1cba6c5c20309fd1d5e03b80750eae15a42b7875f8eb635943af47579b161d5c2b587970f2a3a3603b80751ac9362e6c58e8f0ae63a32747cd370df93a3669b875a8c0b155c3024e0f8bea383a745c0f10032009c6b683d69d130c0c1a54259800e0962743c3b51b7d3a1608887ba9d0715ec2bc8a269d031fac2aa87e49cff23c44ff8111106139f62a8855714552d7e5128b5f143d346e06d8d1a9cf722c41da889e8d7b033421586bc9cf317741ce8e778a2e00aa2ffc4a30bfd0efe31885b485930e5420383f684430884164403f807e14741df4e7588721382726c62f1c9939ce2fc85468b2b075c1b345938b2603042ca4e71881600e40668427072633ec34986950c8a1a941de84a5088d39be17e85c682ef0e0c0bb4e6d8b92127a733c1b71ccd39ae05c80af066e0be2734c07100ee2bca733c0d50c79399625d820a9cc7))) (q (ReplayFast.packedGroup 6 0x12525a0cd2f1aca2a2a595c4b315ab17dc24a484b8c5e2f8c27c474b95aa159a112c3a9109505b6112821b0a59051e13f816d028e09ec1f5874b165635945014b2b9d4a30c413d83eb14ee3a447578a74925f12d424a474b99d209fc0b68b2b028e0a0413d83eb125e2d246b285e91b86143c5a08603186212842538a0f106a1f9c3a58bb49b87370c5134eb5894628626e1c5eb1b852d262f08c3107d62d2475a850f1682355425084a7106e28443a787e9176b04442278bb49d6b3a445144eb38946286a5a4ce9f154e30345a4492f84f60fac5188d65125e2142758c35913313abe2878e729d5b175c2e884949d4f0d4c3114bb5893a05142fc8bb5005533a61f5827b02da300647a8d6511ed2ed61d38bb497c712842354b438222159c28185c10b860c542368229075a14c2497c11116f9212e1cd852a90472fe44694147965605b413f8c3104f60fac5c18b430c66051c30bcd65125e39744258d2f17c62a2c0888c93180220220a3cb8316923a9c6748a2f1c36185c54488231926175440384b5093a051c0a2836703160d2a411ca891926201c25a849d092a051c4114ea79276386c4964b49927229dc54a8b491572324c4058c01896a12740a381450b2a062c1a585db0baa12525a1c27b1802186c2e48b4318f238b66b2827b17c609ec42581111a5e38b46de8a8a9d4b10ec2cb4c799d4a30047538ead18f221242ab8e2d1c2131e6600811118f238b47364ead952e2144227811117693a9e54a8b4918f3113c5dace2d08d52d0e6008b43127617a47168c7897072ed47538b829a1334246794b8397063a9653b8ce994f2386c5364b8399d23a7c752885117062122752c1111b8a128c6de8e6d8c0a2a226e2cea9152d2ed65a18bb49b5f1d3448f4bb5927624b449c8925121e2e0e2f48bb4909734bc4254b7d9bc62662497cd2f125d2cae0b68c3104f60fac5be80bb016a02fc1fc843b165618ac4018b6b907e2dac736883f170635947488aa2970735947548e9115212dae31583eb1b5e280c31583eb16d63a942104b6b882a30625b4c29d1b8920fe2878b4c900718ac3168211050209fc13d83eb1706108403c8299011e00ac7538b69100629dc5338a5f107e270c26981e709e22e1c2d08b6a90070c2c75688471a8206044014ead9d52273c42181111d57079c0cf4b838c5618b41f58b831d4f33cc6848be297072da47528a7714ce297c41f89c309a6079c5c38b830b3e2e12752c3ad171e3a764238e9d15013a7e7548a949d3b0444692c44f08d92da65b48d2516c539b66b28e9114e92cf61768b3c9b5f24944878d259d52246a684cd651a5e3aa45454bfb889e39ba5c7cea9141d2df60b68b2b0c0f100c1cd842118622bec20183a9074e0a7414c8b4d0c0e2de65f982708c0f181c30584949657177c30d4aad969a2ab447a8a19165637e25a7c277052e09d2595c33d041e1ea47348b2a969b17d42a34aad968633cc6978be31aca2a2c556884b09a6160c0888b4c969717dc2ee4825904a12dc5854b49909e044453b4b2d91b20d644624b2b96562cb25a2c5790b0628a2595cb4d09d22d22593cb4f168a187c5a54b1f8af2160c53a4b0b874e009c2fb8149093d05b640e816c909b0bbc2da484580560c2c41ec45d0bb920962fb84951047176c5fd8802903b10ec40ac2ef0b65200e1b3834a82db0bbc0b64617822221220b6c40307360ea4295816d053a34920b6c4030c2e0e9c011827f18620abc04480c302da36bc0e58e51069505b61f58c311d36100c01183a707520e6c013801d0276185c6c682af04fe02240618b21036609ec202816d06a60d046848803102a3a94697881d14c621147098982903b207452d896d103f134c71a481d8b3a127c4268bf30a8a16ca40acb0b102a299c42388199c26261240ac815189220fa40ac59d080a127c40a88511046209240acb1f0bf22fca401c27b10062c9c73685dd1d3e207440f88151032208e57a8bf8903b09ec0f38d2f0bf2245c662892b09a6160c5c34803921e246c40e88e3124a2bd40eec4d303ce13ba0b6c27b0696077417d813f16563a747528d2f02da298c53e8845154204446498147100505b60b6883d14b62de44b6416d827e2bd45c7833f02da2df44114ea599b23a9457a8ea69d53113c7024ea79a5e25145fc89e29d3b2c2c74e8a67108e2a0455481111926051c4024e9d9d3a25c452f8b79107d3a7609f8ea9028e0cfa585c9c313d627642518b0a96572c945958b269c5b128424a4b2b9a5e3a9a593cd2f11c12c9648d881d11c624945bc88d2964318bc751861b1b5e3a72426caf5163e38b44264b1f8222079c5958b2516422c7c593842900b60ad46e4c0d901592e3e5c78823909a37244114ea9971e21446e488249d4f24c44678dc986b2372230bc2ef0c2d3a964e18d2f137d2de626981e706b22de26c6c5df1b19185e201834707520e9c30b48419a5e3a944208a63033620f2420cd411a562102752c9d51ab2272a751c62f09fd185e2dc86170bba16cc2fc8cc49d4309ec2dc862f1d422d8c69789171b8e2482750c90f123624946e3c44f1b8d3a7e69789209d3709fc31882f1077e100c011802707363a6c21082f1077e02240618d4f06ca3a762e7834a9d370d140c581c907190efe21d83be8da30b2c368413d8bbe04f274cc0bd04253a5e2bc87989d2b) (q (ReplayFast.packedGroup 6 0x26a303c13d103a100c14cc3a90736211a09ec13d05322e0c40180b50806181c013801d02762ab2401c2991005022620180891909200e5c1880310812ab613f8ea5186209ec1f5840307522ab2401c27f1d4a008c30380bf07f2200a5c1c27b07d62e0a420c27b07d6186c2ef8b82853304f40a3807300e209ec1f5881d08060e6c21082991d4221043c7877b1d521da209ec27b07d63a6c09e8b82964702c45914cf3811e008c14083810122317c59d863698bf2fdc23a847707362f2e08d802a96770e6c239802b031206ba1c0c28116760e025a0c5670a0614aa59dc023011e2fdc1e5847b08ea30c42588ccb01e2127c2e888468b2b0a04011808f17ee0f2c23a827f1d36165224bc55711ed0e061c082810046023c5fb8c3104f62f2c25084b1095e12b4665849706160d2c1a983eb167639745a08e1119e52cee62f8e6d16760c2c1a583531c2139b65538b27153907960f284f29c23134c62d4c5f90a22a5c554880d09a6317a665c02b0266152a5e5c475093a0f341cd8e8b00552ed650a8bb389521f8a24bc3810502125c13f82811d36023c2cac02309622ecc2ca408f879a023c2104595826616525d9c0270616100c1a58b25817e0d9a2cac47b073600ac18581010b2a0d2a0eec85113d62a5c0ee8aa8892f008c23a8477079a0e6c01580f1092d0e061408023109e2fdc1c048478a620a7421043818bc6186c1c08b25108d2dce23a84770736332a5b7c74b17692c960e48b25031613dc0798476908f0e0476788470bc6186c31a84ad09f52cee7368a94964f3bcc70848478702213c1a285e30c360a0413f802304f618bc5748847164b07241088b23831602d40138402908f178c30d862f1b1a213c0118847164603cc099802b073612c423a4b2387d634bc4278023186211dc23d839b005603e4250849f0962179c19f8b2315422fe44c14b238c062a344c889e309a62f2a574c281079611ec0798ebb0055211e2f1861b0c5e3634427884708ea11ec07989e7896204ca423c84f0302008c61883eb080a0a141cd8415080600ac21d80f301f211dc592849f0bf212c419f826113ce211c40281091675279e4f38b2703ce2c8c5b28b6d16de2ddc5748b73021e016415f81c70d792c9e6ac884293cf35644e7484f80320074405c9e703150e0676783450302178c13f8c3104f60fac74d8c0d1d4a3bc405f818b01e611ec1e5841507021d2c5a04381817e062c079847b075a11dc07c8019016a178c1a2849f070212c46164381850209fc5d98cc30bf223d41308a21101639f45a78381055e08a4292480b909e202c55c81090e122c9a5d9c33717653bce2ab8a2e9de3100c013801d0736062c23a847b039204cc0ba842105320e1a767cecf080602fc0c580f3095e11da767c01d07363b3a6a5c3cd1a953b3e23a847b097a03cc0994ebd89423abe3a88dc397f21c5a600c3cd08412d8e05f814894df030420148098b76159a0a3c14704f60fac76785ff0ffe359450247ff94de370c2ff8b630502008c13d83eb10123af460087ff1aca3b8c3f447ff9aca3bcc3ff480987d62d046b283eb1a5e3abc2f48ee30c0620242508d0983fa13ea537c5ff012209ec1f58d09167a09ec6b2827b1a5e29ba684cec91de20fac6844eaf9d522a7a6e1c5ff04f60fac6e18edb1d5e35945184edb8bfe2d8c048827b07d62d042b385c30e96060476d4dc38bfe024413d8b3d027a0fac72e4ce785fa0c522ffca0316c6370c2ff82810046339c75e8c011df23b8c3f34ef98ffa3bce2f48d7299cf2d8c6e1828100460fac7798ea919ce3be47718c011c36201a77ccee31802202a673cce715393bde5fc898c9deb2fe44cb4ef39b862a2470d8a948bff280c0488b3d0bfd3bc60488b3c8bff3b241f585ff1d523b8c7784dd39ba62032600c1fd1b3e047c0898c0100553af614080911d793abe140809100463bbc7574ebb875214aa011c0231d753bc604883eb100a07ec76b81ac8bff2a2454a8ec90bd2155c2ff8a809b87283c6e18a79027a3bbc4e18a671db3134c76c4eef8bbe18ac30d4dc3889e02441f58dc29ddb116c0154ecf828e0a0413d83eb1d7e3b3c6748ee11d8a27fc775c27b1a5d3b162f48ec518620fac7488ea91a5e180c2508ee71dd318bc27c4ee7953612842fc8ee5892a175c7394ee3821a324a770cd8d07d63b846978a709dc33b141f58d2f1b1a0fac7548eb915413b7e71a899099d33b141408ebf04f60fac76f8ce91a5e296a674c5e919d209ec1f58d2f1af229f276fcd8d07d63b766978a8c9d9f051c762809116c60fac7678ed31dba3ae45334edd9ab238140c085c51db706bc08183129db338d44b84ed39d8a3ae47694ed7830234aa769ced31dab17a475a86029da7113c6c683eb1c0a2aa2768ce3513313b3e7628d8d14be2a5c2f48d7919d22a02766c2ef055d36be49e8daf12513abe75786369d9717c41ac86229d93080c31984fe9d8f3aa44944ec588763b0e2018c01873618da5b1c28104f60fac5b18ebf18013b066958103030206ba75fc5e10c3602446a7862f1d7b18dc1e38eaf1d7702ec2014eaf878e0f3c201802b016a02fc0c481af035a044c1094b6384f60fac7578b629d7318bc2d74eb79d522482757c3eb04f62ed422780911b8734ac0c081af020611b41d6863699d318bc4264bb5923634bc48b4b498bf2) (ReplayFast.packedGroup 6 0x6041a643bf831a0efc48c8564877f18c43a58d4f1d46030405f83bf0b9e0de461f834903160094141456582220fac2b28de31c9e35ec2bb85610b8211ac251898299b30a0c1a445658222378c432419998620fac2b28199044a100c21d8e1d15ca3a943178a879d162a947548a92833315940c6829705320dc408883eb033218bc27c84a11b1a39b46de8a8c833304441f581991cda30c41f58c991c3a100c1d48e8b150e15dc6ce8560950f2d345438ea9153506660888629193234bc13d8cbd045e0c5417d834f030234ac0cc8a8503ce274a65ec8af1d5222da64ccaa11d522a325c1c22f1bb515960c6829705320dc40888b6b0aca10ec201801d044a32f46938ea316870374049456598620dc40888b6b07d61594112840315ca3a943178b8309461e567458a168acb3bf43178cbc852f0ffc20080c1087600a40138297050635ec05f80c1031a3caa14bc40107360ea401383ff087602fc0608371031a30c41f58d1f1e5609ec3ca8b430b6a0b5414b8531104a34bc52889e3151a15942278c050c3e0db25a1c3eb0c5e18a45a18d2f031a29445468dcd19b11e560c683ff0876347c2008027017e03047958eb904f60fac5a185fb04f634bc0c68795094633623a5c403003a349c70f80928d9332643a5437186e20fac79686c918e615dc2d7862f0c523cd64948ea9123d3cb661883eb044a100c21d8e1d1d4a3a2c49b437198620fac1b886311e5a23466978c7304f615dc4688f3311da3cc676b834e9cbb0bec1a749198bc2353a1b8c18d18620fac7968f31053234bc639857712323ccc46c85af0c5e0dc472e4f338baa17642a3437184f60d3c1a4818106a634ac1b889149cbb2164754885a923331cc74589191d52248c3178e5c9e630634797c3eb07fe100406080bf004e34bc13d8f2b83163caa796cc3107d61b24112840308762b94752862f1d16246475489228d93063448b844f1d52248431784f9094212d4364846a9e570d9c1a64f29893e125425a81488463171418a407f876a31cc69785871d0e1044206823104fa033403f4f27876a1e72495c2f50b6524064808ec512553c966f189909abb14cc29683cf1ab93c8e18885c305f6159c2b0827b0aee31661a485b306a63162790c22f1b0625c278fc22f06220bf44a54f1d85ea0e2264ccc990b713c6e251882e9e33176461a4f17845214b235bc4b70d6d3c5625086b6970711ac23785c5075a2e0c18a4f138bb214aa788c9891d9e22da787c4a118853c366c188209e1704343d24f0986a61892783c62f1e0b35dc27c4f0387d639b2780c0df0b653bfe1178c76964318c431489ea90332b8440c498b82220fac6f189911d162c844c54efd822232f46b48d4c997b04446a684a31bc6260a606c5df1a9d234646884a1094613e477e48d1981a2fe446842f785ee32f277ec58312450dc60f3819b05120dc277dc9751d9e2292778c5770ac139467288c729dd7095443382fd186d3b8616a85b29db70bf46634ed38aee3b2a767c22f1b053b161da8d2f08220a2c7434ebb8222378c43648bd9d1622f2752c6630a9e098c2d94ea18452198a5b5cc67062e0c4c28e8b6a9d372fe44634e8b8a12160c2b0485389462fe44294e6d98e639762bb85ae9caf18a42d74e518aee35ea716c2d50b7138763148ae49c2301f42084ce985fa2ab2652c1e71c01321611482d50551320e6f1898898f32fe446788d1181b154c70e4b83845214ca387c2ef0e1d2dbe2c18eca96d717142364b698b0631ca590ccdd09422d1a573c3a91b092b9621d85ae95c304446ec4aad84520c42424c50f0a5a14ac127839b184a0ff22dac43b0b69211e31885b89083378c4c6483b80f20aba401c92d1d2224aa3ffc1110f3b2c4c23647639a5e1d8c1da846f02223554428476394aa1d8c41d47958f2a2ac43b188488f2b159c2e08e7f08d51d8e0888d4c8e9710ec2cd470f84860aa2385cc830a65185e0c084cc8c0f241c46e88c91212244c2ffc4d305cf0d6462d4299853202fc20183a7011230c417381d303ae1736728834e85cf02fc20183a718620d241a685d503a2127a14cc089053217341a68ca506ce0b9c2d945cd81120a640c580270616100c1a480c106cd0a6631882f105520aac1df82a50806173c013834f069209fe0e9818a828f0d9c1a4413d85de0aaa04dc2f10b7102260a38089013604f413d83eb0bfe1ffc6b2876e827b0a0475f409b81363b6c044409b8112051c13d83eb013633a47708ec51dd61d9a04dc77b1da61da2044c089028e01cc13d83eb01fe026c3a5876281370fac13d81470136178430d862f01fe04f403980711a821d2c372413d9aca1c4207fc0730ef634ac3b44089813630c4777827f028e09ec1f580ff0112181c60685cd0531022604d8023103a022459040ff813630c4777828104fe051c13d83eb109e03fc09e82990c0f185c3ce87951c361e8214cceef04f6303431985c9053238b40398b6e853331e4387413d8136008c13f8ea3103a0724385409b827a1784618827f028e026c401860705323a9442086350c352106038807315ce2b8441f87490a6e2b92401c13d167a0a665b4813c81ff0e9c07f8c250805026e303813d0bc2186c04d8635027a0a64201843b0bc2186c3038c3104f60fac5b5409b909e0a0409e82990806309407c80ff1862395c59e829d082a)))) (q (q (ReplayFast.packedGroup 6 0x163431781bc8b1b0a5c2c685cb0b9b15a4618850f1d4a14ac21d83c70805172e02583eb1d16299452e84d31c6a25ba2c6c569044a100214bc04b133a1634317804b052e17342e5856b1e05172e3178c3107d60ffc21d8e8b0b9628022e6c58d0c5e012c7828a708b1b012c1f585cd0a0e16344e385e91d1627042b085771862181a2c6c58d13f60fac34c46b1818202fc1fc802b06ce0c2c1a446998a0e159c13d89fd09a6356462d81810c730d4c1a646078bf2180c2508ee48b9b012c52d8a71137e298c26985e90c4a0d644b645cb8b5e3c8c2a7856d045e3baa2c6ca6114d60f862698e3512e90a5e1f0862f009616341f0862f0b9615ac75185cd052e16d22e6c56b15c9172e02583e118620fac1ff8401017e009c1d38b69121a17e4794458d837a242a1f0c04b0c0d0a5e2b6874a837b15a414b40ff8ad63632044c3a7108101fe2b681bc809730c4044856b08020e9c03f8b2b011218642b583ff00fe3a8c2b680c1080200a4141801d0ad2094c1cd8391004e02fc025800d18620fac2c685cb09f212842e680ff02763cac10387a90c723aec40940ff83fa0f8407f45cd9aaa2ac22e5cf05127516362c680890c3215b402585690ad601fc1ff8ea3018210040148283003a094c1cd83a70722009c05f800d18620fac2e685cb1e5606340fe8139035e060434c8ec50c72043469587ec8d3334ac46845cd811218642b6804b0ad215ac03f83ff1d4613e425080c1080200a4141801d004e10ec05f83eb0b9a362c0c58c3f06f216ca2e6cf2b03fa04e40d781811a563554546458d87d630c4044856d0ad60ffc20080c100520a0c30c807f009615a475183a7004e02fc2c685cb9b16081c0c581490b99163600e80271e56212c0fe83e182723b5c0d74299876a1c0203fc0890ada15ac1ff80c1080200a4141801d0ad2094c1cd8391087630c41f5807f11ea0efc14c83b5104a08bc5cb8b93172a2e3429282bd07c216343588698853329247548a3e80ff02242b5840107520ffc21d8c310da22d342b680c100520a0c2b48027017e0fac42e829912563cac0c685cb00fe3a2c7548a468b97172c03fcec500fd2176745890110b9210e0fd81b08da30fac36883eb011215b42b4856b11fe210c48c892d197a3aa47628a4c925b290c76288ae9233141c2f48919089e3aa44968ec50b8e0bf44af492d8a0e39bc43549199ac228e476288a691a301fc44a48518baa151a421c92d1d522852044cd8d0111210658584b7092903fe7828a96811303fc04488411086113c3178f071276214427f84f903fa12846e948438c5e2a5c42184ff03fa3be2420c08907d61b423b1c5131d29146e28d85c68da31b447548ed515511b4648c8a968113363404445cb96d228f214cc299141637347458a9a853328ec5228a4f09a61722044c299011218bc75185b508763ae22dac0230806349c00e80dd0c36388c04985cf069e1b441a54299811218bc2da884d0876349c04882988b6b18bc1ff81bd85de16d2044c1bd01120894201843b1af630c4112840308763a9405f80c107d62a1c1f58d6110823a2c53f45c98b063302044c1bd01122b9c200408985323afc044809104760ab20dec0ff18620fac3b188d1037a326428385c9089e3aa42648c731312187473745c98c6231cc2bb85830b962a4c6a785c90a8d06f661883eb037a0fac72841bd8bd22bd42278ee31d5234ac74581bd153617e44c182fd0b8e0ca428182550a9923461f58f350c6230c41f588d107d63adc48b47638ec630c41f5898b16662cc45c28ea913b92e162f48b851d5221ec1178b6b1b7e119c3014b859d522752598c44f166232642838c731a5e09ec2648d2b0c3a060472e85c69663113c2f48ea9170a141c5b58b311aa92e166aa8e8b1dce15dc5c0cecb1305119623285c696670fac59988af19322cd61178d8313012cce2f48af50a0e2dac6aa84631663171c597c467061e36fa57acd6114f9262e4c58ec7089e17a475489210a0e159c2e3827b05f63cc24c5c9151ac2247a499c22f17e924b648c88af19323b1452149199aaa240e2518a0891ff212c22788ff1d52216c76288fc91ff23fc6e589209097245c47d8ec510b121066958181103b0d9c61f481985f60d223b1c74b103a0ffa3a5c29901120662108c10d1a9906661778e0281ff066407f8225080610ec6bd8225080610ec72b8c311d4a02fc05a818d15ca18bc108874b022220645be474b9236238c492893303ce134c5c08b850a6e2e1a0eecea912f903fe0c6819907d603fc0ee88f50e9638742018029004e0074129813b1c3a100c1cd8391022230c44208ebb0c7308bc5998b31165e2cd4214805b07760c5418082ff0c721a4c67d474b82220fac3a58a97089e37144258aa88e9704441f587630e96393c412c8ab1d5222ca3b1c3bf0e9735343178d6886e306341ff8401018202fc014802705063caa0eec18d053210041d48d85031a0a64200802707fe030405f843b1a3e066400e813b073602d4618837103ba18bc2da82d5104a27ac758836c83bb08446c681dd15ea2aa21b8c3eb0332063414c83ff0876347c1b88401004e030405f8f2b04f63ae42fd83bf1d6a1d8a1dfca891d522a721b8c91b120624b422783b508da34ac0c98410852f0894572840283330dc40c68297053206641df89190c620fac736898a8acb) (q (ReplayFast.packedGroup 6 0xfac298822908f6040c70b884a80ff024c0b8804b08020e9c03f83ff075210ec61883eb06e239cc30b85070fda181c45e881b845e206a1b8ce7306e1024e0b880931252012c42088e7123e134c0ccce3511ad024e049819906a302442b5804b011e008c1a886368333024c025817108aa06620cdc98106b2274a0ccc84107d6066c0cc85070f823c44303881b045e207e440881f10e1207676789888f83260476788ae83370894184819a8c2f3a2c54943719d162aba0cdc56b0796293c23d8421034a0d3a049c04b0ad605c41f5819b012633cc13f813d08f6040c3e08c8309a638146ac85bd030218e4312409390820fac697827b0126115c22c86170805024e1f588411a5e09ec0118093079a0e6c20180c1017e0dc43584093908215ac23d8421009231b404980b3164620723e0cde31301066e0b8804b0ad6066c679827f027a11ec081898b1e4916562b5804b011e008c57485948337012c4208171121a06665468aa113c6134c76f417183320ffc21d892b033210041cd83a707fe02fc060804b0bc620a40cc8401003a00a4011804b02e2233c7974171923205c40cc840107360ea41d3801d0052008c025819b18be11ec25081230b6a245c47089210f82134c401c1e909dd16d62b6852a833705c40cc83ff0802009c48c80bf01823cac2b684010736009c01485b51092066a2dac27b07d616d440149198332100400e802700520ffc060802300960a0c30b88cf9aee317a30bc0bf01823caa0ccc04b1082185c01280290806030405f88cf0502066479548cf8c2e00a4201843b017e0304025884102e230c41f58e8b11e60dc4110854e90a306946904617809615ac0118617011e21440488a470841214602580230ad6185c0478bf7108233cc09e84750d62100c01384b11995185e025884102e229fc2b580230c2e0894467891917ee317c2508d4b07d6141c1128841004634bc13d86b108060e6c4288c78919f245c47089210bfe233a428cd4b0ad6008c61883eb084211ec08d81a500560ea477888510e9524660468c00909f352c015839b0842069423d474b869e30cc1a54225908215ac01183cb044a293c2108403011a1ac230bc04b108205c453f802307d624340cd8c731a5e15dc13d86170bb62fdc427834e8c2f012c42080230c2e0f341cd86b10805066e470874b124105c60258171033505d63188d8b1d46081c665417190821004014839b074e007401181711232317a0b8c841080200a41cd83a7003a009c0118631199611ec23a817502e23542420c5e3105715ac6a748298c5e3a8c420880f88f6068430d856d1039066e0cd8296901710041cd83a71479181e2e28e04852f10041cd83a7147a012a0cdc80b0096066c14b880f0bd2141c61883eb1d1615842bb86071349203e01183eb18e634bc2bb827b14de352c51e839b082a291c20180c1017e0dc21a8ca470502066214bc04b0ad60a5c679813d147a09fe2ed845906a209fc1a742978a0e012c53f83eb052e20ac414880f08aa38141178aa58b8a206a14bc3eb1a5e09ec63985770096008c6aa84a1052e0d4c1a8834d0692213c1848b729017012c4058a7f8ad627762f18d709017012c4ee83eb14fe272c4ea84d318b60d4c6ac8e0503021704405834c94ff15ac52dc3cb0bd2296a4eec19b009615ac4ee8a7f19e6066253fc19b13ba012c53f8a879aaa312c5da4a7f8bd215ac1e58a4f044a100c480843b14df176c62c4a5d88aa28f252dcd9312012776025856b14b633cc4ee4a5b809624344184a4f844a29bc2e64a479676317a1b8c309028d066e1f5818d06e2141c0cd83ff0802030405f802710973cac405c27b0acd066e02585e30ad635c4025837107d631cc2bb881507d631cc2bb8507031a066c22a8617075a212c29146178ad6108423d80491e02024a0cdc3eb18e615dc283856704f6066c504829706a6187c30b834c83370fac283856704f610140c68c4906a60d442b2819a86a3176c22b845910160d4251ec475123311ec250838182060af21b8c18d1862012c1c083ff08020dc4420818d017e03040138f2b07360fac2da89189477170460245b584f615b41f58b4086e30dc41c0c18d009615ac2da838113bb04f44dfc5e90c061284686413d8ad6105409e498b8ad61c3a2dac04b031a16d461883eb121a246674589190f3224b45c089d4925b134c50549198bd215dc3038a1e8b6b15ac3178ea30b6a210605f8840921b15ac1e582250842100c06080b5017e173404980191e55206e18a881b0a45242e23a83ad1c2924066a3847491ff144c32cc2390a590af671d860284fb144c11d852c833731cc69782bd03362ebc081810f08ee11ec25083ad15de36fc066822f04fa196404148d188f60eb46df485d8bf21772425c22f10e5210631780b51d46399427c481b875a204e081847a8fdb3a2c55247a981aa085a3b1cde317f2040c25084768e97206c65288ce8da3014c027847a8b973c84450407f8ad20892025c04b00fe280a0dec2d5191d01fe03f80ff037901fe2e583ff018206f405f840106ce30c4014807f05060d242ea808880ff18a403f45cd8ec60a0a0dec1bd0b9a15ac34cc6311bdd17360de85cb87fe10ec495458d8ada347a14bcee106d906f602583eb052e06f42e585cd0b19172e2b48c3107d60ffc21d8ea50b1b3a2c4e041bd852e) (ReplayFast.packedGroup 6 0x212452a4a3d90a228ba51dc5c5079603a449589e7931626fe6aa84a918961f7a4d8c5090b06369c635498b89b20fc46aa89378952312c3ed492b8bd2180c48cc4a918961f9a2e2c5c514ba1e56049878308aa11ec081812d0ea614bc1148ce71301171652e80e906e209fe2e284d3187609fc26c83f10f2a245e2bc86210c4e16ec486c5bd06a6158c265856584f615923cac09314ad09fe3ca827f0886243213fc4d304fe132c0c084f109da077c25081ab08ea040c2ed8313069616fc784490d812629523cac0931571171626985e10ad2199442887950c36171426c85c907e2294a2e2c4d31da22c8213fc44d0b8a09fa480c3f11d151e562b4879491c30bec18848518ad23632074c0e914111fb64df809315091d4e2eb85130a222f2c23d40e98fda0f2c50c828b075203a44128a4d0ea621261e883c90bc2115442484af1ada046c42885f700560c242ee48518a26143c71440e98796292c0748aab07e23a2c7078aa28fdb286414583a906e21fb4208c411104a024c52648258af20fc460188250ac209ec1a985c1069a06045fe484b93623b2c4af47ed8ade1e5620f88510a9714ac78c85328823024c555428b8752152c1d683cb143627bc1f886391aca0bec18884110516222231cc3f11aca09ec1a483531049024e22a80928a97355451e84a10bae11f42978531820633d21d4c3a914111086765897687530dc41d48a1908420fc44f744218ad2363421089891b063a843f644218ad21e543318229084235521d4c30d0e7e15a41e58f130ad217841e5841f011a14ac29985d70ba230d40c486c086e30dc421c86fb09c20e9e05e81db187d0dc6186837080f701ec1b889fd07d613644fd437180fe01ec1b883eb1d16136429885790752158420085030b860e9c1cd847b0206212c18a453192fe2a4417e83a90a1e0c442008229073614ba26cc4d31ab238140c085c10b7a159c312827b0c710dc603f807b07d6152c17e84d905fa15bc1e58371155a14c22a5c9870a9625da1b8c5d706e1152e2bc8d65104a158413d83530b820d340c084ce89b30c4c2008103074e152a074c7911506276c4c382fd0be20d641938ecb09b20db4189836f01d232442c38e66919f170c18848258af215842dd86228d630c5414980791bbd149625b8c1a89930bf41898373077f040c0ef81aa83bb22fc1178d83132d01ee1f5807b0a4a1ac42648825077e08bc6c181dc899301fc53b88a114da08bc1f58c3114be134c3cf84c9089a17042de85210c4217e424a859f094213b2358c5250d61213e2ca88b28a4b213c29283ad00f6233c74e8a66909f01ec42788cf94060fac5c7484f80f614941cd840114ce0eb41f584151502113c760846c909708a4297440f888601f4207483f8af61c2e16d85a88c0f143c297452580fe01ec1f58c310a4a1c2c42583ff0876181c5c78a79107e1e7a425c5250ade0fac7068607171e1e7e52f845114e51c2e03d85251aaa128c50146079d3e29da292cc3107d6299c540844f1a5606042928ed5155217dc24a84a1096e11ac08688048a4b175c2ed83a7186a10042b78530884700ac1848e78812712bc23a407b88460eb403f870b00f630c422a809315722304558822f1de61492211c07f0e1601ec618842308aa11ec3cf810307d6024c4608ab1045e181c18a44238e16212a03dc07b07960e6c200407b98620fac425884f07fe1004060842300520e9c03d879f81262a5a03dc283119e024c03d445189a638f203dc8c10f3e295422184d31c0a35642078bb70b7a114403d807d0cde1892467c0931571213e4258c31109e212454b484f909e11ec08183eb16263812427c56f1b25212e5548c31109311540494813945a155c510470b80fe1c2c2fd8c3108aa204c77a8b271ded204e2508b491095202e767897c8e17202c1d4c56f079611542958371879611ec2b780230bb2144c1d4874b080603cc05f884f03150d4625082bc852f0f2c09e85d7120104f61e5856f0a55023e114829480ff01fc47a808f08020e9c618807f009604f4049840107360e9c424427f90260c4a112c4d30c4904f614b808f80fe23d403f804b06e215ac112808f06a209fc3858cf3027a212623d810316f91c2e02582250ad6023c1a8827f0bd233cc09e890086a30d44112c22500fe012c1b8884908aa355425084770206378c4aa46b191662a742cac22f1b062612210c3170942040c6b642258ad6012c1e584211082008c112808f0c6e1c2c13f859508f611d4154823b0d62100c01389e684ff008c13f828117ed08961e5856b108224342da8224917b17e473c484b94422af45134849956220a6460880f9d9e266230bc59b0b6516d6289852a80ff012c03f837108020e9c618809286e318a42f181758ad6186a0b8c22f1b7d024e2578ad480ff012c2f1802300fe18bc75184f9097629fc1ff8401018202fc0148027003a0e9c1cd8175101e332a03fc09308020ea41ff843b02e230c41f5807f1d1639cc49b407f82e2024c200839b07520e9c1ff843b1862012c1f5807f06e2163423d85b50c2e09ec7398d2f0ace142455746178ada0bbc05f80c106ce0aac0d2834c86e3024c1ff843b00fe16342008027017e03040b883eb1e5609ec1b88d2f1dba2944550884b09a628ea1b8c09307fe10ec03f858d017e100401380c10ada0e6c1d483a70096))) (q (ReplayFast.packedGroup 6 0x8a264c851009507ae17e8d831d9638d461b8e010456161c2c284d703d50efe26c8dc709a60fc44d68e3512b509fe03d804b01d2214413f850f0bea16d430e818106762a544e788ab099225f219dc44f09a60cec30c8c43094211ac1df84ee879f012c2fa850f0ade294c4c3427f90a203a4308879f0e3a09fc1e78181152a273c45584c985b613221e7c4d3079d18460748a53043a0604308421d8ade087238ecdc7147e2a5454789cf1156110c41f46118c221e7a30ec5b50c23371c50745b594be3b644e1454b869e363c1a544cf85b6169a228c01b004a293a1e7c3cf0be238d44f28620879f265c71e899284ff25f44cb8451132501ee0258e4504fe01ec50c83cf0af2212c41285b4879f286c52e8569067729bc29682fb155909fe2b7807b14a608762a5808f078e02dc05c836714ad023e2b7854b079e087203dc04b01d2060403d862d19b609fc047862d0302133c4bb82fd0be20cec4288a830af2188c1a9838b03f6184219dc33b0c230c4c08687f8899f18b42fb86111e1e133a13fc62d14ce261417e86111bda201203dc181009603a403d8a19011e09fc3ba89c912ee0bf41ac8ecb1b0638d47008c3719be0db42c281bb0f5109fe2278d2b17fa132c13f884b0c3a1d92267c44f17fa11ac08687ee811f29645198bfd07e220942e08e8b14d2158453285690aee143c5a686650cc60f9467c407b809615bc6c6807b099e1e342bc808f0b6b10844e4408f8af2012c2b78a530302113c69583eb011e250c39682fd0cb217dc2f9852b0b6a275a047cecb0e3a21ac32c82db011d261e2da8e0c8f1726c416d808f0a1e1e2c32c478d83022a0c4ed844f1a56261c2f88ecb0ecb157473744cf8ade36345298181150222cc3c689d9154e113c32c82db099e0fac047c56f083a14b403c808e80f701ec074876514a615bc0c48419078e14a629488488b9b10e41fe42cb869e0d2c16585cc95cf2fe446a450d8ad2198a285cd8300760bf4737850d0a152b962b485328c7f07a41b9450b980a171c5fe81c10a1603ac31f404b809623e402580e91476131e5fc88c48097012c2634ad58ad23c5a263c0e915aa2b946b08a131b8e131c6e68a2e898f29544b384d90be2134c17e84c70aba1882572c0e915aa2b9450e463f830619cc31f4ae595ca3ad44a789ef14120fc441282fd1d16286c1888a170ad23a82572cbf9129d2b5652589fc955706045374aa394ba30d43a5801b00520f4c2974a85889e2ff253fc5790b4917362e6828314ef006c01483d294e7180c2de846894df297461a852c949727b44fd875d1405092612485328cb3144c28888488b6b0f1c2da421d94ba15bc295852d078e087442445b59c62196442444c194961faa1bbc4a30473129c3f04023804616d46af884882ef113c2f9404b809605dc5298a5d19b615bc295852d078e30d452b877906ee0dec36041778ade012c07481870312294c51e852d0a560f1c11c8c251092100c270805f1b6e130420e833702ed294e2b7808d1a31292e2528a1c8f3f1e7c53b407b8df601ea51ec189030e144c2888c25147a2122025ccdb0ade18d402583c7079e292c52b8a5d0a5a30d42ed85d5079e0f1c5294a5d8bb2144c3a54a5786960d34184875294a717842ee8779016e02e41b34a4f827226ea525ccdb0c6a012c1e783c7075a03a40c381891496293c11c88491b6e1cdc25087010e75293e2b78e5b1ab9292e2b784e1017614a46124a3b91de2bdc47546c180ba018413b4177834a068c0bd805d02ed012e2b7854b0ade03a402586fb0831012e0c4856f0bc2012c20f808d0a5614cc2eb85d90ba23964360416d82da1d4a3cac77906911d4e51d88488a5308e46ae417784722122011c023083103a63a980e907920f4422a83d90bee104442440e98ea60f441e483cb0bc203a4181812f06360c7c294823d0c361e5442481771ad924de25487ba81d303a43a983cb11de292c52389371209292e4778a47149529365fc88ca94973a6c4824a4791ea1d74476498b8aaa23ca3e1c5790be218823a9c09301d21154625847b025e291c3a9898b11ea23bc3e188e90eb223b23e1c7c3180e23523a9c56f0ea614aa523ce4b0ea7115423d812d0236144c2888753184a02dc51ec4e11cb128ee05c828293cf060461a49bf871609a41c649bb87520d2c0e681aa931724ec48f890507e236ba495c779069521263bc802b0fdb06243a54795836206ac33f8189015e00aa3bcc309061600aa2e2cc3107fe2d8c24f43a9835606bc06e821286e322cc6dd89d885170d2461e85dc84ff25dc5fe895e81d30dc40748c3b04fe171414583a913ce27e4509875d87e213621d4c92b145d0a2e074827f0b8a13441d48a1905162a0c74b8a8485172864074827f0b8a0a2c50e45c587a20f2422a84d10bee18242578477023600ac208c5e10612144c2ee427f86e230ec2e2841104fe26fc3ca427f931609fa3acc3f10e9910462e2837118761fb41d4828b082117160498371143224ac13f8a9681d317141e580e914761d643bc875d14261cec4244917888628423aec4d309b20fc448b83cb0eba212452b47798bc215a44288d4f1426134c26c83f1137638d44b34759947617140748a3d0eb22a5c3bc88488eb30eb42698759148e104c278807903be06b40d8818102062c4c2654a47888628b23acc3cb0eb2) (q (ReplayFast.packedGroup 6 0x7763a683f1133502b6252829880f7008c07f807b015a278454584d31c6a263a056c07b004602b4625835d07d6134c0ee83f39c6a26320eec4d30af20d6c0ee43eb951215e47658978815b01ec011835d015a0fac45c82db118d0fae011807b06ba222c01180ad0af217dc16d835b07d611542578d6d023620fc0c3814909310fae31f87f286bb277c4e584d30f8625121adc4d31b4615920eece3512d902b645486590ff501ee07f85f7080a218c43c87cd00f612dc62580ad06b6077449c435b9896134c1ad835d1c6a21ba1aec50709a6063426c856500ee0fd42af8dc71c6a060446a8721045e1ac46df828f05260c0417f83bb05b232bc040435b9222228c1178d8312e502b607f88e513d221fc4e2822f0a0e159426c855f07d6310c1498dbf0c3201e41d6841e80f703fc4318a2d01fe218c43c87cd1196134c30480ad06b601ec3db435b88be141c26984d90aca157c6e38e350302114417d86b111a902b607f889109a617dc07f84050bbe136403b83f30b9202b422a84af012635b408d812d075a0f146df8423045e24d2056c7f70ed6313c0f4835b06ba13c41b982d90159232e3eb88e513d221fc1178dbf075a024c6ea89c48f9b03fc62683350606218c43c84d3119638d44b98dc7030226ec0818dd70f99232e07f8c4d10c621e426989c506060ccc62989e7063121e64568a950efa24741178d8312fd1df63be85f70bbe0c0c1998319063626c45768a911a26388422d839d0a2a0eaa431c8631196134c43c88d3121b38d443648d38c4e232a43cc8cb09a621e443182db1c6a189c4638c4b0b6a371c0c088d3045e2fc414a827b00f2258a463c4d31c7a38d43048941121a371c0c088c70206375c3e549418bee177c22a84af012635b408d812d078a108c513490d8c7e1fd2313c4d30a0e15e4313890d0c41232e43188cb115615e47658868923712940868b46919721e443188cb1017202c48d48cb8af231cc765841b045e232a43cc863066a31343ef84d310f222144a0807b0f6925064318c4d066a1f7c43c89b5110921e619a83031cbe077c0f4887912b6371a43cc4d31c6a1f1a3efc8871cbe07a43ef48638bee250c4a0887910fa264c4314941930e267c2698609128227044718dd50fa927064c3899f09a618244a089b58a0e15e42b2c4d30c4e371c2b183530ac9264e26987c29283269c2fb85df1282115425780931ada046c09683c5084623644d28551170525063e18940930f269c626899f09a626742bc816d0c4d25ee199861292df12dc2fb891688370fac16d829500f236fc1d6841a92c70d3c0d782fb1bfd20fe2fb85df08aa024c1ec812d107e22824adc181069e06b413d80791a85250e25b8917867a184a3a9c2290ea5237e1d6852291b7179c31246b1845e1ac2463c1ab075202f40e68c3e91432f943a5485b86723192425cd4b107f0f143bc48038a0e158a228c4510e951fbe11783108f53312c450440d881a25544478ecf11e9103622787a9076a0fc4602870109ca10323d4c88312923b3c474478d934e1e344cd479f821a378a3c6c3f11d8a21ca3c5c22f1d0d1d961818c350ea70ccc613472d82062f8a24cc499093610f4270471d875a392a38dc1ab035a012409c46b393d2110c4db465985b618fa30ec35304f60f72264c10319250b2e1988d9a81d338d4469408f865a366a03dc4a51005012e1d682470a5d008e047802300f6012c39f82ca811f023c011807b009603a439b82ca82db05b46e3408f8046012c03d808f09910b2e181856f14de062412886590a5614b41e38c0882db06041a98e88811f15bc1818aab1b8d01ee011804b06060944074816d00f6299c52c8a330c7229a42b489b1059629940c4808e80f705b45048a1901d2008c025830302da27bc03d856905960604542416d81d2292c011816d09933584509416d81d2008c0258303047a2a8a047c50f0bc217e435985dd08b6187203dca1913de18e450d402380f603a472284c914a6214401183c702da1c6c49288df1212216c3868915124e023c3bc81811a560fac3c5471b9c8a13245298023078e05b403d80e911d639142648a5300460f1c0b6807b11da01ec383808f047b134c0c08c5282db15bc0b6830307ba0d3c0e98189047a1c6c6ae423d847a1842264c71d1c8a01ec39684c911f91cb638e8e4500f61cb426488fa8e5b1c74722807b0e5a236c2698e35118d1cb672284c88e3b391403d8405077e1326181825101d22a8c0c38189147a132430e871b8042184230ec3d3181214ba264c45b09911846015875301720d9c1ee44c98bc217dc51e85dc84a304ac128831e879f0ccc30743bf948e23ba03dc30d0096391403d427f888626a210ec443140907ae02681ae80f701ec02580e904fe132410e85350a1e17d41e781ea86770cf430741eb86760efc0f545299d9621a4294895c877f15e44cf8ecb10d2257416d89170b5107ae4bf88ad0efe07ac4e8433b877e1364269818107e20cec51a87c312b50876264827f00f60874308861d152225ec4e6870b8af23b2a30ec583133e3b2c4a6461189b2134c1f885c9136a38d44b1452988861c2a10ec4c904fe01ec0748a53043a06040118611078e06240c3856f0a5217643bc852d19d21c6a294c56f14a605b41a48367017214a2308c4d31b8e172458f896f1d962702011ca530ade) (ReplayFast.packedGroup 6 0x351c23b4315862a0cbe2f4812f065e180a19ac22908aa2342197c4a11ad90c56097831b065601ec097831f186a061c11484ef046e0914308845708f60eb46df89eb07c22662149c237048a00aa047c16d0526023c18a87f5180e25c218ac29302da0c5461782291bb50c562f285530aae30bc1958c35046e091418d81a11aa61db453a84d510910a4e0b68d550952108422883590bd208941b8418f9322278c71a84d3151905b6011807b031e29c45588aa1151a113c0b6893109b20d6c2ae8edb132105b60b68990831f01ec0c788b705262074494418f852601ec19a818f10c223042838871065e22ba0c7c3350526063c17d87ef00f624ec46b85070be2322c48f423d866e354a0c7c335052601ec0c78a9709a6371c0c0834b0d0626620c7c50700f6063411e822f08ce063c13d835d13020bf42f884650629063e1178dbf07760ecc2838d2f0ac6362414785790b0a032c04086510cb619b434486a907ee11242698dc709e2063c18b423d80f6235c48f823d09a61a0c1a544db9c6a21c2233c75d1d0e08bc48f4293852601ec50e429380f60cd4149887102da22ba149c33500f60a4c54b899902db134c0b68c5085270cd4149830308ce34e411e8c3488cf01ec19a82930606119c1818d39045217947438a4310562a643c185e50af211b42a88aed1526135622d851510b9119e195831a852701ec149881f115d0a4e03d8335052626644c085070aca15dc2c18dc7132a06042fc84da85270c0c14989eb07c30d642334293831a1ac474483dd030209ec2f8872d06b234bc31283e11b8e01dc26b84d504521e047658293051e36fc74385870e411cb66e389d28e43032c01c8c7e8d630c0c1a983e1186a06046e38a1287c30c0c18f8103024217c41f0836f0c4a07a4269880087c31f646eb89d2866b01ec452833507c201ec5358a6112ea134c2f28a790d6206043e18a7b105628dc359c3f11ab11ac62698e890d070d4c62843e180f60f8453546599df6244a1f0c9c707c22982313c32506da0954719460d914e141c227886b0bda39ba304c683088d17262ab846c8b7b24cc52645b58f82247a2cac80f1275157e76789668a17180c2dd852087d70ed41f544db86061794450834f0bae08842a4446d9bb6169c143880288cf27ac1b781e905962032228c2cb0f8d108616587d286e325a45fc84a905961fc219ac913045e360c4ba41e19e061062056cdbf08ce0c5a03dc1e100f6008c19a80ad07e6298a056c1e100f6008c19a8983153a29f422780ad12420bf42f98e0f153502b6056833583c201ec0118983066a298c626892105fa0efc189433583c201ec0118335148a22c44ea8a9d0f121e1c0c68a7d07e2323c2278a8503021d9449082fd1b060c4c14388090a150cd603d802303c2260c0f0807b0046275407f8a9f0e162a720f0c07b03c222cc19a859512490cd605681e100f60cd440289d906e229245408421189a299a210c44f076a1c04236815b1c0226121b8c1e100f603fc553898513b20d641b841e183c2108403d802308a2136c453889707e231cc20f85790c5222d226dc093075a107c3148dbf045e245447e8825124d11462fb8451114e225c73d889f104a1c0445a84a10c19114622884db1d0e0854117891489b723f4767895e88a3103448441e1884201ec19a8c4d015a22240f089fd042a27ba0f0c9c90eea1dcc51c897708a21fe452c8ec50be218941f68e0106da03540f082d709b5108603d8421111223bc117831105fa253a294c41b18e5108607f807b015a108443d88b50af23b2c4354421989a0c0c07f85f7084214a4534844f06660c6c39686128a531d4c4d0841b1c11108607f89c9150615e421044ef804a1fb224cc9151d9e25da228c35912ed103644f83f59d9e25aa1f9c62d10b50efe08180e880f7391403d432f889e3b6a0eec4d10c4903a62578d6c815b17dc1978df680f7008c03d80ad01d2282c26981dd0eba0fca0eec4d31c6a2582074c9df13661d744e540ad80f602b407481dd077e11443ae84990c5217dc20683f50b6912662698e35132d114626985f708a218a462184a1096e13bc0f487da88a338d44b243bf80f602b40ee83bf0eba269a1dfc9b90c52107c3c689ac83bb221c074880b00f602b407481dd10f218a41df841f8bee0fd62578c42877f27ec743822f077d077644a88fb045e360c4ae40e980f60cd407481dd09a6107c1fa875d0fcd0fd62fb81e909a60fd220fc7db0bee07a41fac4ef094225ea10ac3f11d89077607480ad03ba25f403d80ad066a17dc626821506061f244fd83b5094a0fae2378e87020608a418f41dd866a07741e787fc83bb17dc0ee877c879f07a4700421583ba2902074c335015a01ec0748c4d0bee08544ce82990942129430687d6842b17dc4dc81dd8c520f3a074c07b135e273c62689bd076a1d4c6df40ad80f602b40ee821509a6189c48680e9045e2fc413d88e106bb134c1a4834f06a6060431285bd099503a626980e8842b01ec05681dd06ba0854455435d901608562bc852883bb267c0ee84d30bee167431388e30d6608bc27884ed0942085448b87d4842b056c18b40ad80f60cd405687df06ba0fac44c87b5088607a410a43eb8e9a0fc4441435d89a6189c71a8e5f03d21f2a056c335189a02b44cf41dd90ea1d6443e40ad933a07744db80ad0fa9))))) (q (q (q (ReplayFast.packedGroup 6 0x5c61f8891f02e222ba278c16d074e008c3178ddd0996136e2778500874f0fac1d384cb02da178c01184b309b6377422a8c4b025a046c23a833f09e21754184846704a62f545c8846507e216d2278c3ad096613c43e08dbf0dae119411788bd07e222ec63944f1927a247c31c890489df07d40d0854a89b712cc2f1802309b613bc6ee8455189604b423a833f0ea223e41d688bd1b7e164c11788bb17bd136e2ed84751a960f143a88778874f132c011862b074e175462143a7804618ac265816d074e37740d08500899705b42568022898702cc05883668967165446043a78046152c1d3849983ea13fa235c1fd0a01119644d822f1209114613b8ce504e10fae1f5816c86e30c0c097831f186a061c277837108ed0fae696802285cf080c14cc32b1aa507863028ae683370b141b3416d9aaa05b20c0c293063105b60b681810336008c2e7862f02ea0c0c32c81e11052141c14c844f05ce3b6c43842e78e020ed42af4299915e1e2c521419b82da06040cd41e1920a24ec4308215123d066e18182fb03360b9c517419b94f225d453d8a610a0e331c2bc8c7309861f0a0c0c0230c561754228416d830211940cd81e1152e113c0b641e1830211940cd81e1053227e20f0c8af14863a1c11783eb123d066e2328a06830311940f0819b0302281a173ca13089e141c47c8edb12b106060118633040613bc6c5850109a212d438d818118a6284a0f0c19b140e1794509844f004618cc1018d8b0a02134423f848511420604265419b945e281c0cd80230c5e284c22781e08337224c503819b135611ac2278a310af20b9a235cb35123d066e0cd841b9102230c2bc8ecb10e1066e4d5819b089e11ac081831f045230d40c08d2b083628c20cdc19b13022a64236c5f11b2911966d5802288a312cc62143f580460ccc12c41e18ad611a41d681e085cf14a4234851d08d906661ac8dba82db29e46f98a54811f176c425407b88aa1d8a011c08f00462854047807b004605b45588199094612a45368c4b100d0666011808f02da2634011807b011e05b45fc8ab082db05b404780230332312c5d98d5502d908e62848562833305b404780231aaa128c4ff418f820611da0b6c023011e01ec0b6818f13222a34269875d14a221043e18ab2831f023c03d8023031d023e0cc808f060608e442789248473066404785db047212642508475075a0b9c0b8888885cf023c0cc830311dd08e6173823902da06641fa860d113d0fd605683f485cf05b42838199011e0c0c17d88cd121217b46458914833301ec0cc82e708a224645174451811e0664228846505f60c44117856488cb11440cc807b11820b9c04785db084111460cc808f060601ec411893a85cf0664047830302da08e425185cb121d066604785db033211441738c4b1aaa12842548475075a05c43d642e788a20b9c0cc84650952128c26d87af113a219c0fd84d30f86157226dcecf0f8e13640fd823d12e5119622882e70332023c17d87ef17f221a426d84d303f6119226dc86910ce3b8c3d544518332023c18184db08a2126226dc2e70332023c18184990952128c42b87bd09b207ec26d44999aaa0662233ce930b89119674b84f085cf066404785db05ce312c23284211aaa12a43d6446586063554228cc4b126d0b9e047819906061144233846509a63554251887705ce219a233c451011e0bec3f74451811e0664181845110a6215a228c08f060606642288d55094623742ff88c888a31144483433587ca151a0ccc16d011e0c0c17d85db00f623e444985071035023e0478889066a11542108198881b17e42ee835d8a2a39da19ac199011e0cd442740ad845e02b219ac08f033205b411c85e90a0e0cd41ae844f0b8e2cbc5b5435d861a12644534335811e10340cc42399aaa05b20ccc08f06ba1c3411c85e3033213bc23384a108aa35b423a812d117a0cd21aec239025e0c6c1958199047204bc2f4831f186a061c277835c86e3115c1b84239811e23bc1658199011e119c11c89fc88cf35540cc4335957a248a18ac3c508f50666047807b1252023c03d816d155204bc19a831e811f066418a808f08ce12a4251858509a6159c3d487b48b0b066423384a30952128404783150bd2134c2b385850b0e312c0fd8e970ab9161e27786c50f5e178c22a8d6d08ea04b455e88bd0f65161626987ad189621dc312835910cd159e2f4822f0c4a0d4c1a58311030231722b2cbf910d9157611e88a289e308f443744db847a244226cc5790b91023e0cc84d90952023c26d8c4b0f75136e26c808f00f628ea26cc199011e131a233cd5503310eee3188f1c862b0664047831508ca312c1dd446588ca358444e44658b7a3b3c2518968862b0664047885908a2241c625831488a3128c2de43bb876621a460387b087671154210431590b21efc25485bc8333023c03d816d062a06642f1845509a60eec228818108ca08bc1d984ca88cb230443884d30f86230c42086b3113511461a588a106a6236a1ddc4d311ae17c41dd827b1e120d221ddc4d30775108611783e0833305b422a831500f6023c269819907c208bc26d88808333066447343e1862e0c4408185c311be11ea1ddc93b11ae141c2b387c307e224f44208904876717045524315811e01ec2da408f862a05b46b0808e86bb0d741b8c237048a18421aec45706b7) (q (ReplayFast.packedGroup 6 0x21ee067815f00d11a5e34b83da90f318bc28040d181a2328243bc0d30f5521d60728cc890e316846e443df8a6a0f7a437c429182921b603a82bb0cc121ae018886981a601aa433c0d90b46112a219c43307bd130665c849e86ef0ddc26048238ada0bbc411486396e22b3c0ab8b5090c3055c0ae815f1631217e0638dc090b7034c2258ca700d118f631e869700220f6a42cc34f03a60d220fbc1f709f50c76149831c90af115442e485380fa04440cf484f848e1432425c109057921262b88b3c908f18a46fc483f832207b2309c5f70c2520f62b78d5c9057175418c4829847e1192412c56d1b19208e11f82a8903f0c040828312903b17842f288f10aa623ca229c4a70f7500562298014903727f4088882e8d171a443454813819a0e5c2048d22901f070c730480d81a6327a405c40903b108f6103823c901328545dc89fe8f3315dc3cc4807894e1fa42ab87e2900b27fc2ab8a048c4f0bf42f883591b0608a43134801858e16ba145cbab16b60c8c5e640a3868e028c14547fd867234d23fdc5071cdd1fe6140834e8fef006c67747f584861fce2b8852c8fe3038410642c788820b1a302c1d50c091fbe17f831283df13a40f747958052008400d87948ea7134c3cc404180821d4a3f6cddd095a1f7e02884748ebb15c43ae47db8ade14ca3eccbc30a762e723ebc0c700d51f5631584b918851a1e71c815f02a62d620b2c1651a0d0b8634382e08fa70adc63747cd8c9a1a3425547cb8032009c1ea428780ea0acc1438c708f93035c67847c78752072c0d547c1873617323dfc5691af50eee19b83ba8aff15fc66b42e381a20b8c03547bd86621ef22a6c51507ca1532285c5570a151ef62b4824711fe3044296831d073e014408a802a8efb36541a9877c8f6f011c66147b581b210a463847b380a617223d8c56d1a9d173e1a585cf0c3615cc61f47af81b232ea3d5c05519591ea62138cfa872f10b41cb83da86fb0df430d4797974e0c8c5e4478d845209d23c5cdb709a238d438b45e7817602dc2f384e11b6d1e1e19b817c8bcf17dc3a885e71a8d1e0e6d6806a8f0308a413d82a886e3143c031806106e11df616a83888ee7109c3cb476d829a398a1bac5711831032e065837484fb15c413e476b8c663252085c10b1d091a5e02b86968ecb054c3cb866b0d6a00440028d1c8ebb090c33143d380a20f4a163c2c715b91b2e75a8a028d332cfc56b814f16b1161e2b485870d9602441218ecc8ca319446e141138ad21a62080c7790056044c0c4845d0201161e2b488ff0bc21b2c12182ef0cc614cc29682af0bb21744288804d108e35c46888587003e05a23a9c0db012d1d3628883c90a551cb6299852d0a220f4a390c56904930f44124471b8c5e16e2386c5450bb91bfe26884fc8daf15a42f08d708d9715a42f086c59ae2008a0b4c77902d1136e1e884da82d32fdc0b4802a8d7b02cc74c46b3836206b40798db28d63014409c468980560624495468388b60eaa080c145020119b601c86bc8cb307342a546518e6e128c39f46398d962b3c71b8ac48c2f17e441e46118ad214b2306ce250b6518160ed834a8bff00e437f45cb86060c6a0e8c1d101f205222e4c39b005517162e28b29158e054c58e45c58b8a2b340ac8b528b8b05340a78ad08b830b4c2cd45bd887a0fa22dac5f11add1656250849c8b0f309401580b90c2d161671385b28acf1754718877882d3132c08d8189020206ac0b489ba8acb252c4a784a312b1157e1cc84f082f705fc0bd44d989b22f5a2aec52d0bb20c622a4c52d0bb21444289831f0a53046401544ff9112128c44244f1860a0c1c01544db8792136a1bbc3770fba12a44fe44db825e136a1b1c363075113062608a0689b7381c18f8305005513665ed861f178d132e5fb802b023611da259c09108391196090832088c326ac4ce84a313410fe65e48bbd06d62dc21fac0f501ee17721c0c0b5017e084a1b8c5f50a990d8e0e781aa8613021c0d641f586c634020bac023011e12840b8817483c30ce412c4175811e128401181e10c5e15ac0ba850109f2173c0fa854b0346107469383f91845078604783f503c20dc4447830907010dc604784a107ea07841b884611026319a230c46118ce3b3c2ab895688c3125c1c0c4a108aa242a0f0c3f5011e078423283811c3622fa1c0c507070217a425984d90aae141c70a8461099513664568bfb10dd12ce70d885e88cb07841fa808f08ca23d47678e1b132d119623284d9015a23da232cf1f092e319a20dc885094e1eb21c0ce1b1145078618183f5011e0b2c0f08a03094e1f9a0f0c1e1094e0e021fac3f508ca12cc20d88f91d9e2562265cedb10c91196011862b1e2a023a1fac3f511260fd42328999157206644f5446587ea28c44d5870b12b10fae2fc854887031fa43e2870b0fa107864ce8a050e16252a0b6c633040612b4280408f804605b404784ad004605c63198c40811f05b40b881e10bb6132c23b838107d607840b685db099611dc096812308ea0c2c2ea808f07aa0e641d3c49b1a0e1252047c707011d0786265816d0046078431784db1bb907860b8816d099607841c08d6c83c305c41f581e08613155c448417187d605b42f1802309960e9c317817509e2176c2ea830908ee11d4091812d075a310c129833f17221b5c2328c5f17aa05c4460822f1275) (ReplayFast.packedGroup 6 0x13243f1417597fe05d2285c50b17722852285cbf912a1130611788b283030cac176823f03010f6e2f28bfe871315cc04882ac86ff255c2ab895886a326a42ab89aa865b15b442641819bfa09e4614838e826702943f140b98662309a05bc2290206221a057c30b060604ca031c115002e0602030c3b51339017e0e481a1041501761e28474803f005c0958528802f02e400b8339002e37ec05c40179d5e02e400b801f0043080c31984a10a01007e3a880210fb21cfa00bc75100421b3c05c80610656017c02e80170cea128428540178042007c00b806101720cac196813508aa1b0417a80b7015e018c02f820d098217542fc8c6906321d0c114874f0cba1d1a196c0af00be017418d83890d9a33342e940618ea2018401086ce80c31c1c00b801f004204cc0308ddd10fa128442586de80c31b0405c8017003e0084099805f00ba1b0c1a8838900c20dfc1ed425387260ef2030c0b900be01741c4837f0b8900863a880b90ca20084196890b0a361cfc39b850a8043157436080b900c2017400b802105da0cdc12982748abb194436080b900c6018402f805d05ea0cdc3c3851b06f2179c717874f0e2e1d1c2aa828a849b09342b8855c8a171b0405c806100ba0bd413a874f0452091c28587428ca312d43c586508e6f128c39b473b8c62361a360c73b0d8237743a886c1017218cc030805d1b861284280820304ee02e400f80171bc11b0639f86c10ea202e419b87d98d9e12a46e1473b8ea21b0405c8737066e0cac36787071dc61cea3cbc63319011e2e258887c8deb04bc4848d448ba7018c02f8e528a3702e402f805d040e05f21edc86111ae1bd21ecc7d50972174c23b40bb884e0f6a05cc0bb01720f641998ebc87b302e428d83d9067d1c9e2b88d3e87b31c1c1ec87370e2e146c3cf86ce8deb017c02e886115920544561460f821a1e7228dc0b90a360cf43a8451b81721c9c38b851b01721c5c30786f500c6017c134861117f212846bf46f58e86018402e8d83045208bc13982ef0de91c9e19887068c1f1c5c2f6874f0c1e359c3a1460f81721c5c198870719d202e438b85ed0c021d3c030805d0aaa09cc3a3875d1cd5146e6748d7c88d3024444b43718a3611a2184c79716b102e605c80bb8f161c9a05ccebd017202dc1b387270176018c03087170e860d641b887d9061102ee031806101761c5c3a783590c520c2430785f50fb31f643a340bb8b3a02ec38b87470aa20c2205dc0bb0172018c03085f51c7d0c26030805f051507fe0ff830883d701440f54911868e1772487c4b11215243619b8c62921704a46cb89098bb611da34bc5e10822211231ec409086d003e31e800f0d2d241e038807715c50f063498645078111e609384788def063437b49058856168422548fd81ca0de417c48fb82ae32721fec43b07f9239e60f83ea91cb01cc65448e3880e158246ac8d5183d21c6215887091c300bc067815900d116e603a82b30cc111ae30c846a885b10b465a8396883318bc2dc841d01be106222cc5db08ae11641498d4488331074655841891bf040c33948dd85de361a46dc4dd09f9235e0aa8ac091ab16f46bf4497846a090401542bf892e23e215dc2bf05762e6243ec5e71c81049e08b8127005520fe0da883e90af035c43e47af8bc6215a389c42b0f5d05d628c8174811f1464047442d885a1c4a469c33d0a490cd62fc833491a305cc35d4829866220a23ebc02d0fad15362fc854c915710ec57d48a9834e22a23f6c1a111550e8622a87ec81130e84044476b89761daa036c15f00d91c3e2b8870e87470e641d1847a809f013c62a483f819220fa1bdc37b0c350b361668d3c919f154c51348cd895e059463248cb8ada34fa458cbff00451ade2f08df08a8f18a435b42d18a1e38bc2a382d1116123262b98d3e8d671acc15746158bea310a25fc4bf067a1852463c5e11c8d1e663cc85b285e318c417842cf859e2fcc1a448c391862adc2c18ab8918715e42bd8ab491832ddc5ae815315b522fe03e8294900320042dc48bd81ca084a45dc49b01e20e9a45cc69519f522de5b28b5502a62b4a167c2cf04c1074e0e9836682cb11546b6847500a20f540138399092a059424d44e789ce0dba45ac427089122ce4678520916311042cb476593fe129c3f145ad884e1d920f6c1b703d916ae2d685ab0c352136314884c8abf018c2af401b8036009409a48af825604641ae409981ba0262434c869084e392207bc0f71dd90c76198812908ee176c22b84590639170666285c1069122b6079818a915703cc0e4818a9153037404ac0490129229e2f284f10bb922963148dd088cb0cc423248a38d7e14ba450c4430b49227e2b58d70913b15b41208ecc913704ac443409b8c6215b404d48998a5e176418f43358a2a0cd244bc573055d218e2b685b88fe3009c00e81328f7310e43dc469983921fc21c4c69907122c6c0ae8aca8713055c0a88ac485e30bc41c4469f87e21332343c5510b4919d634388628ce712c46b6429d83120d3c14e81a88497092c098831e896700ac5fb831487ef15cc01141858ae612ca004c429019a102426281850cea19cc34f865707ee0024040489581ae342a384cb5f0e1239f4518488786060c7a440c03310d121fe0a5814890fb109c0db815510fa003c31e487d82aa06dc34b470d8a821c32437c1bb10dd))) (q (ReplayFast.packedGroup 6 0x1794165812100811c6e31882559882008a056c0ad04aa35542f285fb015e15b428d8d7106ed10363cf88f084ab02b42fd8d55015e10344a884a10136268c1ac825511e1103638d85fb015e1034177856d0ed628ec3178ed30b611c6e2fd80af01360bbc2b6871b08c11036177856d094217ec2b2894b12aa18bc1b885b1129215dc40187811d0d02b620680ad1aaa17ec1bb84a10bd202bc400862f01ee05ec4ce81dd86b207720bdc4a10bf602bc253817b0fa11d96059825f08a110360568115866217941818c270b9608dc122811506ba0cba056c40d0eca0d4c6aa84a1015a23c44a8825585fa0952056c5fb015a02bc3bcc2f50c6224340fa858f0b651d963bc840d9aaa103420d88011d9e1d923ccc54f1d9e221470988108ef317ec6aa80af077602b4478895113461dae17e83590f7902b62fd80af09421dac05688d9147605ee1ac817a815b128417e873f133a21cc05689a68ed723144a58955015a219239fc35904a9153e462882112a2252c77f886487cf163c1f3854e8d93155444846bf9d021fa233cc3f502690f1e2b783c68ceb15544d2452f931623da289c2470a5e2264288851302611946299831d8e9a178429585d70ba20c72306c67901be1832312ca171066280457088f288f31d3429585d70a2611e2299c5330a5a0f4435f43c78a660f1c33a45af8a22235222cc62f05de218a10ac2151419106631784590ad61b2420c418f8bd631d42e38313094211340c7455785ee09ca28ac37305aa1e62264c455093d11f62eb8515057f11dc098c131057d0f361e6847708ea0f1409343cd88ae157409383cd08f90e2e2eb851507162ce222cc62f0ad616ba1a8c3a106a1103622988ea87171f7c23b43718c5e0dc21bfc93711dd0dc62b58ee90e7e21e21a8c3d51a190c76027847a857f0474015425d9892268a057cc670f7202bc092870901ee0afc2ab825d1d9e224212ecc670f7202bc092870901ee0afc17e8557063a0d44502825d106e379418988df0fd109762ab835104ba28121a8c5571d66355218ec12518ce0bb43dc80af0e1203dc15f82fd0aae18cc18e8a050bc61dac5ff87e906a2379441b43518f2e17e42568164863b0afc2ab8deb106e1e5c19b87e9021a324c50840f78656172c1818c2f046e091411285e501ee0cbc2068707023a045418e432f81ee2172193c45b081908261048c60863b0c0c617832b060f091461a85cb01e604d2149c08b07a906062bc88a0815f319c3848951024a06041498d55063a0c1c2f184a10ed611546ee83a11a1a17e40578651004a03cc3a5431d944617a41938809066e081c319838b06a636545104293824a35541498021150d0a4e2508171101106061768d5505260604183c747121e0c1a0c0c63303020c1e03d88f085270c9c404833710510896181832b1b3104961bf81251bd21c241498351044a0afa149c9a311e208961ac82fd0f8d049609289a306a2319a092c22506fe0d641838c670e122f042ab81251892286c18e87e903c63802092c3590bda0cbc19885cb184e18943018125022a08dc14984d1094203dc1f28b48860f0d645118c67060e36ec44543078e120c0c2f2851b047e2fe44438779064d08961bf830708b20dc463387090aae0d4450883590aae178c1128a1b08aa312c6ee83a1095a17e408d8e2b11760f94211437188b20c1c1bf85ed18ce1c244028557057e0d4450882fd06b20dc222cc303060e13240978d4508b208fc23b84a1011d1326181837f18ce0b2c197c32717f10c1e1bf89a3060e23c417e83591bd21f1c3844307865e0dfc4d1835913fe282c5118dbb0992222a020c3070081213648189fa844b17b4112484b89a2352227ec4ad1a1907761b781df03b907f678d882c82f70dbc0ef862f109501060fe81b11c9a227c020817b1d4507760ee84fc909735ac27e4845844a287212ecc4b04ba2fe21bfc37f12a120f63198c8c905318cc6fa4371889e1ef41b8437f86fe319a403c507145d20064a584a70f891f6625081710ac91f1e6aa87bd89420952193c807100909562f8862509a20c94193862304aa04fc2bb88e68f730dfc4a847b3940a26740cc88848f4b178c29484a10de91e2e4798ecf111912ee4658022863b12ec18e47879d9e23e23bcc131023a1d4622a840c8e9f20e43d284a9105d1d1e5da8a24885b131421646f5825e1bd423e847700a6386212ec5570fd212a450d422784ba089a13ac27504e21d0e0718cc28e5f07443e3452382163c2a00dc01b063d0bce50a8e7f1bb10ba617982e8816f11bc05b8522802f005c3974479802e11e234bc0170d2d013e00b804e88b3005c22c4497802e125a093c017024d1cfe00b880085ef005c17b431d802e0c7239bc01711451c5e00b87b881ef005c07b435d802e0d72206c01708191c1e00b88ae8dfb005c45346df802e1eca259c01709651afe00b86be8d9f005c42242e9802e0ba2366c0170f790b1e00b82c68d13005c3444101802e04022a4c0170a9105a600b81688b93005c2e441f5802e07d2265c017099513c600b84f089b7005c26d4293802e0a4a361c0170ef11b0600b892a8847005c2114675802e20f2328c0171cf1179e00b8adc8ba7005c37e45c5802e34a2100c0170401030e00b80c28057005c015455d802e2fda294ce4d011d146e18183311b31132611f8829110e) (q (ReplayFast.packedGroup 6 0x3dc121816b046a044c16a82ed02e2155451689a9168a3b2a0b8c0210242323c4d241138ae2044a0b5c0211c26048209fc1450b5d049e00a8021024e116409f8a010aa6161c4ff413f8b0e00842fd85e9027e154c285413f9af2285a093c0150ada00842fd813f1402252c177855313fe23743fa82430c62144438782af133a049c2c28bf31c6a2fe4138827309a205ac2ca413f802a116400a80210bf618942a982ef05e61fd4121870f17e609c4139873b067e05e40b585ae822711a4157808b0e59005601080150046044c40e852f11e635c42a9856911e1044e00a80231aaa12840108113024203dc17e8171027e15545168177142104fe514888d03322692089c021002a008c31786b71aaa12841b8810f0aa628844f889011415043e4a9878b143d00566aa80210bf6005447a852f11e623ac4628a3b08a608f45b788d8802b008400a812101ee384c11a4015802a35542fe84a100420dc40878a0112960b2c2a9822913fe2b942b481130e5a26740238626821f07742a787991c2620c200acd550bfa128401085fb09fe15941bb86cb03fa189476782fd0a12155440485f3062637ac076810f140a1cd439c8d83045208ac30885af027e051419483c70a7227b42b083f107de005211ac8330aaa20da0eec6ff04522b9430883ad0a061e74231830f0b8d05965fc812192a615544ab40f79402155450240ad8aee1efa010c0f7015a0084181824b047e381c0b240f7815a00842f185fb01ee39343ae80ae81ef0084056812103ba09241318229046a09042ae85fb015e03dc4a883e11189098e01080ad0242077412485fb015e0bbc2b682af1896049a124c57104fa09243a6816883bb008409080ad0bc617ec3d880af0a1e15c413e82490fe61d342958689099600ac361837d08e60a72090c0ad0eba0084056813d0bf602bc0ee80f78bf2205409085770452360c07b41dd815a17ec04d80ae827b17ec057856d13ba20844a7813d127e079c28a84d3129904f62c6894d0aee1d4a056c021015a07740118021015a04f40eec5fb04c602ba09ec5fb015a0084057813d03ba17b430184a10a1e17e422a87af1872104418583d1079200aa0eec95510ca255c4108949129e01f469983f1129903de76588d8815b03dc010866507a215a43a6850f015903de07b80211aaa12841b8838b03ba0c0c3d741dd84f203dc6aa84a10bfa18bc010829905a207744d142d1804203dc31782791aaa12842fe829903ba0b4214cc9510532219213ccd55094209e438d8d550942008442080f7047a37743f8835085330ecc462427986060a641958c2f0b961fb461a40f78042008c6aa84a101ee09e412e835506061ebc28b847c84bb268c1ac825c86ab0b441aa83579c6a0d64273435591123b3c47742d190e63b3c46c425d9062097450a427992a221944a784a908aa1f146238421118903de6aa85fb00460b4413c87470e9e03dc1bf8ecf1bce1eb2168cd55129e12a43e282798ef20eea131c50f0bf2115425683a11a1a0f2434b413d8a1e04f212ac24709b6144a10ec24708c90846289857518d20f241828130840f137c6a441658bc61d42090c2ef0ada17ec15482af0502049c62584b10242346c0b28278824f0cfc0378278824312c41e64105824e19ca056c5670f5d0086056875d024208444a580210f6501e61bb86028043008419580ad048e309a010c211129623ac6748211110a23ac4a582fd024228142f68a03015a181c33183ad0c3215bc010899d00f204145fc84a1110a0c4c72f815b08d61f72082c2db13da0bf439c8735105a36a445f8dbb1c220c4c2128445045608b41ab835507de041432f407993da22144a585ed13fa08743018da9004607f2010c3ad11d6221403c82070042180a103c82d0c060c4c25081090a02081c3ee407993da17ec4fe821d0c060c4c6d4841303fa0ddc0818079108508460568211048e095410880ad0a1e178430386630ade29dc443830311360cba12ac211015a091c1318121042202b43038663075a15bc12a84c705a229cc253833108362002168c0ad0c0e048418c83211056176c0288cff0abe0b4449744c7912220dc11889f684ab17ec1d6825514e60cc41bb4263842202b41238d39042109561d68321020611bc692884c846328b470883f114210846090821104c608c425384a1015a04841088255098e008c3678d830452198c235841b883606643e846cf894225544008e9709a23422263c4a112ae1b3c4d442318462131a12ac25504c7215446c88c5033223da12ac6ff0452181c1d687ff104e20dc4088199104108c60568bf50452098a108c211094202b42fd82310e0209540b88a3a84ab33a4331861909420952380c5fb0fb108c610885fd024202b42fd823111ea28ec22988f70c66081c19b8d911b2908c611882290dff31dc7864231894612843038663075a18643ce87ff0a46206c41b8835040e1bfc74b42118e7e0484056850f0462131c5fc895704220eb4380894c84232fe42f489550a56186410887c51b2a07ec1a989be846308a42638bf9104204441188dce8e7f02b4131c76b0c0d0486056850d048e3554056812104c612842fd856508c228ec367c2fd0e7d098e317856911fe143433280530a1e17842fc86cf0a9a098c6c3476b875a29ca165c94b1b0623aa090c63105ea361c05640418662) (ReplayFast.packedGroup 6 0xcc469e8283187a1ebc00d412580c62054060c02100c60c0c06083e707d6145c0928131817a0a0c42c412585ee16ca08ec281047e221c1818021027e0d3c05982e519aa0a9c0d28094822b096c09f40c184be088409f406380420104199812b00c501ee06080c319b1018e51889ab12b21c2c517404b897a3082020c0210bca018c08a807b1c9a012c1818c2705d602cc11b804103b604c208ccbdd16ea05545ad407b80f60c0c61385cb00c6366c1048021022a13bc1238d99009602cc0ed82590e12054c11e407b80c617941818c270b9601ec1228119064d045618180631b32008a061c0c1164902de22d8b4a80c702dc08a811d00c6009c18180210186062a08ac11d096a02da061c60503ed02de05b8847023a018c0148303016e04541678c450042172c613851b018605cc135816f02c616cc2bb81250aca3b2c230412584e20b4c02540c3823a018c0148303016e045416780210a3609dc175804a816f047405b84b70c2502de08e8279016e008409280c284f3045408e413184ee1d941674125824a26ac1ac8958823b04741818d98823b04741818130823b008418185cb0096047405e818a84ab09541d5427186120fe449f4225817a02c417c418b8316152a104c1d1190e0d2a0a9cad916ea054c5ad41db99ca330c0218320818702bc5188d751455008601082250656358c31981db00420cac11287971ac60b1410480c309ba3b22112c22500460086195830306320c6c11b8d990041098e2c9824117c10976019886884ab119c013840084a3185c193802a83b7076c24c424b84822302124ca3113f2110c50e402186061d2c01088ac84832d147344157974e055c5aa40c790ee1eac0638b00847b02bc3f54235846a14e429d8bd2846b2e8429b8bac84632f645e8840b1605089e02883d6843b03246374135804e007409a4215816602f410641f1819e07c2104c633041108464a9855112a1061631b85c90309081e3ae82430ae22de415441fd856e1ed2085c10b0a46205a0f7c56904a215220eec3cb0fb5018e1818062815f17ec05740d981b224120b5c0d702d5059606b816483af033c2d641d3858a23f20cfc62d0ff906660398906831f115c18a40a3868a028a0bdc0550f0505e62fb88cc82ef0ae4438417183762252004c1c1001105ae2138cfc82cb06ec0f740898bee02220a3c56d13b904fe42c814681ef009c1f280f6827b15e43be85a682630c1c613412b802a319a031c33100c6172a093c6ab0c8104862ae8281044d043e383832e8173022c44e407b8172091411b807a81ef116c1d340b986320c8409584f080f7007c278831a80f3076c0eb849c80970c0c613804b03a630d2025c303184e34f41a44021817a0a0c010401b860a006a010c36507b900562fd8021002a01e4384804b0ae209f412687f518220cc42ec8511075a1afc6c08103026203dc253846e8097008403c80150bf61c24025821d0d7e095407b84a702c9012e03c8021046a02e42aa86c900f2008400a807b13ee01f42fd8709048e012c4d48c27110e0cc408186bf03c6067a025c015004217ec03c870918d21764025823080f704842f685fb0e12091c2b787db078e0f2c29680f717f235cc03d40b9804201e409085ed0bf61c2400a8a2901721afc6b98a0104223a0c7658674817317ec38480b7848e02e203cc0150bca00840898079016e043c2c3812700820b9c09e855317f212840bd86f513fd04f62c38a1f0fca1e9404784a71401043e03c8021002a044c01140b78ad61b1203cc021002a01e405b856911fe091c30885d70a221764366810f0bd6304409e813106b504f628885d907a60c7a087c9530fca2fe425384a1057e280203cc021002a044c20c8015016e043c01085fb027a17ac12386110bb201e209ec953027a285a05bc021002a044c0b88127027e02dc317816b0606287c44689f3042a28045fc84a11a1a377410387f7115a1d2a05bc127016e05ae284858319be18742b140b7943e285c4f98507180e1f946238a01076a128c05b413f802a0c0c010812702e2044c20c89b1142e301c3f28c47027b36e450041138ada208c11f82ef17e60abc1398271066201ba087c56b07963484572811d063901e6366807880f71afc250813e802b00540878021024201ec297410f821e044c474802111e623d448088ec8227043c01088f30aa623c42b48a5b0029043e00a85e30042044c08784590b0e05c43d8812705fa05ac284818e824f25442a98952821f044c00a810f0bc615a4362410f802a00840b8810f0aa605e2089c0150042044c0938113002a008422c813d02ee154c04d825c82ef026c0b541718042233c510416b942e26941ab8d54828b2b546c1411382260bf400a81990ad21d34010816b106a379439088ff17f21f9c01584a1028a360c2d78ad482d7044c17e801502e205aa089c113002a06642b4816b0bd6178c43288211ae215a44a48955002a253c30184a109521f1423c81771299044e0cc816b0bd6044a0ccc16b0aa60054510817992a20bf40b8c5f3089a1d8a0b5c0150042254c513888d10660bf4087856902d627cc0b884a1062604243f28a0d08f205de1f883ad1c2105c60108bf912a505ae010810f12a617b40894127824e15b41778c190486183415741278ada0f2c60c4113852e005601085fb002a049c057852f0242)))) (q (q (ReplayFast.packedGroup 6 0x55c0ae8b3701e2124c246839d009e0b2212fc003174a101414e41fb82d62b4c01681c5174e000c5d2887b0c92194c0fd8b9f052e09e20fdc16b15a607145d3802d10f619243298ba50162102c2ff86f304f905ae05880db01c22bc45b2816b031a06540c8825f166d05ae06d8af1174a07ec5cf840b02d62e840e28ba701c22d942758003018a17fc32b865b0cf61aa422380a90f9205542488b5483f705ac5d080e31736000c5d28abb073216f42458bab0a86168c165416b81b62bc40e28ba700062e940fd8b9f052e2e9421380e116ca07145d3816b0d4a1a8c34a865319da09de06d8af101c209e45b241fb81c22d9406d8af1174a102c15f816a838b2e9406281fb174209dc57881c501c62e6c14c8b9f08162eac2d182bf11690b2e2d98246857f305c3d4429984ee2bc45d2800305320a5e2028409052d0a660e280e3173609dc5788ba503f62e8421380c505322e2c065865b0d5203642244299838a000c05a80b11576011c242847f0bba149c67b84ad09c1071613b8af1174a07ec5d08427000602d40598ad305322d942f38b9b057e0712164cb9b1716014c64b80ca857f1014001827715e22e9414ec4091746102c3e08b9e85332b4c1218ba4852f1f045d14279818a02c4379827d010109de5d2800303f62e8406d8ad301ba2d94121c48703ae2d520fdc483000507165d280c517561f5c2d18db08007000c068cba5175213a45b280e101ca09da001cba900062e841218af101a22d9407080d7052e2e8a06bc0e115a600b45d2842903b22e9405a8405081607ea068c07100b62e9421480c50376034406b8661038a2b4c0718b9b01b3168c5d540d181b22e94214827915a6038c5cd82b705662e745cc82830d4a1a8c34a865301a20e5c5d140d1974a0314059829901962e2c69e8285068a03440424299880a102c1fe839b173d09e65d28429018a02d40e286a5088e1014204840b174607ee1fd8b9e838b01940ef80b10c96340c07cc14b03f503665d680d9173603945b2805b174a03e42c086b90d4a162c34a843281f32d945d68071174a035c2cf8baa81b301c402d8ba50852031405882b90b42036406b86a50d422d94325869b11ca03840e28b6115a62d5468180f910fd090e06f80db04ed014e569886b1715000e5d4800300a630c45d1421b8c961f5a068c19116c1014e5d2842904f21a94351864b0d3a194c0298b9b01be03940718af116ca2b4c0168d0310f60a72029cba515760adc15c82b3173a2eb45cc80d115e210240658b8b04360afc5cf80530fae2b4c070829904862d9215fc2c9098a0d145b04299816a0e6401583e9185614fc1fa40d181b603745698b6501a223840a588b7190e2cda13ccba5018a111c2048af101be0a645cd4003974a2ea4214827915e2036c06f80dd17360a645698b65174a0314001815f053b22dc034c489174d000e02a86a50d42192c0b8800300d10a0e14c8ba484f32e945d48429018a01c41418b5500ae071413c4283974a2ea421480c5016a02cc1418b6501c221d45698b9b005a01ac32786a90533219c5d5429795a600b45d2842910150a0e5d481bb00e22e9421480c5050609e634d86a1088e101420482788507077c39e848909f509f61378b3684f3304c5d14273832a19dc3b6427189222e82137c18d0322097e4568b6084bb0b345cc425b890e22da121c6f3166d07ee5b28ad3116e05646718b3683ef07dc68a8d9f01e6090c1e341f783ee00a4013801d030907de12d8a5303ee1b0c0c481fa84b702442b8841d14a6096c11d8c2505020e2212dc5711a4d01260f3837300923aaa12cc27b103109466ce856282cf125424e845d02cd05ce0b9824f88e61ac2123c24f048e0054518424f848e319c5184247848e25bc3f4424792ae006c47b879f1bc60efc50242458be20c9211fc8c5045e219211dc24f047600aa10fc5dd043e03f436f423d81e20e74027423788aa0f241e886968443123c245821e840300cc034880d019e2d9a0edc1b103b606ba0fdc659069507de176824308d107be5d08431175107ae22d86831cea127a0edc1c91179062e24b82a682df110c4f84169825a07ac23d41539a9605a2098c68b04a504961408794824302f405f859a811b023472140b9866e02e208ec93f022b3b3c43941139b062522087c505045e148205bc5df016d012e19e804a80bb115c02e40d781ae21ba060c631097502e60fd838e811f0e0c393407b84a200ac2ed83e5093d018e176820680930b5441d40418af6133a012c39304b9006e01280630036044a012c30300c60094020824703dd01060318025004618bc2f2801b060601041998021017214a425080490b82110427c40258036008404783030b8202fc03d8025031502e60958ab1155e26445b789e280f3152c03c834a811f006c1818063008200841378049048e15a447f808e80930104031804904d216ca024c04106660084095806304de006c181808f017209cc175813f04f628945178049100502e65f98114811f0b3c03d81310aad012651785831455006e18180630bca006c024823f0172047408788868093006c031884f025601041998023018216442c7820110f212840478a248037018c181804106621794092801b047e0bbc2b682af110e01bc02482730a8a1c342a081210cf1006e010830300c604942c8813f0082) (q (ReplayFast.packedGroup 6 0x21b43c6828e805b003c5698b9b15e2086c20586550d4a10dc0658713050a0a245c5825d1759003e578802d008a010c5c58b3717561474205803900062d940a5800108a2004c018867d0d1e00fc00783c28063102c066800316ca052c32a86a50bfe111c0c6819309c61a645b0402d829600046614013885610a45d682c71751003e009810d0465000e0078b55029a2cdc0018ad3000205544688ba6801f052c0e8800315a6052c0078b3702b62e9c59b8001004a077c672806f003606a45d58b8b090e2e7c28e803d09122e840f7839319f6042c1e04025808e09d41358450801f052c0018ad300021aea001c1df00ca057c45b8ba70912000a002c01b026d000e03281df02be2e9c12d81ef1742056459b88b701e2033c0a5801b049e2e7c0198cb719f50006058800f00022bc406d80f900022bc406d8ad301be2e6c0028ba9001e2d945d280c5004a000c5cc402580aa06ec21485b90c96328a001c00115e2036c569805501be2e6c0028ba9001e2d940dd8ba509d210a400185d90baa176c0628abb12220d045b08b9d00e60dac3e94001800a2ea40078b65174a13a421480c500e2097c22386a30d421a9c329867b004a05940408001006e00b40b88b8b15a609ac5cd82d7010900960128b37001e2d94058826e804b2e940028ba9001e2d942748429018a00d40ca8025173e00c4304808080632e9405a840508120fec5d1400f800a2ea405a80b1016617140728af1173601b459b80310ce2020c0078b610382064c0758182810700c432a80b1016602d42e28af101c22b4c0168ba5018a345c31e8083173e2e8c20283fa806301b459b80b1016602d42e28af101c22b4c0028ba90d2a192c681814f02ba2d545d38489174203441cb803080db00145d487ed16c2070400180b1016602d42e28af100e20384569802d01ca2e6c5d28005175210a406382b7056603645ce403181ae2e8a012c40b0c1217fa007c0030bb217542ed8abb051200c2002c003174a00145cf800f004a2b4c40686470c9a1a44333867b0f522e842418491174e2d5406e8ce1173a2d8440781c301fa2cdc03687ed16c901b627586f70ead00960078005173e000c5d280c501c6036c070802517362bc45b28ba100e2102c2418491174e2d542758057036e09cc0bb8b37175a010c03686550cae19a4357867b19c212ac0f68b6108be06341818b7a80db000c2ea8ba5157617fc68b818d03220a141448b6101462e62007c00f01c22d940128ba1090612445d3815516a900960028b9f01b62bc401c8ba508161ea4349865304ed003e0028b9f174a2b4c00780251741003e241849102ad00165d28005015602a42138ba1090612445d38b5500da2b4c0ab800e80db0e6400180470d85003e5d580030bb217542ed8ba5018a02d405880b315762b4c0078b650b8a179c5788b9b005a168c47d82e301de0a245b0803192222e62007cad3174a13ac00786470c9a199c33d86b519c21d5c07386f716c1003e6518ad2800b000c5d2800500622e9c241848717422d54036800f15a61dcc33580ba801f01b45d08003018a038c0708b9b16ca06dc00782b301b30d045cc406d800601b407080d916c901b60a5800315a6053c59b80f500a211cc1818138806312840368ad30062057c0ab815d16ca31ec59b406d8942000c2ea85db008e01b424d83990d8501b60708b6501b62bc402380030baa176c5d280fb09220e9c5d08163166e065401a881317460e6c3614031800a000c5d28ad300622d94275817316aa03ec248817f174201443b9867b0d1a12ac22f813b036a01b209dc7c9031a006c09d417380622d9406e866b02d7193465140dd8176000a018c003016a02c405985c515e2340c323866700622d5405dcce100db0d0c5b04031800603ec68382050985001600185d90baa176c5d280b501662aec5ce803115e200145b280e10bce2b4c5cd82b700da06fc0e18b6116aa12445d080dd1a06191c34880bb072e0e445d185cd043e101416440dd82960742036cad3005a01c406287aa800b2e7400180c503be06e40028ad301c62e6c1c382b700da2e9c241848717422d5400780d9829a2cdc00d80f502e501b60028ad301c62e6c1b582b7037200c45788ba5016213ac036814b02b6055459b8ce316a901b60388725043900160dc803115e201c40018ba5018a01540168005174e13ac0af887b0c8e193434d867b057620fc1a38b6080632e9406d80df01ba2b4c5cd8b6506d606e4002806d174d001624182431741000e5d2800303f62bc40f88b9f000a2aec2158427084a2eb45d08ba30916123c20a86e0800b07ec57881c5174e05ac56980dd16ca057c5d284eb01be2e6c00280d910b500160f88b9f03f62bc406e8b6502d62b4c0018ba5157600140178031166e2e2c1008ba103ae2d54249848d047908060fd8af101ba2d940b58ad3038a2e9c00180c509222d540db88fa83e307145d3816b15a607ec57880dd16ca057c5d284eb01be2e6c100864d0c9e19ec3548283015207c41b4836b09862e720fdc16b15a607145d38003174a09e45cf81fb02ae39c413841fb84be02d400180b303f62d942f38b9b02d609f4569427984be02d400180b303f62d942f38b9b02d62b4c13c827d90be0a141468289171634f45cc427984be02d400180b303f62d942f3816b15a607145d38ba51576) (ReplayFast.packedGroup 6 0x26c4d14005800a00d60958a24800b2544002803192a200c44d180af144a18b401a84d1006e24b46a48a14806f00c44d1802111e227fc0578a25014a1e7c3f14035806a00c44d1802111e220c40578a251bce04ca01ac035142a00c44d180af144a31441a983391ac500d62718031134602bc512862d0bbe091c458816f09da00d40bc89fe806b12940994031806228544a88033925a38d2018c0af1b562892017c01b11e100b617e8ecb1c6a360c61b84350376085a012cc730b4a101c28f4019845e0b6c14a8317032a397a00bc2230559004e2fa87d480233bbc011400f803623e2004c36507190016769832c8007378c47c40018206000c22f8005174e00445aa801315a600043f0812302fa20bc0ef84ab0d5a1a34333864d19c2340c0cb400180122e84007839908e22e940098ad301a600145d3801116aa000c0008abb09d613945b28ba9087a073c2de8c2b002e2d84670866b0c9a340c0338af11716069c11081050419005e02880f30845003e0098ad3174a00145d3801116aa117c0018b9f101a191c333801709d6003a00bc0030f9a2032009c005000230a40218cc3022e005c5d38ba516ca13ac5d5801904d62e6c2d182471842004a00ccbab173e2e2c39b851d1429005e5d28005174e00245d08c2916ca13ac021800119862eac00b8bad0b3e091c61080151439005e6058525002704ac50e4011800a2e9c5d28009174212445d484e500061f840b18ad3000a2e9c5d280091742117c0018491175213943f084ab02c21a340b58b64801300145d38ba5001200145d38ba500022d540088ad31852010c6618b65025213ac42b88ef129e0d7c17e82448023000c3b981d70cd6003e5b28ce10fda2d82004c00909d631ec5b24009800a2e9c5d2845f00061f8425581630d1a1dcc56940078f5200e42058130800b2e940038405095e12c4002400789622e942398b9f08be000c00087e10d762b4c019880d0c8e1924333864504a60ef45d08011090612245d484d702862d52002c473173e128408180030002102c5788095025e1eec15e87ea80072e9400380091742109c002800316ca052c000800f09c600941058013013e00640a58001000e000c5b2800f004a082c009809f014e18cc1b48abb000a005c1428c0f054a0a8c5cd82e100a50096002814b00de000c5b281cb16aa001c002814b15a6055c0a784f7166e22a463e83db095a04da009c00f09c6001c0048ba1084e00140018b650296000455d81f9002e2b4c0698013003302645a18405009a111c5cf88b90d49004e55d80010296000c5b28005000e003c0fc801715a6034c319836900122e84213805b054a303c5c5829f0546004a00bcd1b19a6190a007c00700122e8402d800500062d940a58001041a083c0d981c9039e07341b48b6117522e74039800f0c86341414281fd1735003e0048ba100062d94000814b000e08340e58b5503922d8403981cd173a06cc616820f042a109c02d800515a6034c0a78b37115231f4150840505e22e6c0bb82b7175a19842cc869507bd001e0048ba1084e016c002800316ca052c00081a703462cdc5b0800f15a6053c0ae802f16aa2e9c0e580070426006400b8b9f072600bc43440198382121c5d4401786d22b4c06980731576005c1be8d0f173a2e6c15b8876802f01340008cbf082e2e2c33f8da1053e004e5cd82871731001e002800316ca069c59b800f15a605745d380d303462d840048ba1084e016c0008abb09ea13dc5d4861b0382001c5cf804d197e105c6d0809700a62e6c14f864b0b722e62003c00500062d940d18b61034e2cdc0078ad302ba2e9c27a8ba90382138c0a78b55039600bc00480eb00e62e841c980d3084e01ac3d581d902f6193c1588407000e1aa42e28ba3089610ec2be8bac801f333c0024009800a052c037800500062d945698009001e2cdc6188c7d19a222a2007c00f15a50026002800316ca000455d8009166e003e0a7815d00d22d52004c399029622a40d38c7d082e303c0e5815708e6089c1268136800b052c55d800f173e00645aa8005017e00945698157029e2cdc028847300120e641138c2b07d2120428786fd07ea093a004caf100062d9400281c916c2073c5d48ba1004a00645aa80171746003c5cf8ad302ae053c59b847301de07345ce802d002602fc02b80cd02962aec0048031031a07cc33785ab044a2d3c5cc4031826a100a012c00f173e052c00087b6802f1024216400580322d540018b65000a2e9c0ab815115a630a459b40098c3e2eb2002c00f173e00b400c8b5515e2000c5b2814b00020094569814f166e01440188005041622f402f818d09ea2d845d480ef00122e8c1cd86c0800b00040a5800316ca003c5cf802d00322d540128ad3029e2cdc0188473002e358c0024017805a000c5b2838500322d5455d80010296003c5cf802515a6053c59b8031173a070c02b8af1019a08340c681a10c362d840778017175210a43378b990536008a00bc0cd00e200042418ba1084e19bc5cc82c3002e1c5c5d68ba305821a046da4031858a0de41b34019805a000c5b281cb029607440a4802700321b041bc80c30ba500b60a5800108a1003e578800f005a0b545698055081600e4066800316ca052c009888103b21924327864b09c6194c35485ff086e11240c682850b3a32c40e981b3173a))) (q (q (ReplayFast.packedGroup 6 0x1e4c3ba8c1d095e355c4fe40179a621b62003c9591c6a26aa001c00312b1000622a8c4b0002005c6ee847b035e024400385f9004e1cbc1b1849f00520e640294027804e018c0008017035607cc00385f9035e0244625845508f6377402987cb074605242648c890669009e0008017035e021c0d58c4b04da0e0c69f829f0699001e0008017035e02440d58ddd000e009c0158383011e232c024402b804e018c013800700aa0132013c455002e11ec00081af0122312c1d681ab1bba001c01c812b07521af451581210052014c3fb83a304c200ea00bc01708aa009c23a811b000e00040b48c4b005607fc02d845508ea312c08d805d07920e641d385d50bf20824023849d09ba0122015c05b07320e9c2ea8078802f312c0038055028e005a013cc4b004e015400384ad002d009e239863702361154000816900b6001c2568d77049211cc625800108aa05a408d80270b26230c5f587090ae21942013c5f906ba0f9412a4017825600dc4d58a1d079e2562003c093189603a422a85f7095e22ec1cc811b000205a402d4001989611542f181d1004e04b408d81a5000212bc2fb809309360e64032802b009e186400b40018002009c096811b06ba1ebc096811b06ba17e462581d1030e1b0c07b83e5095a11cc0f54001800e000401381a1034a04b462581d1050a164c01a80590e86081c3848be116b62c0c5df8b7517a208c45ec8057036e0ae43364059800e000401381a1189607442c9824b006d00d60038001004e068462581d108e600d43848119006d00d6013811b0ae20f2411d8532800f312c01c816d189600e401381a510920bb4000811b000e380c0c582a704ca15340244007989600e401382ed03420d141c68619004e312c01c81a510923a3c132811b092e15340008007078a0122003cc4b004e046c01c81a51d1e125c000884904ca15342c98709034218dc003400185de009c2b6812f1a7e18bc00086fb00fd0006013856d034a017c15580551a7e0a146258629007218bc1a2812d023600ac0d081a503a2178c1a384d5059e000401a8e2508a100d609580390b3a00d40338b5d16ee0c8c02c4067825628ac01c853916ea00e41458059928e1f3c0f48988806b01645ab8afd178a2eec5b68bcf036e01c406482b5085e1a12013cddd004e030422a847b006a0e7c1cc83c9031e03a46ee8049189607442fc84c903aa1ebc6448f328093001412380af118609243438a2a806b009c22a85e3031200d42b98d4b0122367c2598d0f00bd00d60c480271bba11542f180350116014c015857104760a04024837b055100d60d881df01d2377401380c108aa11dc2508d55143a0924279402788aa11ec0748ddd189600e40958027030e00a401a83d500a61b440ed81b1054e0abc1c086bd068a15b427082490b2e136201acddd189611542b9809102a6076c02f402981d2377439385870c69009e62581d11bba03a422a847b075a00e4095818f0792019c0d881c90d7a0e0400e839f0732009c01485e309c2394c01a813f059e3314515803b846a00ea033c1a300de18e401b40659192231c0bc405f99360aba02dc02b0d861fe202ac6311195014e149847a800f09045c48007162d0136384826280930494011404783ea0d2a022c551048d00fe00d88ee807b006c46c403b9c16294454689011561001e22f84fd17ce00dc5f5800708162fa44fc89ef09d212a45f7848317d900e600d833e806f1f9c00d87bb00721f4401d8519002600dc3858246806f00f401d851900361eec00980390fa200dc31485691d9615dc2c185b10fca09a4286403d8076146400d87bb002600e43e880370e16091c62b85d1028900ee01b8005007600f431683391c1e026c3f282470bde154409e403d8fa200f4123870b0f8900f63e8803b006e0cb476987c48077001400d87bb0f5a08bc6c187c48073391401bc12b0fd500b61ac8c8f06de0b7c01640358bf201ea019c10d1e4d00c60ba8cdb000900be11480488027001400982470b0e208436b894f0ad200c4432812b12b200bc6068949127e01f40f38eab10a604244a5804b0f8900c6412812b12b1004e0028035006e004c01889488027001401a803300262552019c005006a00cc4a589550bf61c6438a8579007216ec2df85ef0ac6158418883130ab208641f7803b020e049a01cc5791b2a0d4c01c8313021a25bc3e240398b860bec6d28562806f1c6438a8821005e252440f89550af200dc4a581111bd61ffc12887ef0b8616fc1d683b7075e238c2b08d950c420dd431d85a907da071c43282dd0b7100de01a8955005e2524009c94d12021d644a98013129d00d6019801512b100ce0198c6712b100ce0198e45127e00d44a780370c56231a01bc865099e15e44aa403583022552019c94918ce2564018802f904200bc4a58d210a620772018c56f03ee0042017c11118ee1e7411483ad0fb50016018803513fe00144d180210c6223c44a882fd06261e7c73f87e305ea02e2002c9511c6a00bc0c6803309c60d642f88005111600d44ff87410e8a38041b6862303760b5c16c843500361034675402f806a27fc4188e13005d00ce0198a14806b00d42f18031006e227c50a403792a200dc01989a2806b00d4018862902f100de01b812b144a12e460e4037804223c401880c1106225446f387e3009600d2002c031000a) (ReplayFast.packedGroup 6 0x14b42ec89b1134d002600d800d0012003c47a88f3165a337a006c01b000600541238cdd0bbe2144002856d0942003400785f50012186446c881706762cb43d38036802b006c00488f5001223140078b2d08d9002600a80130032186400a8005118e003c00488730006214412389a71b0608ac11685f10af2188c1b0835f0ade266c39289a10046110c2bf88270b5236a440f840f05ba0e5400f40198006003c6f18103001212fc1ec8033006d00260018015000a21441238009002500560078015127e003c00a80250229005600a80250006006412380ff110608bc0894019804a0064447870b10c9006600a86190006177c11780191b0625240188820802b000c015802d006a08bc2fd8d8309820c444aa871505f60bfc1808dbf13620ee41d8855b0d56005201ac00f004a223c432887305fa17c41ac8c510ff6378c61b85b51d9600741b6836f189e10d40768257002d00b60018025005a36ac444402d845e000c18b81031d9e25544a78e8707b2252a015c30d004a00ac0048865047e36ec5f8831106a60962015c025001e0472014cecf127d00960078003104a091c01289a700122552012c003104a091c2b98029004a00244a440258006209412385790056141c012402b805218640018519104a091c004821111a6107c01580368053000c412800f005215cc30c89a1133609fc0168045134a24fc2fa833b188600dc25081e5104e0004019c79f133900b600785731336000c41282470052268413f8a7e8053000c41282470ae6003c014894913ea1c2c4cd4029805212fc0014029806e000c412800f005200ac019802d00c100ce007802d0c1e2672016c009048d00ae019894a8053000c28c85730c3205e2007c003067218646fc800280173914001400782120c5a001c12b001e001c00189ab048e2564004ce550015000e0048839004223e40148a07022200840014029801220e401088f912b2378c08181090ce600da004c007048e002450e8a2f00521f0c4ac402989a6284a004c007048e256400483530be2365451740099ac60cdc41e8959040618cc004802111f200dc17488db0f3e12b45034007801e001c4ac85f114260bf40148c8b140d001e0038807000900a60158631119600a2015c95913560d642f88a13108a00a400389590be200145098147140e113c3fd8a2e8053256400380051126006c3c3400792b2001c50986d7143a17c426980ad0c41001e36b8a1d1426134c00340278026231200ececb1c6a10d41ac82fd06da0dbc6c18c3701aa06ec00e400b801600b200fc00b0cbd00760058216802f002c733401580161902006c5290045002605e8365030e00240d581ad0b9e2dfc1a6400b801600342f4800a801b0054300800b8036002c00e803b004d002e00f800b001a006c378400d804e007c005800d1a621be2006c00b004e007c0398071001a1b1c0f18028801b12fc006400b80e201d46a1800b0036003400b85470e21005e006800b067a00d401380170f221c7c02588a518ae3b3c4fe84a10ba22ec438e8788802f34c4013400b806a009c0058d310da5002e01a801b001600ac00b88ee8057009c0f1807300e200a60848196804f002c36d800b00361b6401386dd003e1b540148d8305b61bb403b8075045208bc374861119661baa014c00b003e00a436a401d8016009c03980710dba0074382401f803e00d4015803913fa00ee006807300e20efc0ce40399aae1dd201ac00d0c5601cc03b80750072359474880350e921b5c30a877f097234ac3b7403980e601dc3bd8d2b099a212c3b4403580e601dc03a8d371d221ddc3a48d2b0bea1f543b3402b803e002c373800d0c56002c372807300ee34ac03286e2803f002c0398077003e3564372401f9a62009c03980771ab21caa00ecd410e51003600586ef004e1ccc03980710f0a34c43c9819d0206355c6ee87708017002c3d0800b0056002c3c9800d0e06002c03b80750f4234bc3cd81f70ec234ec2c387a2801b0a14011400b804e36ac01180350016003400f8e750039007e00680bf1d85007601a800b001a007468a81af1862152c63d8e52803b002c00e83450336380a00ec125031200d400580ff001a0fdc31b8185011a01441c484691156076c19e807111a60904582400d87ee1072005c03500e201dc01d807515f206641a28b07001600342688547009200e45868443009a1cc2006c03b00ee01c401a8b1100ea2be41408199068a2c1c1a381870016209400685f7096e0074080811f0362187c58a843f02ce2bfa00ec0b707c63ab2005c03b006a002c00e83810361007601a807100ee066403a8af9068a2c1c0c38825001b01c403b807515f22bec2708b150c3e2c42005c03b006a0664412807700e21fb4575807515f20d14583818905020d1c2ef809d0016028400e801f0d1204b40218051157e2c24006861b0d662bfc30585b704ce2c3c56f8af302aa0c8c0a0401d80e201dc03a8af9003a02dc1ae83a50e92164c29e8bf315e500ee1ff80bf0872011a01ac825007600d4123404d86b21c8a01ac09100ee01d469d8034809301cc3aa878f0d3e1dd2023c089080100ee03b80750f1e35943c8403980ee01d43af40359aca1d6a013c02703c21e84013802b9a6e1e6c36b8e8d0f4500a603880750521009e01380291ab61e12014c01b0c5a177c006861a804f)) (q (ReplayFast.packedGroup 4 0x1c00780030bea0024005899d00020014706850f046d0006003800b133a006c46c893f00020452005c0070036236449f800f00061e7c4698036800f0034003800b003a00fa006c00700220f3c01b40078022253c01b80071296246c0064007929e00dc00380011042006c00488c5021200bc18b4007800e091c4a7886505b6007c008c00f11a6000a003c007001b006c4624007801a2194001800f10a2001431485f5001208bc19d8011006e001c410400f8016254c00789a500360074479400f8026002c500802111e6000c50b8a0d014a375401b400b8016003c2f785350006026c0cf82411d4d003e29a800f048e09046ba8353002a09ec11c89551caa269a00ac00b0a6a09041238009069217643fa8005008a197464285a6801f002c006c8250005002e001800d10a2091c005851900363954013400d800a003c006800b10ca17bc2828e6f1d96378c1ac85b506de323c076858b0b12053400b400f800a0034005822f001e000c6c180090032008c00a894e8047000c2a3801f8c7e00da00cc0030c52002471640158bbe35c2006c00b003621540068247008a0102006c01b06d200240018629165a23146358577037a16c2005c00b0019004e1f98002801f0114087400d90e60034002801b00522362006c03d0a3200240098d830452) (ReplayFast.packedGroup 1 0x11b56000a000c003001e383c007800311a6001c0008827127e00dc6f3803c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24247 : (runProg 6 (evenMask 217) (s24247,get4 s24247 0) p24247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s24247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4881 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R (R Z5667 u36 36) u100 100),Z799,Z799⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z269,Z5245,Z269,Z269⟩,⟨(R u93 Z1054 93),(R (R Z5819 u109 109) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u107 Z2217 107),Z3505⟩,⟨⟨Z436,Z5368,Z436,Z436⟩,⟨(R u57 Z1245 57),(R (R Z6996 u28 28) u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2506 u104 104) u110 110),Z4246⟩,⟨⟨Z599,(R (R Z5486 u91 91) u109 109),Z599,Z599⟩,⟨Z1650,Z7471,Z1650,Z1650⟩,(R u63 Z2834 63),(R Z4641 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4954 u36 36) u91 91) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1976 u104 104) u110 110),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z308 7),(R Z5273 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,Z5841,Z1114,Z1114⟩,Z2242,Z3689⟩,⟨⟨Z478,Z5397,Z478,Z478⟩,⟨(R Z1340 u94 94),Z7071,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4357 u91 91)⟩,⟨⟨Z679,(R (R Z5591 u36 36) u100 100),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z7590 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2888,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5030 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R Z5729 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u71 Z2023 71),Z3325⟩,⟨⟨(R u71 Z332 71),(R Z5308 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z6731,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2294 u100 100),Z3868⟩,⟨⟨Z514,(R Z5433 u91 91),Z514,Z514⟩,⟨(R u93 Z1484 93),(R Z7134 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2652,(R (R Z4489 u36 36) u100 100)⟩,⟨⟨(R u7 Z720 7),Z5612,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u36 36),(R Z7732 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u57 Z2945 57),Z4793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5206,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),(R Z5766 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2138,Z3385⟩,⟨⟨(R u71 Z365 71),Z5346,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z6925,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2451 u109 109) u127 127),Z4082⟩,⟨⟨Z573,(R Z5458 u91 91),Z573,Z573⟩,⟨(R u63 Z1572 63),(R Z7322 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4547⟩,⟨⟨Z764,Z5640,Z764,Z764⟩,⟨(R Z1791 u43 43),(R (R Z7768 u28 28) u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4842 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4891,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,(R (R (R Z5680 u36 36) u100 100) u109 109),Z804,Z804⟩,Z1928,Z3107⟩,⟨⟨Z289,(R (R Z5251 u36 36) u100 100),Z289,Z289⟩,⟨Z1079,(R (R Z5824 u109 109) u117 117),Z1079,Z1079⟩,(R u107 Z2224 107),Z3613⟩,⟨⟨Z452,Z5375,Z452,Z452⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7010,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u57 Z2518 57),(R (R Z4267 u36 36) u100 100)⟩,⟨⟨(R u93 Z631 93),(R Z5492 u91 91),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1654 u94 94),(R Z7488 u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u63 Z2842 63),Z4651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4983 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5699 u36 36) u100 100),Z864,Z864⟩,(R u7 Z1986 7),(R u126 Z3301 126)⟩,⟨⟨(R u7 Z315 7),(R Z5286 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R Z5848 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2261,Z3696⟩,⟨⟨Z482,Z5401,Z482,Z482⟩,⟨(R (R Z1365 u28 28) u155 155),Z7078,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2605,Z4431⟩,⟨⟨(R Z699 u94 94),(R (R Z5595 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z7594 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5043 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5734 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2053 u36 36),Z3352⟩,⟨⟨(R u7 Z336 7),(R Z5317 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z6749,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3986⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5443 u36 36) u91 91) u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7166 u104 104),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R Z2661 u116 116),(R (R Z4495 u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5625 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R Z7737 u28 28),Z1746,Z1746⟩,(R u121 Z2949 121),(R (R Z4805 u91 91) u109 109)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5214 u91 91) u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1007 84),Z5771,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3425⟩,⟨⟨(R u1 Z389 1),(R (R Z5352 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z6936 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2463,Z4099⟩,⟨⟨Z579,(R (R Z5465 u91 91) u109 109),Z579,Z579⟩,⟨Z1606,Z7428,Z1606,Z1606⟩,(R u126 Z2809 126),(R Z4575 u117 117)⟩,⟨⟨Z777,(R Z5647 u117 117),Z777,Z777⟩,⟨(R Z1814 u100 100),(R Z7832 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4846 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4925 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R (R (R Z5684 u36 36) u100 100) u109 109),Z808,Z808⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3120⟩,⟨⟨Z293,(R (R Z5255 u36 36) u100 100),Z293,Z293⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5829 u109 109),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u107 Z2233 107),Z3642⟩,⟨⟨Z459,Z5379,Z459,Z459⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7024,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2541 121),Z4303⟩,⟨⟨Z654,(R Z5497 u91 91),Z654,Z654⟩,⟨Z1659,(R Z7527 u28 28),Z1659,Z1659⟩,Z2858,Z4663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4996 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,(R (R Z5705 u36 36) u100 100),Z884,Z884⟩,(R u7 Z1995 7),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z320 71),Z5292,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5858 u117 117),Z1129,Z1129⟩,(R u107 Z2272 107),Z3729⟩,⟨⟨Z486,Z5406,Z486,Z486⟩,⟨(R u84 Z1434 84),Z7088,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2611,Z4459⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5601,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1718,(R Z7673 u104 104),Z1718,Z1718⟩,(R Z2926 u116 116),(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,Z5741,Z910,Z910⟩,(R u57 Z2102 57),Z3372⟩,⟨⟨(R u7 Z340 7),(R Z5322 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z6789,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2401,Z4010⟩,⟨⟨Z550,(R (R (R Z5448 u36 36) u91 91) u100 100),Z550,Z550⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7192 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2667,(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5629 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R Z7746 u28 28) u116 116),Z1758,Z1758⟩,(R u121 Z2955 121),(R (R Z4826 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5220 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5777,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2171,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5357 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z6961 u28 28),Z1223,Z1223⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4191⟩,⟨⟨Z585,(R (R Z5469 u91 91) u117 117),Z585,Z585⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7449 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u126 Z2816 126),Z4583⟩,⟨⟨Z783,(R (R Z5657 u36 36) u100 100),Z783,Z783⟩,Z1879,(R u63 (R u57 Z3031 57) 63),(R Z4860 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4942,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1971 u104 104) u110 110),(R u126 Z3201 126)⟩,⟨⟨(R Z297 u69 69),(R Z5264 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,(R Z5835 u109 109),Z1105,Z1105⟩,(R u107 Z2238 107),Z3649⟩,⟨⟨Z472,(R Z5392 u109 109),Z472,Z472⟩,⟨(R Z1336 u94 94),Z7038,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2560,(R (R (R Z4323 u36 36) u91 91) u100 100)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5504 u91 91) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R Z7568 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2876 u127 127),Z4686⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5000 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5725 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2018 71),Z3319⟩,⟨⟨(R u71 Z328 71),(R Z5299 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5869 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2280,Z3823⟩,⟨⟨Z490,(R Z5412 u117 117),Z490,Z490⟩,⟨(R u84 Z1438 84),Z7112,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2620,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R u7 Z713 7),Z5605,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,(R Z7687 u116 116),Z1731,Z1731⟩,(R (R Z2930 u104 104) u116 116),Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5200 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R Z5761 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2119 121),Z3378⟩,⟨⟨(R u7 Z344 7),(R (R Z5340 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R (R Z6846 u28 28) u116 116),Z1196,Z1196⟩,(R u63 Z2415 63),Z4059⟩,⟨⟨Z557,(R (R (R Z5452 u36 36) u91 91) u100 100),Z557,Z557⟩,⟨(R u63 Z1560 63),(R Z7253 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2690 u20 20) u36 36),(R Z4538 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5634 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1765,Z1765⟩,(R u121 Z2962 121),Z4836⟩⟩,⟨⟨⟨Z247,(R Z5239 u109 109),Z247,Z247⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5784 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2186,Z3471⟩,⟨⟨(R u65 Z424 65),(R (R Z5361 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,Z6976,Z1232,Z1232⟩,(R (R Z2501 u104 104) u110 110),Z4227⟩,⟨⟨Z592,(R (R Z5482 u91 91) u109 109),Z592,Z592⟩,⟨Z1640,Z7458,Z1640,Z1640⟩,(R u63 Z2827 63),(R (R Z4634 u109 109) u117 117)⟩,⟨⟨Z794,(R (R Z5661 u36 36) u100 100),Z794,Z794⟩,Z1898,(R u121 (R u107 Z3058 107) 121),(R Z4876 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R (R (R Z5668 u36 36) u100 100) u117 117),Z800,Z800⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z270,(R (R Z5247 u36 36) u100 100),Z270,Z270⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5820 u109 109),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u107 Z2220 107),Z3524⟩,⟨⟨Z440,(R Z5369 u117 117),Z440,Z440⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2507,Z4247⟩,⟨⟨(R Z620 u29 29),(R Z5488 u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1651,(R Z7480 u104 104),Z1651,Z1651⟩,(R u63 Z2836 63),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4960 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z5695 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1977,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z309 7),Z5274,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z5844,Z1118,Z1118⟩,Z2254,Z3690⟩,⟨⟨Z479,Z5398,Z479,Z479⟩,⟨Z1358,(R Z7072 u28 28),Z1358,Z1358⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4359 u91 91)⟩,⟨⟨Z680,(R (R Z5592 u36 36) u100 100),Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z7591 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2897,Z4723⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5032 u109 109) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R Z5730 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2044,Z3326⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5310,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),Z6733,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2306,Z3974⟩,⟨⟨(R Z515 u43 43),(R Z5436 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1485 93),(R Z7136 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2656,(R (R Z4490 u36 36) u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z5613 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1738 u36 36),(R Z7734 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u57 Z2946 57),Z4796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5209 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5768,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2140,Z3388⟩,⟨⟨(R u71 Z366 71),(R Z5348 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z6926,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2454,Z4083⟩,⟨⟨Z574,(R Z5459 u91 91),Z574,Z574⟩,⟨(R u93 Z1581 93),Z7337,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4559 u109 109)⟩,⟨⟨Z770,Z5641,Z770,Z770⟩,⟨(R u107 Z1802 107),(R Z7809 u104 104),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4843 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4898 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z805,(R (R (R Z5681 u36 36) u100 100) u109 109),Z805,Z805⟩,Z1937,Z3116⟩,⟨⟨Z290,(R (R Z5252 u36 36) u100 100),Z290,Z290⟩,⟨Z1082,(R Z5825 u109 109),Z1082,Z1082⟩,(R u107 Z2226 107),Z3632⟩,⟨⟨Z453,Z5376,Z453,Z453⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7016,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u57 Z2524 57),Z4274⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5494 u91 91),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1655 u94 94),(R Z7491 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u63 Z2843 63),Z4654⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z869,(R (R Z5700 u36 36) u100 100),Z869,Z869⟩,(R u7 Z1987 7),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z5288 u109 109) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),Z5850,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2264 u36 36) u43 43),Z3706⟩,⟨⟨Z483,Z5403,Z483,Z483⟩,⟨(R u84 Z1431 84),Z7079,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2607 u116 116),(R Z4439 u109 109)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5596 u36 36) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1706,(R (R Z7595 u28 28) u116 116),Z1706,Z1706⟩,Z2908,(R Z4769 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5044,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5735,Z907,Z907⟩,(R Z2055 u36 36),Z3353⟩,⟨⟨(R u7 Z337 7),(R (R Z5319 u91 91) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z6754 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z3990 u91 91)⟩,⟨⟨Z546,(R (R (R Z5444 u36 36) u91 91) u100 100),Z546,Z546⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7170 u116 116),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R Z2662 u116 116),(R (R (R Z4498 u36 36) u100 100) u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z5626 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z7738 u28 28),Z1755,Z1755⟩,(R u121 Z2951 121),(R (R Z4809 u91 91) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5215 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z5772,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3427⟩,⟨⟨(R u1 Z392 1),(R (R Z5353 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z6940,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2472,(R Z4107 u117 117)⟩,⟨⟨Z580,(R Z5466 u91 91),Z580,Z580⟩,⟨Z1614,Z7441,Z1614,Z1614⟩,(R u126 Z2812 126),Z4577⟩,⟨⟨Z778,(R Z5648 u117 117),Z778,Z778⟩,⟨Z1871,(R (R Z7848 u104 104) u116 116),Z1871,Z1871⟩,(R u57 Z3020 57),(R (R Z4847 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4933 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z809,(R (R (R Z5685 u36 36) u100 100) u109 109),Z809,Z809⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z3121 u116 116)⟩,⟨⟨(R Z294 u69 69),(R (R Z5256 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5830 u109 109),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u107 Z2234 107),Z3644⟩,⟨⟨Z467,Z5380,Z467,Z467⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7025 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2542 121),Z4306⟩,⟨⟨Z657,(R (R Z5499 u91 91) u117 117),Z657,Z657⟩,⟨(R u1 Z1663 1),Z7539,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2872 u117 117) u127 127),Z4667⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4997 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z5710,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u7 Z1996 7),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z321 71),(R Z5294 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5860,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2274 107),Z3756⟩,⟨⟨Z487,(R Z5408 u117 117),Z487,Z487⟩,⟨(R u84 Z1435 84),(R Z7090 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2612 u116 116),Z4463⟩,⟨⟨Z705,Z5602,Z705,Z705⟩,⟨Z1720,Z7675,Z1720,Z1720⟩,(R (R Z2927 u104 104) u116 116),Z4779⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5193 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5745,Z915,Z915⟩,(R Z2105 u43 43),Z3373⟩,⟨⟨(R u7 Z341 7),(R (R Z5323 u91 91) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z6808 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 Z2404 63),Z4023⟩,⟨⟨Z551,(R (R (R Z5449 u36 36) u91 91) u100 100),Z551,Z551⟩,⟨Z1553,Z7198,Z1553,Z1553⟩,Z2668,Z4526⟩,⟨⟨(R u71 Z745 71),(R Z5630 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),(R Z7753 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2956 121),Z4828⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5235 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5779 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2177,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5358 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),Z6965,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4203⟩,⟨⟨Z587,(R Z5470 u91 91),Z587,Z587⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7450 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2818 126),(R Z4621 u109 109)⟩,⟨⟨Z787,(R (R Z5658 u36 36) u100 100),Z787,Z787⟩,Z1885,(R u57 Z3033 57),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4946,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5690 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1972 u104 104) u110 110),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R Z298 u69 69),Z5266,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1106,Z5838,Z1106,Z1106⟩,(R u107 Z2239 107),Z3661⟩,⟨⟨Z473,(R (R Z5393 u109 109) u117 117),Z473,Z473⟩,⟨(R Z1337 u94 94),(R Z7043 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2563,(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5587 u36 36) u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R Z7578 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2877 u117 117) u127 127),Z4687⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5008 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R Z5726 u109 109),Z897,Z897⟩,(R u71 Z2019 71),Z3321⟩,⟨⟨(R u71 Z329 71),Z5304,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z6410 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2281,Z3824⟩,⟨⟨Z491,(R Z5413 u117 117),Z491,Z491⟩,⟨Z1439,(R Z7128 u28 28),Z1439,Z1439⟩,Z2623,(R (R (R Z4482 u36 36) u100 100) u109 109)⟩,⟨⟨(R u7 Z714 7),Z5606,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R Z7688 u28 28),Z1732,Z1732⟩,(R u57 Z2939 57),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5201,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),(R Z5762 u109 109),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3380⟩,⟨⟨(R u71 Z361 71),Z5341,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z6847 u28 28),Z1197,Z1197⟩,(R Z2423 u43 43),(R Z4063 u91 91)⟩,⟨⟨Z559,(R Z5454 u91 91),Z559,Z559⟩,⟨(R u63 Z1562 63),(R (R Z7255 u28 28) u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R Z2691 u20 20) u36 36),(R Z4539 u117 117)⟩,⟨⟨(R u71 Z751 71),Z5635,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z7762 u28 28) u104 104),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u121 Z2963 121),(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨Z263,Z5240,Z263,Z263⟩,⟨Z1023,Z5786,Z1023,Z1023⟩,(R Z2187 u110 110),Z3472⟩,⟨⟨(R u65 Z427 65),(R Z5365 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z6986,Z1235,Z1235⟩,(R (R Z2502 u104 104) u110 110),Z4231⟩,⟨⟨Z593,(R (R Z5483 u91 91) u109 109),Z593,Z593⟩,⟨Z1641,(R Z7463 u104 104),Z1641,Z1641⟩,(R u63 Z2830 63),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z796,(R (R (R Z5664 u36 36) u100 100) u109 109),Z796,Z796⟩,(R (R Z1919 u69 69) u109 109),Z3071,(R Z4877 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4885 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,(R (R Z5669 u36 36) u100 100),Z801,Z801⟩,Z1924,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z271,(R (R Z5248 u36 36) u100 100),Z271,Z271⟩,⟨Z1076,(R Z5821 u109 109),Z1076,Z1076⟩,(R u107 Z2221 107),Z3545⟩,⟨⟨Z446,Z5371,Z446,Z446⟩,⟨(R u121 Z1270 121),(R Z7000 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2509 57),Z4263⟩,⟨⟨Z621,(R (R Z5490 u91 91) u117 117),Z621,Z621⟩,⟨Z1652,(R Z7486 u116 116),Z1652,Z1652⟩,(R u63 Z2839 63),(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4962 u91 91) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z5696 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1981 7),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z310 7),Z5275,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,Z5845,Z1121,Z1121⟩,Z2255,Z3691⟩,⟨⟨Z480,(R Z5399 u117 117),Z480,Z480⟩,⟨(R (R Z1363 u28 28) u155 155),Z7075,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4421 u36 36) u100 100)⟩,⟨⟨Z683,(R (R Z5593 u36 36) u100 100),Z683,Z683⟩,⟨(R u65 Z1701 65),(R (R Z7592 u28 28) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4739 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5036,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5732,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2046,Z3327⟩,⟨⟨Z334,(R (R (R Z5315 u36 36) u91 91) u100 100),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z6738 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2310,Z3982⟩,⟨⟨(R u107 Z523 107),(R Z5437 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1487 93),(R Z7143 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2657,(R (R Z4491 u36 36) u100 100)⟩,⟨⟨(R u7 Z723 7),Z5614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z7735 u28 28),Z1743,Z1743⟩,(R u57 Z2947 57),(R (R (R Z4801 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5210 u36 36) u91 91) u100 100),Z141,Z141⟩,⟨(R u84 Z998 84),Z5769,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2145,Z3390⟩,⟨⟨(R u71 Z368 71),Z5349,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z6930 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2459,(R Z4091 u109 109)⟩,⟨⟨Z575,(R Z5461 u91 91),Z575,Z575⟩,⟨(R u93 Z1582 93),(R Z7413 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4562⟩,⟨⟨Z771,(R Z5643 u117 117),Z771,Z771⟩,⟨(R u107 Z1805 107),Z7812,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4844 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4899 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z806,(R (R (R Z5682 u36 36) u100 100) u109 109),Z806,Z806⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z3118 u116 116)⟩,⟨⟨Z291,(R (R Z5253 u36 36) u100 100),Z291,Z291⟩,⟨Z1088,(R Z5826 u109 109),Z1088,Z1088⟩,(R u107 Z2228 107),Z3633⟩,⟨⟨Z456,Z5377,Z456,Z456⟩,⟨Z1288,(R Z7022 u104 104),Z1288,Z1288⟩,(R u57 Z2525 57),Z4286⟩,⟨⟨Z652,(R (R Z5495 u91 91) u117 117),Z652,Z652⟩,⟨(R Z1656 u94 94),Z7504,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2848,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4992 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,(R (R (R Z5702 u36 36) u100 100) u117 117),Z881,Z881⟩,(R u7 Z1990 7),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z317 7),(R Z5289 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),Z5854,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2269 107),Z3725⟩,⟨⟨Z484,(R Z5404 u117 117),Z484,Z484⟩,⟨Z1432,Z7081,Z1432,Z1432⟩,(R Z2608 u116 116),Z4442⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5598,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,(R Z7596 u28 28),Z1712,Z1712⟩,Z2913,(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5045,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5736,Z908,Z908⟩,Z2083,Z3355⟩,⟨⟨(R u7 Z338 7),(R Z5320 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z6760,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3998⟩,⟨⟨Z547,(R (R (R (R Z5446 u36 36) u91 91) u100 100) u109 109),Z547,Z547⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7171,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2663 u116 116),(R (R (R Z4499 u36 36) u100 100) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z5627 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R (R Z7739 u28 28) u116 116),Z1756,Z1756⟩,(R u121 Z2952 121),(R Z4810 u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5218 u91 91) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R Z5775 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3441⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z6947,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4111⟩,⟨⟨Z582,(R Z5467 u91 91),Z582,Z582⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7444 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2813 126),Z4578⟩,⟨⟨Z780,(R (R Z5653 u36 36) u100 100),Z780,Z780⟩,⟨Z1874,(R Z7851 u116 116),Z1874,Z1874⟩,(R u57 Z3022 57),(R Z4851 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4937 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,(R (R Z5687 u36 36) u100 100),Z810,Z810⟩,Z1957,(R Z3123 u116 116)⟩,⟨⟨(R Z295 u69 69),(R Z5260 u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5832 u109 109) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u107 Z2236 107),Z3645⟩,⟨⟨Z469,(R Z5390 u109 109),Z469,Z469⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7026,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 Z2547 121),(R (R (R Z4321 u36 36) u91 91) u100 100)⟩,⟨⟨Z663,(R Z5501 u91 91),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z7541 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2873 u117 117) u127 127),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5714,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u7 Z1997 7),(R Z3315 u127 127)⟩,⟨⟨(R u71 Z322 71),Z5295,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5864 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2275 107),Z3757⟩,⟨⟨Z488,Z5409,Z488,Z488⟩,⟨Z1436,Z7092,Z1436,Z1436⟩,Z2613,(R (R Z4473 u36 36) u100 100)⟩,⟨⟨(R u7 Z707 7),Z5603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z7676 u116 116),Z1729,Z1729⟩,(R Z2928 u104 104),(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5196 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5748 u117 117),Z917,Z917⟩,(R u121 (R u107 Z2112 107) 121),Z3375⟩,⟨⟨(R u7 Z342 7),(R Z5324 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z6823,Z1182,Z1182⟩,(R u63 Z2409 63),Z4055⟩,⟨⟨Z553,(R (R (R (R Z5450 u36 36) u91 91) u100 100) u117 117),Z553,Z553⟩,⟨Z1558,(R Z7217 u28 28),Z1558,Z1558⟩,Z2671,Z4527⟩,⟨⟨(R u71 Z746 71),Z5632,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),(R Z7755 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2957 121),(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5780,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2183 u110 110),Z3449⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R Z6972 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2487,(R (R Z4206 u36 36) u100 100)⟩,⟨⟨Z588,(R Z5471 u91 91),Z588,Z588⟩,⟨Z1638,(R (R Z7451 u28 28) u116 116),Z1638,Z1638⟩,(R Z2821 u117 117),(R Z4623 u109 109)⟩,⟨⟨Z788,(R (R (R Z5659 u36 36) u100 100) u117 117),Z788,Z788⟩,Z1888,(R u121 Z3046 121),(R Z4864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4948 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5691 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1974 u104 104) u110 110),(R u63 Z3228 63)⟩,⟨⟨(R u7 Z302 7),(R Z5269 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5839 u117 117),Z1108,Z1108⟩,(R u107 Z2240 107),Z3663⟩,⟨⟨Z476,(R Z5394 u109 109),Z476,Z476⟩,⟨Z1338,Z7049,Z1338,Z1338⟩,Z2576,(R Z4342 u91 91)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5588 u36 36) u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R Z7588 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2878,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5015,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,(R Z5727 u109 109),Z899,Z899⟩,(R u71 Z2021 71),Z3322⟩,⟨⟨(R u71 Z330 71),Z5305,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z6719,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2284,Z3854⟩,⟨⟨Z492,Z5415,Z492,Z492⟩,⟨(R u84 Z1440 84),(R (R Z7132 u28 28) u104 104),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2632,(R (R Z4485 u36 36) u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z5609 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),(R Z7693 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2940 57),Z4789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5763 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3382⟩,⟨⟨(R u71 Z362 71),Z5342,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,(R Z6883 u116 116),Z1198,Z1198⟩,(R u107 Z2432 107),Z4071⟩,⟨⟨Z561,(R (R Z5456 u91 91) u109 109),Z561,Z561⟩,⟨(R u63 Z1563 63),(R Z7256 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2731,Z4542⟩,⟨⟨Z754,Z5636,Z754,Z754⟩,⟨(R Z1788 u36 36),(R (R Z7764 u28 28) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5243 u117 117),Z267,Z267⟩,⟨(R Z1044 u29 29),(R Z5817 u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2188 u110 110),Z3491⟩,⟨⟨(R u65 Z430 65),Z5366,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z6992 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2503 u110 110),(R Z4239 u117 117)⟩,⟨⟨Z597,(R (R (R Z5484 u91 91) u109 109) u117 117),Z597,Z597⟩,⟨Z1642,Z7464,Z1642,Z1642⟩,Z2832,(R Z4638 u109 109)⟩,⟨⟨Z797,(R (R Z5665 u36 36) u100 100),Z797,Z797⟩,(R (R Z1920 u69 69) u117 117),Z3079,(R (R Z4879 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4890 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z803,(R (R Z5670 u36 36) u100 100),Z803,Z803⟩,Z1925,Z3104⟩,⟨⟨Z287,(R (R (R Z5250 u36 36) u100 100) u109 109),Z287,Z287⟩,⟨Z1077,(R Z5823 u109 109),Z1077,Z1077⟩,(R u107 Z2222 107),Z3547⟩,⟨⟨Z450,(R Z5374 u109 109),Z450,Z450⟩,⟨(R u121 Z1271 121),Z7003,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2512 57),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R u93 Z628 93),(R Z5491 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1653 u94 94),Z7487,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u63 Z2840 63),Z4649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4979 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R (R (R Z5698 u36 36) u100 100) u117 117),Z859,Z859⟩,(R u7 Z1984 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z314 7),(R Z5285 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R Z5847 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2258,Z3692⟩,⟨⟨Z481,Z5400,Z481,Z481⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7077 u104 104),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2596,(R (R Z4422 u36 36) u100 100)⟩,⟨⟨Z689,(R (R (R Z5594 u36 36) u100 100) u117 117),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z7593 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4745⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5038 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5733,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2052 u36 36),Z3351⟩,⟨⟨(R u7 Z335 7),(R Z5316 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z6744,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2313,Z3983⟩,⟨⟨(R u107 Z526 107),(R Z5441 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u93 Z1490 93),(R Z7164 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2660 u116 116),(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R u7 Z725 7),Z5615,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R Z7736 u28 28) u104 104),Z1744,Z1744⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4803 u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5212 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5770 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2151,Z3422⟩,⟨⟨Z387,Z5350,Z387,Z387⟩,⟨Z1212,Z6931,Z1212,Z1212⟩,Z2461,Z4095⟩,⟨⟨Z578,(R Z5462 u91 91),Z578,Z578⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7418 u104 104),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4567⟩,⟨⟨Z774,Z5644,Z774,Z774⟩,⟨(R u107 Z1808 107),(R Z7817 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3018,(R (R (R Z4845 u36 36) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4924,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z807,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z807,Z807⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z3119 u116 116)⟩,⟨⟨Z292,(R (R (R Z5254 u36 36) u100 100) u117 117),Z292,Z292⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5828 u109 109) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u107 Z2232 107),Z3635⟩,⟨⟨Z457,(R Z5378 u117 117),Z457,Z457⟩,⟨Z1296,Z7023,Z1296,Z1296⟩,(R u121 Z2535 121),(R Z4299 u117 117)⟩,⟨⟨Z653,(R Z5496 u91 91),Z653,Z653⟩,⟨(R Z1658 u94 94),Z7506,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2857,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4995 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R (R Z5703 u36 36) u100 100) u117 117),Z882,Z882⟩,(R u7 Z1993 7),(R u126 Z3304 126)⟩,⟨⟨(R u71 Z319 71),(R Z5290 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z5855,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2271 107),Z3727⟩,⟨⟨Z485,Z5405,Z485,Z485⟩,⟨Z1433,Z7087,Z1433,Z1433⟩,(R Z2610 u116 116),Z4447⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5600 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1717,Z7661,Z1717,Z1717⟩,(R (R Z2925 u104 104) u116 116),Z4774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5051 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5738,Z909,Z909⟩,(R u57 Z2089 57),Z3359⟩,⟨⟨(R u7 Z339 7),(R Z5321 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z6783 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z548,(R (R (R Z5447 u36 36) u91 91) u100 100),Z548,Z548⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7172 u116 116),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R Z2664 u116 116),(R (R Z4502 u36 36) u100 100)⟩,⟨⟨(R u71 Z740 71),(R (R Z5628 u109 109) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z7740 u28 28),Z1757,Z1757⟩,(R u121 Z2953 121),(R Z4811 u91 91)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5219 u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1013 84),Z5776,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3443⟩,⟨⟨(R u1 Z398 1),(R (R Z5356 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),Z6953,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4115⟩,⟨⟨Z583,(R Z5468 u91 91),Z583,Z583⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7448 u28 28) u104 104),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2815 126),Z4579⟩,⟨⟨Z782,(R (R Z5656 u36 36) u100 100),Z782,Z782⟩,⟨Z1877,(R Z7852 u116 116),Z1877,Z1877⟩,(R u63 (R u57 Z3029 57) 63),Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4940 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5688 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1969,(R u126 Z3200 126)⟩,⟨⟨(R Z296 u69 69),Z5261,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1103,(R (R Z5833 u109 109) u117 117),Z1103,Z1103⟩,(R u107 Z2237 107),Z3647⟩,⟨⟨Z470,(R Z5391 u109 109),Z470,Z470⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7036 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2548 121),(R (R (R Z4322 u36 36) u91 91) u100 100)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z5503 u91 91) u117 117),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u1 Z1672 1),Z7545,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2875 u117 117) u127 127),Z4683⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4999 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5715,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2016 71),Z3318⟩,⟨⟨(R u71 Z327 71),Z5296,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2278 107),Z3799⟩,⟨⟨Z489,Z5410,Z489,Z489⟩,⟨(R u84 Z1437 84),(R Z7097 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2619,(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5604 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,(R Z7679 u104 104),Z1730,Z1730⟩,(R (R Z2929 u104 104) u116 116),Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5198,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5750,Z935,Z935⟩,(R u121 Z2117 121),Z3376⟩,⟨⟨(R u7 Z343 7),(R Z5325 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,(R Z6844 u28 28),Z1184,Z1184⟩,(R u63 Z2411 63),Z4058⟩,⟨⟨Z555,(R (R (R Z5451 u36 36) u91 91) u100 100),Z555,Z555⟩,⟨Z1559,(R Z7248 u28 28),Z1559,Z1559⟩,Z2677,Z4531⟩,⟨⟨(R u71 Z748 71),Z5633,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),(R (R Z7760 u28 28) u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2961 121),Z4835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5237,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5783 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z2185 u110 110),Z3469⟩,⟨⟨(R u65 Z422 65),(R (R Z5360 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z6975,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2499,(R (R Z4207 u36 36) u100 100)⟩,⟨⟨Z591,(R (R Z5481 u91 91) u109 109),Z591,Z591⟩,⟨Z1639,(R Z7452 u28 28),Z1639,Z1639⟩,Z2825,(R Z4627 u109 109)⟩,⟨⟨Z791,(R (R Z5660 u36 36) u100 100),Z791,Z791⟩,Z1893,(R u121 (R u107 Z3047 107) 121),Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4950,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5693 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1975 u110 110),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z304 7),Z5270,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,Z5840,Z1112,Z1112⟩,(R u107 Z2241 107),Z3670⟩,⟨⟨Z477,(R Z5395 u109 109),Z477,Z477⟩,⟨(R Z1339 u94 94),Z7069,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4343 u91 91)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),(R Z7589 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2884,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5017 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R (R Z5728 u109 109) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2022 71),Z3323⟩,⟨⟨(R u71 Z331 71),(R Z5307 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z6725,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2287,Z3866⟩,⟨⟨Z493,(R (R (R Z5431 u36 36) u91 91) u100 100),Z493,Z493⟩,⟨(R Z1443 u91 91),(R Z7133 u28 28),(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2651,(R (R Z4486 u36 36) u100 100)⟩,⟨⟨(R u7 Z719 7),Z5611,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u36 36),(R (R Z7695 u28 28) u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2941 57),(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5205,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5764 u109 109) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2136,Z3384⟩,⟨⟨(R u71 Z363 71),Z5345,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,Z6911,Z1202,Z1202⟩,(R u107 Z2434 107),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨Z564,(R Z5457 u91 91),Z564,Z564⟩,⟨(R u63 Z1571 63),(R Z7292 u116 116),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2735,Z4543⟩,⟨⟨Z758,(R Z5639 u117 117),Z758,Z758⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z7765 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4841 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨Z268,Z5244,Z268,Z268⟩,⟨(R u93 Z1051 93),(R Z5818 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u107 Z2216 107),Z3498⟩,⟨⟨(R u65 Z431 65),Z5367,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z6995 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2504 u104 104) u110 110),Z4243⟩,⟨⟨Z598,(R (R Z5485 u91 91) u109 109),Z598,Z598⟩,⟨Z1649,Z7465,Z1649,Z1649⟩,(R u63 Z2833 63),(R Z4639 u109 109)⟩,⟨⟨Z798,(R (R Z5666 u36 36) u100 100),Z798,Z798⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z4880 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24247 ok24247)
