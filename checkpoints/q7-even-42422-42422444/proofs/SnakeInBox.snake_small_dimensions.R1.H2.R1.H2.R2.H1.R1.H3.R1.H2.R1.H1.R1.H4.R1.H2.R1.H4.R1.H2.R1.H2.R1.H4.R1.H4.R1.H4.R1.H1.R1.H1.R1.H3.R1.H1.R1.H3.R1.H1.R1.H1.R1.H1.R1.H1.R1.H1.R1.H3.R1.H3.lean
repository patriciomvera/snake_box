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
private def s30173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116994970222804999) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 9150593965840568942644) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 828750302701420570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 62129856929895)) (node (node (lf 42333143932933) (lf 8264916047727113371672) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148121765) (lf 125357211287616) (lf 12148121765) (lf 12148121765)) (node (lf 1468229558381068294) (lf 972886383511928902) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 2023655)) (node (node (lf 10403094675) (lf 8264979100320919928860) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 1117009263874359380) (lf 97318390292621) (lf 97318390292621)) (lf 134154915848388) (lf 3326235)) (node (node (lf 119307817394327) (lf 136350985551916) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 7453151215494289850380) (lf 3959857203) (lf 3959857203)) (lf 1153045214564909216) (lf 954846692946640920))) (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 15301640246) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691389089) (lf 999900283084193824) (lf 106115691389089) (lf 106115691389089)) (lf 131957436235950)) (node (node (lf 918828891648401540) (lf 9150422813661565763608) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10847144912193109417990) (lf 116561923440716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 44535388921925) (lf 17181868268)) (node (node (lf 86321931657363) (lf 8412634117704157593628) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 1103463281693196296) (lf 7449485359) (lf 7449485359)) (lf 1777753) (lf 3178801)) (node (node (lf 1269787) (lf 1116987273641803820) (lf 1269787) (lf 1269787)) (node (lf 3557064724) (lf 7453223273088327909388) (lf 3557064724) (lf 3557064724)) (lf 57181383442468) (lf 85770967531548))) (node (node (node (lf 4630814725) (lf 1080976068271767563) (lf 4630814725) (lf 4630814725)) (node (lf 8264866511433774596240) (lf 1035953265466703926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13356277955) (lf 101166210482214) (lf 13356277955) (lf 13356277955)) (lf 1153054011731837104)) (node (node (lf 1695889) (lf 1008889886529028120) (lf 1695889) (lf 1695889)) (node (lf 828759099600830600) (lf 131956428636256) (lf 828759099600830600) (lf 828759099600830600)) (lf 1695823) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 9150620974244193681436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 828743704423596040) (lf 16040583343) (lf 16040583343)) (lf 136904298930329) (lf 3342663)) (node (node (lf 15944730714125) (lf 8855274923874838855732) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 8191264172823892541452) (lf 12953526425) (lf 12953526425)) (lf 131407143526567) (lf 837768490630152203))) (node (node (node (lf 1122439) (lf 1080989263955099748) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 8265096210403906191418) (lf 12013887651) (lf 12013887651)) (node (lf 11953940565911115702276) (lf 972878686393663536) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 2023603)) (node (node (lf 3288604689) (lf 7527082315773431414812) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 8486511192379956658252) (lf 102816082649251) (lf 102816082649251)) (lf 16040845519) (lf 3293453)) (node (node (lf 1253401) (lf 94565113970732) (lf 1253401) (lf 1253401)) (node (lf 12953460911) (lf 855785093397463048) (lf 12953460911) (lf 12953460911)) (lf 1827023) (lf 3318163)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 104466155454618) (lf 765693305882492948) (lf 104466155454618) (lf 104466155454618)) (lf 1621357445551800420) (lf 105562176487478)))) (node (node (node (node (lf 155659) (lf 12886007872) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 9150611980239078457396) (lf 14966841503) (lf 14966841503)) (node (lf 105565935583406) (lf 7453250302382673575962) (lf 105565935583406) (lf 105565935583406)) (lf 62129856897071)) (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369412773) (lf 136352327729216) (lf 15369412773) (lf 15369412773)) (node (lf 15503777987) (lf 118759604682840) (lf 15503777987) (lf 15503777987)) (lf 8121139304)) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 8855464099248444571744) (lf 97318390243469) (lf 97318390243469)) (lf 14967054535) (lf 3195173)) (node (node (lf 119307817394325) (lf 8412670155297269645356) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840787) (lf 666609717644263436) (lf 3959840787) (lf 3959840787)) (lf 6913040483) (lf 774704900767711243))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 16643981366) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 828753601907441700) (lf 141300197744801) (lf 141300197744801)) (lf 131407076245678)) (node (node (lf 253969) (lf 112160387203096) (lf 253969) (lf 253969)) (node (lf 15503581351) (lf 13691076684) (lf 15503581351) (lf 15503581351)) (lf 43985633099844) (lf 7919747134)) (node (node (lf 117108525670547) (lf 8412670146501176623132) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 1103490770289606676) (lf 4228243495) (lf 4228243495)) (lf 66526963769369) (lf 3326257)) (node (node (lf 102815008792731) (lf 918833285130797108) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 7010528436916257636364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 130307497435301) (lf 1116978477548142603))) (node (node (node (lf 13221568645) (lf 1026937272333533268) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 136347495776310) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15235342531) (lf 1071957877524906022) (lf 15235342531) (lf 15235342531)) (lf 140753663525040)) (node (node (lf 1433759) (lf 1116976278525526040) (lf 1433759) (lf 1433759)) (node (lf 101166882275464) (lf 131956697071716) (lf 101166882275464) (lf 101166882275464)) (lf 7449747535) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 98967589650476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 828744803935240200) (lf 62126769446959) (lf 62126769446959)) (lf 1818778) (lf 3178833)) (node (node (lf 17594132414476) (lf 8265006135112823734324) (lf 17594132414476) (lf 17594132414476)) (node (lf 1116998273120764056) (lf 5903633724897170210836) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 131407143297191) (lf 12080021515))) (node (node (node (lf 1122313) (lf 126452897759334) (lf 1122313) (lf 1122313)) (node (lf 29140078338083) (lf 1008908578226700346) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377247941) (lf 972874282441506864) (lf 125908377247941) (lf 125908377247941)) (lf 2007269)) (node (node (lf 10805715085) (lf 8486313007608072929308) (lf 10805715085) (lf 10805715085)) (node (lf 102266125508770) (lf 1026932872340865100) (lf 102266125508770) (lf 102266125508770)) (lf 12396716465226540220432) (lf 3244303)) (node (node (lf 18143619768329) (lf 9150422824656682041388) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686289) (lf 1071931485487693832) (lf 11879686289) (lf 11879686289)) (lf 53332690018337) (lf 3285391)) (node (node (lf 6375612447) (lf 8486421107193269551156) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 909808493958610964) (lf 1564735) (lf 1564735)) (lf 60480320979018) (lf 442379)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 12482723894) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015844126878) (lf 747685504442744864) (lf 105015844126878) (lf 105015844126878)) (lf 7449960527)) (node (node (lf 112710479126669) (lf 8855247886883911794712) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565637) (lf 8486457142587358347328) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 1071965570348154950) (lf 58829174317131) (lf 58829174317131)) (lf 136905775325369)) (node (node (lf 46731190509587) (lf 9150449837458353291292) (lf 46731190509587) (lf 46731190509587)) (node (lf 1062946280693907620) (lf 1117015860944126048) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16577716423) (lf 3227943)) (node (node (lf 119307817394313) (lf 8412724198492798189612) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824099) (lf 828747003226963980) (lf 12550824099) (lf 12550824099)) (lf 15369789635) (lf 837755296490422283))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 1117004865827602486) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119024) (lf 891802891542118436) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856716849)) (node (node (lf 647179) (lf 126454038577176) (lf 647179) (lf 647179)) (node (lf 11208532105) (lf 125358553464916) (lf 11208532105) (lf 11208532105)) (lf 130305886871749) (lf 17249018081)) (node (node (lf 117108525703317) (lf 8412724189696705167388) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 1103492969715548186) (lf 11879702695) (lf 11879702695)) (lf 16711885013) (lf 3195205)) (node (node (lf 12550643867) (lf 1035926877187260468) (lf 12550643867) (lf 12550643867)) (node (lf 531458844581576742) (lf 855785093665898508) (lf 531458844581576742) (lf 531458844581576742)) (lf 9003074083391570215076) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 1026943869403299936) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 9150449853951027707962) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 8191210146121038413866) (lf 46734412128323) (lf 46734412128323)) (lf 811091)) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 136354877866086) (lf 58826892337187) (lf 58826892337187)) (lf 6375989319) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 8486313016404165951532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446929) (lf 828750301493461000) (lf 62126769446929) (lf 62126769446929)) (lf 1826911) (lf 3342675)) (node (node (lf 88521223397517) (lf 8855301945472603127860) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820293658) (lf 828747003763834900) (lf 34088820293658) (lf 34088820293658)) (lf 1071983720075411622) (lf 1026919677798285319))) (node (node (node (lf 1188963496839159814) (lf 1117024657037197323) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10773132750418740527108) (lf 8855464078357723643962) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839618) (lf 882809992917844030) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 991351)) (node (node (lf 11879587985) (lf 10469425180) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 8412724220483030745172) (lf 26941055131661) (lf 26941055131661)) (lf 48933972369429) (lf 3162391)) (node (node (lf 48930482233365) (lf 9150449846254446313516) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833297) (lf 6051198665889813790732) (lf 132503030833297) (lf 132503030833297)) (lf 53332622901280) (lf 3187075)) (node (node (lf 4228112407) (lf 8412670159695316156468) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 7969714098252183502870) (lf 35738356211759) (lf 35738356211759)) (lf 16175177957) (lf 136347495350279)))) (node (node (node (node (lf 1204357) (lf 105560230330379) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 1116998268757737526) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362584096) (lf 891813892027105312) (lf 4362584096) (lf 4362584096)) (lf 110620845065368920025317422)) (node (node (lf 112711552835717) (lf 10200989720) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 1026926275271098432) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1071975465952804952) (lf 13758980291) (lf 13758980291)) (lf 1121531563521802424)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (lf 122060287819926) (lf 3162411)) (node (node (lf 7969714099905612644488) (lf 8486529189186280128556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 8781343810401557757964) (lf 29140480991253) (lf 29140480991253)) (lf 1035953273856082082) (lf 954848891969896476))) (node (node (node (lf 2483134469) (lf 16107233392) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 1026943867054456886) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 855785095410728998) (lf 1597507) (lf 1597507)) (lf 62129789599792)) (node (node (lf 81605370723245044590002182) (lf 918817893981454360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 136353669906516) (lf 12416589989) (lf 12416589989)) (lf 112713499443340) (lf 17248821441)) (node (node (lf 99516339626117) (lf 8486529180390187106332) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226795) (lf 6272523563778688778248) (lf 12819226795) (lf 12819226795)) (lf 16711884953) (lf 3211591)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288703129) (lf 7453340366678639755276) (lf 106115288703129) (lf 106115288703129)) (lf 61029942616103) (lf 94565113888779))) (node (node (node (lf 73735) (lf 1080987063388209163) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150469) (lf 8191264189316566958122) (lf 55530505150469) (lf 55530505150469)) (lf 2023669)) (node (node (lf 5435957261) (lf 774704904928591900) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267569981440010) (lf 8412670172889455689804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14966972619) (lf 3178765)) (node (node (lf 10256632915856606773254) (lf 918828887084285996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124835161333661712) (lf 828753600028393480) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 1843423) (lf 3342681)) (node (node (lf 87971467575444) (lf 123157382692916) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911276699) (lf 738671708118220820) (lf 105015911276699) (lf 105015911276699)) (lf 62129454243941) (lf 1080962874132037643))) (node (node (node (lf 221195) (lf 8412417942723020161048) (lf 221195) (lf 221195)) (node (lf 12148056227) (lf 9150666026733141884986) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 104465953521726) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974903)) (node (node (lf 1812111379) (lf 1026906483658768412) (lf 1812111379) (lf 1812111379)) (node (lf 26391299309580) (lf 8486529211176512684116) (lf 26391299309580) (lf 26391299309580)) (lf 48384216547348) (lf 3326231)) (node (node (lf 84122774184073) (lf 125355869110316) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607889) (lf 828743704692031500) (lf 132504104607889) (lf 132504104607889)) (lf 141302345490593) (lf 810731504870522904)) (node (node (lf 10805829783) (lf 8412724202890844700724) (lf 10805829783) (lf 10805829783)) (node (lf 4362592287) (lf 972878684648833046) (lf 4362592287) (lf 4362592287)) (lf 15906676909) (lf 12483354682))))) (node (node (node (node (node (lf 155653) (lf 1116994971229945914) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 8486529193584326639668) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 6272631660065350516762) (lf 106115691405487) (lf 106115691405487)) (lf 7584211051)) (node (node (lf 42334217805837) (lf 8412490000317058220056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185285) (lf 126456722931776) (lf 11611185285) (lf 11611185285)) (node (lf 1468229558850871302) (lf 972888582535184458) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 2039929)) (node (node (lf 12013707411) (lf 8412553052910864777244) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577771) (lf 9150666041026793046100) (lf 130304007577771) (lf 130304007577771)) (lf 134154915848340) (lf 3178785)) (node (node (lf 101715094462601) (lf 8412634126500250615852) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 666609716033650700) (lf 3557187619) (lf 3557187619)) (lf 140752589668512) (lf 1008889885857349643))) (node (node (node (lf 1597575) (lf 14228185172) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 15435874358) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744825) (lf 101165808025632) (lf 141300197744825) (lf 141300197744825)) (lf 1080995317645164718)) (node (node (lf 918828892453732493) (lf 105563317338136) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 88859811120685952352403462) (lf 123158993305676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535388921869) (lf 7986864191)) (node (node (lf 99516071190675) (lf 8486421093999130017820) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 1103463281961631756) (lf 3154468903) (lf 3154468903)) (lf 66526963769429) (lf 3211569)) (node (node (lf 85231410240267290920763402) (lf 9150666019036560490540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 828753600296828940) (lf 99517816152213) (lf 99517816152213)) (lf 55531914428452) (lf 85769020735499))) (node (node (node (lf 9463472261) (lf 1117004865827602443) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 125351439925302) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13624713411) (lf 972878685722574886) (lf 13624713411) (lf 13624713411)) (lf 132507124990128)) (node (node (lf 1302663) (lf 8855446045267516456984) (lf 1302663) (lf 1302663)) (node (lf 101166882275492) (lf 136354475212896) (lf 101166882275492) (lf 101166882275492)) (lf 5436465227) (lf 3252619)) (node (node (lf 7822122132367603810436) (lf 1116978477548781596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 666607517010395144) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1117015867454554264) (lf 3162443)) (node (node (lf 18143888187405) (lf 105565196386356) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 909804097522712588) (lf 16711688377) (lf 16711688377)) (lf 127008828350631) (lf 864790093561856052))) (node (node (node (lf 1237127) (lf 1080989262411497483) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 954865382698156090) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 101166881767472) (lf 117111747289283) (lf 117111747289283)) (lf 1859763)) (node (node (lf 5436088337) (lf 7822230220953321111580) (lf 5436088337) (lf 5436088337)) (node (lf 837765199746654370) (lf 1008918473831350348) (lf 837765199746654370) (lf 837765199746654370)) (lf 62128917192781) (lf 3326221)) (node (node (lf 18143619768341) (lf 1080958476085542956) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686383) (lf 972878683709308936) (lf 16174686383) (lf 16174686383)) (lf 1826975) (lf 3342687)) (node (node (lf 2214846491) (lf 136351522422836) (lf 2214846491) (lf 2214846491)) (node (lf 104466155389082) (lf 792714903646765076) (lf 104466155389082) (lf 104466155389082)) (lf 1621361843598311524) (lf 105557411676171)))) (node (node (node (node (lf 286731) (lf 918839882200645643) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 9150620987438333214772) (lf 1318945) (lf 1318945)) (node (lf 105565935583390) (lf 972878684917268506) (lf 105565935583390) (lf 105565935583390)) (lf 7584211023)) (node (node (lf 81000834017453136398098442) (lf 8264952076524132401176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15369281669) (lf 918839884214009920) (lf 15369281669) (lf 15369281669)) (node (lf 15503843527) (lf 130854232637544) (lf 15503843527) (lf 15503843527)) (lf 8121139288)) (node (node (lf 801725406134829203) (lf 105563585773596) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 130304007577741) (lf 9150612004428334268512) (lf 130304007577741) (lf 130304007577741)) (lf 16577716441) (lf 3227941)) (node (node (lf 119307280490633) (lf 8486457131592242069548) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 8781316788803793485836) (lf 12550840499) (lf 12550840499)) (lf 7181475939) (lf 810733703893778460))) (node (node (node (lf 873787397950718084) (lf 15301640199) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454623) (lf 954875276826345526) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 7453250307880231714852) (lf 106115288670369) (lf 106115288670369)) (lf 1974385)) (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 131955086458956) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 43985633099788) (lf 7919616062)) (node (node (lf 117110136283283) (lf 8486457122796149047324) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 134700107169812) (lf 7449468967) (lf 7449468967)) (lf 1549291054346960920) (lf 3309887)) (node (node (lf 10671595675) (lf 954862082686631988) (lf 10671595675) (lf 10671595675)) (node (lf 1098977826827436180) (lf 7305676342096147333132) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1099008066820260036) (lf 810742494416699403))) (node (node (node (lf 10000375941) (lf 116557293109332) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 1117024657037197366) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 972878685991010346) (lf 15235375299) (lf 15235375299)) (lf 974947)) (node (node (lf 1695903) (lf 6641602571436743295004) (lf 1695903) (lf 1695903)) (node (lf 101166882259080) (lf 136354743648356) (lf 101166882259080) (lf 101166882259080)) (lf 5302214727) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 7527082324569524437036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605713) (lf 675614716265152520) (lf 35737416605713) (lf 35737416605713)) (lf 14899822746) (lf 3211601)) (node (node (lf 15944663597068) (lf 8412580087702768582708) (lf 15944663597068) (lf 15944663597068)) (node (lf 1531963) (lf 828744804740546580) (lf 1531963) (lf 1531963)) (lf 135805189808295) (lf 918833285130780679))) (node (node (node (lf 9739988966106397196292) (lf 131950455947370) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140078338053) (lf 9150593969139103825978) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 972874283515314224) (lf 117111747289221) (lf 117111747289221)) (lf 2007253)) (node (node (lf 11879456909) (lf 810733701947621404) (lf 11879456909) (lf 11879456909)) (node (lf 102266259726498) (lf 9150611993433217990732) (lf 102266259726498) (lf 102266259726498)) (lf 12396716473473078771728) (lf 3260687)) (node (node (lf 48930482233367) (lf 105564659515436) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686381) (lf 5534689831825006821388) (lf 16174686381) (lf 16174686381)) (lf 53332689952801) (lf 3309935)) (node (node (lf 2080595991) (lf 918833287144243252) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1071938082557460500) (lf 35738356244535) (lf 35738356244535)) (lf 60480320978986) (lf 123154362794038)))) (node (node (node (node (lf 548899) (lf 1026926277217255488) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 1116994970222805046) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 7010528447911373914144) (lf 1581121) (lf 1581121)) (lf 7449960495)) (node (node (lf 112711552868493) (lf 9150395792063801491480) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229436549) (lf 954868681233039424) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829040083011) (lf 118754235842640) (lf 58829040083011) (lf 58829040083011)) (lf 1153058410315284696)) (node (node (lf 46732801122323) (lf 116558702215196) (lf 46732801122323) (lf 46732801122323)) (node (lf 1062946280693907596) (lf 9150666047623862812768) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14966907031) (lf 3260711)) (node (node (lf 119309428072601) (lf 8486511174787770613804) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824083) (lf 7010456379322219577356) (lf 12550824083) (lf 12550824083)) (lf 15369789603) (lf 864776894657298443))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893777) (lf 1008922871206674486) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119008) (lf 909817290051633188) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 62129454063665)) (node (node (lf 385055) (lf 10201415704) (lf 385055) (lf 385055)) (node (lf 12416589991) (lf 126458065109076) (lf 12416589991) (lf 12416589991)) (lf 112713566560397) (lf 17249018049)) (node (node (lf 99516071190661) (lf 8486511165991677591580) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 134702523793446) (lf 12819243183) (lf 12819243183)) (lf 14564368537) (lf 3227973)) (node (node (lf 10671579283) (lf 98963160481844) (lf 10671579283) (lf 10671579283)) (node (lf 531458844581576726) (lf 101164465651724) (lf 531458844581576726) (lf 531458844581576726)) (lf 1099008066820014244) (lf 954857684640038923))) (node (node (node (lf 13221666949) (lf 1026943867054456843) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 7453367404769078444074) (lf 55530505150531) (lf 55530505150531)) (lf 811059)) (node (node (lf 1140957193) (lf 8264916049926136627228) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 16107044970) (lf 58827831877675) (lf 58827831877675)) (lf 7449731143) (lf 3260681)) (node (node (lf 10256524826167014998022) (lf 810742498040643628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215908654132681342992) (lf 720650712538939400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510338127) (lf 3178841)) (node (node (lf 86322065875085) (lf 9150449850652492824628) (lf 86322065875085) (lf 86322065875085)) (node (lf 34088820228122) (lf 828750302298767380) (lf 34088820228122) (lf 34088820228122)) (lf 1108012517094375590) (lf 1026919680147488820))) (node (node (node (lf 9731907717) (lf 6641530511643681980440) (lf 9731907717) (lf 9731907717)) (node (lf 10773348923200854310916) (lf 9150620990736868098106) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284410613892) (lf 891817192172601406) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121147495)) (node (node (lf 792721505079361672) (lf 918820090991263772) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 24741897609229) (lf 8486511196778003169364) (lf 24741897609229) (lf 24741897609229)) (lf 46734814781461) (lf 3227927)) (node (node (lf 48929945329673) (lf 112161729380396) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460881) (lf 6124985642184786214924) (lf 12953460881) (lf 12953460881)) (lf 53332622835744) (lf 3219847)) (node (node (lf 6375596055) (lf 8486457135990288580660) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211743) (lf 828753600967917590) (lf 35738356211743) (lf 35738356211743)) (lf 16175177933) (lf 136348502523958)))) (node (node (node (node (lf 1335429) (lf 1080969471201902603) (lf 1335429) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 13690830902) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738289045536) (lf 909828290536620064) (lf 35738289045536) (lf 35738289045536)) (lf 132507192058063)) (node (node (lf 112711552966797) (lf 1116976278525100056) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 9150611986836148224064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198019) (lf 1071978764487688286) (lf 13893198019) (lf 13893198019)) (lf 1153058410180837560)) (node (node (lf 29139004465157) (lf 10469851164) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719403) (lf 1117019159479009382) (lf 3288719403) (lf 3288719403)) (lf 135254830153878) (lf 3195179)) (node (node (lf 7969822186296669536392) (lf 1026915280154820652) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557179428) (lf 828750301761896460) (lf 3557179428) (lf 3557179428)) (lf 1876069) (lf 1008892087498440732))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454617) (lf 123152416636982) (lf 123708011454617) (lf 123708011454617)) (node (lf 4765294659) (lf 882806693175001126) (lf 4765294659) (lf 4765294659)) (lf 132507192107185)) (node (node (lf 1187975) (lf 8412670144302153367576) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 125359358771296) (lf 11879620745) (lf 11879620745)) (lf 129756131049612) (lf 1157561459784024256)) (node (node (lf 117108525670533) (lf 1026906484061798428) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452267) (lf 7453115184498247565320) (lf 16040452267) (lf 16040452267)) (lf 136904298930389) (lf 3227975)) (node (node (lf 1286173) (lf 8264979113515059462196) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7453367388276404027404) (lf 12416622745) (lf 12416622745)) (lf 57731273252903) (lf 1080958476085461003))) (node (node (node (lf 188423) (lf 1117015861950873696) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 12483117114) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 909820590197129258) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2007267)) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 8486457149184428113996) (lf 96218878664867) (lf 96218878664867)) (lf 16040714443) (lf 3195149)) (node (node (lf 10268893331) (lf 954857684640120876) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 7453250292487068925960) (lf 11879702701) (lf 11879702701)) (lf 15101321423) (lf 3162463)) (node (node (lf 87971467575436) (lf 125356405981236) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911211163) (lf 828753600833699860) (lf 105015911211163) (lf 105015911211163)) (lf 66527500755045) (lf 1116991672695062580))) (node (node (node (lf 352267) (lf 702645111867277336) (lf 352267) (lf 352267)) (node (lf 15369281699) (lf 112163071557696) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1071961177267748926) (lf 1630279) (lf 1630279)) (lf 7986798647)) (node (node (lf 5570207763) (lf 85769020948508) (lf 5570207763) (lf 5570207763)) (node (lf 24741830492172) (lf 1026937270387376212) (lf 24741830492172) (lf 24741830492172)) (lf 46734747664404) (lf 3195163)) (node (node (lf 101715094462613) (lf 126455380754476) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 7010429357724455305228) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 141302345441441) (lf 83571943850008)) (node (node (lf 12819112095) (lf 8486511179185817124916) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 101165136936982) (lf 4228341815) (lf 4228341815)) (lf 15906480301) (lf 1026922976333217803))))) (node (node (node (node (node (lf 286725) (lf 1116994970222805003) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 1026919678201331764) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 828753601236353050) (lf 106115691405471) (lf 106115691405471)) (lf 62129856929871)) (node (node (lf 80999653353768227677749252) (lf 774702705905336344) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369347237) (lf 12885770304) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 118759604551760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528440295513)) (node (node (lf 10403111059) (lf 837755299711893532) (lf 10403111059) (lf 10403111059)) (node (lf 95119232770189) (lf 8486529217773582450784) (lf 95119232770189) (lf 95119232770189)) (lf 1098997070629994644) (lf 3244321)) (node (node (lf 119307280507017) (lf 918828889097732140) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187603) (lf 7969660049559096819724) (lf 3557187603) (lf 3557187603)) (lf 140752589619360) (lf 1116976279532273688))) (node (node (node (lf 1335443) (lf 14227767307) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 868406) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 1071957877122252832) (lf 106115691323553) (lf 106115691323553)) (lf 131957436039342)) (node (node (lf 918828892453707908) (lf 864774698452910104) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419427) (lf 125358016593996) (lf 11745419427) (lf 11745419427)) (lf 42336231399437) (lf 7449862207)) (node (node (lf 117108257235091) (lf 918820093004709916) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 1103473178103300116) (lf 4228243499) (lf 4228243499)) (lf 53332287332377) (lf 3244337)) (node (node (lf 10404098780955983101962) (lf 864790088797044788) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1098979476296319140) (lf 7453232280287582666764) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 57181383196708) (lf 1080949679992307723))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 1117018059967332406) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 999900283486847014) (lf 15235326147) (lf 15235326147)) (lf 1153054011731837104)) (node (node (lf 1433735) (lf 9150593950447406153752) (lf 1433735) (lf 1433735)) (node (lf 96768164659336) (lf 126459138850916) (lf 96768164659336) (lf 96768164659336)) (lf 5436465223) (lf 3293443)) (node (node (lf 7822230220957885309074) (lf 810742494550982700) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 7969660047360073564168) (lf 1450033) (lf 1450033)) (lf 14966939803) (lf 3195211)) (node (node (lf 144131132739452940) (lf 7527136372163099492404) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 136902151184537) (lf 8781559983183671934988) (lf 136902151184537) (lf 136902151184537)) (lf 135805726941383) (lf 864790088797028363))) (node (node (node (lf 1368199) (lf 1117018060974129252) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 8855392020763685584954) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 891809488611885104) (lf 125907840311491) (lf 125907840311491)) (lf 135256306630834)) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 95669055742114) (lf 9150593979034708475980) (lf 95669055742114) (lf 95669055742114)) (lf 62127843418129) (lf 3162383)) (node (node (lf 13745439023113) (lf 1116987273641377836) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 101164197412872) (lf 132504104607919) (lf 132504104607919)) (lf 1843297) (lf 3309929)) (node (node (lf 2214846487) (lf 8265060178308352278580) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 855785094202769428) (lf 102816283967642) (lf 102816283967642)) (lf 1621361844068098150) (lf 442375)))) (node (node (node (node (lf 548875) (lf 954868683179196480) (lf 548875) (lf 548875)) (node (lf 35736342749209) (lf 1116991671688314932) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144299262110) (lf 6272631663363885400096) (lf 864796144299262110) (lf 864796144299262110)) (lf 7584210991)) (node (node (lf 112709673787525) (lf 8412526029114077249560) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517413499013) (lf 9150503900445091135552) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 972885277557784644) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121024600)) (node (node (lf 1220629) (lf 7822284264148849655836) (lf 1220629) (lf 1220629)) (node (lf 130303739076749) (lf 1035951066711900256) (lf 130303739076749) (lf 130303739076749)) (lf 14967054487) (lf 3162407)) (node (node (lf 119309428007061) (lf 954857686116761644) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 6125012663782550487052) (lf 12148170915) (lf 12148170915)) (lf 7181492323) (lf 810733698323546123))) (node (node (node (lf 1089541) (lf 15301927012) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 1026932871938015286) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197630113) (lf 765702101975515172) (lf 141300197630113) (lf 141300197630113)) (lf 62129856913489)) (node (node (lf 253963) (lf 123155503644696) (lf 253963) (lf 253963)) (node (lf 11879637157) (lf 136353133035596) (lf 11879637157) (lf 11879637157)) (lf 42336164282380) (lf 7382745150)) (node (node (lf 86321931657349) (lf 954848890023739420) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449600047) (lf 1103503964429336596) (lf 7449600047) (lf 7449600047)) (lf 1549304248956297240) (lf 3350935)) (node (node (lf 102814874558611) (lf 1008905279020384308) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098979476296204436) (lf 7453250294686092181516) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1099008066820260004) (lf 864785690750451723))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (node (lf 1017924579749298371) (lf 1071957877793341482) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 974931)) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 15435907174) (lf 1400875) (lf 1400875)) (lf 6375989323) (lf 3178761)) (node (node (lf 1237015) (lf 8264952087519248678956) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 7969669054559328321544) (lf 62126769446957) (lf 62126769446957)) (lf 1654938) (lf 3244369)) (node (node (lf 17594132365324) (lf 8486367063997741006900) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638576050203) (lf 675621313334919188) (lf 34638576050203) (lf 34638576050203)) (lf 1108016365720846534) (lf 954862086109429812))) (node (node (node (lf 9739988966106397196292) (lf 131948912394251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 8486529196882861523002) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 8781623053369664536624) (lf 125907840311429) (lf 125907840311429)) (lf 2007221)) (node (node (lf 10805715081) (lf 8855247889082935050268) (lf 10805715081) (lf 10805715081)) (node (lf 1417261) (lf 9150621000632472748108) (lf 1417261) (lf 1417261)) (lf 1522262859110170642) (lf 3293455)) (node (node (lf 48929945346057) (lf 7822284272944942678060) (lf 48929945346057) (lf 48929945346057)) (node (lf 106114751766673) (lf 5682263784414951669772) (lf 106114751766673) (lf 106114751766673)) (lf 53332287299617) (lf 3342703)) (node (node (lf 4228112411) (lf 9150503893848021368884) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 828750302432985110) (lf 35738356244511) (lf 35738356244511)) (lf 60480320782378) (lf 123151745204235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342700049) (lf 12885426230) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 7453250305681208459296) (lf 35738356162593) (lf 35738356162593)) (lf 7449927759)) (node (node (lf 95118293049477) (lf 837753097467379736) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 9150539929242110165056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175202411205714526218) (lf 1071975465952673872) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1153058410315284664)) (node (node (lf 29139004497941) (lf 123155772080156) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062944631225090188) (lf 9150621013826612281444) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16577716375) (lf 3309863)) (node (node (lf 119309428007049) (lf 1008900881645305900) (lf 119309428007049) (lf 119309428007049)) (node (lf 837768498751226002) (lf 7305604284502109274124) (lf 837768498751226002) (lf 837768498751226002)) (lf 15504007363) (lf 10470088732))) (node (node (node (lf 4630585349) (lf 1106026) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938193) (lf 116555346772022) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231053472) (lf 828755801064947750) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 62129789796432)) (node (node (lf 647199) (lf 131951596797976) (lf 647199) (lf 647199)) (node (lf 11879637129) (lf 14227947604) (lf 11879637129) (lf 11879637129)) (lf 130305886822541) (lf 17248952545)) (node (node (lf 117108257235077) (lf 1008892085552283676) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040468655) (lf 134702926594110) (lf 16040468655) (lf 16040468655)) (lf 16711950553) (lf 3342661)) (node (node (lf 12550660251) (lf 1080962874132054068) (lf 12550660251) (lf 12550660251)) (node (lf 531454995955236886) (lf 972878683977744396) (lf 531454995955236886) (lf 531454995955236886)) (lf 1892455) (lf 1008900880973791243))) (node (node (node (lf 13221798021) (lf 123154362876000) (lf 13221798021) (lf 13221798021)) (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 891806190077001770) (lf 55531042086981) (lf 55531042086981)) (lf 679987)) (node (node (lf 2214731789) (lf 8412490002516081475612) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 16643981418) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449862223) (lf 3293449)) (node (node (lf 10256632912558071889926) (lf 9150395803058917769260) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124826914795126800) (lf 7969714090555602108424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6510338079) (lf 3227993)) (node (node (lf 88521223348365) (lf 112162266251316) (lf 88521223348365) (lf 88521223348365)) (node (lf 32438948806682) (lf 720657309608706068) (lf 32438948806682) (lf 32438948806682)) (lf 1108016365720617126) (lf 98965107064884))) (node (node (node (lf 684626317392527492) (lf 85772107743256) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10773348927598900822020) (lf 1080966172667363386) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878448541828) (lf 909831590682116158) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147447)) (node (node (lf 1204243) (lf 954848888547098652) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 1008922871877861460) (lf 26941055082509) (lf 26941055082509)) (lf 48933972254741) (lf 3277079)) (node (node (lf 48930482233353) (lf 116559775957036) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174817457) (lf 6272559594774731063308) (lf 16174817457) (lf 16174817457)) (lf 53332220182560) (lf 702645113813434392)) (node (node (lf 6375858207) (lf 954862084163272756) (lf 6375858207) (lf 6375858207)) (node (lf 4362592311) (lf 7010528442413815775254) (lf 4362592311) (lf 4362592311)) (lf 16175177901) (lf 136347495350283)))) (node (node (node (node (lf 1597573) (lf 1116998269764829248) (lf 1597573) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 14227767350) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362469408) (lf 101165807829024) (lf 4362469408) (lf 4362469408)) (lf 132507192058031)) (node (node (lf 774704907479523460) (lf 7084387477402337886232) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10847144907794593103878) (lf 9150620994035402981440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 113263389532354) (lf 2105589)) (node (node (lf 46731190509573) (lf 131951865233436) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288719399) (lf 9150666050922397696102) (lf 3288719399) (lf 3288719399)) (lf 135254427353238) (lf 3244331)) (node (node (lf 7969822190145161576584) (lf 9150611975841031946284) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557179412) (lf 7453205258689818394636) (lf 3557179412) (lf 3557179412)) (lf 57731139018789) (lf 1026906486007955484))) (node (node (node (lf 2483200005) (lf 1026932871938015243) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 1080987063388209206) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 891813892429758502) (lf 5033730115) (lf 5033730115)) (lf 141303419363505)) (node (node (lf 1302673) (lf 954846691000483864) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 126458870415456) (lf 12416491657) (lf 12416491657)) (lf 1062962225558880396) (lf 3187075)) (node (node (lf 117110136348821) (lf 9150611967044938924060) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 5534689829625983565832) (lf 12819226791) (lf 12819226791)) (lf 123709622493337) (lf 3260743)) (node (node (lf 18143888236565) (lf 8412553066105004310580) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 7453376395475658784780) (lf 16711622837) (lf 16711622837)) (lf 61029808136231) (lf 1116987273641295883))) (node (node (node (lf 319495) (lf 1117015860944044043) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 131953878499386) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 1071950177185366058) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2007219)) (node (node (lf 3288473609) (lf 810733698457960476) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 954875278302806092) (lf 102816082665643) (lf 102816082665643)) (lf 14966972615) (lf 3244301)) (node (node (lf 10671562903) (lf 1008900880973873196) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 765686708812726280) (lf 106114751783085) (lf 106114751783085)) (lf 15101321423) (lf 3244383)) (node (node (lf 86321998758028) (lf 126455917625396) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816351084699) (lf 7010528441314304147476) (lf 102816351084699) (lf 102816351084699)) (lf 66528037642343) (lf 1116991671687872523))) (node (node (node (lf 614411) (lf 9150287705672744402968) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 116561118134336) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468216364241534982) (lf 972885284000301124) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16712130791)) (node (node (lf 1812127763) (lf 1116978477548355612) (lf 1812127763) (lf 1812127763)) (node (lf 26391299260428) (lf 9150611997831264501844) (lf 26391299260428) (lf 26391299260428)) (lf 48384216432660) (lf 3244315)) (node (node (lf 88520954929289) (lf 11543593004) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 7231790286609372577804) (lf 1466419) (lf 1466419)) (lf 140752589668568) (lf 864774700399067160)) (node (node (lf 14966595743) (lf 1008905279691817012) (lf 14966595743) (lf 14966595743)) (node (lf 4228309039) (lf 1071957876451164182) (lf 4228309039) (lf 4228309039)) (lf 1080994217999302828) (lf 102261695397899))))) (node (node (node (node (node (lf 548869) (lf 12885426183) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 8855464075059188760628) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299262110) (lf 7305676349792728727578) (lf 864796144299262110) (lf 864796144299262110)) (lf 7584211047)) (node (node (lf 81000833945388945089052676) (lf 9150359763266782461976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056197) (lf 131954281152576) (lf 12148056197) (lf 12148056197)) (node (lf 13893165251) (lf 12348883024) (lf 13893165251) (lf 13893165251)) (lf 66528373178456)) (node (node (lf 12013723795) (lf 8855274910680699322396) (lf 12013723795) (lf 12013723795)) (node (lf 130303739125901) (lf 1026943867457142880) (lf 130303739125901) (lf 130303739125901)) (lf 134154714382484) (lf 3277089)) (node (node (lf 88520954912905) (lf 8265096202707324796972) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 8191020978444014092300) (lf 3959873587) (lf 3959873587)) (lf 1859683) (lf 1116976278524854283))) (node (node (node (lf 1597587) (lf 15033171975) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 16107044918) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 1071944679627227168) (lf 141300197744817) (lf 141300197744817)) (lf 1080995317645164718)) (node (node (lf 139275) (lf 9150449835259330035736) (lf 139275) (lf 139275)) (node (lf 15503515811) (lf 126457528238156) (lf 15503515811) (lf 15503515811)) (lf 44535388872717) (lf 7919747166)) (node (node (lf 99516339626131) (lf 9150503880653881835548) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 1103486372243030036) (lf 7449468971) (lf 7449468971)) (lf 66526426865689) (lf 3309873)) (node (node (lf 10404224882845061103626) (lf 12080037940) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1098979476296319124) (lf 828755799320117260) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 125909316706469) (lf 1116978478555529244))) (node (node (node (lf 11074084997) (lf 1008922871206674443) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1117019159478976566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 101166210678822) (lf 13624729795) (lf 13624729795)) (lf 140753663541424)) (node (node (lf 1695879) (lf 9150611964845915668504) (lf 1695879) (lf 1695879)) (node (lf 101166211170440) (lf 15301689444) (lf 101166211170440) (lf 101166211170440)) (lf 6376005711) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 7084360466799689891884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 5903633718300100444168) (lf 35737416622125) (lf 35737416622125)) (lf 1818826) (lf 3342667)) (node (node (lf 17594132414484) (lf 7822284277342989189172) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622809) (lf 1071933684510949388) (lf 16711622809) (lf 16711622809)) (lf 135805726941351) (lf 12080701492))) (node (node (node (lf 1630343) (lf 1117018059967332363) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 909823887121399856) (lf 125908377182403) (lf 125908377182403)) (lf 2040053)) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 102266259734699) (lf 8486529206778466173004) (lf 102266259734699) (lf 102266259734699)) (lf 12396644407632502292496) (lf 3211535)) (node (node (lf 48929945346069) (lf 102266124582956) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460909) (lf 1071957875511640072) (lf 12953460909) (lf 12953460909)) (lf 53332690018385) (lf 3342697)) (node (node (lf 4228128799) (lf 8412634130898297126964) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 972878684514615316) (lf 855786745484361882) (lf 855786745484361882)) (lf 61030076604459) (lf 1105974)))) (node (node (node (node (lf 286739) (lf 954868679756480523) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 9150666023434607001652) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565935485086) (lf 828753601639006240) (lf 105565935485086) (lf 105565935485086)) (lf 7449960551)) (node (node (lf 95118293082253) (lf 810731502924365848) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 8412670166292385923136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1071964470836527172) (lf 1663051) (lf 1663051)) (lf 141303956299993)) (node (node (lf 29139004465171) (lf 8412580074508629049372) (lf 29139004465171) (lf 29139004465171)) (node (lf 792728653582860428) (lf 9150621011627589025888) (lf 792728653582860428) (lf 792728653582860428)) (lf 14564253847) (lf 3211559)) (node (node (lf 101715631349897) (lf 9150539918246993887276) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 6272586616372495335436) (lf 12148170899) (lf 12148170899)) (lf 15504023779) (lf 85765531074571))) (node (node (node (lf 872488965) (lf 15301640203) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 112157300195382) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194036617376) (lf 8191120070829955956772) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129856913457)) (node (node (lf 385035) (lf 125354526933016) (lf 385035) (lf 385035)) (node (lf 12416508069) (lf 123159530176596) (lf 12416508069) (lf 12416508069)) (lf 43985633050636) (lf 17249018097)) (node (node (lf 99516339658901) (lf 9150539909450900865052) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 1103512760522489876) (lf 11879702699) (lf 11879702699)) (lf 15101272277) (lf 3178821)) (node (node (lf 10537361555) (lf 1026919677798301748) (lf 10537361555) (lf 10537361555)) (node (lf 34638307581975) (lf 7453277316283856453644) (lf 34638307581975) (lf 34638307581975)) (lf 1099004218327990436) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 1117009263874179083) (lf 13221601413) (lf 13221601413)) (node (lf 2885984291) (lf 7822284280641524072506) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 7969849217236121141290) (lf 1613893) (lf 1613893)) (lf 974899)) (node (node (lf 927837191354318982) (lf 7527046286976412385308) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827026571307) (lf 131956831289446) (lf 58827026571307) (lf 58827026571307)) (lf 7449731147) (lf 3211529)) (node (node (lf 30238650343447) (lf 8412526040109193527340) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672337) (lf 6272586614173472079880) (lf 62125695672337) (lf 62125695672337)) (lf 14899822746) (lf 3342673)) (node (node (lf 88521223397525) (lf 864790091615698996) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820293674) (lf 7969669061156398088212) (lf 34088820293674) (lf 34088820293674)) (lf 1108016365720846502) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 136347495776267) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528894275589) (lf 1026922976736215098) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182341) (lf 1071953475720249392) (lf 125908377182341) (lf 125908377182341)) (lf 2023543)) (node (node (lf 11879456905) (lf 9150395794262824747036) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131685) (lf 1117004865827848268) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 3326223)) (node (node (lf 18143619751945) (lf 864785693569187884) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 5903624713299868942348) (lf 132504104607917) (lf 132504104607917)) (lf 53332622901328) (lf 3252619)) (node (node (lf 6375596059) (lf 8265096207105371308084) (lf 6375596059) (lf 6375596059)) (node (lf 4362592315) (lf 720658409120333846) (lf 4362592315) (lf 4362592315)) (lf 58830449360938) (lf 131948911968267)))) (node (node (node (node (lf 1106053) (lf 1035933476472012864) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 1026926274868150326) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362584112) (lf 855785095008075808) (lf 4362584112) (lf 4362584112)) (lf 7449927727)) (node (node (lf 112710479093893) (lf 864774695634255896) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 130849266532432) (lf 13893214411) (lf 13893214411)) (lf 9445854497302812229816)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693858444) (lf 1117018059967381604) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 135254830153926) (lf 3326247)) (node (node (lf 6789122479188201341064) (lf 9150593961442522431532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 7453178237092054122508) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 918820090991050763))) (node (node (node (lf 1409392645) (lf 868363) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454621) (lf 1117009263874179126) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027619828400288) (lf 828759099599880230) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 62129789796400)) (node (node (lf 647215) (lf 136349643374616) (lf 647215) (lf 647215)) (node (lf 12416508041) (lf 131955623329876) (lf 12416508041) (lf 12416508041)) (lf 129756131049668) (lf 17248952513)) (node (node (lf 117110136316053) (lf 9150593952646429409308) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 5460866824533992112136) (lf 11745452199) (lf 11745452199)) (lf 15101272217) (lf 3162439)) (node (node (lf 12550627475) (lf 1116991671687888948) (lf 12550627475) (lf 12550627475)) (node (lf 12953526453) (lf 101164465848332) (lf 12953526453) (lf 12953526453)) (lf 61029942616135) (lf 1026915279751708683))) (node (node (node (lf 1105927) (lf 123152416636939) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128261) (lf 909820588586516522) (lf 46734412128261) (lf 46734412128261)) (lf 64877763379250)) (node (node (lf 3288473613) (lf 8486276978811053899804) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 136355548954736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13893198023) (lf 3326217)) (node (node (lf 10256632915856673923078) (lf 11543167020) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124835161333678096) (lf 738665111048454152) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1576312652513787934) (lf 3277145)) (node (node (lf 720662262378037388) (lf 116560312827956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276715) (lf 7969714097152671875092) (lf 105015911276715) (lf 105015911276715)) (lf 9076870067985174806694) (lf 1080962875676033076))) (node (node (node (lf 106507) (lf 7526974227183351070744) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 1116994970223198266) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276495052932) (lf 972881985465417790) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 974951)) (node (node (lf 1543675923) (lf 1008892084880850972) (lf 1543675923) (lf 1543675923)) (node (lf 26391299309604) (lf 9150593983432754987092) (lf 26391299309604) (lf 26391299309604)) (lf 48384216547396) (lf 3293463)) (node (node (lf 88520954929301) (lf 123156845821996) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686353) (lf 6493920523659648335884) (lf 16174686353) (lf 16174686353)) (lf 123710025179297) (lf 774702701744422923)) (node (node (lf 10805829787) (lf 9150539922645040398388) (lf 10805829787) (lf 10805829787)) (node (lf 4362592303) (lf 855785094336987158) (lf 4362592303) (lf 4362592303)) (lf 15906676941) (lf 864793387331960843)))) (node (node (node (node (lf 1204359) (lf 1116998268757737483) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 15033172022) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 972878685319921696) (lf 106115691389105) (lf 106115691389105)) (lf 131957436235982)) (node (node (lf 918820095555379332) (lf 102264782405656) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10847144912192639614982) (lf 1116998268758081600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1679437) (lf 2105581)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 1117024657037197418) (lf 4228259887) (lf 4228259887)) (lf 135254830006422) (lf 3309867)) (node (node (lf 7969822190145161560200) (lf 9150620983040286703660) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140413874196) (lf 6272631652368769122316) (lf 29140413874196) (lf 29140413874196)) (lf 57181383442500) (lf 1026906483658555403))) (node (node (node (lf 4630683653) (lf 112157300195339) (lf 4630683653) (lf 4630683653)) (node (lf 7084274890716363292816) (lf 1117015860944044086) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5033746499) (lf 909828290939273254) (lf 5033746499) (lf 5033746499)) (lf 140753663541484)) (node (node (lf 1433745) (lf 9150539907251877609496) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 15033253984) (lf 12416589961) (lf 12416589961)) (lf 129756131000460) (lf 3195139)) (node (node (lf 117110136283269) (lf 1035913683316555804) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452263) (lf 5903624711100845686792) (lf 16040452263) (lf 16040452263)) (lf 136903762026649) (lf 3293511)) (node (node (lf 18143888236557) (lf 837768493851426868) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614280857) (lf 909804095912099852) (lf 136901614280857) (lf 136901614280857)) (lf 131407143526599) (lf 98959670804491))) (node (node (node (lf 581639) (lf 125351439925259) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910645915652) (lf 855785096081817648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651)) (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 8855392030659290234956) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 3260685)) (node (node (lf 711652314142883974) (lf 1026915279751790636) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849709) (lf 792708306576998408) (lf 132503030849709) (lf 132503030849709)) (lf 15101321375) (lf 3277151)) (node (node (lf 87971467526284) (lf 12080463924) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155454634) (lf 7453250299084138692628) (lf 104466155454634) (lf 104466155454634)) (lf 66528037642341) (lf 102258474139659))) (node (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (node (lf 125906229436579) (lf 123158187999296) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 107764488405060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2040055)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 1080980466318524500) (lf 97318390292645) (lf 97318390292645)) (lf 119311307415701) (lf 3277083)) (node (node (lf 101715631349911) (lf 131952938975276) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 7305577262904345001996) (lf 3691421747) (lf 3691421747)) (lf 123709958062240) (lf 10201653272)) (node (node (lf 10671579287) (lf 8855446060660679245876) (lf 10671579287) (lf 10671579287)) (node (lf 4228309023) (lf 1071939182069088278) (lf 4228309023) (lf 4228309023)) (lf 1957999) (lf 1080966172666970123))))))
set_option maxRecDepth 524288 in
private def p30173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5e33386968d2719f43494cd38cda334a709c0491985327e0328c9e9c2317dc3504e0f82ea0872706c06303f205fc0af4d3b83f2018c0bb8d3a80e315b40384e0b8aa61a9a703c2411c0e08fa0bec06303f205f40af4e098bf60c426aec31f01c210541a9471b9aba1c6a703c6b9195138160b080758086018407380749c0707f42bb82408e571d8439547478e5a1d1a700c101005537fe03281f902bd37f60fc80ce9bf716d406486209bf319e432b4d27867618a205cc0b90c62349a14ec05d053937de0768df580c201d26f9c6770d4d1bae37580b89be301741d78d569bdf1b640444ded89be033a6f5c361019d37a61b180ce9bcf03bc0674de58c6213a26f1c5770a39378639b86cc9b2b365410f4d579aae02e2696c3231a591d163b987449bbf0cbc0674ddd80f20ca4372c05901721b943b886cd00de00146974ddb86e2033a6ecc0f10481375e027809e8e770ccc20846e981721b9437487710ede1b3439d806d000e11f26eac0650662033a038c0711ae335c410f4dcf83da01e46e74dd3809a02926e8c0b90dd21dbc39d8dd08e2b0ebc38a4dd1887e11f26e7c0fd075e1b0a6e6c02f0111372e06e84cb1ad1358626180591ac111fe02c847e9b9302e437287711b8f1d242744dc581d619226e1c33b05d51bbe37780b89b8302e437287710d9a01ba6dfc04f013936f602c816902a536ee02c80b90dca1dc43668059006a01ba6dcc56b197536de368874c9ad301646b446c78d8e120a6dac6e50171349e69383569a5f34bc14e4db385da0b9a6d8c3ef142101ae02c806a9b5f1b443924dad81b636ae02c807080d700cc0354da98b6a18a26d3c059006a01b26afc41506ad34e62b584ea8e2b01646af87610e2a0a6c00780051a71357e02c86d50dee357a6abcd570541350605c8d41043d36961fd87f68dcf005405c86e70d7d1c7e3b0871e9b470cd431447338ede1cca6d0c2550625367e07f8d728e831cb43a046d98db202e26a1c3cd0172350c0d14cbb817213ac65d86e49b3b0cd431f4d9b8da21b726ccc33308190b5603d82d49b2f07dc0ef4d959ab61c126c9c5210b011b8638f87610dc135b607583091ad9364611781d89b1f08ec2c248bd84b60cdc175487b90f6045408c892c90f722f408f887a8327064c28d4d8d8bfe175a376c6ed0171362e0b1839c9b130e041ce4d8787020f526c2c3f5082d360e11b84349b0308042084d7f8bb61a226becd23086d35ee1a084109af30e1c1fd83d09a4703a46914d7787020f426bac6490c491c36073870c9ae7018c102815e8e331dc438c47118ede1c426b8c7050da31dbc368421b82d2086a361c05b0d851bce1c0839a8d8702e437486c30de605626b7c71b1aba0d5266bc04519ad1b6e3b986da9a5334a41aa4d6d809a02726abcd570e21358e11b84369aa701746b146d98dca1dc436c48d7809e0282386c04301391b2e46b88e904da24e2363c74101721b2c37746bd8e1a1c5435e86c70d9a1cfc6a94d6b8dd202e26b4c0b90dca1ba435e86c30d9a1cec6a9cd5300dd359e3b7873a9acb1c543b0873e9ac7094414e4d61887e12126afc06b000605426aec7730e4535666ac80b89aab355405c4d5b8ede1bca6acc6f31aaf1dbc3744d558dd633540a847278d8e1c9a6a9c00708fd348e0ea8d228de31dc43784d3f80b634fa6a8c05b0066036c0b48d2580d602e469286cc8dff1da437f4d359a6a1c326a7c1eb02a135363b8870c8df71dcc37d4d4b862e095417547378ee21cda6a4c0b90dd21b0c39d847c9a8f06946a2c0b91a871bec373c7730dcd1c0e381821c9a8334943814d3f81fa34f605c86e90d861bcc0a94d3b81fe057a37ac6f50ed21c4a69cc15100d634de3788d358ee21b32699c6c70e2934c62c585e89a5f1c5405c86c70dd934b6128829a9a570d4c694c0b91a4f1c84692c7710dc9348e025809c9a4302f405f84109a3f19c43544d1d8cee1aa268dc28919c1102e33886888813102c064840884bf19ac298869684bb097412f86649a3308e468bc373086d345604884be9a27113c25f4d118ce21aaa687c345082d343633386af0d291a4e33386af0d25342e12c802a9a0b199c2988d049a1319e43554d07842e1062682c13d0a05340e33585330262140a680c213083133fe1dd8cfd8cd60e2c09b83a699f704243324cf98cce1a4a67bc2370b090de61f083e307220b921b2c37906ca033a2ccc025004e166267ac26306760b92679c2330122076a678c33705c933be334850099db19e41fa83b099d70064013847299d3095c12a83e499cf0f841f2825519cb0ce41724ce38a26042a670c66d076e0e9266fc17701fe050234dc6b10d3533761aa870d0ee21c8266dc0c10196090266cc0670d02123266bc06101da061c03a4cd58ed21bd2669c38b07493346063802a84b3095c12c8664999f1a0428c806709ae1232666c67f0d25332e27080ce9993197c28d4cc78d661a6a662c67d0d31330e0768061032201d23adc7710eb5092607f81428487092405e82429983199c34d4cbf8192091265ec73719771dc43a44cb98cda0a242d94cb7847e090465ac6b90d4132ce0338441091932c6149827f005532be33a8cad8a521a2a655c33b05cd32a62fd86a0994f172464f4ca58cea1a2a651c68b0c9e0e6a650c38707d60f3a64fc25b066e0aaa64ec34d05ed) (ReplayFast.packedGroup 6 0x2ffc5b48c5d05e205944434f658bba1a227a8c0631ea13d8e2978e949ec307ec70b4f5f8b16168a7aec4a309422df27adc34d082d3d661c584089eaf07ec1238f338cfe3cca7aace8508f93d4e5c2816d16d53d4603385189e9f03a45c14f4d898a3d2e6f084829adf179c6b74f49805e128c0434f478b920aaa7a2c0bf048d3cce29a8f329e8736dc2744f419b36021279fc339019d3cf61ec84089e7703dc07e8b6c8d7f1afc3674f3983f6033a69ec05b1a793cde02a802a9e6b093c17982d49e671ac467c471b86360d4c38d82d485af0c6c12782ef05ad3cc626985b709093cbe31883569e0b135c7824d5983ca35640ab4f2d84020f6c7624f2b810612ba794c5eb1e4f0fa4792c2cd07bd3c8e32586a69e430c2c78fc0eb01413c7604d81de9e37150434d4f19841615c278bc5890b413c5609783a69e270a041d24f118d661a820a5c101037105160a5801902893c3e30186a8877f19841df83a69e1b0fa42194f0b8672103a784c55b09393c1e29885029e0b111c2464f038d5e1a82780c07700f63bfe13682fa9dfb17c4324447980fa01dc256447188e2007423c4efb809e12cc77cc44308e53bde1bf839a9deb198c2d843d387de0f4a779c28f07553bc604d84be9ddf06c40ee4eed88d2141a775c6b706ea1902774c5230d153b9e3388eb49dcb0a241d64ee38a4e1a2a770c6b50d413b7e1bf83f507653b762a88d109db711a42d84ed98a4215f276bc5df0d113b5630185ec9da71ae411b84329da3148c7644ecf889e1402766c37d07393b2e2c9802a9d9319c43454ec78d6e0dd421b4ec586721032708c6691c213b0e27c864d0d153b0610b85749d7f04ec2834dcf8b26373a75ec1b10a91376e1af8dda9d7719643504d938416364a75cc52f0af93ade29e80f1047d3ad6290868a9d6704c42814eb1869a0be2757c11f03953ab614483a49d570f0421b4ea98cd21a82753c66b0d413a9612a82e49d4701f403b8e9c9d4301f403d8e969d3f0d9c2184e9d89c612aa74dc07900ee3a6610981c89d2f162c2f74e95827a140a6c0c33907b63602749c05d0e7e359c6998d6b00160a72748c07d099e1d0a747c0e9019d3a3636d87389d1710fc744c4851bc337840374e87806a0374037472b863e1054200c6ed0e561002742cde100d93a0e5e285bd17793a06021809e82fb04140be4e7f8ac2151a73ec1ff020a06e273dc0c1017e189273cc62d0b6e186273bc109071606e273ac17b02bd37be33282591bdd39ce0f883af02a139c62ac85469cdf057c286819e9cdb036401d84a7011135be177824f1add39ae04d81da9cd316fc2e286649ccf10ac69181d500960c2c1848e510cd6398a224c4490cc9350e03d83251a8534d669a829c9ccb38742394e63885a1a8272cc1d51cb13986126806b1a6a0a6a72fc4c70e853976103815e9cb705fc11f47038de21c0a71ac32304a201ec02e86ed0e3e38d272cc177047d395e1b3870c9bfb018c6fe4e5581a600bc03641a3879a07b40d14e53880a033a665c209199539460a1814b02060e92727c56d09cd393621d847c9c97387423b4e49853a004c2424e47863a16e4317861899970d046654e458b4e1992721c4a7010d39062dd8bc29c7f15b410e430d861a1a8271ec02908e90f461c383d09c77001c23e4cdd863a16e43178cdd053938e63a187029c6f1b840424e3585b20f2c2034e339c2a36aa718c6d100dd32ce26f8cb29c5f011c6fa4e2d8b7635946a94e2b81fe057a714c1eb01fa054a713c3411bd935be18d8d6f05ad38963a484e69c4733540a94e218796104c2034e1f8d9a1bc43b54e1d888a199270dc04d061a12d40504e1983de1d0a6a7c06d1a6e353a70bc341081d385636686f102a537fe3578cc084e309c4385871c9bdf0a546e7c591005537363898cd502b1372e0b48d4e9acb35942424dbd81fa05626dac1ef1a7d01c602c80709abf01dc6f74d2f80ba34ba6abc05d1aad35460228df49a7301f46e546bd80be1af2667c1e51aa13336667851a8ee7131c69c4771863e357a3b7c3291b9d1db63338ccc8ed707946de447f898a11fa3b4c0771b9901be02c806e80db016403641a380f2068a14dc05d0535022603b808885af01ec16b41a580f206920d3c079034d120602f8480810b01dc042447d80be11f2242c05f0909120e02f8482853f017414f42a380ba0a8a150c05d0541056602d815882a7016c0a9415580b605520abc05b02ad054602d8150892b01f424a408780ee021a045c07701150b6603d82d88ecf05fc6ff46c18ede1b023aac76f0ea91c2e3b7870a8e871dc46da472d8ee21d0a276c72d09d91d96396876c8ec71cb43b347618e5a1d8a3acc72d0eb11d3e396874e8e6b1cb439a475f8ec21daa3abc7610ec91d463b4875e8e631da43ab47078ed21c1a35fc7730d7d1c263b987308d931dcc38444ed8ea213b200ac6c900291b1636280148d831b0400a46bf8d7e0052696c05d1a59353e07e805b1a9d097e33f825e8d37199c34d4cc58cce3312663c667198d16b633485ac875319b41d443ab8cda0eaa653c065194d0aae03282aa8a0719ac281448d80ce12320afc06302bd16ae33485aa8b6719a42d945af8cd216ba2d8c6690b61141633585048a0319ac28045078cd6141a1d3c66d074d0eb633683ac874b19b41d246958cce1a5234cc6670d31)) (q (ReplayFast.packedGroup 6 0x2f1417285b90042098c4198ddf09ba17425cec07700fa01e45cb8203058a0184321881589c20cec06747ad80fa01dc5dc8baf173a10d420a88150f59301e678883d093e028400d8043009a2e36172832f05892d3e3e48837107a425c24f80a7001a0004058807900fa01dc03d84d9093a00a400e844b088e15145c68b8f180e02840738b4f00de1b3439b8485172b16342f74b8d80f201dc67882e905ca02fc19c833b01420f845cc8b95171a19842de85d71065426641e9097093e1eee3dd85fd00fa01dc03d82fb095a17bc133844f0b0e16ba3dbd0970f7617c475087b6a12f17e42fa90959d42218a3dcc86d0bea1ee23d9c4550f6520de8488836902b09b440a50938cc20f7a780c10d074120f603e807b107a17c42fb8841907e3b54420483d9e0220f42f9886310be424603e807b1da93c0678090930bf64242849cea10f714246750883e8d1b177c3464fcb8cfa3f2a374c6e9000200347aa508f82d2407a846c0dd0d79422e69b806ca1130e2c1f0508785de357235ece890d793f761288fdca10b11547af5083823e2222840c0f10afd41fe3038603159941f645b85dd116141ee4ed8ab1023e245a83cc5d90bbe2b425ffcacb17fe2b127a0c02f1e81055e37a8156a0ef0934194829a9d03039c7405075808a03fc0bc8142a0e7080c0a5507181b213246af506f8cca3874836c597005541ae35b8644a0d310f4250849499e3096c6784f4181a63d040364e5983f203a472c50678082167422e5065820a35ca831c6b5205939d607f8e74a0c31a042e6505f840a103a310c2530555187e30f80cd0c4132ee18f80e50c6632ea82ec4a700760364262843b1c9a1ce46b387090e9a116c29284e6a0b70dfc32b4feb8b7a3faa82bc1e520ad416606280bb07820dea5d2c07700fa2e9282bc0e11a79415629e823ea0a70794828c0f702a5413e0f98152a09b0d3420e504b8386035404350498a0e150a823c06700ca1a042e95045803e005c0a4853d0281410e17a808896d310845b450418be23f1a3b0c6ef0ec2155a81fc24d053540f61698ca0a077019c031865f0a3d40e630383f51a3940de330851ea06b037418e90338e8634f4366800300d940c61288d2ea05f09b41d04d538646354a810c06520411c8e3648722a05b17d4350502b82d6079410f50298c9e0e7270fce1f00d5409e39e8d6719aa35ac0048152a04b163c2d650238cbe1472810c0610589407e1948714a03b1adc35045d58baa197c2e8501b801a121280cc6710d4d35661d783291ab13bc62fd8ef0a02f09347f75015831a13fc2a1501387de3442808c43f092934fe0f58d3e979b17cc24e4691a0123ffc290869102c220a45e685709d13004c0028e888d231a447ff500f8be216aa806c6cd0e6e11f2746ce8d010d402e2fc86a0a01319fc7e5500780d61b3414c8742a00b36bc1aa500380ce018c28e50018c4a17527ffc06700c619fc28e4dcd96c605ac5a44b4b82c62d225a1cb4302d205bc5e54b4397a605945f6477d9b9a0a8a3bdcb4b02c62d0a348c5390d223ec43bd46918d223f2c3bdc77d0ef63ff61fa8d089ff70d141624bcd90521dfc10b88088f3305a40b78bcc8eeb1e643ba4ff98bf20a3c77acef507493fde03380651feb163c2e94ff38da61cf47f8c47d000e01b27f7c31d1a5d1af635e829c9fdb09347f5c32b05393fa62738e319c621d327f3ccd109193f9626f848c9fc7030405f86289b7b07ac6de4fe180b607cc3764fdf889619927eec3230545190e321869f0c8d3f6e0f881589fb3125c73f4fd790f219927eac20b083122ee11e8582911b083c20c487989b6112c24e47798ef2223443c81191251223608a811f11751de644688e7022e27c23bac7750f02047c3bc47999faa1e2c08c87989fab045c08a87cc9fa7020c0e64fd18bbe102a7e7c1fb1e7d3f36338868689e7194427985a29f970f0c7d54fc983b6076402580a09f8f163c2d54ef98b5a16ac02a8ef89f8b0e3c09583aa9f8717ec04d83129f830fd420c4fbf8a7a140a7dec10d073d3eee14083ac9f7334d40374fb78cf6163432b4fb5870e3ece1fd8f789f631acc7d7c67f0d293eb6271856e9f571acc34a4fa9868a0bf2660c53519813e9e136839e9f4b08ec21b4fa38be21a827d0c3750c912f465e98bd1037e2de27cfc11907393e7608f839c9f3704347c54f998cea1a227cbc37f1f2b04541ce4f9386fe0e727c8c3c1076e05027c7c52f0a053e362c585a09f17148c7614f89878e3302745c4cb1d153e1e1c38f789f0b0aec21b4f838cda1a827c0c02f00da366c3b44f7f870e0e727bec52319491a5e33f85390d661a5a7bdc60f1a393de616983ce9eef1a747bac26104c619927b9c66504c60f927b8c07b06361bb27b7c43f0b7a12127b6c5bd0905133603e84cd0e853dae19481f51ad53da609983ac9eb3012c7ac4f6182da055a7acc0eb060202827abc20107b606e279cc0f11e7131be0788beb83fa033a17fc32f05fe09541714b699eae07ec123823f1ec207ec20483c91eb2103c062833d06660ce41f281cf03a206b41d58e0d057a0a1c13c8281051200ac5f58b690d6a191a5b4cb6918de102c5628f678bbe2b3a637c67317fe1a2262ec6730d112ffe2ee85db15912da65b48ad097d71a042ca85ce96d32da456585d915ad2da65b4860715ad2da66378beb178e) (ReplayFast.packedGroup 6 0x300a73cc477002e015454787d49cdf047c69ac213038d316e62d8e171a69390e2908ccc90e7085c4394e418676190270bc01b00320bac06481b89c1f02fc05e82eb004a06e269acea91a6935d608081489a87098c2d64d35832612fc24c8476920f241c4824cc1937a30be61789ce848b07dc1224c5d86d6192262dc193092e12640db82df0d420c043ea802b185b12fc02a8a8f86d20c5a180c65911d9064e0d0849709320b3403f84b30132024c0c983010faa2a3c4dd8d7913592a3e5478eaf12012a3e6c38a609203361c4804a6593f23a5c4fe47d585ba06d406743018f9e1e6c757884483270c04182807f0faa30b42d981a1059a123c629819314ca316c74b89291d322a3a532c6b714c6293e6c38ed514c9064e62c81a1059a123c0c98c5b0c92241c6c38e99149d316e4968e991525316619c8f570402007c06741939cfa10d40fb81930481298e6c38a6298a727c474b89f4985b0b3424781b705be00ac4258e97109240ec2d847d5860a16cc3ea4c03a07600aa4dfc9bf1af226ca3eac07f18061f52615c4f9182b19541ce41938d4210c432c8192920f361c76a8906920b361c4824c0383420b342478c031d5e361c4828e971205300e0d082cd091e0b740da80cf18063abc74b879c98073abc3d048ed80c6019c28f47d7867618923eac30100fe0684166848f0faa00940db82eb0676300c32187d7182a274474c8ed511d9274676a89d0982b23ac4e7821318291f5e3598c070ce21f5a60ac1c911d526f62f786530b160f544de4c038d4219143338c2a8fab0c04166848f180630b434e86430faa00ac7ba866f0fae302633f86ba8faf1acc60a8c088fab1f5476a87d6985f0f4c4df4c2d8d42191433382cd091e30ae60a8c07194a3f344d785df136930562918c0698070c04182833b1aea1a746014c0d8a46278a604c68b180f283c76a8a0c980718a4810802b0d023dd25efc2130ae92f0e06f8fe89783081c7374bbf83da350a038c0df00e12ef62ed8c5c9777037c7f94baf81ca3cba5d6c05d1ed52eae06d8e0e974f037c7a64ba589a639e201cc03920852e860f781a696b7134c7b64b3b8bb63d9a41ec0d91c8520de1998f388ee7038c3b9477181c21dc23e4c4c320d11eee01b904a8f6f176478b47b1867e3d1a3d6c2091c2d1da61db8ee48d2f034c3b4464787160f7a31dc5311ffd17463588cc0815b0f1434b40a78f72217c050404d906e1f2441e849f0f6e01343dd85f921290136026807900ee01f43d88b9700f62eb42e88bc10bea33c45d280a7019a0b9c1ed8bb9015a1a945e240ad80fa01dc30d84df178620cc2dd8bbc814f01343d885d1014e01dc026807b00fa1ec45d685f519e217c403c8b970f921a7c05f82e505ce09541ed8ba106ee2eba053c07d00ee2f0403b807d177e029c5de85f500f62eb43e4869f015a2e8412a82e506760cbc32340ad80ce01dc03d807d175a01e45cb869f0c762f143238ddf04021a945dc40a780ee01ec03e8bad0bea33c45d285f10f92029c00680b1015a02bc23d87ad1742095417282950676011c7418b3b1d2611fa3d6c47b174a01f403b8b5b1676018431d8e830baa20ca31dc5f10bea01e403b807d172e01ec5d6869f0c7632ac19d83db019e07dc3d64b5b814e02c4057807d00ee390435e47b18f9220dc3db883d093e2eec3d887ba967312743d9c4430a0d1ec63d987c9009a01dc03d883d093e1ec400e8b3909391ec6026807700f61f2441b8bbb107a127c3d88b3989b6135c5d58b5b16722e745d34b9f88ea14025cec2bf0c852d6e053800116b601ba3d8c07700f617c43e4849d00520a545cf882f04da1ec25adc00d0162403242fc01b003a211e17280cd09391ece3e48837177633c43db883d093e211c066833b093a111c3d9484799e220f424f82e50052127426d84d70f6701f403d85d5172a20ca23cc5bd0d7901363e488370ba21edc41e849f08f2425c3dd804d0d3e03a42c180eb0f6e425c03e807b0be21ecc62c8c57182a15ac75088528f6702fc67882e505ce09545ce404d8f6e425c41e849f0142012c02180a30376029c00080ad00f201f403b807b009a31646048b5b17be074460a816f00da1b4c383821d0ad612aa026c49f0142006c67882e5065e127c0508043009a0b1223cc7c9106e17443db883d093e1ecc060849d005200742218549212e1ee405281d30a0e1eec3e4883d093e02942f8829508f11ece3db883d093e2eec46b80a30142006c00e804d10be127406682e50f7611e641e869f00f201ec2f884790f66300c6178c2d03a2160c606856b10a6115442347b3905e09b43d94bbba12e1ede03b807b0f6d2d3e03c807b1b0d217e02585068f7302fc06082e5005212722e8c8370f9201dc03d85d10f6f21b43dc85f11dfe217a2e8c7c9106e01dc03d9099169e17445dd826705f61eda5ddc07d00f601dc5d685f1107a425c24f8c2b177603ac62d88d718a616744174bbb80f601f434f86470bfe17b22e8cb4f0f9220dc84c909719e2174405f82e505ce09541bb8b9d8be21a7c03c807d00ee2e745cb8ba107b62ebe3d680ed05892e7607382c48ba31f2441b909719e22d3c84c85f1001602bc03e8077180e2e942e88baf173a095414a82e51786011c02a833b16762eec5e28e870b7234d22e8c07900ee01f45cb820319e22e9431d832f1786))) (q (q (ReplayFast.packedGroup 6 0x17bc74b85ff0b0e16348308a02a16b111c26b849ca167282474b8a0ca163136c31450ab850a0c4281bd037215542be1fa86aaa06f0804102903707c942ae1ef83e30cc207fc28f50a99bb6428413e831080af015c2a481b51d7e42a406290ab215b103c1ef50ab80ce018c81b50a980ae125c2a481b5036e126484050a19bb600ac04c8312a103376c1888313013209dc0154ebf8d6e385e1b786489c1f01e403b8eae9c0314042818443180f04a40154a5b835a0772503c5df13c126f610885748f6700ac0a087b293772aec482c529115d2406065840e90d7140428184431c01212e299814085b7177c56a41938cd60b342478499092e15240d090a1120e064c04d81af03561a840d9884b04c6095416d8f7510d60c5c067890501e23c7477884ff21021aec33e8edb13761fae50389de836711ac75f41938a92428424c8e17032611a42838101109626f413185b08327064c2a490a103660684166848f14b6361c48041938366152485084990fd6385c166848f0326212c08085030a423b246034193859a098c12a8edb0326277a3f5c5491c2e126433f85490cd63dd442581011e0d06ce2a490a1092e383c48387eb004a06cc1758ddf1cdd1fae2a490a11c2e068424c82cd091e212c13182551db61fac52d8e9721511fae24787eaa153361c52b49bb94b6361c4dd4a5b9b0e296a850c49709320b3424787d50c7642842348501214f1484852c83b214732943f350a1906a3a5c416509f821a34d23eac1b705be1f54015809308d612fa84ec2010819426e013801d028d4266118857ea12f0dfc1cf50958cce1ac4350506b8d6a15f2834c6711e061a2a825cffd149141161b58316a08719e41fa86a89fff08dc35c8582844308840674ff3845a051a7f4c6810a2d3f4634085d69eef19fc28b4f6d823e3622660c44b198139061978e409ecb098c12a85ac9e2314dc28b4f038a462afa754c6731ec939e62918ac0985b30b44a14d4387d21aa2689cee9126530b608f8c2c9983110c2d549b3994a26ca62cc4db0c4930be74b85ef127a192c7744c2d9f262922601c1a11a692cbe7be88dc9657163c5384b2184260732584c5890bb2167a547c3671cf129d664f82c294e319f42e64a6f93860fd44d34a6d8c06183c5674a6982be147a531c36b0c89298601583930cc9293e1b58642940f3a5c4ed49d18f4228ea4e0c0e51b9126fe3338f0286d31ad42c1405786d2015a4dec2550522212a4ddce970bda29c43008a6c92033a5c76a8a7086d3152475e8497093206bc0d5809b12020c5c48383691bbd241e01080c505d5240612a8900920b0bac067825512070db418b49018506212a476c6671e2122ee064824690d7008412a8ddb062d015e02b854890d3180c80c41939d2e064a430c367062d215683f8ad290970bac062802a9093344c27b4845994a23e23d0c11f1f250c0608f84f8832717b43018a0680af0b3424781a10326015c35c86b50d620c044228849149e1e844834849859a2124142884b062e0cbc6a182ea909712cc2d94849980621247e88a6e9093361c53a4845891e0b3461789d11daa0b3442a430185be06dc24b80570d6a12642478301059a20d476a88388f43047c2f783d58ca60e72180c7d50056024c61640578602015c70b8d75091e0b340d084971096383c62c87d70d4219a43d08e9712060f5408f8a4e8f4324141ea811f14c50f565968b270d4a2cba02bc301092e1264166848f0d42015c3eb87a105be06dc1ea47a18cd2005c4248d751089015e43086a105be06dc1808497093215f42c180570176024c7bb802a80af19a40da83db059a123c3ea823f00ae01840328067208a21240b087a1023e2cb45938b2516522c8459581f50652134406f86e890c31a8432c8497117623b43ea484580ca196c32c80670bae19a443087a110d621a408f8607165d0c060d082cd091e0c044228ea9198121561e989c090a3181c68e484b9c1e160c0fb81b9004a007c1758ddf1c81211624782cd196a0c0433481a10fd726f44df479b86de41aa180c497093206dc16f86a106020f563ea802b0126160c25f80f11ed9064e0d082cd091e064c425879b07aa29a44808d870bde215453043d5891e0b344dd89fd0bde194c1ea479b8932214454787cf0f36211408f8f930fd52a3e16f81b70056299623684be90a30b7c0db849709320b342478a6510a21f540158f7716122bd449a811f151d3dde1b884bf1edb015418b4a8f951e316e13383a096133a5c76a8b0894cb0b342478a6495e33a5c2f78af1126221563298f9c90a3215474b885094d3361c534484b8326212c62d4f6b8b0e17ba7b3c11f07413d361f784189d073a0c27c4a6f9b0e29ba7a3c6730d153ce614285b29e5f247c2ef891c9c8b148c5654e438a462b52430ce971daa2182425c84b1c2e12fc24c8e431c8a197c772c2850b593a0e32885ee9cf30a1418b4e458d3a3ddc17580c5065e00ac18b81091c89240e6c389029cdf0cec3214e439c2e11da601cd8714ed212e25f8497093206dc16f8c03109639e2601cc030cde0b7c0db84bf03421264741846d0056390c3e387951cde2022721c0631c861acc7724f17823e13f2772c68b10753a0e25f8497093239e23d0c79d1d2e1e82425c46d104600aa424c84b1d2e2122601c69d07ba199416f81b7097e125c24c8e7908da) (ReplayFast.packedGroup 6 0x19664a68523194a251208ecd31022317fc31f40a7814e015c85a848f022234c42ff811d08aa12b4041895504e31abc31f411d93da4314357867d0baa1a541598640822326fc504408181023a5a053c0a7216a015c1e5848f108e09c435b86a10a9219740d083df07d2044432d865901020472167c5ff1dd504768628d310bfe1732088c07b13ce253c3e88671059e0b4404186ab0392072c25684ab0d5207a4071811d0222114426486e684e3123c85a8847079624cc3e5808188aa34c419384ad210a020c040824f04e23cd23e5c933091e42d4423807b129627141678d310bfe184431f87cb0c561ad42a489e50342148c10985710aea155474c80d91b9124ce4e589e7129e020c8618e99039227e4105836891f7068474c484792663a5c2f689e7129e27e42ff80830d6a439417c40a780ae211c4d580a711f628bc75e892c945f0b342478ebd1d2e24a247dc0a700ae211c4d582cd15e228bc67882cd216a123c47d4af1891e015c16688471356029c6294a2f931a2b745868afa91f73a5c5ca85ed15f217fc2ea47eb91b224ec1368ef711f5029e57886b71d7a029c02b8847135633c416690b50fd623ac46c893b04da0bdc4c2c3450c911fae166848f0fd5217e76889308fd71a8432c865b0a9206c474b8b950bda363449c40a795e2015c42389ab10be06ec0a480a688032614517826d212d029e35b8cf1059a42d424787eb023e029c67890b508260f2c3508b29164a2cb4591854900be134403b81a107b6071c5938f9303d2035419484008fd741842f685ef1d2e17fc2c38fd10fd52bc602b884713560b342479093160e2bc45828ebd12852c1674b8ebd12792bc658380572126211c4d582cd216a123c6c98ebd15e224ec5828bbd216e24fa578c48f059a424c6178af11d91364e2478d931d7a23aa6c9ce971d7a239a583c0572126211c4d582cd091e2c1c6c98a9f1d2e2a6a6c9c057160e424c42389ab059a42d42478ebb1b263f4a849c6af1d0612740148e419c820b927e9c9a115de2c3458b4e838d5e30b26c9d093023e0b3424789bf1d2e2c2c7e986b51b263a0a849c48f059a3a5c08f82131fa6424c5ca8e830a421a4c0e680831331424e74b8f9314593f4e4ce8fd315d53aee85990611d2e17b42f787eb0bfe161c5384b0d84da0bee04182fa960f123c02b90b5059a211c4d5893303763aec08f8ec315e3148416690b5091e2bc428b86590d021a8435a8b07177a2c32578caf10d6a1a8432c85169d77123c85a82cd126633c48308e970bda17bc4fc87eb0bfe161c35a8ebb0bad211e0128027108d24ce867893320c3254c50289eb08aa3afe04184ac9357217c660849d1eca3342499d0cf20c124be4a989eb0106072202bc9bf00ad0d7e1af8ebf081d13e61bf90ca80af24cc02b8ebd09f20d7c85a8ebf125e4374580492f80ae3af449984f91d7e0d7c85a89ab21ba24ba4d5c0571d7a24cc27c8ebf06be42d424789ab21ce2a54868909315ed439e75e835f216a437633890dd0d1543961a28640a1a3084c546841d06fa0d14868839a93e7084c7e049ab938e26ac4f78ee10cb2196c33489f11a6217fc30785cd13e526ae1098fc11355438e13390e1868a0c4286fcf93147d437629090369267015c75e84f91d7e0d7c49990939dc2152432e81b5215924ce27c8ebf126540de81b8517081e424a499d0db12650d7e05f80cd06be1274189801d013d436e1b590aaa1b3183c4e650d58c1e410a546c21307ca0f7c0d083e91d32106c03f8345062524ce27c8057216a3af42478a8d12662c1c49a8ae313fa412e22a90ba95cb195427d493392662c2c86a8ae49267412c4988ec90a422ef47f48932a097412c08f83a1073a099c1be831507ca01fc0d08eaea09727e486a89e4951b015c75e848f151a3b4458b8a0d15de250c54f811f08aa12a427e856720952a3627c80571d7a123c7688a8d127a43544934a8da1b22a6c86a8a8ca1b3084c86c811f1a6a07340d0807f07c60c4c1f490d6a1b328244f690d588aa12b486a8f5ea1af0d1420d50d584ce01fc18a50d386d643461338310a18b279c4f490698c1e34c2772c6930a4230aa62ec49d185b136c31f44f980ae0b7c27c8c5d185a0b3485f90c1156a123c5ca8ab298bb1abc62e4c2d89f23af477290c520d230b2867c11f1f1541a627c8ee520d143367688934a197099c1cd50698cd23b8483450c9823e2a2c57190c7a18634d2862ca0d0ce219a47708ee913f9430e0d08548a183163c2d685ab0522110c668849c9dcb13e4166848f0bde161c77250bf836e152285cc6b70c9142de2908fe8940701fc18b47eb940a2e5450144f9859a015c85a848f09f21fac74b8ab48fd72bec5ca8af90bde17b434085870c9617fc28b8a710a421a2c57e44f98fd60b3402b90b51d7a123c27c8e97216e148428b86590cfe1a8435a90b908aa42ec4a190bd8a4624d285dc11f182b305427d50b995de148c57150b79d2e2c1433f85170a7221ec554845509f92c1674b8b0508aa13f408f8ec912852c1657790b9124913e63f582cd00ae42d475e848f09f2148428b86590cfe1a0435086b5160a2c5c2918b06960b42dc5ca811f162a3e2c58244f989f219fc28b85390ef23a0c56344f989f22c5c85c893a89f317bc328907b09f142e608f8ec2a16f30bc49847eb891e0b343f550618bda)) (q (ReplayFast.packedGroup 6 0x2452439c48f12861f2c4a0902504ce21ca472c27111c9212635a857d10920da2472cebd11bd217e3318ce684e309c41b486b50afa0444334901d0376212642285490a6e06d411f484581e219221f3c2670b5909c60888669203a0f9c13889bf15111db629c876c84e309c408f83e7108a26fc86f4845823e431a2f6c5390d2509c605383e7217e04443348499091e09c450089fd0f9e1f2c4fd90250cfa17b47e3427184e2148460686930cfe14d6782851684e342fc13889bf141909c60dd84970932123c3e588450d5e14d413848458cd21f6c505858f204a1a042d585ed84b211b401545358c9217fc19a85e90c5219448128d6d10910f9e0888669203a14d408f83e71f1629fa1f3c057091e14d408f90cf1d863c0c4bb8ecd07cd14d676889d8822304442f688451d7a123c29a891b0d6a047229ac6b50afa14d449e48458bda0444053884510be3af4472849711ee199c80e890a91ef123c3d389110fa71adc69885490bfe1f4a472cebd121e262c49e48458222211442fcebd123521162f6811100ae211475e848f10be233413688dd9dee23c2469c11910e921ce77b88fc90bf23bc47286af1a6217fc30788e90cfa190434a8345078e21cc20e48459d7a239c498879f11f20dfc33c83f51f82410c1d9839d082e085c309861101ee415a2f6c1110bda211435a8ee70af9211675e90cc8bdb17b40888057091e217c35a857d0a423af408e884490bf217c75e8ec90a46234c57588f690bf3af442f45ed822217b435a857d0a423af465288dc8bdb3af459788e4883703ac32140918122076c7f981dc8223029c02b8111083617b4499495b84da3d9a499c11f126640bc4df89a0926726fc58b45ed823e3b0c290906b219e274220dc057014e0444247841b0bda34c42ff863f023e1abc499826d073e0dfc51445ed823e123c7c98a450f963b9452043e7823e0e841ce86530bde0b3417982ef1d5e105c0d083e907cd106e02b80a70222047c2f6841b1f2640bc4ab441b823e106c76c8ec28bdb047c35a841b1f2640bc867895c8837047c76185231f2628e2088c9df091e106c088895b0bd9262e333901c92b7125c2478d310bfe270c3e385490fa706d41b286448bdb123c08884970fa626bc4e58679203a19742a481b506ca19042ff85ed1e4e1aa2088c11d022124ae3078a0a822326bc088904288371ad435b86af083626944e48f7d13a519661bb8de88837123c4958e971a6215240d08659136e255450083f50835196632c895b07ea26b24adc52304261a942b846598cb2276420dc2131d320bc420d492b94123b444fc490d946e2bac4c7467b8cf635fa47dcf9312bd238e6608c5c814f3af405388fb11c624b485a848f0f9624ac48689291982127426d89a8921b123c49687cb125642d469885ff0baa0a5c775890d14e223d247dc0a7156a029c85a8057091e256c660849d09b626a44c587cb15b6020c7758c2d15221ad42a488fb15e5262e3e5898a92b7029c02b848f216a256a167c2cf1a61256e4eb895b11c328ac04188e1156128ae56c826d07360dfc515495b8f9626244c58d310bfe17544ad8eeb12d9256e14b895b14e30dfc67648f3810623861368d3105fa17fc279c3450c85029e75e90b500ae029c47084f3124a23642d2893b1982127426d89a904e224fc4a1867309b609c44a18c2d0d6a42f434545a584da11542d289430b4619442c484f7127e148434945a58b4a176c2d1893f0ca242dc27b44f39d7a029c85a848f09e6330424e84db135209c447989998f962502479c48f185a1ad433887cb1a2513ce02b8ebd014e238485a848f15c223842478aed14e213cc27d893d0f963f2c49c44f392422664479858b04da13cc1bf8df894e342d42478a7109f6243c49e87cb1d0624e424e867d0896173447c8af18bfe410a538d0b5091e249c4908e831a621f2c24e85ff1246112c5384aed891e235446d86af02392b8675e8ae715c12bae1368ef695cf2b9427d87cb1d9242dc49c4ae5924209b48178ec909ea3d7a570cebd11aa3b24291811d0d6a234a470d0b5091e232c47588e11307330424e84db13521f2c47448e1891e23ac47088e709f7115474b84ad05e64212053c057014e13ec4c18cc1093a136c1388ae115de211c4d04ae189b63bac5708c2d0d6a152486481a101063aba570cc2d219e1ad44ca498380ae029c27d848f1305290e2008ae89307047c3e8898301063e4c25684551485260e8178ae88fa3047c7c9896089f7123c4a990611982127426d82710fa22832053d0b500ae029c27d8cc1093a136c13889a9091e260c4d58847145f1f2c4cf49ab8f962bb24c1c4db1352260c423848f0f9630b435a90cf15c126a681285d5055a190a4c1c48f0f9630b435a811f219e0e844c98267204913ee053805709f6260c08f88471333123c3e5902f15d63b945734983823e24cc247811d133a1f2c772899892671ad435b86af0a92265c601897089f713ec32d88478106430c757465b823e0e841368aa489f7047c32d839d0caa13ec22a89788cb7260c20583a1073a167457240a780ae029c660849d0cb619a480e8c2d1d061ad44f6895513a61524500808311f5196e32d87d18cd2123c35086b50fa2020c256844f0b5616cc43c82671f52190a3e8c9e50a4632944d4465b8cd2196a3e5c58d0c1e17a232dc6a10d6a) (ReplayFast.packedGroup 6 0x3d7c1b883a084e314f4422823e8433064c02b82190f3a09c402b8ebd0a92123c3ca89171d923a5c5de8521059a1404227846b1ebe21ac13386cb07220a9c2cb826484e309c45408ee70a02113c7af826d12d509c62a481a1091e09c476485210a02140c227810d1ebe34d40e3826d041615fc4bb42718a92068413886b506d215f410585210a7a07240e3841d1946045417a888284e315240d08271039634d41d0839d1322194c17985ee8f6719bc345479d80ae3b9c3c5c5010a0619ee221861380a611d2138c10d1dce140a10ccebd11be064c02b8ebd0a9206d485f8219138617cc2a481b51d7a123c13886131a6217fc4ec86b50c8a0da475b857c8c2727e435a8eb884e315240d0848f042634d408685030a4232944d782711a6108660d0848f004613cc2a982131d3234d410c810d1a62140c29082708aa7271425689468047154c24e8029004600743d9853d10d5154e35a80c106d241542be44f3929a2794256c083095a072c1b8c44f06bf0434283421993ce020c4a7419386e2086424b84990bea015c3358ee10a9206d485f8ebd091e064c1af84f31536207430944f3891e13cc33d893d0f4e184a279c48f10b6184c585435f8bea1f6c4e98a0106be23ba1b8c219092e12642fa80570a9206d40d090bf1d7a064c2a984f30f16123c69885ff0c1e190c1b88ddb1baa019c2ea88168f1717d4409908089e717d4335849709323b842a481b5217e3af4247878b0cf61e7469885ff09e60fd4478479d8bea1e74840478b8bea3b242908501096620a46ed83128cf717d48684553892e12642fa85530f8642022a9c497093217d42a9878b2101154e2fa866b092e3b8424785530f9e27e4309cddb0c2634c22a9c48f0426239c698892504e10d7e8508391151908662fa80570cd63b842a481a11d7a123c33d835f04322a6c2c585ef059a434c7af844f1432141c1bf8fbc8433123c4ac894b11fa24f43d48ffd0aaa0dfc1fa867919da162c74b85530cae0e741d98419064603ec0b182191a7925665858a3f1d2e3bdc1fa82cd04ce438420b494b842634d408681150a0614842b889391a621a9420c49398a66231a493c7cb161d0d7e33d80571d7a249c33889390a9206d424785f5216a34c474b85ff0c1e0b341af83df0cc2198c2e68a829273285c1bf89290d1524ce26d8642925b038480b49278bea015c3358ee10a9206d40d08ebd091e249c74b8ec9059a14841af850307be24ae0868ecc924f23e449388e9147123e647488f8925314841ce810d0a05249e338868b124b148484f850291d33e4c652810d11cb1484281467ba16a17d402b866b1dc23af4247867b2166274c5048a0111de0b346988a8d0bfe029c495467b80ae3af42a481b50cf6272c85a85f5091e34c474b85ff21b20b341af80a707bd19ee338866b0bea3b8485a81b5091e23a44fc89ad07ea19ec6988e9713f617fc16688e506be211a474c1b511ce42d42fa848f1a623a5c2ff860f059a0d7c1ef86610cc6173447489f31361239e47389f3135d248e02a80510a0d24864ae898c921f17c466048fb868a361247ac6b71f4123961d882970ba91e6e2fa879a89e713cc20b48e19ffa28da46ac5f3137d234611781de919f19842e648cb89f627b243dc05508ed21de3078df29093103c1bc484786fa0f7a3e8c1191d851de616683148cb71ad476c465585ca0f7a2d2c0e9013909be47290b0814f198433185cc8103279c3e589a913d1015e04080570be617c42fa869f1d7a09bc0538add125a26340418afb04da0bf41a28549034207240e5820b10f60da457a8e991d562a4a053c26f00ae3af404085a50be224a42fa88d104da029a309c5ff0c851696137808100ae17cc2f885a5091e23822d2c5f512e909be04089d682230dfc518408180ae17cc85a85f10bea123c75e8081022224ec47588d90b4a2492088c5f30be217d40889061023e40bc3e8411195d22814423899a8103123c088826f09f6015c2f885f31d7a184c04081110d3e123c3e589390caa24f433e869511f20dfc1ce83c70ef1195624790b515cd184e1378081108e04422f6c7570e7d09be088808100ae3af413785f10be6248413683a11242123c08c88770c262b942f689268c2741a4491426f8102044402b85f30be2196a08ec655073d04460408111023a21241e5848f08aa34c474b8613210a12b4254826f1e6a036471b4849822204748258080859f115460a411d80ae17d42f98ebd0102233c08f8f9312b1044602b85f51d7a02042f888d5023e23ea040c0570be2123c04089db09f617cc4ea40819d7a015c2fa848f079617c42f988cb129e02044a540578222015c75e8912814f3bdc47a405780ae19a480e811114fa015c088811d156a029c85f882309321f4c13382ce8fa716cc2d6846d1d950b3e247839b0ca60df42f785e9059a17fc1ef864307d2343a08ec11113ad015e0888057137e1ad42be8521091e2124764811d15f9015e02b8111121e1f4c2478933059d25761368ef7146924ce558826d07360dfc50e493186ea10c2167c989131a0b3c4b647d3891e029c088890f092e1f344fa89f10fa6271a487caaf04263f0450e48499d922c02138c5ff0ae21a9486b86428223044475e8669203a212413848e59b3a1922138c9bf04e121ce6d1864884e323940888ebd04e221cc76488f78a46)))) (q (q (q (ReplayFast.packedGroup 6 0x257606282e492b310cc15c843492a724e41f0895183f607624a7c93f07c1253649f802b129706b4422493f87220e4c015493b845a077c0738198927307640ee80e9048d24d61ef8cf50cc924ae0d8854d1d7a136449385070a02142c479892b108924be58f8fad15dd249e234892588861272479c6690722164c33248ef8b1a183c7948d1c91d714a468188b291c717c44df48d98b22301c28348b98b26163c7f3485f8b56217c2d948a5821a316a447c0c9110b08241bc484b8ba6136c19f86248fd7194c1cd47d58c0617a432586a88f9f14e4662478b86fe0e7420e86e1821a082c0ec408181022652255c4e3010612aa279c58f0b5d12b61178a3b03260762254c02b072241ba200c5310a010f1656985df158d0e7e29086ca864f11a4193427188d2071e2fb85aa810309b477b8a3a8047015c33580810046207480e85f10a5e1e2a011c05701021ad42a481b5217e3af401185f304e1020602b854903423af4040866b091e12a435787d5205a0e7c47685f1078a071c44788eb13fa084449741c78fd613cc20084ad0dc2221410881c688032ba445c8115080113ce571899509e623021e2c53f078a331a1cfc0570cd612a4357902d0faa15240d08ebd0102123c3e7839f139e23ac4fe8213125d0e7e2a481a110960e7c3f547d591aa12a2370c10d022a140c29f8884873f1b8454c87d512de09b41cf47d5821a0454281853f11490e7e0e3839f0422194c45285a30a7e3b3a370cd350aa7043478344a980ae15240d08ebd010219ac24786e10aa640742fa84a911d627ac256895289531524335901d0bea068475e848f109612a45778943095a2682254c66b203a17c42fa8ebd095224ec46c867104da1a2c2908f010a0512a62a4866b203a17c42fa81a1091e3b2429085030a0204342278a43038e15b4254455380ae15240d08ebd0102154c50689cf11d627f449289b28f9f17c447145538102015c370855315aa42d485f8ec90a42140c2808053088612740668cd105be40da2a9c05701023af42a481a10dc2123c425855315de250c54f87cf1341154e247805701023af42a481a10dc242fc2a9884b216a3b242908503021a23bc7f487d491df34d40e58a8b010625ba425cae3126a12b44ca45538aa62b523eac93f177a24ea370c08100ae207475e8549106a125c24c90bf0dc22afc425846b096600ac1c887d513be20d42a481a10cd623bc2908503021a23cc47cc68120dd23ce47989431a6a2a7a479cac7177a2b32477cec9162e26845758a488fab17cc0da8ddb0faa0c4a425c0571d7a42fc2f985070a0212fc025884a8dc320d42f984690dc2410428384bf0096027405f80eb11cf18a432148c78b2616aa279c08309e5020602b8081118e14c434948c780ae020478288c6919f09b47af48c78a623dda1b8c26d06e1220e075809c90d737d4165485b919e21161f28ce507c1207633588178be64072179c1310a0d04467648d031375020602b866b091e3af42a481a1010240742fa85f305e6044447789ed095a2552088c2f300ae0204335901d0be217d475e811111b624f4136858b06e20dfc47e411185e6015c04081110cd640742fa89808223015c04082f30cd640742f98817091e09b4479858b02220dc61cf83710b45205e335901d0be22b2a279c11503950bce75e82f311be0bcc04080570cd640742fa8949091e015c2a481a10cd640742f984ad13a90bce04080570cd640742fa8ebd05e62334335901d1d7a17c447c858b0ce209b42d1844f064f3ad428042f38102015c335901d0be617c42fa85490342123c47482f3143623cc4ab42f392be12b45164193821a3e4a040c0570a9206d40d090bf1d7a064c04084f30046123c40e832713320c9c247892705e6205a40ed0b50be2123c660849d09b626a44d58927145e205c3e7899889e7015c2a48497093202040c990bf09e620ec37044f388d2410475e848f103a13cc4cc481d88d2410440bc7cb153913ce2f884690a0e13cc08685490342123c69a9041124d204e2c9827b0b5902060c98057010211a477385008dc317c40da87d521511b2e814868a89e70da469184be8103064c0408057217e17c42798ebd216a17c424789828103015c85f81930102154e2f884f39982127476485210a02140c237810d19a20e842c983e68103015c75e90bf0a9206d401181930342020427943278be20c9a279c5f1091e154c3e583271399020685a85f10b36123c3658cc109e6127474c84db010226a404187cb12a11b2e2f8848f05e61f2c4fd8327a04a09f486042f38be234d40868507167211bc2218cd10433164c13e85ac8327015c75e8193217e15240da821905e6204c40e891f1512123c75e8549036a205c24f81a107960c9c4cb826d0d950c9e6988e97064e3a6469a810d0236140c2838521089e2f7c7af80d904da3cd43708088903b3af410c891f04322a2402b8ebd217e15240da802303260864179848f158615240d0894a9027015c75e8193217e15240da821905e6068449e88130d6a0da42be820b0a7a231c08a81c690272a6c75e893d0a9206845858d35021a045449c850285e70684247895510260bcc40bc5f30d6a09c61b482710af90bce4778a0913a628048598213038e072408682f30a0e113c7af481391de274c0d0802313da28043e7c0831d311e7634086648d97) (ReplayFast.packedGroup 6 0x1caa3dcc8e50d15175e13c828700550b860d883e519ce211467882e1146d024604b80570bae024432e866307221ee442dca450cf22c5c0d88ebd0a9a154443b896d0d4e2c5458c85ff102e42d442d47b981220e2c34840918bae025c02b8b1711de2c544a5886503620f841f28845003600a475e8681111e15842a689f31e7e127433680908baf025c51887b9117e1974330866312ca025c4d081b11d7a15342a8848f0f96267c538837907c60cec678896d0bae268c40b90b4917f06c41f28ce7108a33c4170c1b107ca098c01483e1080a3af42b0854d05c233cc24e47b9946222fc48687b90cba0df44e48097136e025c50681b11d7a15342a8848f141e232a448c3c11d8d1ee6518890d03620f94678884519ce2a44448822f0f712a460d883e504c60f842028cf305c2125c2a64a0f902e25b45074a31921a28dc348c1b10cc20e4c75e854d0ac2158c42480c5017e28c44f8849d216a00744d580a103b60624348490d921a025c5614a8d8be612fa51bc1b10e56223c75e490d921a28da51ec5950f3924361c5890c946f025c1c581b121120f9439583e9059a223c2a5848f1d2e28f245fc097131e22fc51b4a8b836219e435585510a9129c61f48d08917f0e2c45f890d8362339c67048bf812e2bdc45f890d13ed22fe1c581b121120fa445f4a658762105c14b8ffa94871a2c32585a094833e3431b82ef13d928f654f8419042e27944644a3793ee09b477b8a36940b17fc50248bf952a106410b89e5117d28ee7af84f5074128e62718ec0946b154c1ce494b804a252a519caeb146527c60d8849913e224fa518c2470959025e8048096945f15443554a2d87262112515c67f0a6233e250bc13d074d282e10b8fc09413149408c8c2a940b0b344f64a018a7219fc1e3869893f7113c2d149f983b224e406481fb06f1025e33381b1012e19fc75e85630ac215344f990b5093a0e2c1c9801d088621244d58401017e051c050853903b61a460bb851c812f06c4333867f1d7a158c2a8854d0d2212644f9893f012e21244f88f4503b527ce7b9884493e304b404b81dc93db162c2f549cd80ce37b24e4c26d0735265608c8f92929b113c8074891803600944e444ad83b2076c025814680af06c44a68057095a253402b81b111223af444789950e5619841c9854d216a136424e801d1356051c29c851d02f61a624cac8911d7a015c0d889950cd219fc05685610cca15341c989cc929b25341c581b119ce42241f2833919a627b475e888f081d25360d8838b108a00844a649ed836210843dccfc90f7215324f5c527194927a62928ec093cf0fa4166864693cb0eec78a49d58716346a4e9c44f13370a242d7494d871617dc4cd81ad13a225342d585ad08ca32c24e8c13905260eaa4e7c3bd0d29273624e801d1393051c4d549c789c62a1a4c8c4e3156d25be4d5892f809e0772460c3c70d29217e30190428f17409434a80550b1e11cc22082af0ba51cae1f28f0b07c11ab61a68636895b3af42a886910bee217c236899080af015c4e684ad138e283c5068ebd0aa225ba2b9cf21086d15c634f8436895b015c44889cd1d7a15442568571036226541e5878b118224bc4b68a310fe225943fa84e30c0615cc35686a70c72079c325834f0e5612442f4492f9496342443b867907d22c7435383e307c217fc67886610bae230e85a854c9183390c497478b96022c0c4b68a368ae32c44589896d147d12b675e855100ae273425681b111221b84291857104163e6c0ec46e18f161b844348ab68dc32bfc51a84e306fe1b842b9478b95ba21a456f44ad8362015c4e6878b1392230c75e855110d219c43458527095a2302461ca3d06fe32941ce8527021a3644461478b938e273c3c546e18dc20e724e7c057139a3af454481b1111e15444e889cf09c615cc1058fc9017e21224e7ca3107ea273a4e8cffd1495273e57786030d591e2e4e38057139a06c44cb8a9716260d343c58a3e939b06c475e854d121e272e26c849c938f015c4e689c71d923c0c73c89cb1d79271e0d889951122271a4e6c1b1132a22444e38ab51d7a2adc4e5c55110d127264488aae938f17c477c854c938b0a9c2e949b58be240924d8c5f10b6526be10b841c935b32944d343e78be20f9a4d5c1d903ba03a405049a98c0618d24d2c01b005211ca326c68b0c9a13da4cdc99519ce16b24ccc28b0b6525362c98591129926464ca85f70b5616b42328ce91299249e4c888b68847148c29388ac80af015c0d88999132a38442fb85ab0b5a11946738927127e108c21384bc933317dc04b8a649323149456140579c2217dc35d805708ca11b40d88927132a16b4673866108da11944c849958cc6164c422492787c20f8c1c88926932319a4332893f01860314207498d93b230344eb44bd80c2019416440578bee217c2fb889100ae151425b4057835a17dc3348057097a025c2d585b30cc6197c81d8dee92bb24fc1ef42e18042099417080ce924f25744a6489191223af40d8854d09b2249a4afc529111124ae2c686010bd51a1e33a8686912324ac75e81b10a02141c2a8854d0a4204c409e84d90802142428588f3108a198c80789d912be22444c189e3131317744ee49838ba61734154862491232244507495f92be278c43489de92df26dc4b6c6030cf21a9a4afcfcd141d22464488caf1369)) (q (ReplayFast.packedGroup 6 0x13fc7f38b27121d224e67480a1112627d447c49ab814226ac0ef81f7048d33061b1837706ea0d0c2f885b30b5a11bc2c982ab18c2320e1e48df5058d3186681834298a72e9c05048c78d6a1922449c1d7165e224a1a1c5f1068626642d985ab0b22099c4638ce918a52f3e2e38664968708dc0ef49fd8aa21602449c1d7168606847648892912b0fbc44a4343868627de2f8893b8cd23b82487cc891902312c5da8b631906310c26585bb01a60c8c35e48f9819e365c0ee434399d6343c33489fd1b1a099c145827b19d20e5466088f90be227f46878d8d0b4e3be433490b9081233ac13d83950cca0a2c239844105d2113c315890f0a1614541a18c831902312c63b8bf900fa017c265832503e22e9c63088d7179e2ed464280d91a510d0e28a850b04ce0abc1e483431276043476484fd13ed0d0e2a884091afe0d0c2ff90191626278a6c6c6690be240942d686630cbe164c7328049058a0aac19f864293fb17c41bb836313fa099c2d38ef91aff33a4587c5470a9a39fc10180ce93fb343c1ba85f1204a16b42c889fd0cbe14845078af3161e3ff4689c5510a8d27f61a28ec9151227f420b4d0f8be219a4679cee100ad060649f818099d31f1c77b87e69983263477b8af2952311bc5484c5d9d8a07ec10081da8303060401548bb817e22ea473c9f511cd316e029814698a72bdc0154c2f805606b44a74c2d82b6042a615cf4116c12bbe01d907085270a4c5774c0d9046148c4144c0785a60f4a5a5c5590a912d0e5a18b5116962d02601c2ef082d2fc6233850697bf07ec206824697af17c42d64bcf989631841788bb4974f3f8c321493384120f82487c5471266243a5aac1af0a912d3619782e6921f243c24e483d807620f25a2c38b074d2cbe0ff810502bd224e45088c91126221c596c2d31b0d2ca658a877e964f110c0154b2594aa148c5294b15962a2f5c5a28169179d2c660a980090e852c5658a8b4d02de2fc258ac16302ca2d52589c39b0de60dfc5094a0d8d5634245064b0f9e0a272c28b4b0d868218a2583c4dd09192c1633c8ede9607148428c4aff893212da574cae912e12bf6668802b018a239a57dcfe50c852bde0d78af715f3272c2a64af78a8e152424e81af19a12bd60d5854892a719847fb893e830328dc09481ad021607640c0895295e7287450f85231451299e0198ba693ef299c37989f695df32c456d8aee94e727f45394aef824e0e9a576c44115b52ba650c8a511f6a2a7a0cbcbc1032d103605f80bd08192b9e1f78f7a95cb142c12c4ae38b5a198c1d24ae18b5a198c2c8859307562b7e093802a95bb25dc291897495b70e341c7802a9523119c5484ad9884622ac2948aae9533017481a4a93867e0aaa548c13d148d29ce52883fb1431249e4938ab894e30fbc3554a479f8a0eac1c6802a948329dc3078a72947717c419d8f6505d528de01581290a0528ce04d84ba946304bc1d64a0f951229f42918a7e941b19dc52349ff98ee318420a8c1e8dd3017c37449fd87ea0fbc50949fb820619924fac0c10196091a4f8c67d0ba50886116822093df023c0ed49c98806394a4d9c3c30ba126864ba852710fd264e34085ce92db1ae411b89318a5e1612490c6b919ed243622089058a3a397428b48eb8362153245fc0570362211401488be919f08940e7872a917f3af4784854c911702fc05e840e910308942c1485b84621612424c2c91c5e0b0a40bc2370f970edc76346e18bae0e92348cfdf0899180622a8aac8ae7015c256c5591d790dc633c8f0e812f15442be409187ea3d6a040c5d90c02290202bc08100ae2aec048808100ae025c68189051d920242170c58d0bd5025e048808100ae3b242918ab08123212417086630722020402b8097012219ac42d42e1917e2122040c4ad05c20e2c1b8808113f90dc6256857306e21484280844f0d22233c4bb469185c212b41c589d88ae715cc4b684ad0d220b840d8854d091e19844b68521200602442c584ad0cc622042f487cb13e217fc4c990b50b991a464cf8a328ae712b4170838b012225b44f785271116162c0d886910a9a08bc24788910bd2180c4ff44ad812e12b42b986e111d62b52370c2e1095a1b8440b837d073609b449848178dc212b404b89a1119615ca370c4ad05c20e2c04b89b3141915ce25682e1071602444b68523124227d21b8cec906e112b61b882e1072219840d88ebd0a9a158425689c902763b2429090031c0112b60d882e10a9a3af42b085630aa221241b886610ae612b429085290a46400c455822f13e2076485a851d1cea1b841b2c6b706ca10da256c1b107160e4c256822f03b2043440b8ca510d2243240bc37d1f4d15ce1708371071615cc29189d68ae70b841c9838b06e206c475e85510cba2124256822f03b204b40ed8fcd0782281c40b86b70ae64072256cf1909592126170838b10921a424fcc22f112127ce24485cc86e30244170838b06fa025c4f189810b160dc2424cd0307260e4475e81b10a9a158c4fc88490276031405f802b048e126405081da9393141c0ee84b3167127163408665136f1654836499f84da28ea4c3c597138925b6764809092c706c41f04881930e149c44049618a423a524a5c4630a0d24c66528960921b22444b148e58d6e24c2432cebd03622192465c26d111f0e841cd810d0ca627ec28348658ac6) (ReplayFast.packedGroup 6 0x224611d88909db72aec7228ab09da319e41fd86aa9d9f17fc80c4ecd8a4e22d42ef88ae9d972ac42ef8ab694cb0dfc33c83f51dee099c5324ec78aa23ff2761c7350c7d02e607280b89d8319e41fd86a898f3311c5fd83af18f124d61ee89349d3f0f0c74f4ebb87d6328420b82cd21c13ade2c5905a9d6b27ec0154eab8a9a41cc2a34e9985be0f9271ec01b1c793a0e13686f29ceb17e414790249ccb17e418b4e53850a390e2fc85ac9c7f03b4120473589c21cd2499c203126538de1c1839c9b2f03743198d9692bb00a4010801b12b923666d7806a8087010c46c4e119f1e14bc6fcc0530a0137a61fd8387079d22e62fc88b8972337e46f48b909c1717dc2d94e01820215226fcc1c3172131ce63985bb18710a8619482a09be716ec6c749878d02261c2e9802a88f3134c23c4def81a601ba6f6c6b10a7633e25c8cb9b037a2e424d5c25109a626aa6f4c1c1180137366e6817502d22fe26f2c33d058937260bd8e5c9b833dd41714daf9b5e0d4a6dac203037102e619080b88e37093c177871a9b4700a401383951c3936560f28d9502a136760b18b789a5701ec18d82ef1a55365e18d83569b2717e42d54d9181c638fa3b1c5b91fda1c5c3b185e09b1f3a4c242800d1b1b004c6974d7f8886272a6b2c5f11dd5356602d805d0769355634f83109a8b17d418848e587822392687c60b1c1533a62ad857c8c8f27243238ddf0861330606e900500dd32b62908ca4990b130c2744c8380aa0a52640c3bd05120e9433086630d2a1a7c2d643a987760ea2630cadb0056048c1d345d38b2a12242e94a438bbe290a1d4c5f10512204c65c85ad0752111402981230055112e2a4854d0896272a616c6610a352f9e78783e91859258e07284c71a55213602a8b26901b17d480e480380c6253c082802a8fe70c74846437987c2197435085fb06f11f860728de48fb701646e047cd898a39323e1c4cb0f6710fc23e442988521a823d3c1f302b11e1662183af18ed066e13382c6833319fc0cd8521033220a441d85230f0a1f0c406850303261f823c2c19b0a421e067a885511ffa1f9a0cdc7b3033506660cc819b8cfe20ea0ccc1990f8e23a43f341998cfe19bc41481990fb63ba43e6419998c220a40cc87850cde018c030819b0f4e06743c0419b8cde018c030801f002e1e0411781490f4e066a3c0cee90f011e9e3378ee907821e023c2c829033219bc65641998186318433f8661105202ec0318061109a32040cc87850232149458a880317ce2da44b18240833319fc3f9837f00c601840cc822f1f3a1e9a640c06300c2007c00b8149028e08bc63ec3c10339318633f8c611075200e6c4880298c319bc75a46bf8d7e01ba629c38707d60ec2625c267059a0c424f8c58f00ce01944f84c2d868a10c2606d01d0f592eee2628bba975f0c845d74c0b82c6414a4ccc5f113312ed62fc8f3881af17dc76d403981ae00e210cc5f904312d8e02e9006965301746ac4afd80b63552573c6b91b1d28ee03c8db4822f045c84149f580b6409a4d5c5bd1aca3faa49dc7130da601b4002829c927305a45dd8cd50ed600440018f54920701e469f48f5808e342a1b6c36b05020b2a1aec36d06ba033a45cc285204921ce029847290d70e3c1d34735866a31ba22ec8730c7d0dde7818ab485e72f9c5b1816517f1023e047890284f703240658624834719a42f881a319720a2457185ad0776198c32f85911dc227441d59015024e22e448241a38be209ec0d1809b050a41120d1c5f1127609ec23685f11026068c23488350b66099c283812919d200aa0d1c2f304f6239c23685430346007c03080630176030c0a38247104620ec2118b2883470bcc13d805711ce11b424f85f1102606ec2cd8377208216ac2c882e910d6197c2a18517204600ac2a880ff020a03d41e48409135631f46258c8118162f9c63b843b034600fc22e87350e0121ae78284b686ef0bcc13d88e708da17c440988f50b1e169c1e48377017e0d8c435437787920aac6418377058523d62f8881300ae0bcc174827b0be2204c23688e708ca00ac0d7854d1df62d540dd866911ea06bc5aa86810ac627ec49c48f58aa203d458385430792102447a89ab941e3ff457948f5990a302c6258bb5190231dc262807903da068c19280d900be3512179c27b11ea11a417948f591ea20ec487cc0d214523d613d846d0be2204c47a85ab0cc616440158121035e30b247cc3630c3a190a47ac27b08da17c44098465005604840d7854d1df60772236c5f108da2662473c5f111e909ee2f888130cd209ec142836b21b640942d985ad062e198c32f8591009e42e47708e6515fa007c0c08a3b0c85236607380a0906b164423385aa868716cc2d6859108e509ee1a1827b2082119c2c788930be2204c57b9047005509ee13d85f1118e17c44098d0f0cd217c41a1827b217220d444988d90b6616ac28386630cbe04a46f748d99a1e17c41a1827b217220d44498467146e09ec1a185f12172224c27f8d0318a6077c47380bf1355224e2f8863d88de266213dc5f104f64094156858f0cd21a8431e8992906b202441a87f915ce20c213dc5f10cd23b84660827b0516099c1a185f119d2224c46c85aa91273304133837519d20ae415682bb04f60a2c6878b4d06c60ddc1a1846718c2224c2908a36912733a405088930252))) (q (q (ReplayFast.packedGroup 6 0x2dcc5c485bb00822e147098b7d087617845c384d1090a1cfc6998d5316ea1cf466a8763031e0ebc5bc8b7b057a0afc0fd8b711c4e2dda0c7c29f001e1e9a020cb83031e1d8c5b98b8901da018465d8b7f09be36f45ba832304a201040678dfd03f607dc5b58b7b16da0ebc6d490b080831d8c5b98b89066a2ddc0728633200a09441918b7d16e23d9402082ef1e621c8c13946c99fca16d46a9870f0d922de413982bf1ee51d8e3b1818f831e01246fb476397122dcc5c5903f200a1d8a81fcb890c5e40c23b1cb711eca1d8a7e7c48d08822df26dec4df01da01847e7833b16f6033c6fe832903ee2dac5b683af1b7a1bdc699903f20d1389e19d80ed00c22e0c82980ce8ebf16ec2dc8b7f1c4e2e2a30ccb8b0c62132407285b506323e045b5805b03e242cc5b9833716ea3dc43af86190bce1a945c090a9170d42ce0f8805b075e1df46b586c30e22003c151477d8012002c3be50a9891242a45c5851316d6272c2da854516da42dc5bb807b0632127c8598b82a16f0c64198833316e62dec12883af216142ce0f5805b138142c615186f51b79270631889c0a15336cc5c54c1f964613142638b7f183e2e1a850c41f0f59427e0b081692077057c5b54e2186360bbc46c8e2105a905f60f981ef03d22dac5b68b6f02fa40ec59b4ca78e6e329c64f8b7f212f16d42414db9898e36e2849c1751b5541c60339070a11b2de41578b70a0e341c4841c545170141c626e82091e7e41c4840c509170941c6068805b098601f4375870702d615b410f84131e5941b62dc8b88a0d340145b84b198e9a1d246ad8b189bcf01846f3506183ce0c7c3a14f3780f60c946b54e2d9c3a3cda2f0c06101da384c0fe8b7d0a122dfc5c1843b098a2e242f084e1019e0c6419d833f16ea38b45b950558a1a2e12829c24d063a131407284e109b62e1c5c0807d20a62dbc0f490451fdd414e03e84c500be1f0c6b38d6b03e607bc5b5817d16d9411e24290458b762e2281dcb7701ca00cc03786cd0e6e299c5c584db0f862e0281bc0ed1e9e2cdc81ac0332053037c03745e199762e147098b7d08762e2c392862d16ee0aec2f0418f831e2de265dc0ed00c2131402f9035001a10fc5c090372052136c81d85bb16e60cfc06781e103fa07ec5c38b7b0ace32ec818503b898a120a81ad035206f2e2c3929030a06b131423e902981da0184262873f1ace34cc3a69035205e2ddc814902ca06b359c3a684c509c22e1c2b3902d20632ddc817c2bf16f140b6072863309d540a62b38b8703fa033c18c833b067e2dd45b982510b760a72813c72517113cc617783548bdb134c24145e18b6e3d9479885ed0bc1407603d9030a0332dd47968b6ca02b16f42698d670e22403e242900780263faa742c19516f1391e072832b08f11d9605485b91aa61c5c3b28e470bce3a145c04e479c8e36ce2648b8299bb18bc2dc8ce500f601e40058b7516da33741ed83391b65339618e805d1a5e34a4125825105da33945ba4fed8b7238347f65005857a2de2742c5b9016a07845c1872516fe019c26b8447200a2dec7428f3f16ea354c38b874f0fc2127c24e500583ea07b45c3854516d93a165c1872516fe135c033862f1d0a2db40f581ef1ff72dac7f8c513170d3a162dc80b50a8a2e1c0f981e916d62dbc0828e851eae2dd46a987170e9e3ee62aa84ea9d0b02fc11090649c1b00040058fb8974b01f426186e48e2b2dac7a9871496b705fc5bc47258e4a2ebc2db83210c620394262805f1c1a121439f8d670eae1d7c3a685e10bca2e942758ea116b635aa706c631064203942db84c500be0034241873f1ace1d5c3a68d6b0bca13ac5adc3f90aaa3442392c5b7098a1c946b3848294cf2ddc19080e508f22dcc38ec71d13570abc5bc471d971216dc5338b7082ff1c745b78e0d02fe04145b681ed16f610844458b688e3b07840f181e903ce2db45c38b7b165e05840c18513166e2dfc38e8d670da23fc238ecd8116ea2cbc38e872513562dcc19e82af05660f045b88b77080e093c17783cb05a926ae2898d8116ea2dfc5978183166e058403189ab1716332c3d68413083e2ddc1ab862b1cf526ae4d58b5b000e3a127fbcfeb16fd3e062898de38d4a2e1a56ccde30a3d249e56c89269e3323244508f8711352f462fa836b1e312e465c88bd0983f144412e4be98c420b2a5a8cc1f16a205b45f64bc982da05cc0ba8bc88437036c10d44a59f022fa42528b829f03129c2508b809c63037c7188c8481a7034c7c04ff380a60522642c4a119093fb619586e49b6f037c2758db700d93f9e69e89f5002211f244bc3e504020f7a114c2290afd225644a8896837304240dc4db187ea36c27e9c2171e993f461f58f789f93020c08f81cc9f7b0a244da4fa9822a1b2a547c5f9151d3e9e2948ec89f431a7c18a4f9b8d5e3eba7c6cc1702d22fda7bbc16517c93dce1778b769ecb2dc42ce8b7c9eab06fc10e4f5189fe11da7a2c67f0d311f4e2fb87d29e8319841d24f358052009c1ca4f29850228c24dfc5f5137d241e18a8317120e377a6dac0270a9a36d42a34f27805606dc4a74f1985020c42785c385021e0e72784c0ed1c5d3c0e21087ac9e03149c44444ed846e160200ac4ed00293bee7cc8a1c9df32abc08f89149dd71cdc3974e8d81b21f0c2518e8c9b4f037c6d34ee584aa213276fc4a31785) (ReplayFast.packedGroup 6 0xc6400f802500822dcc195831d06462e2c5bb8b750a5a0b946ed86248a5b2dcc1948b7b06320104208832b1716136c5c084df16fe10fc2708b8706462dd41948b7b016e03d41e583db16da2e8437e8d67208d12962a890650a9105fe059817e88ff07a46dc42b38b720cac14e87170e9e1c8a150c5b50b9211fc5bf4207855a2dc2101c4c9065a35aa0ffc31d03222dbc07084df03ca01740c285b5091a3c14284843908822e045c38b7d099a3d7439790671711061618e81e5049a0a7438987510a122e1c263856b0aad057606d817500d9055e4fa847c815f2e240578447170211045be8439170612e425284c311523a145c186c703222dbc5c2856d1546139c3a6873320ce2dc415d8b770c662aac06ec6b50b0902be26e819116de2c1c2848513170a2dac0578b730b922e2c5c481571706132406e415780820c64190815681bb079402d86c70ada18b458c84ea815f03745c184dd03222dbc02080af06320c740abcde716ed02be58385b50a262dac0f280af16f61b1c80e890316ea41c45b640dd970606445b7851316d6079458385b500c2010459184c9171639a40578b7b19960d042088073127d02be1d78157054101065c186c70082131c5c380af05662cda057cb830082131c5c3818516fe420406e8b73170601042638b8704122dec1038b6b075e07f45b782031e761b1c2b6816b0f4e3652020cb830d8e03745b981e102ba01045b786e5166e02bc0ff8b7b040a08041048b6b1e762e1c2b586230a9e2e1469e815306561be43ac8d1f0a59153e3728b371d0a1b9459b8b830d8e057405780dd16e6078405e8e2f16e209342a78d2e8c4702bc5c186c701ba2dcc0f080bd02c2367471782bf16e2405c5bb41ff97061b1c0ae86e5166e02bc0208b6f030a2dfc06e8b7300ba078419486eb0e0e07fc5b58207170e15ac3d3821f0a1e188a3d3c4152061188e3118b8483ff03745b98b830d8e02bc0f083291be102be5c186c701ba2dcc03c80af16da07fc1008b6b21662dea372c04116de2e0c36380dd16e61b9403c800100122db40ff820116d62dec0b4908b1ce51b960208b6f17061b1c0ae80dd16e6078415986e5170e0ca418e856b16f637dc6d586d30e0e105c10f404197061b1c0ae80dd16e6078402081f703f62cdc5b68ddd16f51b1e06f80e30f4d05762da86c702ba2cda2a7c0dd16e60ca45bd8201041215220aec19116de06145bf80dd16e6032c05e848d1e0a00745c08df500fa05840ae8b6b16522dec10082090a9d1b1e2da818516fe078406586c7091a3c142208b8116fa01f46dd46c781ba2dcc194829916f637dc6fe88d8830b03745b986c716d608145bd8329170607e45b780e3030a2cdc26286bd0b7a2e2c5c186c716d607e45b780e303fe2db403c81e101ba2dcc02e820516f60ca41038b871b7218ac6fd418581ba2dcc02e8b830d8e2dac0fc8b6f01c613140ff8b6d00f207841028b7b065235ac6b380bd125a06146fa80491c9a2df2496cb830d8e2dac0fc8b6f040e2e1c2b5857f125a0574456492d970a1b1c5b5820516f62e0c26286238c4624b45c546c797063dcc5b780e3098a03745b9805d03c23ee45bd820116da01e47f686c701ba2dcc18e8b7717063dcc5b784c501c624e47b24fed81ba41145b94fb997063dcc5b784c501c603745b98329208a42ca7b9cb83098a03745b9804103ee07ec59b8b6d16f6037c3b74f65a05e2cda713cb810b6a3c126fecd371b5537de0fd820516de05a45b54dcb86563fb2661cf7505d50ace06e8b7303c2081c10481fd16d60acc5bd47658796069a159d08f16dd03760f0876516de06440fb81fd03f62cdc5b68b8716f601e45bc82b3055e2ddc5b880dd063e00cc6fe8b828ecb330c3b281e102d2372c06d8b6b16f208140ff8207055e0acc5bd8b6d170e2dc45bb831f00f200cc2878b7f09a21f6a3b2c7651975357607080dd0f4f2dbc0c88b368ecb03245bc82b7055e2cdc5b88e270daa1c9c7b98b7b0f4e2dac0fc8b6f210e35745ba82ed0ec91e9e5bc82b71ee637dc5c38f650de21e9c5b781f71e76413a7b9cf650de20784102820116d63cec0a94f658d9a389c661475f86421d7a713ccbb1c2703746d548d983f608141008b6f11b22daa6fec4c70fb537de10481fd0f4e2dba311cb851b962cdc0f080cb019206445b7816b16d62de40ff82b7057e0af45b68b7316ee2dc403c805d0652093407090611a5e1c842da87710c56188a496c1f916de2de40ba8b3703fe2db403c8207170e078426a8b89056e0afc15e8b7316ee2dc42dc892c9b972e147a9817503f22dba6dec4d309aa2dfc6d4c509170d330e0c78b3699771d8c5bb47a78ec61e9a46ccdcb16d91e9e0648b77166e2dec20a831f01b626ac5b888d905da0bbc5ba876584b60b923b1c2b316f11d7e31783568e7b019c0678f3f067a0ccc5ba8b7316ee01ec128875f01ba1d947f747238656130426e84d7170e2e0c5c080df1f722e92364c0df0fb51786271821f07e2105a14fc0f11bf909ce15a902716ed0646020818f856e2de2020cb8901da2dcc3b18041170a0644709818f16fe36f46618e2f16ea00740168b711eca0944364418f80822e142f08b871c262df43b18b73171203b42dd843b09a2121439f8d671a661d346a98b750676063c5b58dfd09b62e0c5c0902f16ee03943198c84831f)) (q (ReplayFast.packedGroup 6 0x6145b985c917162e243758b6d00f207ac37e86ed0e4e063c5bd876316ee0fd43af418f96460a8c0c28b730552172c2e180270032007c012804114c210420c2c185166e0a8c2da8155034e2dac1d7818f16f62de405481e503d6053c5b78b6d08423cb45ba8d531a9a1b346d5418f804e007c00c81a716d605541d78b7b0a5a0a8c2da80ab031e01045bc82bf16ee107c203893f17061b1c80e8b751e5a042a15fc1a716d605545bc83af16f6061459b82a30b6a14b407a8d5d057e10845b781691c4624ea15fc2a3057e16fc2e2852d015616d40d38b6b02aa0ebc5bd818f004e006400f802500822c8c37d42bf9aba02ac0d38b6b02aa0ebc5bd8b8b19ba2e220c7c33306722ddc5ba8d5d203906160aa81a716d6063c05782a30156069c5b5819116de07945c186c70b6a2c8c5bc82bf057a2ddc5b88b89202e337403c8b8b16da17142df8cfa81570614055418f96f60ebc057c18f16e502ae0558b37015e1c6e5c184c7170d06160558b3703222dbc15185b5034e2dac0b58d9d170a0afc15b82bd16ee2dcc5b88185170502ae1518155034e2dac0138019003e00940208b2301563d4c0b48dbd16f22dbc5c587b10b8a16fc5b983af16f60d0421086fb94c2101a055c6fb015636aa37dc0b5034e2dac07a8e148547009c151848c8df300d4718908288f314b464f8b7500f61f6a151c155034e2dac29680f50032009406680c10982137426b82ab170e2e045c18b7303e601f436383af16f62de469e81611bea2da459b816916dd05560d38b6b0a5a03d40aa84c109ba135c5c38b81170607cc03e86c70d8505565c18027091a16d40d38b6b0a5a1b1c37c8b870a122e143878b370df605547a98b770dee335423c8d330da62dcc036800505451c3e0c880af02d62dba37dc6f9170e14240d3815519aa3d4c36986228df31b1c013848d0b6a069c5b5852d01ea2c8c0f984c70d8601e43be8b6d16e61bae08487228c4735746d544798c4636cc23c4155834e2dac07a85091ea60552372ce0d1aad188e0d38b6b01ea009c311833106660cbc5b98b7b16ea12342da8fdb0dea3f72311c1a716d614b407a801f0082033c6f380d101e22cdc5b7816903ca054457e8cd500021b4c03644858ec62dca23cc62317150f361d7829a834f04140d38b7f0a2615220d3c4850dca2e2c19f8b7306762dd4128852d034e411414e41a7890a1b945c5810516da0d045bd833b16ea0f3423c80f5034e1c3a372c6eb0e1e12143728b7706622dcc1978b7504a23fdc24286e516ee04141998b7b020e338c6f146eb820a2db424286e516ee0ccc5bd832f16ea0f3423c80f5034f1bec0d346e58dd62dfc3728b73090a033401382a909191bae3728b730dd62cdc02c810516da121419e8b7b066e2dd46ae8479017e01e429680f50082134c3768bbf0e4e06ec37c8413082a2dbc72d8b788df335743af8b888dd704145b684850dca2dcc19e8b7b066e2dd41e68b7b03222dbc20a8d5d0e360ac45b846e59aba11e40828b6d00f21b945c384d50dd62cdc8368d5d202e41a2375c4791b962e22372c7511aba11e402e810516da01e42968d6b0a2640545bf4479890a02fc0828b6d0a5a007c05481ef03c607b45c38b6f16f6332c0c8833d17162cdc5b9851308f22dfa242c10516da1d645bf848503de3fc2242c01f0082121406786eb16de3d3c37c8b8b053e2ddc31884c901a21cbc5bd86e516e604145b680790eca3392375c6f917161d4437547658df22e2c372906d16e51bae0828b6d03c61b945b9805d020a2db403c852d003e010424280cf01a21bac37f872f16f603d43b284108eb31be45c5801f0082121406780d10dca2dcc0828b6d00f214b42de84d311522dbc0f18e930eb122a606887a7832211e459b46f9890a1cbc5bd8107020a009c5918b0d0c4a16d47348b7f0df22e042a48bcd18191be600f8041090a033c06886e516e604145b6852d0996363c0f18b6f03221af459b44858dca2dcc37e86f916ea0944260810516da01e4296848516fe137426f8b87171607bc8368d2e890b1b945b986fd0df22dd4260805d020a2db403c852d090a2e2c27084db170e2e040f78dd0890b0944260810516da14b47f585bd0e2e40743a081ef090a2e1c21f84d917011be6260852d16b613043728b7300ba04145b680790a5a1bac3768d6b0dfe34cc6b386f917161e9c26b8b7f0b7a401c242c4c109091e9e0828b6d00f214b426086e516e6017437586ff0df22e2c6b58d6701ea00945c082eb07962e845c384dd1ede2dfa37cc0f5004a138437c8b868e5f1e9c37f810516da0fa408380250e5e07b407a83cd034d1e9e3d386fd020a2db40f686e516e6017403c81070a5a009c37588a9170e2e0c262851316fd22a659184d116fe39a47f247a78dfa1e9a397c72f16e91e9e5c5810516da07b43728b7300ba01e429687511ad6359c7c08b7f0b7a1d666c684848ea3041c08284d509a62e1c6718b7e8e5f0f8417546e5820e009459182ab0dca2dfc391c5c30b961992372c107004a0aac0828b6d0a5a1b9437ec6c717051be65d083cb05d51b960c78b371646153c5c584d30b6a01e45ad8d688c4700943d8452d8a5a188c5c583211975188e2968319004a0aac29680270032007c5918623127e153a311c319004a01041758b75064a10445bd45c18556153e2e08bce8a5b) (q (ReplayFast.packedGroup 6 0x1c7c36882bd16fa11047828fe5091a2e045c580cd0bce02e416c841307de38d45bd42bd806a40a2159c1e516dd09ce0f881f51ff5096e39e8b8884072e0c1018b87032205545b9831d1aba02bc59b825b04e60afc5bd817d16fe019c2648ccb171509ce38d817d08f1096e0be8b7f0a261c6a101c4c71705053e055804102c2053c81d417d970606440aa8b73063a02bc59b8d5d098a411435e415583220d140578b3702fa0cfc5c58b8302aa299c5bf415582fa0cfc5c58191067a2dec19b8b75063235740578b371712080c1548b711e0a0552101c07b00b200cc177824f00de1b3436a87190e4e0b5c16a825b06a60fb4302874282ab094c0c880af166e05f419b8b75067e2e2c18c80cd00ca02ac5c085e702aa3a1c5be8055005611045bf85b705522b320bec17d170505fe0bf8b7882fb01940c8834500822e24067827304062dfc392817d055509ce5c4827309162dfa139c5b5098202bc59b81910c66357402087251716138426d8b871702358439f8d670e821c9c3a686d7205a1dcc6d5856516de058412384131b2e0d645ba82ed19e1096e18d8f3082ff05fc0f98b6a83232ddc0c88b88840f427c5b74191890a064402085b90b762e2c5bf8335139906460578b370322019403386fd16e62dfc5bc82b916e20934019806f0d9a1cdc6a6829d016e120a0c8c191171602bc59b8041040e2dcc195825b1bbe033c5ba86fd0666354c5bd8d4d0d9a36ac0b0827316d63d4c0f883af1b7a1b92103c2b3008237542458b7f17061b1c15e820685670acc24242bd815e2cdc01984c11e950ace0c88b8b015e2cdc020832b04b6377c5ba86fd1aa6353436682b316fe134c35e42b3815e2cdc03780351f9d096e19580af166e130437e86bd16fe137426b8b83170e2e043168ba5056607bc0fa825116da2dec5ba83db05fe09345b841ff82c2057a0c8c0af166e010419a8b83019e1b1c26084df09b613845bf8b81170e358403e8d670e821b5c745803316e20ab45b980af166e02ac0208bad1b562dec84f840f084a2dba058c441088e2df46428b80815f40c45c180af171218cc0c88b6f01622dac12d81ff16fe0af4394874f0ee63fc215ec19116de02ac3b88b7b16f2060c6b941ff863a13142dd902d0e9a359c3888e4881630c746ae8b8903222dbc0f280b116fe13146f940b183222dbc0f2831d00ba2e243198d5d016217045c285c50dda1c9c3b88b7b16f2337415e8b8b03fe2dc22e2c4c71b511706058819116de079418e805d171218cc6ae8db90e1e2e1a058c07d170201e45b6807b16ea02c418e8d5d1e0a16d48598d8116f511e62848b7e849713140f2816b049600347f3424b82d6092a12dc19116de15ac2b69055170d092e0f2815682fb0d145c584db170213845c3843f00fa017c36384c104a6096c5b88b75063605f46a4420396ee18cc6ae84df09ae2e2c5c082ab04a6096c5b88d6f16e9069e3b18509170a1374032805900822ddc2898b6b1ea6188c3688203034e033a101c6c7067a0cdc19f8b7b16ea2e2c0f8807b0405069e2e08521015601045bb8b7908f20abc5b886d50e4e1b3438c80ab04962dec2e28b6b0ece069c0f38b6e8b8b1b3438c824b16f60abc5b886d50e4e07c40d3c0d1017e069c1558c9f183e2dd47a7908716dd092e05f82af16e2034402082ab193e092c7108b748b83423401985bd81a201ba296cd5d015601043688dab08f305840af8f52866340b45c442bf96d607c438a42b79eae2db2139c0ab0082057a0d3c059193e18845ba8b7100f60c940198d2482ab010403286d50e4e1b3402c80cf1baa0cfc19e8b7717162dec6ae8e9107f21d7a084d01f16e502ae0558b7f030a1bf40848b7301562dfc0d38b6b0a5a05545b781e5031d05560558b7f02122dcc00f815517160afc5c3873516ee064459b90450fe505560558b7f02122dcc2de86fd034e2dac2968d8f03ca1e9c5b7410982120cdc5ba807b0a5a0cc45bb8d5d034e2dac02d833d16f607c46b58d5b01ea05545b78d3d0ed6367415b8b3682ab064459b810906620cfc5c580ab16fe299c5c1410982aa2db40848025164609cc2e08b8a84e72e0c1398b3701561c745bf4273815609cc5bf42bf857e2dcc0d38b6b03e602ac5bf852d0ec62ddc5bc8d5d056e0abc59b8b71006601bc36b84790fb61d042da901a857f1bf40d38b6b03e602ac5bf852d031f41146c7415582aa2dec15f8b77031e007c02081a70342009c00c8411127e042a0aac2bf02aa2dda15fc2bf1716069c5b5807901562dfc296801f00820cd437e85c5019e379c0788b3716de2e0c0b484c51a7d171615f8b8b034e2dac0f5807901562dfc02d852d0982136c3778b810e821eca0aacd5d02aa2dcc0d38b6b0ede02ac0c28b7e831f357415f8b8b02aa2dcc0d38b6b01562dfc1a08b7b075e06140c742bf8dfa02ac5bf84d302aa2dcc2de81a716d607ac03c805b0a5a1bb43778d330e82403a0aac02502aa0afc6ae8b7706730cc415542bf82aa0afc0d38b6b03d601e40558b7f0a5a0ce45c58b79056e2e2459b85b71ad10ce60aa802515250afe0558b7f004a134c5498b8a8547104c3d6418f834e2dac03c81eb01ea14b4361415581562dfc0aa8185898a2e0a0aac6fd0b6a069c5b581eb00f202ac5bf852d16f20adc6b48b368157069c5b5805b0a5a2c8c0aa82a30156) (ReplayFast.packedGroup 6 0x400a016c89507ea0fec44e4007898e036425181a50e021bfc3a386df092a001c043400f81c6397a004cbff167641e456b4005800a2dcc3b180af001200b2002cb79000a0c8c5ba832916f60cac5c580b917060c745bb815516d602bc59b800916de05a405b80b301a2107c0078b71006601ac36986d70e0e1d3c8508f2d170e2db42b587731a9e17845e1400f800a0c7415c8b768013001405c80f116ee0c6c5ba832117160c745b980b70012329c3664009817203c45bb8005063a2dcc81b908c800b055405c80d1015e2cdc002818516fe003c7a784c7099200245c38b8b16e6142415f8b791e062dea007c0af001e00b607980b8801f001405a815516d602e406880af166e03c46d98b8316de2e2c263800902d22e1c5b98b792142407c5bd4009830a2dfc0578b37098e13245c38b8b0b92069a002c00902aa2dac05c80af166e00140b48b7916de1084445400b87160eaa002c15516d600b415980b9005a0644366871902aa2dac0f58b6d001200145b9800f00162ddc06880bf015e2cdc055804102122dd4058908c82133d5c1198f2c8163093c710402d801200145b9800f00162ddc05c80d1015e2cdc02c8d25005a00d4019818f16f9003e03d807916ea2db41ed88bc800b00240aa8b6b0172034405f80af166e02ac020800516e2093405886cd0da61c643838b79029e04245bb8e2116ea003c209842116de079410d8ccf037601e415b400f815e2cdc020800516e2093405c80d1017e002405886cd1a9a0a6c0a7871902122ddc7108b75053a05545b5800f1e5a2d8c0f58b6c829f05545b5800516e2093405886cd1a9a0a6c5bc8009017203440578b3700b205a40a78b6f0e86108400740b1800a2dc40578b37006605fa002c15516d602e405d80af166e02ac0a8816916de3d3c10386cd057a2df400287171a661d04058807b00fa2dd47728b80816302bc59b80b902aa2dac0b48b6f1e9e3d4c0688fe1170e14245bf8e3b2051001605c815516d602bc59b815102d22dbc7a782070d9a00143a480f116ee0024068829d053616d40a7817d17122dfc66e863301623f945c54005815e2cdc0029028840f00240578b3702aa2dac0a88b7902d22dbc21080b901a201646a6800f0e86053c0f58d2d16da2dd41ed840c82a300240aa8b6b017203440578b3700b2054420981910d9a1b4c103870716de079410d874300f2072a103c42116f105460848b77001205545b580b9015e2cdc007815103e607945c38b6f1e9e081c5bf8e470f5a2e2a103c0b902aa2dac0f28b6f1e9e07cc5c381eb16da02ec0578b3701562c8c1038b7d0df218cc5c4420780aa110401582038a2209620c8c0b901a202bc6d58b3682a304245bb815516d602bc54c8b36821300245bc841f0016003e03d80792031002e0aa8b6b017203c45b781e501a202bc59b8059206500260aa8b6b017203440578b3716f607c40048b7701e22dbc0b481091976002605c80d1015e2cdc02c815516d62dec0f880091ad61c446ad800b16e60ebc1e6800f1fb5002e0aa8b6b16f607c40578b3700b202e406880090e861b340058b7d02a200b4019818f96e2094c05c80bf017602bc59b80ab055616d40158b2708822e0469c8b7e82a305545b58b7b03e202bc59b80590172034400487430d9a063a005c0af166e00d40a8400996f605545b580b9017602ac03d807d0002002c5ba8b8100122dc412a884d16fa05443668d4d079a26ac5b94151817203440578b370156010415e806d1e9e081a004c00902aa2dac5bd815116e60ebc83b871319aa3f6a0a8c0b916f606445b78f4f015e2cdc03d8b75001a00041a2815516d6034464f85b502a205b45c4863300de1b3436a87370eae0a842f28643194a1fba0a8c0af166e0034004815516d607c405c80d100d6054436686d50e6e1c9c1508b8b07ea2eba0c8c0af166e00240aa8b6b017203440b48e1e831f02bc59b817f8b7a02e20a8c1511a6e01aa0aac0b9015e2cdc055804102aa03c45b7909f02aa121402080ab02be02e40aa80f116de2e0c06880bf015e2cdc0bf8b7f0a1e144c5c2819f170e07a41e082b9081e01c45b88b7b07ee0fd4730417f82fe1cdc5c184c5208a120a0bfc155090a1b3405c815501e22dbc5c180d1015e2cdc8498b850a1e14345bf8b87098a07a46d5817d02c20ca42528b7a82ab05545bf8513170e143c5c280af166e2ddc296874d1706131c2b3833082ab2ddc0aa8b73063a05fc36687371a9a411414e8013090105fe0578b3701720344055804102be05846d5417d817203440c74155817202bc0558b790ece03ca05cc1911aba05f45bf82030172055426e817f170d05560aa8b7b0172080c0be8b7f00ce02bc59b804104a22dac0f98b871996096c5c542519706080c0be8b7f032202bc59b850f0a262e145c385670a5a1d341984155817205f41398b7e8173080c0be8b7f032205545b9831d015e2cdc6ae80b916fa00d43ed8e0d00fa389a05cc17d16fe110405c8b75170605f45bf806703220104128848d1e7e033c5bd833b0c3109460578b3700b206446ae815516e60c740be8b7f09ae2e0426e8b87099a1c845c184df171618c41ab8413019a0104128840f16f509460be8b7f09ba2e1c26f86a5171502e65c1820302fa2dfc0c8815516e60c740578b371aba0164020807b04a240747b88d6b0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e3e38017003e00840a080651f1e01042908fa90f29019625e80c5002e007c010814100c601843ba839f031e0194215863a833310ec22d4065818a018c030818f08562c52010c83b018a1e9c01083b905b21a544148823148500860cc84bd018a0194030801700420d9c1e08295058d06663d384bd13e20314033806500c601841ba83c118fa1a5421281991fea20e43f388310bba31e24f8c0c500ca01841dc89f095c70a3c2fc8ae2948712f4062806500c20dd4163883904ce0a24521882c921f0ee435c823b08651e9e29b87a7121d208e29188228ff31adc77e44bd8ff212f47c7883b097a031435c806500c2428c2908585046e0b24062801f002e3e4225ec829097a20ec06283c115cf1dfc29490a294cf17cc75347f9897a031441183c1076e1dfc3f387c702323e5c6c487950ff212b42a180408f5f1ae46b147a78a66299c2814695818a018c030823b033918ee5e487a715cd14ee29d850288fb131423e40c58d2a031431d83bd214d18ee06287af0c760f2257ac5f91d4d18ee3e3863b10461f9c3d789950efd2bb66c583b295cf018c0308bc9168e059c59f4a9987d6300c6504a93823230523d7c0c50f5e0f1c41d47af818a2b9c3f38a93018a1f9c54c87af00ce018c15c8bd7194a148481147af905a01940308ef704ce09b4162836b0f5d2b9e1dd87c695331f9c33a883915323b5c4164a99818a1f9c1dd87c709f203143f386750d1220e403280610bba0b1441888b920b12a4e27c90208437026c10d4a67826e01024f8c289058d1e163c28bf890131ad45494781827a141a062c0c50d2b1e0440440c785120b02062d0a7018a030c2078809018e019c03287e7105a0fd44f88a9914cd031e0338065018e1f9c41c83f50d5e299c34a867d153331cc41840c78c56031c3f388310bb2299a063c0c7018a019c032867d20012a4e2fa8f8294cf01940318c7893df08cc4f7492f80a624ba531c66507ba3702519c3c11a31283633488f314c10f16316863318d90b6e1e28b1705b62c7a503c47708e6055e2fb9024801b3f9c006815693eb01dc03e8b9688bf1ce4384845e93e7132431884ea939b03c4212837a938305b471949ab9eee2d8224ec4db093924ee6648992927301e470c492d84020f640dc48f5894217a246cc0230a8d0a0e1418cc8915301840228eb4913b13244e0462f992a18bc6344895881224fc395485b8062036c0b7806c8fe701ec18d8d6a8fdf1a7c42d47eb8d6a1f8632484bb01d61df625d8dbf096d1c9e0f58b388dff04340a8468d8d1a148437f46f781b21df21aac3eb070e19d41d883b30832105c34481671816038418e86f70e4e0d542ee83ce8faf0dac77e47b38aba16023d6c5511faa16023d3c16b16790a0e583902284ef09dc141802a8efb128c2618d5e8ee30fac1e8476f940e278a3b6c3811f3d1d9e2a88d088ecb34246bc87638aa2430a194cbe5182e058c5fb432586520c9461a41bd837a3d323afc28513611d662868e7d0a911bd61f78d76879f0f441e78e290dea354a2e7c6630cc23dd445e8dc30b9d04d6092813500551c460f187108497038c12547518cd61e723a3c4991b691d0626487e08e37009438d44cb89964042276c6b909d91cfe35b82d48e7b0f1c3e7424d8d020932397c18b1aa11ca61dd8f2886df0dbc6a24725805e37ba2e9c6810ba51c8e26d87d6856f075415b472180c223d238fcd1114191c7629e8ae68e37006457b407182ea01c238cc5f921b51c5e5f482c88e2b03a46eb471380a2342a388c0d51ea91c3e0278443096611d2213c4270d410cee19d8ea48e0304ec09489b68dff1a24325864f0b3e0e74227810d0a091bf609b81508df7176c56646f98a62107c12f46ef9952015a376c1a11af11bae3348fa28dcb09546e146d58d5e1db2363c58f1fea173419f83cc8d8717ec75345418a820f1c34d46bd8cd2402a311c66b1dc1186676786428c0b17e41b390aa830b1adc0c245e188f2327c1ef45cb809e12ea2e4c5c9163a183c58f45c98c06181c58d45c79f1a2d822e2cc2517fa05a45b345c18d0214722dec56315e916ee04182fc8b6f3b0c324452d80a63d4226bcf8f0a5e15647388443199a34ec2bf44cd81e2091a260c51d01fe2412252cd671c99121629c86988907303c5f9816916b112061608479867a0aaa210c201081d107e281850100a611d401384410a2e372428e440d8ad210621fbc4c509d10fb63f585a084bb171c2a7825d07290f36270862486b32ac429388ae86af131449c421d83ca08721a9c6af14c50cde0338aec8663006c0128142824f04e409389b68657014c72540a381d2028a191d029098a403217fc2d312550bce2ae857e85b304dc28142d79a4e2c341ef42d58bea3a9a15fcdcf051e053a15bc0e9013f012c04f42b38cda2b6c33242a18d5e3e2214ec3bb14610a6e6e785ae851b138c31a42738be63b8212dc6b70bea385a12cc5af0cc60eaa129c46b0a0d094616683ce849b16544f9421b8bf60c5a103c5f50c9107ae013801d0281069e26c8bea834b1a7c218419183ee38fa0c7c2f3031e2f2c0b98b48831f05b40b38b40830b0dbc218417f8bb218d20bec323203905566e68b5082a314cc281414f8bf216c2084c1ad07ca0c140eb40f3851a04fc1d540b9929600aa058c5fb00ad02be34f84b6815717ec51940418332) (ReplayFast.packedGroup 6 0xb6411882370d6e24c2118c19305b208c413983fb0cea3b242908a2f09d909ce5298ec90a4e1f1a118c19305b228444fc865b102e269a0cbc23103be418c1398043032e0da20c9c2db06aa064c3b2876d14fe340c7d388a28edb329468185210a06043409e876d115a404c2b48f4c8edb3f4c7bf89d88ecf340c457476585b60b642becb510d6a329429087670af9064e16d83550326295468186ed995e227a0c9cf631f1e064c4dc435585b62d443b283550dda283c65246ed8cea1606355855121861dc21aac76505b210245a882db06aa1bb435a876d0f5a08c465285210ece16023d6c9d707922cd48318aeb12e91db635a86750eda08c465285210eff28bc2c046ed8cea1bb43bf88a31dc629f23bfcca50a42342435a87ac8edb0e1c65285210a4e102c2ed8b6711610d565588a810eda276c1c386750de61a2c1ce8a9906a91db64f588af0ddb08c4376476585b22d4416d8a530eca1f9c65247658d6a32942908527113e08c4343cedd0b010b6e5a882d91422285416d8687143e3f4c346cd0311311a1e5a88a1105b6285435a852f0afa154480942db85b6180232dca1d0eda2262300caf31d910b6e33886ab0d16154432d42d98d0e0b6c16c860116c61dfc474876e8c030b6430082da8c77340c5948ca48c0318ec7cc868d144d0b6616d89610816002416c86fd076e18043408ca50a422ca42808f8f1c2204ac260833709120192300c2db05b21bf44b0876507f63b2429089bb0d723b742be42d992c21d9420583fb0c020b6c4148f2f0bbe12f465285210832083c16c88b490531d94205860105b62dd42908503026e20a24b0cb251441180616d813d16e60b6c5bb860112c23f325bbc13d14422dce65685028dc31ae46c142db85b62b5c5148a5f1d82180c56a42db8dc22dcc3b282db16ee2dec205876f0f423cba5bdc9a71eda23c25bcc6b91f492dde51089db122e0e1c7ce4b738dc21dfc20585df1d9214845b48b731cf12c96300840a8eff28843b28ac91d522b141fd838716d91d96508877f1f310b6e16d86879452297c27ac3fb0ec90b6e27a840b00121dfc765867105b6177c3438e790a421a045a585591cfa146a343cb7508150b6e5b183fb15923c3c16d44f58d0e2c945b18ecb0ce20fec5ba8b690a4e04bc1dd89e5053a0e3c2eb84f5081200845bb85df1cf113d65f284f518e21aac2218d1296ef22bc11786ed825e1bb40ec4b75994a2d8a592cfcd1f3214845798b7316e11a1e529877f164a1a1c508408f876e1ca47dd828106ce10ac09c82cb0d3e023c6fa4b258a42149c592889f16e708c42ac857e96e32874293889896df14844908af296db3b245b5c52116cd2da67668eca96cf19e4355855107620ecc3548297029a24ee2ff893a96c718045104b5b956e29f4048897496a336c450a8db107f62932393c72713950ba67ba82e89693284447489b8968f23a44a44b4193ba2bac4bd4b3f9d06255a16ac2d500ad14f629e82d88d1b177c34689a6967b04fc09589c490eb247c43a8529122926ee4dd8aca8217042c129802a947328e45134b3b817e0cfc6fa82c490532a0451083eb10512ce605f8cbe9473226450f8a3914352cde6d184749653177c45a852915812c9e16382c3163303bc6fa477f8efe297a4a8c2c31bce0b1a100c20112a1234e08b88d28dc32ac43708ab686630cc41d54815957641ec7c545a386e62c62062c4fd018a168a00bc0171029283600b8a0c8e27005c3894277802e09da09ac0170269225600b88948e03005c38045b7802e16da32cc0170cb10a6e00b829a857f005c15f41a7802e069a4dbc017136d271600b89c4824f005c09342b3802e0aca591c0171c59213600b884c8173005c05c4b1d802e3c9a58dc0171b9d298600b8a609633005c6f54987802e261a1aec01706b90ea600b83a88c8f005c3234b15802e318239ac0170e692c3e00b8c2e8443005c1104b0d802e2c3a570c01715c1060600b81809613005c5934293802e0a4a4e4c017139128de00b8a3695b7005c56d4a91802e2a42523c017148d0d9600b83648baf005c2eb493f802e24fa4a7c017129d12a600b84a88fa7005c3e94afd802e41ba57bc0171bbd2b9e00b8c6e95bf005c79f4837802e20da521c0171bb527c600b8e8e9077005c6654839802e32c2067c017019d00ae00b802a9063418c2b9482d87160eec7894829922e223445740c395ae2ab4061882915851e9e65485728f2b1e9c3ca482989c63232411c9f9124d1f9e5928a5e8f8f27e444f47a79c8a2aea3cacca514410fb613683ec88570edc1b3828108551dfe52b85df14b91dd63368ca88dc3177c77d46958bf6026c18a43cf870e0fac33a8c53194a0ecc29383ce8c773e645104601944e177c51444bd950e177c54443538bea0d4a215cfbb0596335c21b439f815a22ba0c7c455161105061dd8cd2818b099c086800a81872ae43008aca81770e4c1c5814080cf048c032c0170dc1018e22a8a7c80c307dc0e7823e8083118c280401f802e04e456f4017818a005c1e180171f62031200bd0a5018a005c00f8021846e1ae42908584803f20ec0108ae71051005e41d80210efe031400b83b700c6018400f81550a42290a00fc021002e03141db84bd06ea030c05d806700c6090456c86610d02346c1d2882d04ce20e43db8830802f20ec00b80210efd)) (q (ReplayFast.packedGroup 6 0x974118858f13ca04744d68669194a289451386030602113c2d48cb500ae13dc5084301994a19c451285ab0d3e1f4444c8f0f045e0fa44ac411d84ce26b465288f1023e047418049678462173e4b384f284bb08c44da82891d92148411889b50b9e410402a8669145e03742398ceb049a174c4c4825c945f14843418af3141e26344b0c37f12c1262635a898893cb32944ab49898be2204c4da904100aa163c334868114c2174c1568efc92cf113c3264651943a3bdc4eb45cf8d6e0dd477e823089ef0b4c27b86510bd5065e1dd866d13ca04bc0cb43598d6e33dc02b423184620d64764866d0d0602ec2fa85cf1dc2249a2e7c683017619b4140882d07762f442e783a4918f26544ed435984621a0c76480bb06b22884290825b15020fd451789da86b3231c34180bb06b20dac2fa8989131a1ad45788640918f1a0c05d825b06d617d44638a0e86b30dac2fa85210d062bcc50e8a250d6a03743208a1b0bfe27b462590848463259c1ac8ec90d06249c29086710176064c5b886b50a7a08c453e836987ea0da2118c5210d0602ec2938231114528ce05f82a91091259e341835903261a361dd866d0716334c5a28287024627121acc3590d1a0fa4764852112ce276c5108a2f86fe2d9a4b3c68312ce02ec0c9899f86ea1adc51989c90c37186c321468d933e0d66764868d13422dc4575835893d7256c57589750f4223324cfc6831d9202ec472896713b62884540898986fe0fd45b549678d0602ec29089671312270c4c6823187ea08c24c4c52106fe258453e896b133e2a124b3c9a7143a28944cf895686cb0ee420289c904720d924b0c3f516cd256e4d388f1144228744ad89568bab186c24585d4831b06240c6843292bf17744bf493ba0fa22d2498c3350591071e23281c691ff27ec0a147c78bee1f1a47bc5dd150521964c489e090530a242d782590b2716442c985de904704d47df465b906a19a42d5865f0cb5205e172832f1cdd1fae6eb80eb174d1f4e55e89191566433c4ee45b38b6616b42378b1a8f8f16cc23287d28507164414142078d6a0dac10344fb89f618fe2478e7084df1ad431f85f304de1faa3d6c3810eff24a47a34771821a13f23b7c6590589186620e83450c31069635b81a50c811db633586648ecf16543b2c5030bbf04fc2ef471d8a06140423181348e0304541078bd28d0f16543438b9e8c7f1ad42f9863e8dff38445cf468d9e02275a343cdf90a05037635a80dc8b6f257c4ec40dd8be641ac2db80dc8cb71c4c283463b891e151a2efc12b005512b66808a808177102c5b180bb05b212f4004853d0ede177c2568aeb12fd12b62058b6301760b6425e80090a7a1dbc1bf85df095a196c55b863b123a3e541ce86ff116918ee2ef865b0c762ada32dc5df1cf23b22256c4bd08160d9c5b180bb05b2002429e876f06fe177c35c84ad156e19ac38e8ca9116a196c7ca891c8cb71ebc340852f083d12b63b785df1f3a12b448e453d876e2d141c58ce1050e14f4336879d138a049c09581230cb5191e35c838b19c20edc67381b50c8e08f611e8d168cb70e2c67083b70b030a1c6738b450afb04040a1442b812a11d2146cabf09c62aa2088c603051902ee2058009144212f416c842b02223b242be85810cd6148438e8f8f1c22140434080bb15fa009408088448afb2b243388b691db60f0411d86b908660fa47878ac6822312f4764857d004204422bec52112423b6a215c3671d9215f4215858193761bf42c0442b8d7210ac2c0c8e913b515f65b48edb07822de229ec38b076e3c4a25ec9610a7a3e640048581097a15f43b745819502276c2bec3f506fe2db229ec53d150212f4205453d85b215f44b083f50cb6102c0048f2f0bbe16046808ac10a7a22d41078fc08b030fd433a858107762d1466986ab0d16048c2eb85510a4212247f4465b87ea2b24205865b1eb625e232dc009071619b44168281194a002c59e8b688afb258416c857d081612f4300c3f5151516065b48ca48afb2584540857d13b60dfc1fa8f9916da00222bec2d90716219216cc2d9032628a452f84ed09ea3b042ff879a89eb2b547da898089db064c5448a5f14520fec33c8580832f0e3c0cb419385b213b42be81931d92180427a8a5714aa14a444f86fd13722bac39f89668763154475c42738a5e14020c9c57d05b213b40c9865b0d0e1a341398edb070e0fec29086750eca0ecc1d88bbd1a121aa40a682970e022aca3b2c38707f6148433a852307660ec45de8d090d52053414b8abd0e03154449d42738d0e1a341398d788d1b294c3f38527113e08ec3d087cb13711a1e290891711fe0fec1c38bbd16ce246232dcca50afb0b642768a21142215f43008a1f1d9214a444c86fd134e096c59f460185b213b435b8ec906ea3b642a886188afb1804338868b0a422dc411d80dc89db064c16c8b5109da15f432d8675145e430c6bc465b949a23fc6808a548afb15f4276436986d21062276cb51142223c450a84ed1a02287a276cec90a4219c435a8f4d06d3082c3bf435591ee244a139c1a1169508c620c820b0d6a1a1a0c9c19305b208c41398ec90a420b6c1aa85290ece3acc29485210a0604f44448aeb0e7e21fa1aac67114aa2aec1c383fb177a140c55e83b10d521c0414b85ff13250b6e50f85290d1909ce11882d90326208c76442318326) (ReplayFast.packedGroup 6 0x99404b827106b22d1a138c68301760b442578b5084cb07ac04b8683023a015c01080bb04e2340c376826511d2277c4a4903d1385099650a82db14710476010868303d602ec08e82650b1e1a042978e110a02119c1594265823a07ac3418021017609c414586750d16148434181eb01760084153826486b3025c0f583590fa2270a08ec02103d6025c08e8683017612bc5a882d111d20da44ef860313c1047634181eb004202ec138828b0cea1a2c290811d054f163c340875119de23cc1c9846f08ce00aa08ec0210d0607ac05d8271051619d4345852102390a2e4ab8a2711e2286c1538a1e823b07ac04b802116a20b44145811c85a3255c5138f5b14290a3654884f2812f008434181eb0176107c16886b9051a19d404b868b0a4233da168c28d0042025c68188e9111232bc4ec428d812e008434181eb017609c45128a271436269c1688957144a015c50f82db14223eb416987631b0d025e010868303d602ec20f828d0d720ec433a868b0a4207ac1ac89df13c2025c434435991d20082146c3b10cea1a2c290828b0042047608e8b468517008434181eb0176099c145835908ce33ba08ec0210d0607ac05d82710b1e13cc227846f08ce0a3408e83f8851b2b4c48d8aa9051a3caa1fccfb516910ec6010868303d602ec1388a2512ae289c4788a1b054e287c168c6b9076221a2153c08309c63a74795848f089e141c2a6810d0342072a0f5c1eb136a0a2401081eb04e226d4133904108de113c2f888350d06068c153835905a10da647482fba086270a168ca2512ae1f943f48a1511e2269c50d86711e563afc17d85bb01ca124c24885e705a21aa41d08f0b07f23cdc08d86c0854f1a0c0f581a3004209c44da8267208211bc2f88835054e0d662c78ef713be25247da8681141a26e2153c95711e2286c2dd83450ff107ae15380211d92148406e86870d06064c0f5838b0ea107ae0f582a71d92148434286b500420d6427283691501139601082a70d6a07ac76485210d0a0d641b4855a86b32884272895683d71a0c0c98ec90a4213e41ac81ea89f30a9c34184f9032507ae76485210042207415388911f1e07ac37f44f986ea186c32342a78d06064c01080571d92148415384f9095a16141c587510b2e1d9a256ca8107ea12b22c2c55b0b0a10367fe83f5081916164bb8aeb13b1156e4b58aeb138512b648b84ad157513e634181931442255c50f8529113233fc272c8cb134d0a9e76486830326015c27282a7137621d429e85b715d63e5c43f42a78d060a9c0c944e58d06064c7648a1f0a522264153c99f11c909962c78289105211bc2338a4715b6177c15382651956264a257c58f0d0214bc708850108ce2832138c58f04e1108e1448a9110510a76144829c883f20a43b48d1b07e7119c1c685de879f0c2432143018cd62712118c36b0bea1a0c188831705be0974681853304623a0420f82ca84bb0f2403a82ca846314cc38e4135826a05420dcc5470a9a1db42b181b8823b254c3a8407f8a9215342ad8726804308c445c825d023a28745ad8231023a163c010899b051240942fb8ceb134a287433a86830ed2014c584807f053a39c4087c9270d1501fe010811d04ba0edc118858f13360a2481285f719d62a8422789750b9a244c55789911e55008608e8a1d13ae13e408e897513ae28741bf825d156e19d455a823109e64094227869f0bee008453e807f021e32942908975073a41340b887ef1155043e1a68aa106fe209441089131e5616ec7ad8ebf073a130c272826904d60fcc1f88493021e1b9a03fcaa112ea287433a8aaf13221a2c79585cf06a9008622789d712ea01fc18080210d150c06489868b073a148408a8585047622aa03fcaa10d062abc4c8868b073a3cac2578355124e043403f88d0823b08c408e828908460c0408e82310b1e19a42da84f3089e1dc43268527053a2dc444f83cf11451dc61c5879c8847047411882890602097408e823109e6409422785f7134a33ac211877111ba193429383bb12ce2dc246ec23109e609741d283ad1e82014c72883370d8e3c423b8c97f123a233455544238d06113c46e864d0776249a180c11d04620a244ac811d046213cc812844f0bee0c041db8a31075a108c3b846ed94aa1bb45084959823a08c4144811d076e08c427990250bee269467588dd99a60eb40298b091d55233675f864d091e39c473c43018602110c73845cd89e6163c66983a5075a3d040298143066e243c5bc85cd06c216a613d841082af0a240ab411d84ba04742d488cc8b9f1a0c5798377141e2b7402b903d0fcd16a62d485270a4208c412e811d0b9e16d446e895912c23bdc13390250fde259e4d08091114525862908a2516e221a42a8909892b31a0c5798a0f00ae0f3c3f348dd8a42289c4b08a868b5316a44d645cf8b9e23364a489c3134e1f4604889e08b9f13dc13384f3089e42ec485891d119a024447845a98462328c13385ce8603281c439804f1685047608e852104621a0c18085a90fa224844c647d189f213cc812869f0bee113c2908c15021a25bc0d08cf715ba1a0c1bb8057165a1f9a2d4c68316dd0c0608e868504ba08c4341830113be263478089e10d7208ec1e08f0d1e1d0c06180826709ef3d9c46e43018a4614842799025089e1a7c60a90bb11a63be448e891b047627f4434411d92ce))) (q (q (ReplayFast.packedGroup 6 0x28b208ec37505960b24310833f067a0692087c14b074d007e062828704f2007a084c5bd16aa29a206ec38f120903161d283ad02722b6a00fc01f15b60e9a052c209040a146204bc38b19a602442108ce681230e2c6698ea507bd0086028802a802b0e3419840058d0600840028097001200542fc821915c6394c65c83bb0cc61644227893b1de604342ef81810a4e13f200ac021012e00143418009002a0a7449d84230302149c1384015812e008415380910bba257c04b8021000a0054555808315a608c4341800905120294543903d04ca334c00583bb021a24ec10781cc814b00140108683012e002468d841f0cc606044e988cc802b08c433a868300120a242fb8e0b0f8e11a42d68181194a3b8c00a40918042025c15382310cea1a0c0048005159e2b344bd8091154e0294062893b1dc62acc20f907f208623da062c2310d06002414483bb19a609941c3903d1ef22a0c1f4890e814b0a2455e80c509c612ac1dd8f2b091e334c2278eab04b1024604b802104620014341800905121f1c1c78d1b0121025e00280210d06046c04b81a30ae6064a04bc021000a025c05285f110260a245eb85910cc60ea406e8673197204242ef87b88213164433188730755037651188b1194a149c2908765156503165118abd195e22c204bc021000a046c1378005014a043c0108683018a19cc1448bd70cc6025a062ca23023a2af2052c021000a046c3418193014a04240a680c502b62b144bd8aa709f62acc06e8ca4818b04243418193018a056e2c6860f1ef6279c2f540c5958a2af4553858b195e22c467f8ab308aa148c062414d800a1a0c0c9838b00420424052811b04de23bc55e8caf116233fc08ecf7d1565046e2fa8bd105020dac64f8317058a0b0c1dd8074821f17cc2348eed136204ac32d40978752043a00ac93b0a42046a002c015000a008411888e910c900160028097002a00844ee86730d16037629084d70a01025e002802113ba176c4ed80150be2204c41a89d9134e32bc09a8888800b005433580210d06001406e820703462034084837f0efe025a084ca210bb6288a06ec005002a037433585f119e600844748a230f5a284206ec015004203742ed815a800b005401080050212001400a8021040e04740a685db04b612b20a6c25b012d029601086fb158d025e55e8a83081a3b2203fc3e71ded001600288e90029001604b8015030617c441a814d0ce6255c4788a1b1126204c04180a5005606544118899022a0014080807e832b17c44098015106a287c3458529026a226204bc183029a19cc04b4183829a176c00a815b91d228820a6c0150042288c1bf8929004232945114109821217d41b58f39050a1fac18b41098bea11a479c4097864e00560108683002a042405d886504620604142814d054e025c1a2836702b617745698a8714da410a0adc0210462361454140978bf2025a0a6c0210f4208c208dc15b0505042600a80210d060424103811b1566176c0d18ab082371a0c0d180210d0619c408d85db0f29046e7748abc821300542fa80210d0604245598a1d06d6176c55887d71ca60a1435b85910e320c5c53e825d15f6327c7fe8ca505860b142a881831605042600a8207002a008434187d30bb60dac40a8e53050a1c6464f82c3058a1fe41e4819503060a0a04bc21b062e02541a14091959e25ec0488a82802b025c2b9801481bb288c5a08ac4802b3b240108683002a277c43289dd13ae269c4c68f01112243544e140158042005411881810f420a9a00ac0151d921a14290802101ba04245598a1d0ca2176c1338ab1136217c4473834314fa012453241098516256c4f587a1122d005676486850a4200843418add15e6249c1bb83550fa62bac1bf858d0bba3b6c7db839d1f3a03ec08d8ab71042209477b826704d22f5c141814d02b60ed43e385b9154217a42498014812f008404b810903d6277c4ee894913720b4c31f8b9483d71484010828d046209941bf81811f3a0a9c49082b30bba257c56981eb150d0ace566897b03d62a0a153c9190bba2472146c6850d06064c0d1828b12ea294c50e8fb515690a2e27b826713622f5c2278587182a13c41cc865684e33294118426594ba177452c423194461774513409780421a0c0c9810915ba263457987e7124e0ddc04b81eb141e27e40c08e790a46177455e41eb86fe3f4204bc2d30d062634579837f06aa1f4c7bc8f9d0bba16341f58ab70bd6025c5074109994a04220c0cab30bba2ada084c0211e8e288a04bc5ff1ac90086084809700421a0c73a8193071603cc1408fc50601042604b80210cd61a0c0849063117202ea084c021012e07ac0848265030209c41338683017608c4510888f134d09c6010809703d6042413281810d0602ec1b585f5062e340c12e41818bf2086431e883503010996341802103d6025c0c9858f0bf2086431e8e43106a099c51b8521194a0992084c02103d6025c138866b0d06203405d858f0bf2086431e8e43106a16ac5878a37005624fc21484ff021109c604b86831172064a0f5c097117207aa132c9a70de628420f5c021012e047434180bb032607ac118c681149e08c42ff82671dee0bea0f5c0970d06096c05d411d8d0602ec2fa81930c4623c450f873f142a084c30c855111b1025e010868303d602ec08e809705120a3204bc02103d6) (ReplayFast.packedGroup 6 0x1acc056825f11fd023e66982d880a3014404783b71da61ae42db8051076e023c3d78ed3066608f4067855d1ffd023e048808f00a1024604889d50122320402883b7012203141ab80c7045e150c1448d1b0ed2139433080dd039e230a063c051076e0244062801d023a10bc21b869f018e077c1008411017e0ea405040c780520d5c09780d708f2031a08ec051076e0244062801d004e0ed408e812f146206540ef411d80a20edc1ab80d706c20a2409140d7804e1a041ad409180a2015c04840a79fbe12e42fe4091876e3ec416c406593562fda028c0a700ca1ae41db805116f210dc11585dd01220e9c330838f071a2b6435c83b70bae1224257409180ca014405383b716f21ae421b822b0bba09e425786810121014602883b700ca0e9c11e8361014e0e3c2eb80d7084a2d1435c81a481af198435c890f086608ac06785dd090e2b62028c065014e014421285cc80a30d8403283b7047a0a2402886b90ba2243c219822b019e157475c81430202422416c40a780ca0edc05383a50cc20eb435c8437090234ec048c09115b1029e1db8065014e10941b086b90b06157c2e240a786c20edc1d683a500ca08f433086b9086634ec1158ad9019e122c0914065876e3ec403240918cda0b2c1d1879d0b860b22032c0a700ca1adc2f98f8280cb019408e80a7076e035c1d383a51a36014413c80090372073404882c90bc21d1a048c3b701ae346c789836106e60b640488fd9139106e62a189271911035e1c5818d076e035c0dc4157896e12e434f85fb095a35f206bc3610245019605386fd076e01941d890490256047406b82790bae152c6b684990971035e1db8cd301ae0b6208ec0a702ae14f416c40cb944e160450d40a7876e3ec405340c3960e1234065851a814f029c0618361023a0edc0918289001202ec2ca8c8683130e2c16c4123874a0b1c1c682aa814f0edc29e80a709120624091818d85120b62091c53d076e0eb44398122831310343a8838f071a09c2053c53d023a0edc0c482d9051214f434083ad074a0e3c0538359204a1b1c34f84d7031a145a0c4c0c3076e10343a8838f071a09c400e8189055a261a0c4c3b7081a1d4434086fd01ba14f41d684ff024713cc16c40c3876e030c0c48b45024506261db81b907460a2413c82c90bc20b62061c189023a14f406181238ed20b62061c66d037201441d18289138a048c2a18927018506e61db82ca83130edc0c483ad04f20e9c1c786630cc22d141d68507109a06e20c4c189076e0e8c1654189825604fc37e83b7074a0c0413c854a823b40241ba811c826709ec19b411d876e047409986b7086e10c40fd8411068219142f882d882671adc21b843106ca2d1409981891a76186424381cc8c33158428c45e7806a0c8a08ec6b7076e10c421b81fb09e2047420845dd9a7621ac0af411d876e14f408e45db95aa26a456b45cf81f2001a061c4710185173635c85590b05032e0658e2a87cf3c241f345c599a610422dbc209110116a629385c484a704f4129433986720b2a061c0bb0185165656b8aad09c62b0a2c9ca6708e9096612c813f0535161613d844307f1152e16484af0e2e11e435c854a8b03138c50f455b8936033a040c0811165152e278842e8a4f29b442a43f995b60fe20b6cc4302da2fca291c0bb116d13ee6438c7f094e2eda23bc89f1d8222621f3ccd707590ee60298476844f0ee435b82bb07ce10dc2188b45044e35ec3214481874a0e3424044f981aa35021dfc3b9198e3eac0c583be89ef39441d644f1817e032412044e58bee119477a427f909a110c13f847689af0d042d444af859211e42184081810222d210fc0db043d06960d285828903120421844ad8bfa220c25c44559c5e37d409f83ac847b1ae411e43b189fe094e23183b080cb140428184630256094c0324205840a326463586311925107e336838b0cca103633185950b2e0fe62ef83a687d7288c2ec8a20810322c443f8081115d09261d283a700a209221f3c1871f0903ce7fc84ff01e50b0616083ac879b19f44e743c58756110c2a6428f84361a541978cc2837b1bd40de8d88821f39dc087419f8e2a067a0a0c289028103ce14780f31de62fc42378ada876b071c41c87c68763094c1d343ab95f215221d4c46515fd0e661668de886ef21641b4ce9b0f490d6e24483598a8624121abc78108ce03121aacef1161202aa1a1c8b9050a17e453a8310857f0c7c4b14117822e234c46f414f88d2382a06bc0d70b263bb2079cfc5057e053c33180f280cf0e2c03340bb8d0602ea072c0e513e50a4e0718292867f036c1ab433d86662732198c6b31d3d0c9e013871a838f16440e3430980f227d217dc3db12690b6e02c86be85a319fc37c42c386422272007c1e9001d001e0f780068527131472740c585260312160c0531ca10ace2fa8622854f0aa41ad82c0851b225c856428b862e0c541ad82ea85070a1c7b4427b850e014c1d642718bbe175c1d6426f89120372129c38d0bbe094c56d42658c062f9c31b425d8b02334a118c005081507361dd8adb0399081e35d8ea6840b0f1431741eb84f60f3453441cd962a009403241b58b2a11320d2c2090e7506561848f1e80cf0eec0338b4483271d5c3624183869a16ea0c0cbf702da2d82093c1270f39056e0da854c829b008c2a5414b93a20a245704139836e)) (q (ReplayFast.packedGroup 6 0x3a540284081808600b42a1842309d9019e01680671e2a19840408d0d013a331430f409d80ce14e4040c043005a019c14e84ec80cf19b443c802d003e019c1d28289008613b4221812a80cf198406e8879005a007c221878102d2187c330884a805b02041c5866d005a019c04e8449014e14442a3409d814e39c4040802d05062d1403380a7015a04340a08cfd105a010c04e865f0cde19fc226844f015e062c0bc85190aa2055c57990af141d055e11884fd030102be021802d050602044168067028202b404e80a7030e151c28a819d1672025a053c0ad010200b424c8066813b0e2c3368fdf1c3a02bc04b80bf0d4202742f980a6815b00b404080ad02ae019c2238e7082af00b4040814119fa11c40338b450716010c0c3815702f2408c28c844d12661514395415782ae02b40c386b5010200b40338029105a0e2c021818319d2196404b82c911f217820c3c02d0a6e02b20c1c9330451055e0168081028202b46698267105a010c78d84bd1302247c5568a8903062b5a056c0ad1f360204016806700520e2c056868d0bc233f40218b4519a620b40c4818b0576061c0bc86430bfe055c5799043141d055e0ab8341012d0626040802d00ce00a41c580ad0d1a1784021882d05920d8c04b40ad805a02b429c8f44825719fc34840ad810200b40c48141008604ac0564189805a1a34040418191c22a52040c1811e26198c729802d03023c4c3308485010106060c08f45030214e40164181846228a427a8a5e827f3ed458b40f3830231da047c211041e2a5a039c8c50426229a016c043005a03cc04880bd00e6023c0c484f705121a6c09f4189805a03cc048808f00e6062413c85010b0a39c20c4c3a51f8a19841138500827f13b41c58b450afa1caa079c02d0ba203cc669827907163c4c021813f012e0d8c099413f81e6334c144852301e6334c1448043097a247c095888d1511023e079838b168a334c1438f13011e050c0808ce682670b2451985e0825712f454483f51451048e1188a7281e700b42e880f3031a0eb2079c0f30ba200b2079c0f30086102404082891ca20b044cc84f30c3e08c4087ca730b9231ea079c08f0a06023c01680430a0203cc2e884ec81e70fcc756408f8a5e00b60218231005a3c4c330838b01e6023c34c810e811f00b47dd828101e639440258f1307161984047836d0086150c091861f08120732091cf1307160e3414082a7079a0bac7d040f3805a3c4c140838b0cc2023c1c68fbb027e177c079838d0246198413740f3805a03cc29881891e25020602184ec805b04ac016838b04b900b60958081005a0e9c33080430d320146118810e805b010c2048231048600b4048804520ea03bc72882b100a237fc49389ff0f0a2862028c2311cf63d14493820500a100b60218231005a37fc087c927081229cc63b402d808608c4121866d0266055401680cb1902331408782870286166433f89fa821f0e947288661071e00740ca40cb9e32221a040c12b0086150c0b48c81021e0eb41d38287071e2b6c0d2809100ea39ec7d7824d0d3e020425f827f0975020604085270196410c0c741cd8a4e2d4463d41a582d2010c3ac81a4821f04ac2a18c810cfe19b40e6809100ea011405e8e51021e0e8c47f832b1f5e1a7c25f844a839b04ac021816902660696204824316a2171c23b88b50c0622ca099c043049238ac1d18133059504ae09581a500860e2c04b8cd3017e11541b18279039a178416441a5834a08041d683a70a0a0a1c330838f044f243456d4201808604ac0d28dff0402081e14484ec840304fc0d283a515b6198406e84471d5506e6450889b070e08c4016888711423de446441a58372010c09583ad074a13fc33089b11a1a13b2095c0430cda06941c58cd3168a025c13c8289050e04ac2ef80bf013a080402085010bfa2c8c6048ea6840313fc1008fdf093217f4753868f0d75080625c85fd0a62081a0e6c681083d069602181a5051207347a284ec839b06940dcc289008614c427641a5874a3f14330838d04e206944868500834b0eb427f8fc504b214c416c4195920a2c1c616418f950229ec5418a87031e29f2047c66d012201d407780bf011d05a67cd8542819728540658a1e82af1e144ff8a148267032405e837a825f2cbc6cf83e08197032c4f48a1c82470ce4593411d85a6183c2f540c78b7a156c58640c596ca308c0b48bfa80a3268c58f8a791f6a292a021c04300a20edc11e80910dfa2de429b823b05760ad41b08921075a0e9483a8c2d05e6157c4a840919c5e37d402283ac80870edc021408f99860c3a021c091011e014400f80c5045e0efc0978a310e520aec158842f03be174c1f480430932151c2a8871e818b007c00e805107ce37d405f80bd06e610bc2e284110502015a048c7cb00a2335c1f382270759023e04780510cda346c14487690cc2198c1c688a90122062c0bc851d026616ba048ccd7008a23fc6fa846706e615c42d8408f9f62023c5a282d8811f01440478fb10576335c21783e901221a04056c0bb15ae2144568409180a2023c0238279074619b4048818b162a05e4224851c812319b4028808f008e09e41d182bb19ae10bc7d88df51b3e02fc05e80c1082214f4004809107f212342a1851c81233ec470e8fdf02ae02ec2ca85da811f014433683ad074a01143308663011e) (ReplayFast.packedGroup 6 0x2f6a090cc0f16b2120c0b78e2b17b502ae09083350155048610d86e51f8500a60148e6b1e3a040414287c6805300a40ca809b0bf20a1410c81890516048452d419588ca16446c94029832a00a4013801d06a9065604d85f90976065424b8235044a17e433486a10af22d5475e8215120d065612981950cd2071c35d8ca8838f071c0c48195013619a40d78b5503ba07f4081867f1de2133433285a70435094e4df81a2813b084c20e809d16410946166884684930f542f5423d838203e403c805f09a60c846a3418b831608ee27f8c5a845f2514676894682d305a44aa4229845e08a40028ad6845f08a42058ad6845308a450088b48453289c005822913c1030e298867f0802140c23380c3098108a64ca8f930aa62ada0a5c3c70295089e4d3826d12ad0856148827d0055084607f8e1d0e25083602b82e6840f09540058294840b4214133879b140a0dba100c65d07c907ae233846f1419073649f872a837300c474541b5806a01b46d380db1821061e0ef818703b906965ea8b5302ca2fba0cbca89123e22dc38089e2832b0d9c142821a831f30f42688c44831b3b146cc83128313086401582910f8d061e0fb84cc830709dc187418189c62a920bec5f1102611b40e3802a82d3263c08f88da82af04ec4978506829714fc66241419dd6066209fc4e10c8504ce16f895c8157316405540d78782035a095ca15024f2bac4b541238e5a389208ecef71435046e2c4826d0b4100b61e3802c8217252c085410f866a2cea071c0e308fd042635b82d481bb2c242a340d7845e10da065c0ef062d031616b8a430c8502be2998504815b2c2c49e8213153502761a28a0281031e643bd40738c0e1ab200fc43b0bcd002e005808100e63ef408d400b8086007c1de800b00e60204144823114e62f5c33185870be23ef41dd814b013a032c05680af111a250c08e8940815f223446d40ad94262904821409d846225c454e8a9f023a2942040c043003e002c04083bd0245020606280731012007c1de800b046202bc06b809d037602043f88a130fea29144b28a490832083410a82d3082e27b47bc83470c220e246a38c06810301cc00f83bd0462035c057862b01ba020420c820d042a0e1c33c84170d521aac19084d518a635646f4807b02fa02b469440dd803e002c06283bd0462035c057856512d2106410682151002201453b8679082e1aa435583470c221d8204ec0d7015e007c1de8231013a223447e409d81ae02bc00f83bd001608c402183bb013a22344a18f8711b5035e00f83bb077a08c40058043037102be0058073003e0ef40218231143229441c380af04a22f42057c043003e0ef400580ae818b035c021801f077a002c1188a7300e603145888a6b147e3e1c4cb82810bea3aea062c0d70086007c1de800b046229cc03983bb018a03745e882cd1a0e328444d40dd81ae010c00f83bd001608c45398d07003e0ef41dd8231018a23244438fb51135031606b8043003e0ef4005823114e60eec06240d78086007c1de800b046201cc54f8a1914a2035c4b8839917a1035e5398a191f0e2942056c5890cf21aa46298a990159031668388a0815b16e42d0408f811e02b410b893681232a7c4a18d351621002e04880730016046a048c00b01220e2c16b84db09c2151a052c72b014a0f82048c00b071601cc00f8043173a031414485f110260242062c01f00e6031415c8642818b007c1de8043046201cc5ce800b0716024406282c506c60a341668acb15aa035c4f640c5993e0312048c5e1012203743b740d795aa183c56840ad914e023c488401595123f04514400b871619b400a80ad0502049c00540ad8ae60056039838b003e0eec33680ad002a0a041b585f5062e01d42a782c4802b010c1c58073015a1874146801f07763a941728cf50ea20052056c073149e010c039838b015a17544c9859701ae037606482e5112d035e32c8642819b0b3449540c5854a0a32057c23115d102b61548cf10519027648488a1111a294204bcec7145101ce021801f077a08c40394091819a019c32a407395ae2a24514885f15a90146039887c805b14fc6ff401f808619b40168051013a007c83180970716334c1b180bf04f2065c0488132803f010c02885d1040e00b402883a50cc2007a053cc89184605ac5fd409d813a029c1c58cd3168a00b478a812f0086014446782891e26025c05f80910ba200240628522814f01442e8809d0c3e010c1188409021d02763408051005a007e7388559003e111c788810880a301441c5802d1e26015a033c0cd12010146016801f008600b4028809d1a1a019c3308a1680cf37fc68680a702d101460288067015a149c021840918f502b6028824c814f198478a406780862d42028c02d003e00b402884df00521ec403380a71bfe3434330867d074e3f8c314872f1261029e021809d834613b2033c0510912187a028c043005a014403388d5003e071c2764081827e2672033c02d003e014403380810c3e19f41e6869f096e009c2228983019a1cf40f5408180ce00b430f8081013a3c5433086630a8e13844c1409d805a014412980d7003d020601681b5003d019e01680510932007a028c0511f3601446408067005a020400f81b50c3d0206682847080a300b4028829d1e2a019c0408663089a007a040cd0308e10146021802d0102)))) (q (q (q (ReplayFast.packedGroup 6 0x30dc18f80d303da07c46028bf30a2630f40728e550d9a1cdc3e1812081cb058459740d396b200bc03b80d10fb5022e61c803301a2082c0f3808b16b203bc61b842f063e034c62185090a1a30f45f9800d01c7058c5ed800b0206062a069c08b16b203bc61b8415063e079c0388ba3188202f42b680d302c205c40b58bdb1c562fca069c077100e13e2045c1e700e22e8c03b80331882034402c802f010e310c2b6817500da057436686d30de21d0c383832507e21c445d58f61180a06ec5f983dd1cf901c662080e701d603a45ac8c37181e10540f3808700e2310a043c50901c630f2036c56d02ea35c40ae4033988200040438ba301a630ec0198b33099213142618c49187a30fc28884b31fad00ce0438ba300da310c0458b5901d2303c0ba8c410ada03ac61b803301ca36da019c0d31876021c5d180e9181e022c5ac800118822ccc001803100662f6c6148105187a0cfc5f98515042104160438ba301d2303c0458b5900da310c00080d10a262fcc0f289c081a701b4621808b16b2021c5d180e9181e05d4620856d01d630dc0da86d30dae1c1c3a78271016a087c2098415111630e2043c08b16b201b462180011882042c61d808702da417411a4087820a030400080bf010e303c5738c370116034c5ac410b820a030400080bf010e303c5738c3701162d6408580d381a60bb417a82f118523a9461a410b820a030400080bf010e303c573808b16b201b46218c41166605b40b98bdb01fe145470e871304dd04160008c41093e0972043c08b16b200bc0368c43000231042b6815d02ea1b3c36986d70db61c1c3a78711180a021c2518120810f3104068808709ce130c12c408b80da310c0008c4101a2039c0768ba3181e15b40828c3b094e022c1128c3f0986048c3e4408b81ce2e8c62081051876129c0458c3d00da310c0768c0f0ada0004068883d0dbe1b8c383874f09ce02d46c8816b0a262fca082c08b187a03bc61b800118822ccc2208b07188e39a431981fe8117039c5d1806d18860004620808b1876041424f84a31afe30fa082cc41098a03b4607806d18860004149874d0e96359c3a286db1c7603c60738ba301da0414607408b81da303c0738ba31882129c0c4829280db3104068808b187a03c45d1806d01de30dc0858c3b094e311c319818907ed07fe3218228831332f43e6410b80da03b460780ef186e03c45d18c41011630f400080d10092042c24f84a3187e110c2a28473180a13fc0f18bdb047a0624624410b80da03bc61b80f1174631040458c3d098a03440858c2900721b8c3a780e509d1042e036800116660124285850d15ca387439086650b4e392c23a852d02163c1c0db82d880db03c45d18c41011630f42628001018202fc5ac81ff181e2b9c61b825f00d909be61b8c290042366c01c425f893e00040788ba3188209762518c3f094e35fc61d41ff96b2038c62041218a8a30fa082c0d1010e132c12c40f1988200040458c3d01ce2d640748c0f01c7143419f8bf281171424000406d9882034462387250c663d0a000c001188231142b58c0f01da03c41644001988a000461e806d1746022c60780ed01c6097c61f40e381da2d640178c41098e2f0c62080c1093e129c4928c3a811701dc02f8c41098e03440f4808b01c635ac0828b5901de30dc072c633188d022e0728c41098e04845ac80ef186e0c7c18d8c39186a09c43a6874b1ace1b6c04587c3187d022e62080d1017e062401c8c2904aa3a946e182ed07b609740454189893e129c24e8443187504860f48c41098e04143ae8556820b01a410580bd0da239540b0812081cb31240728c3701e2303c02f8c41020a18343b9874d0c2e359c2f64105981e312403b8c4101c618b462340e580ee017c62084c701a202f4190863101ca038c3a68749181e1b443a1893901da07cc6028b5917e6395408281fe80db03ac07382c880432d6481a8c288003310462284c70002062461f844700422e8c07380eb16b230dc190827118921d3424e86d1096609ba010cc451882131c01086dd0dc61b443a78271186e03c40778278804331140008189187e111c0368b5901de03b461b8c0f06420c6c6248c35093a127c01c87bb18522f6c7008255004101b662084c704fa30dc078806c84fb09c43a6827b8da21c92036c0b31882131c03686cd0eb6155a12ec1bf180901b6607802f00d201b20c4cc41098e09743a6874b0da21d1436d8189186e03ac07880ef174609e66078b59005e01b672a815d00d906266208b33063e0c8418d8c39189230d413c8ba3094600e461482550f9230ec02a872516b203b413d8189181d09ee06084410056123466c85bf13f509e607380e916b2303c709885b02c2120c6cf8bda84df0af461d425d9882034427384a3174603ac1378c368003310462284c704ba2e8c07380eb01d230dc1378b59181e3104068800102ea01b6241800f8a1e310a000c0590e9a1d24368800f000201b2138c26f188109766208c45098e034403b825d17e6016c0f9876084bb310462284c701a2030405f825d181e03b414f8b59186e00bc03786d70e9e09be8168c4684bf2d640178c41098e3b7a12ecc4503d201dc62084c701a21d8410588270a1e15fa12cc225187d094e0e18703181508d62898c3c844b06fc10dc5451809071e19d8c34832b143424141898f76) (ReplayFast.packedGroup 6 0x311461c807900261c3472b82ed057e30da009c007187a0034607800102c2003c12081f917e607dc602807903f630e40f08cdb048613c4262805f00062d6406f816517b60adc6918e67093e061461b82c3063e31246b586271ace425a007c007187a131402f8003001a303c0b0800103aa07445ed8c05001e2d640b2817300622fcc62181f90026091c0178027187610ec0188322805f07bc2868c44804f104c5ac80df00f22ccc01384291cc630e461b831f0d91009e02780011c3612d461488d71e420c1c00fcc371a5630d2009c003001a303c0ea8bdb001e2d640b98c4301be07446028007187a131402f8001166615dc2bd8c450d4207bc0098c3b009e386c25a8f210142008461b83070da21fcc61a40138006003460781d1180a07545ed800f16b205cc6218577188a07bc2b2816517e607e4018800701f201e461e843b01be131403787db17860b6c36b831909423a243a789f1187e13ac26d86091891003e7028002800f000c0b0807500060034607816100022ccc5ac800717b60adc0ea8d230bf6003c0b68e03196e07dc2a4400f8096075472c804319bd001e5ac816502e6003c5f94003801a303c00181f703fa1522001c00317e600346078007188605b40b38b5919ae2f6a003c013187600e40018bf300b62e8c06c800d181e05840008b3300662d640b28bdb00a6009c61c801f047e133403081bb0aee15ec60286a1188a03f42638007177e30fc61a8443065e0c0c4a782e6803f00040b0800d181e004c61d803900062fcc0198b5902ca2f6c01384ff005e3b4c00f402f80720034607842d00062fcc599800102c2004c61d803316b205945ed8027187207c402d8ba301b209040dd81cf0d42301407e802f188a131c5df8c35065e0c0c106402f81b201dc0008509187a13145df8c35065e005c0d38c49187e0cb436c8f48804f0ccc212840e8007003460781f902c200040af8e2b00322f6c001850f188605cc6fa8b5880072e8c0068c0f007200bc06c8c3d00be003460781f902c238ac5ed8037165e30140e0815f01ea009c00c8025007e30e40f68bbf186a0cbc4a78002807f1094033883680730584000884880272e8c0098039068a2d6402c84a7007603640068c0f02c200bc15e8bc30d9e1b5c36885650db61d3c41e869709d206ec176862b1bb20cf40f08c391e6e066c17b403980262d6461b8ba304f6129c36e874d0d2e00e43a082ed05e230a40e38c4880272e8c01f8047008a30a45ed8c470b3a129c01d800d181e05840008849005e01a4385873320ce004c2304069894e03640068c0f02c21b743a6883d09ce06ec0e085650322301201fc161000237d2017c4c9098e312439a8c448027004c08c8274801b00bc5f9816317b600345ac800102d61cbc621402f82c22cbc0068b5902c200bc5ed817118862f6c0008033041638bc03a800b03ae311c614850d1876167401f850f187a063c21d8e4d022e117a019c049164e0aec424402f82c200345ac80011aa10036105806902ea120c621850f0019007e0058144801b01a41058175188606540c78c3d02de2f6c24180ff01b60584005823b187600d46f08e4c800701dc1718dc305da3124042832d0db100060008c41000630ec006801f16b2369c36687370de21cb43e68c3d0a262fcc7148c050a8a1f2461f401f801a000c61d80331882034405e80ef01ce03b400f8c371746303c61e8077094e14242898c4317e615b402d81e504a60b0c5ed8c49008a00bc36e86df1ab61d543838e290a56087460284ef037639dc6ba402f806619846208b33107a39b40dd81bf05da0bc46028c3505f641ca006c00d01da303c00f8c3d0a12144c621816b17e5007e0018c3b01ce2e8c01d8c41094e1f3439c87450db603c2006c003187631045ac800d003e30f2006c5090a2605b2001cc41001a02dc05a84c5098630f461f85090a26310c5f9800300e22d640b6802e80e330e4220803301de03b4024842f127e2d42017cc470066198c3308c4101a2030405e80bf16662d640388c0f13e22b9c5d18c37005e18cc4e08cc101fa0bb41788c0514c630d2038c0710d9a1bc4714821a80e336b45ac4003988200342628c3d0a262fcc2848c430992312406880e516b205b40458003181e356c2b68705054640aa006c033188201c40698c430a12143461e8bf301c600345ac80871776303c66a85771c52301449683d9045a08cc5ef400d81c630f401980d1018202f405f80ef01da30dc60781e5001a0c8418d8c49186a09841eb82e31d8a096c31240e3806603a407680e3181d03a60b08033017a02fc5ac819502ca2f6c081805309fe050c0a382330716101a069c0710a4203945ac80d302ea05b40b98c0f1a762f6a072c5210066198402480e90a3a110407240e981da303c0738ba3009200cc3308c41020e144c4828c3d02f22f6c0e180371d1a30fc22180e5927e3482069c071006631045ac808b181e15b40698bf3020e144c5e08c3d00a62eec38387310a5613bc07281e3180a0f6469040e59b2206ec005814881a7022c607800319aa01b63698dac8007022c60781e500663104068876b1c52000c6028f3d082601b2045c033018202f405f89f11746395436686f101162fcc7148c05125a0f64119909c811700cc0838e5d0472222a038c0c1017e30e40388ba30116303c0768ae716b2)) (q (ReplayFast.packedGroup 6 0x12c55d8047150202ec5658d0907d20f0c769404b80963b4452b404b8aca011c54080bb15961acc33382290dde06042b7804b05a22ac2025c525073d011e05d8acb1442011c005804b0c02245a029c5511d79012e4ed81bb1f260434783907a808f295c1f78229144219e41c380471576105c20c86a90d560d441a482170c160ecc51d83d0808f3ccc16c40458016276a01fc37f20863ff477b8ced09aa07a480b403b87f60dc201ccd310c6a12842cf40358d4e154431d85e8806709b41a682fd0742070c82640319eea0c52017c54d09620f12013d09500ad00966d186128037002c4f140198c1e277a00bc4050869004e00b80130d6a015c00c85f3005e00e43be80170d6a0064017803900260094018800b00ae125c0be86b50046151435786b70462006c422837d0aa2123c01a8ad10cee1aac1f483e3059a08c40198e97004d00e60468a8c806b23e444280ce805f002c0174033953629140568fc08063002c00c8507005e012c546402f803217cc01784b68033004c00c8463004a11ac49f8301003211ac005802f006100662f980330b96005c01980130d6a015c012869d0be612ec3be80eb0c863f8c00c83911389006600980330be6005c35a80570efa12ec075800b004a05f43218fe30b6a17fc068870d006a3fcc35786b70d3a18ac24f80dd190600ac2a88039087211044e28231052e0df40138019007600fc79185e8807f130c24a872d1b8d00ee01d803f05de315462b8be103722d7201fcc3116ae30cc0dc8bd8803305a400c403b98ca319c5f181b916bd00d600b80330d6a004c012817d00ae17cc6788035040e00e625d877d0e1a03ac162403599e2006c02a8049171900ce0058013002e1adc24b802f0046006c02a80490a8a00cc40b83e28067082420786591bc900c600980170d6a015c2f9877d1fc600c2012c025027100be00b86b7005e008a018c5f3083612ea017c563093215140e64017802617cc00b802f03621a8432e8ce6805f00cc0188017002617cc2a2802f04aa3902018c013006100ce00985f31f06008c018c5f30fc1005e01880130be6005c3f081b1040233ca018c0170be63e0c0118545005f080435040279286277c7ce8b0080330e7411740178be6005c00c85450d4219b401140198026005c2f984990a92390424b864908ba098c130801b0ac62bdc0758751140e2a3200bc5f3097623ac00985f31b8a1df2009c5f3004e004c0ad801906d600bc18b83110126005c322402f802617cc00c86a1004e00bc18284ba805f0dac32e85f306260f7c049883b0c81006634e80130062024c0ad802f019e02642a681b70032271430e824d127d006600c80130062056c013802f11aa290c704823115a215441e786770bfe1a9a017c0131cfd0066009803102b6024c16e8e7f019d004e01385f30a8a125c009802f00321a82017c65d06d624cc1f083e515be024c017401986d6004c24c85f304ee0c5c6aa809905be00aa009c0270932125c2a285f3004a00641c98b1d12660f9456f8a4301260c5c54680130d6e2252009c0190dd6004a013c0270a8d00c62f984ba805f17cc1898317151a0b7c42640278016008a010c2dd08060f8a00fc6930cfe14d42a340138b2621ea008c67d0f163f1a007caf106a5001e5398c1680073e4c4f14001821a000c2778007188600445f9801316b200044568131033a2454105852b0ea61cc437886d31c5239540e24001801e30f400f84411882004c5ac80df000e310c0088bf300060004599856d0ace303c62284dd03fa2c1c66c8021180a38a466a86d31caa01ac5d18c2903aa080c09a82408043014c0e78101095241ca00fc0070a01004e003800119ae01146fa8125003e310c6208c0f0ada311c01082bb186e18cc1148dff002500866238c3b18520a6c2ce8aba803f31040038c43001e30f466b8c0f0ada01140008df5188e007c624862d045237fc0028ac2803f32cc3e7801384622b0a008c007188631040078c3d0a2631142b38003115a05e45ac8007188631040078c3d09de000c2898c450ace22b429581770e6201b4607400f800e310c62084c508f6000c000800f17e614642b18561019e0c641258c0f19ae2d6406f86e9120607c46028c39039e41cc2018244801f001c6218c41001e15b469d8c0e801f001c6218c4109de000c456852b02f21cc45dd8b58801b1f3401d84a70281001e620800d093e14c42998006801b14cc62084ff187613bc0018001115a35445ac80351b4e1b3436786f10e12066422d8c3d002214242878c450aaa054c5f9400789fe30ec290810d000600042538ba3013e04f444486cb116d000e620800f000e30f42628003001a303c0b0800100261594018823f003e02a401781610002003c0068c0f002600c411f801f015202cc35c84131666000c01382ed196e0c341858c371b5e0082018c00302c201d40068c0f03f22fcc007800302c22d640b681650af62f6c15b8d230eea14bc0a2401f802615940078007187a1314001800d181e05840008b330456009c5ac80df003e00be05185a5093e013c2738c3b094a1d3200fcb33000205840068c0f0006003c009822b004e2d6406f86b90826001c61e84c500be0c3465b8c29060e0c2c00f40279d02381c3864013801e001c61e805f0006003460781610002090412181e103ee07f40fd8413180a) (ReplayFast.packedGroup 6 0x2b0c5058a288033335c6fa80e703b500362008d031e0e19fc29884c1088204a4682800102ae19ac015806f0e263dd434a8025008e030a000cd030cd62cbc00e813b0252074c00085310cfe100428e844100ea00ac389869f0061000600e813d03a604a409d866b00021a044db875103620e5412b8f75062a00262fc82d880030034000801d039e074c09d8d03165e0bb430f801900462c641a1800919162fec5db8c63184631fc27d8c8700b607941908aee80470034000801d039e340c597861f0b52012a00cc00d000200740e78d03165e13fc00c8009014e012a00cc01d025217e423382150b650036681805312da340c029801d03a62a3c1b38001025200347e18183061e0abc2e9805e801b340c029801d06ce073c6c084350d3e0074681805303a62a3c43082af025209dc2e98001001a118c02f400d9a060074094805303a6218413b8001151e0abc2e9861f0012073c778800c80030dac00e81290e7e17d409e81d302760684681866b00e20c4c0158f2d1d4e1abc02980010a8a008c00c4001803a17d40e9807106261cfc75382ed1a061abc02986b51e5a04ec094802b027a073c0e98b2f034219ac00c83dd147a178400080491fc62122024c23100a618ac024806517fa30941d7805c80cb08c456880530b72308c0298c7900bb286444d8217147d012602e8bf7176231d462f8c1718f6079403b80d5063a133c694401984620b3479a8dc314e628f400c8c7a803b019439f85070092119c4a5801d00ca010c7838f8f00be19ac34081b1166d017e0078229017617242ca817f15a1012603285071e0e3e3c681806d06ce012423a81a3050a17e45978e65046201ac0e88595009602040d2404980ca01a41b38507012a248c024805e80db01941b381b3013617ec03881af005501a6032866b035a01a42fd81b301363c7405c8e6300e101a60d680651f1e19ac03f809500da00ac2fc821505be01a4213831080ff077c1058f071f1e019408485030a423b2456185950ae901966818b2f00fe06c41188f071a063e3c539808300ca17ec04d8f1d030e22ec6a58fc281073c1c7c78af503461aea032c4091e0e340c029850703760bb423a806d00922ec40328c2a80ff3c1c283846703620b62028c23100a101d636186bd05a101c66d08316800f1024003406f805624fc74c406d8856141a006c527184e00345e3401995a229046c3801880d701d40658df480a3023c02840698266015a033c9c907c101862ec822880bf0c3c45e82c480b3002c4ec40558016270a006c4ef04e6323c0258c97001a129c6488aad154615ac2948c9b0a123262029c00b0791012e459800b1112014c45180550b36007c025885f0451012e02c80550b36002c444801f00a6228c02586af0be2410c2ff860f0c8222c415c89b480b301542cd800b1112007c02988a30096217c1148d0d0cbe01fa02ac04b001e015402c86b307863f2c12d88b1045219dc2ec826480b3228c02c822910be226202cc8a300aa012c1a98af111310156007800b111221fc1368ef71131014e804804b846222da01fc3f51b0a10641a8803e808f163c721404582320b3a01ec267013900d62f888130e320dac6e18642803f003c01a8229007a23c44fb8a1f0be201144ab82311452007c4c58a1b142a020c1098b211f92045450e802d113101164df8231145100f64fb81a3007a26fc02b403d9422068c51286af0d7a255c1c08f7911ce2d4201ac00f009600d401e8a1b0bee00a40138044807b003c01a804b093e00f41938047008a22fc02b86611bd901164ab8a250c0618ac508838105a63de41f48b511f961acc1e1861f08622d34626403d801e012c0228a1d144a1a0c3f487e50c06014c325864f0cee17ac2f4839b073a178c1278493007a044c0c940538c063c3c1f48053073a0464500889880a7194c1be83810bd63c9450840358fd21f94478801f14363c2c5128603006a287408f8f9d2176092471b86530c9e113c22b845111ea17a478786a7176a1b0431c849103ea255c1a787f2806b01140258053144a180c00f862b006a193c51a4035944a1a9c2a880350a8e161c2c690b50b5e288c595846f0296043c62c405391e2007c50d8267050a374c1d08957022a16ec04188990c660f1c5d9404b808a00145144045808a102c51440479ca60a1445c85f9176a2c6c5118a25009e1de44954045808a402450a8047143e012c35886bc8097255c35686031449011e0888a24808b286c2058a29008a007e478801f143a3bb4452814e808b17dc0148957144a180c35688ed1429007e08f8f67182a099c2278e0a801f011c0258ab1001e2a0402186b713b628841bf839d132a41ec457837501ad003e5108ffd008a06ec00f856507ea19e4007897900962ac4415882f1f82105c35481e9068e0d2c26a800b118e38e2022c04b1562245c3d08044803f0fd400f8a5715763ff40298d01122d012e023801f14ae004c02580470d5e0b42007c047001e096c540400f801e012e1188aca801f28840078046803f0114510801f00aa2a0200fc04b003e22bc1fd867907022bb47a6401f808e3ff42a88539003d0156804804b87960b62023ca21008e2a0402a89170096154402189db1d7a152452b81a107f635da02ac0471502010c02a89da8097012c0238a810086276c48b805581762b2c7cb839e8097))) (q (q (ReplayFast.packedGroup 6 0x19c40034005800a1a24003c00b000e005400e8008800f0044003800d00161eaa006c0090022001c0068e9b0f6900360038009002201e403b800d0eee083c012400d8a820062003c07700f63ac4003800b0032003436a87d8801b006400383c70046002400688590fda00b41508d0d15d62abc290865f1e2e2534429400d9d360022003c0230012001c74d8782800f008c005800d0052001c4ec40298012083c03c8077004b04540e240239e660062004c00d0f1e0034005878d00121e4c008878900463bdc1a687a500fa01ec133826d0f3e2f5c7b587a28047003400880230f110056006800900f201dc3c980150f89007600c807900ee154c0e540159d5e203a008c00900f201ec00880150ffa0f4c40c40158022005400e800900f201ec012804900523a6c02d402980f201ec01483d3102220243e240298f82202452a4025802201f403d8b4f004a3a5c3fd4025802200545a787ff00121fdc00e89f71d36295200ac011002a007474d800900fa1fdc40c87d507f600c200ac07d00f63b5400a401d801a002403c807b0f220f4c3c94015802a0062008c019001a007401280110052424400ac857002a4252014cea31d361e5a008c025003a006400889bf10d900460088019005226fc03e807b1d2e1af443140298d5e1ac442c40118032003400886af06d1004600c867f0cce01f403d8ea1172a17bc41985870cca0e2c0268ea70022003a012c01d003200244058025137e206a012c00900323a8c7998810803b0064004807d00f6235400e88191daa206a00ec01911aa17ec84a801d001a0dda00ec019001a17ec84a90910f463a6c42b40198012207c00687a900f201dc0e581c91d360434107885d0f0e3efc4278eaf00390036006886f001a0094006801d001a217400c87bd001a01f403d886f1d2e219c01488431d46068c4384019801a01e403d801905da015a006c0091e66003402b807900ba002c0178551006e1f0401587be806f00bc2a88b4f1ffa1f7a017c07b005e00dc02087f708121f7c1fa8c50808301ec01b802f008e10243f183fb18a100de01b85490082074c01781d100f610246098bdd00a22cbc5fa81630095014603d8539189e15a40294041805e01dc03d803708122ea201bc03107ea3692018c7e307de1f7a017c00d0cce19fc174400d805e00c400681b1061201e403d8077171e0b7401b800b1dde06c418481db00f201ec03b8b8f05be0b7419380412136272c75e4041844204b424d8cd0806f06c40ed8eef016200a424b8499001a3af40fe80cf07723452018c00b006200bc2fd89bf006e06ac0c6807d00ee02ac02f8051177201045e24051806200bc24c805080bf01e403d87fd1b0e277a028c9bf006e06bc333867f04ee0a3a01bc07900ee01ec1848b8f0e4631745cc8b930d4a1a8c01b80418c06010440d40378ffa29c440c4031937e00bc03c807700f6017c0288037171e31740188b92806f017c01b8050806300c4751804187de1ffa01bc9bf006d00be4df80410452026c017405f80f2017603d805b8fee361c00587c4805f01f403d8ea3005d014e408805180f201ec1e98a548093206c3ff804780f201ec1e94037836200da020c07d00f6215c76a8858806f00c403c807b1d46206c1e987fe806301f403d8840805f3b5441f402b8cf229c2004c009136621bc00480259d42219c4fb909110e1008e03b807b05f100268048008802b002c026400980161f7400a886f001600243d4807900fa015c0d8802113de4244438880d029a1974598893309b2033a004c009003b002c3ee400980f201dc00e87bd1d5e213c0e5800906bd0076707884f00fa01ec39f88711daa21ba00ccd87100900565a788048013113c03e807700f63bfc4338ebf08d2210a003ce9b0f19000e0018007002a19ec738800100110056003800104e600261188ac3123e084c544400784620052001c0011f1e140c2998053048601445e980031736002460c8007183610fc01b82ed183a036425180890dba359c23e40078002140c7c7853300a6090c2838e3d0b0a001a004c0011f1e14cc12182ed0a1e142485a8c1b17da30840f98bd301ee016c5cd80370012307406c86f709460c6404486dd1ab641440ac83fd08420ca2004cb9117a630746108b9b1802173c60d400380023a0400482b7013e02f400c80031c5600741398022803b13fc0aa804a8007002408681370462000c514401980a614cc28080530a6605ec08686130e1e110428c85590a3215442e080010a9a06841188ad110ee0242004c00902a2014a004cf8f00023a040048533033e02ba004c24305b22d14003c231032d0006000800703ba026c1e28506800f00740048d030002055c00c800d004a014c118804b081229cc63b8b6101e605d469d8006804b00740048501001a009423382d8804b00040ab8129001200ac280802f044639ac012402f8002055c0948009005614041d58fd9005e026c1ae8070804b086471e401d803a00242808129001a00040ab8d03004a27bc03785011a0604a40208467088224143308681025e019c28c855d00bd00960378441120a1984052401d9a06003439f82b30045002600481290002055c037800d0a5e3b9c0048d03000200744f78021018d002600680090002055c094800d004a2c6c16c402589fe00342d582d8804708c400ec04b1512) (ReplayFast.packedGroup 5 0x238c1148005003d003600d800d142a006c006801d024d0036006801d0006008c11488d512e609b408e4023803a008c4be885f12ad008e006869f0006199c13680331dee1bcc50d8a110f4e23c2006c003004600a4015826d0d063bdc1f686f3073628943f28a1106fa0e0c1c28f5f11de116422985e50eae0032015c01b003a25f44ab896b06fe19e41fa8d091d6e3e4c6768b052086005420b84191a0e135407d8299002100a6001801d00523ccc4bb402984da000c1d0810d15d6289450f90850a762872011c01b072e0074011800512ae089c7ad8c9d07360fa41288b508047007400d812a80432bac50a401d8036000c4df8229003a2a140028a24803b000c4df82290bf6007401080051435008600189bf0452180c010858b0071008600e869f0006166c4df8229000a0fac39e8a2b0042012a00ec003137e006c00e85fb0d3e29fc53d89c7004601845418a150cfa230467c804b0a4226f44858001004b265453e4023803617ec53d8003137e08a400e8a7f138e26a200ec003137e08a42fd801b003a286c554885f14f5007600e8541000500760258003137e006c00e8021004a008c03140258036008c5498a7c804700141144021808a287200ec0030b3617ec34f82d08037000c1e1869f1f5e000a009d0090005001e08a83a0800708c400d8003000e2a241148a29000b40e400240078052001c0098a5f00ae008475e4013800608a402189e3003a26040098ad507020e7459686f3021a068413382ff15a2409427985f712dd004e0098980803b2b541e5800304520b6445c8605019a2b42003cad5000e297c0018229007628a2003c003045228a400383e90cf23c3c56a40079da60f043708a29046e1ae4003804313c6012c2d187b3132a14bc55c40139d06003a001c01b0006004c2b9800313020074007826d162500760d18013804a247a001c01b0006004c0d182d88027000c48f8a5f07023e7455c81bd0e7e2a22001c39715aa00740118a89000606c404b814c80072b5400e8023001e004c556891f2096000c55c4023801e004c556873f040a2ae2009c01300460b62010c5610ac60084014c029123d00860d8802113de033a014c04313c600965148f971f261e84025810d02a22ae2011c035003b008c00e893311720dac09f80c48047198c729401d8432239c2fc88b90ebe0dac72982850cbe1644188831715f60b74027851f20be200a00cc01f134d00568218ffd09aa0fd41bf841708323bdc67680e103d20052002c005007d005e00286e6802b001480b4011800a415a006c0050d8900264188056800f032420281a9002e07640ed83791eb20f8a002c007000a)) (q (ReplayFast.packedGroup 4 0x44114852710a20fa45a88017059a0b8451290391509005e00485b50a4e08a400283df0cc6394c00780610f6e438c31b4011801200364df80028013000c00688e3045200242cd800b20720062006c00f001a005c00489570cee162482d90431f260fd458284191b0a03ec30b861502c60042006c00f002e0024136800d00063bdc002801d0042006c50f402180061b5400fc9af0095007600186af000a261200dc6671dc1005e004800b1292005c114806100e5005e0058413000a000c3578a6f134e34742ff88fb0c8100260098008801b018408d400992d60024007800b0042270a004c0550006238c11486070b3619dc00286a9003e3bdc5a882670b5a198c4778a84800b002c00480050036277c4ee8a6f1ef500260058003002e08a433385f5001a002400d867d000a1a7c4e188df118229bc446804a802f002c00289df000a269c00d8a6f06e10036002801b000600344df82290016270c4ef885f134d003600d80050016270c4dc894907de002c00289df1f0e269a002c00d003e007434f800d001e1af400d800512d6000c4718229150a0dfc7d98a4d1dee09a413586790c061aa41ff83fd0bee29ec4038a7f00ae138c687890b0c723cac78584ab069e10f400b401d8006006c7c9810d000a150429d802500950016001800d001e) (q (ReplayFast.packedGroup 3 0x242c50a804b1f2e0152000c0070022000c33e80050016270c0048a7d0002003c7e390250b1e099c37981eb14990006003800914fa002c4e18a150002049a004c0070016270c50a80110006265439e804a800f00340038009002a0162006c0070026282c02540078026287c0258007143a28240064007943e012c003800111e2002c00289a7022a00f41d04007800e08a450f8957069a007c009c0110e7a000a003c007001b002c4d34007801a255c001801111c6003c357867d000a09b43798a111182009c025800711e100460048a2300262a0c005801513b9002600480110cee16d4001825b0662149c6a140118b6a) (ReplayFast.packedGroup 0 0x479980028003000c0088fcb0022000c39e80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30173 : (runProg 6 (evenMask 217) (s30173,get4 s30173 0) p30173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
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
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h100 h104 h107 h109 h110 h116 h117 h127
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u45 := (R u109 Z2295 109)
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
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5401,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,(R Z7297 u28 28),Z1574,Z1574⟩,Z2826⟩,⟨⟨Z265,Z4777,Z265,Z265⟩,⟨(R u84 Z901 84),(R (R Z5592 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z7750 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z418 65),Z4972,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,(R Z5784 u117 117),Z1105,Z1105⟩,(R (R Z2183 u105 105) u110 110),Z3449⟩,⟨⟨Z579,(R (R Z5256 u36 36) u100 100),Z579,Z579⟩,⟨(R u57 Z1242 57),Z6895,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2503 u110 110),Z4010⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4473 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,(R (R (R Z5448 u36 36) u91 91) u100 100),Z785,Z785⟩,⟨Z1638,(R Z7450 u28 28),Z1638,Z1638⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R Z296 u69 69),Z4824,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z942 u20 20),(R (R Z5653 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1925,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z467,Z5006,Z467,Z467⟩,⟨(R u7 Z1139 7),Z5958,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2242,Z3545⟩,⟨⟨Z599,(R Z5308 u117 117),Z599,Z599⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6953,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4543,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z806,(R Z5494 u91 91),Z806,Z806⟩,⟨(R u65 Z1689 65),(R (R Z7592 u28 28) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z322 71),(R Z4885 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),(R (R Z5690 u36 36) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1977,Z3321⟩,⟨⟨Z487,Z5049,Z487,Z487⟩,⟨(R u71 Z1175 71),(R Z6738 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2287,Z3651⟩,⟨⟨Z657,Z5337,Z657,Z657⟩,⟨(R u84 Z1437 84),Z7024,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2652,Z4259⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4682,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z5544,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1738 u36 36),(R Z7693 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z342 7),Z4941,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,Z5733,Z1060,Z1060⟩,(R u71 Z2023 71),Z3378⟩,⟨⟨Z546,(R (R Z5218 u91 91) u117 117),Z546,Z546⟩,⟨(R u84 Z1213 84),(R Z6839 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u109 (R u107 Z2438 107) 109),Z3756⟩,⟨⟨Z705,(R (R Z5360 u36 36) u100 100),Z705,Z705⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7113 u104 104),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2689 u20 20) u36 36),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4422 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z5406,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u91 91) u127 127),Z7337,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2832⟩,⟨⟨Z270,(R (R Z4787 u36 36) u100 100),Z270,Z270⟩,⟨(R u84 Z905 84),(R (R Z5596 u36 36) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1805 107),(R (R Z7764 u28 28) u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z430 65),Z4977,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,Z5840,Z1114,Z1114⟩,(R u107 Z2220 107),Z3489⟩,⟨⟨Z585,Z5271,Z585,Z585⟩,⟨(R u57 Z1254 57),(R Z6899 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 Z2509 57),Z4055⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4486 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z791,(R (R (R Z5452 u36 36) u91 91) u100 100),Z791,Z791⟩,⟨Z1642,(R Z7491 u28 28),Z1642,Z1642⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R Z4838 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z473,Z5015,Z473,Z473⟩,⟨(R u7 Z1146 7),Z6142,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2261,Z3551⟩,⟨⟨Z628,(R Z5316 u91 91),Z628,Z628⟩,⟨Z1338,Z6973,Z1338,Z1338⟩,Z2605,Z4115⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z810,(R (R Z5504 u91 91) u117 117),Z810,Z810⟩,⟨(R u65 Z1701 65),(R Z7596 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u71 Z330 71),(R Z4899 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5695 u36 36) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u7 Z1987 7),Z3327⟩,⟨⟨Z491,(R (R Z5196 u36 36) u100 100),Z491,Z491⟩,⟨Z1191,(R Z6754 u28 28),Z1191,Z1191⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3689⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5345,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1443 u91 91),Z7038,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2658,(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4694 u117 117),Z141,Z141⟩,⟨Z869,(R Z5568 u117 117),Z869,Z869⟩,⟨Z1755,(R Z7723 u104 104),Z1755,Z1755⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z362 71),Z4947,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5739 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2053 u36 36),Z3385⟩,⟨⟨Z551,Z5233,Z551,Z551⟩,⟨(R u84 Z1220 84),(R Z6883 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2461,Z3823⟩,⟨⟨(R u7 Z714 7),Z5368,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z7158 u104 104),Z1553,Z1553⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z4323 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R (R (R Z5419 u36 36) u91 91) u100 100),Z771,Z771⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7418 u104 104),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u63 Z2839 63)⟩,⟨⟨Z288,Z4796,Z288,Z288⟩,⟨Z909,Z5612,Z909,Z909⟩,⟨Z1874,(R Z7832 u116 116),Z1874,Z1874⟩,Z3107⟩,⟨⟨Z447,Z4989,Z447,Z447⟩,⟨(R Z1124 u94 94),(R Z5848 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u107 Z2232 107),Z3501⟩,⟨⟨Z590,Z5292,Z590,Z590⟩,⟨(R u121 Z1279 121),(R Z6922 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2541 121),Z4067⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4494 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z797,(R Z5462 u91 91),Z797,Z797⟩,⟨(R Z1654 u94 94),(R Z7547 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2888⟩,⟨⟨(R u7 Z310 7),(R (R Z4844 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z999 84),(R (R Z5666 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1956,(R u126 Z3302 126)⟩,⟨⟨Z479,Z5036,Z479,Z479⟩,⟨(R u71 Z1161 71),Z6270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2271 107),Z3633⟩,⟨⟨(R u109 Z635 109),(R Z5322 u91 91),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6992 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2611,(R (R Z4207 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4650,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z5519,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,Z7657,Z1717,Z1717⟩,(R u57 Z2945 57)⟩,⟨⟨Z334,Z4927,Z334,Z334⟩,⟨Z1030,(R (R Z5700 u36 36) u100 100),Z1030,Z1030⟩,(R u7 Z1995 7),Z3353⟩,⟨⟨Z514,Z5203,Z514,Z514⟩,⟨Z1202,(R Z6783 u28 28),Z1202,Z1202⟩,Z2401,Z3706⟩,⟨⟨Z680,Z5349,Z680,Z680⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7058 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2662 u116 116),Z4289⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4723,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z885 u20 20),Z5574,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u100 100),(R Z7733 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4954 u36 36) u91 91) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,Z5768,Z1079,Z1079⟩,Z2140,Z3422⟩,⟨⟨Z559,Z5245,Z559,Z559⟩,⟨Z1224,Z6887,Z1224,Z1224⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3866⟩,⟨⟨(R u7 Z722 7),Z5376,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,Z7198,Z1558,Z1558⟩,(R u126 Z2809 126),(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4455 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,(R Z5441 u91 91),Z778,Z778⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7446 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2848⟩,⟨⟨Z292,(R (R (R Z4801 u36 36) u91 91) u100 100),Z292,Z292⟩,⟨Z935,(R Z5639 u117 117),Z935,Z935⟩,⟨(R u109 Z1902 109),(R Z7851 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z3121 u116 116)⟩,⟨⟨Z456,(R (R Z4997 u36 36) u100 100),Z456,Z456⟩,⟨Z1129,Z5860,Z1129,Z1129⟩,(R u107 (R Z2237 u105 105) 107),Z3517⟩,⟨⟨Z594,Z5298,Z594,Z594⟩,⟨Z1296,Z6931,Z1296,Z1296⟩,(R Z2556 u117 117),Z4082⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4502 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z801,(R Z5488 u91 91),Z801,Z801⟩,⟨Z1659,(R Z7588 u28 28),Z1659,Z1659⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z317 7),(R Z4855 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),(R (R Z5670 u36 36) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z1972 u104 104) u110 110),(R u126 Z3306 126)⟩,⟨⟨Z483,Z5042,Z483,Z483⟩,⟨(R u71 Z1169 71),Z6719,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2278 107),Z3644⟩,⟨⟨(R Z646 u69 69),(R (R Z5328 u36 36) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1432,Z7003,Z1432,Z1432⟩,Z2620,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),(R (R Z5527 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1731,Z7675,Z1731,Z1731⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z338 7),(R Z4933 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1049,Z5711,Z1049,Z1049⟩,(R u71 Z2018 71),Z3372⟩,⟨⟨(R Z519 u43 43),(R Z5211 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1208 u20 20),(R Z6808 u28 28),(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u109 (R u107 Z2428 107) 109),Z3732⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5356 u36 36) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1485,(R Z7090 u104 104),Z1485,Z1485⟩,Z2667,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4745,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),Z5584,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),(R (R Z7739 u28 28) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u1 Z392 1),(R Z4960 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3430⟩,⟨⟨Z574,(R (R Z5252 u36 36) u100 100),Z574,Z574⟩,⟨Z1228,(R Z6891 u28 28),Z1228,Z1228⟩,Z2490,Z3986⟩,⟨⟨(R u71 Z736 71),Z5397,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1563 63),(R Z7253 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u126 Z2816 126),(R (R Z4374 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4414,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5403,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,Z7308,Z1581,Z1581⟩,(R u63 Z2827 63)⟩,⟨⟨Z267,Z4778,Z267,Z267⟩,⟨(R u84 Z902 84),(R (R Z5593 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z7755 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z3071⟩,⟨⟨(R u65 Z421 65),Z4973,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1106,Z5786,Z1106,Z1106⟩,(R (R Z2185 u105 105) u110 110),Z3469⟩,⟨⟨Z580,Z5262,Z580,Z580⟩,⟨(R u57 Z1244 57),(R Z6896 u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2504 u104 104) u110 110),Z4023⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4474 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,(R (R (R Z5449 u36 36) u91 91) u100 100),Z787,Z787⟩,⟨Z1639,(R (R Z7451 u28 28) u116 116),Z1639,Z1639⟩,(R Z2874 u117 117)⟩,⟨⟨(R Z297 u69 69),(R (R Z4826 u36 36) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z943,(R (R Z5656 u36 36) u100 100),Z943,Z943⟩,Z1928,(R u63 Z3229 63)⟩,⟨⟨Z469,Z5007,Z469,Z469⟩,⟨(R u7 Z1141 7),Z6030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2254,Z3546⟩,⟨⟨Z620,Z5310,Z620,Z620⟩,⟨Z1322,(R Z6961 u28 28),Z1322,Z1322⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,(R (R Z5495 u91 91) u117 117),Z807,Z807⟩,⟨(R u65 Z1692 65),(R Z7593 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u71 Z327 71),Z4886,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5691 u36 36) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u7 Z1981 7),Z3322⟩,⟨⟨Z488,(R Z5052 u117 117),Z488,Z488⟩,⟨Z1177,(R Z6743 u104 104),Z1177,Z1177⟩,(R Z2294 u100 100),Z3661⟩,⟨⟨Z663,(R (R Z5340 u36 36) u100 100),Z663,Z663⟩,⟨(R u84 Z1438 84),(R Z7025 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2655,Z4262⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4683,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),(R Z5547 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R Z7695 u28 28) u116 116),Z1743,Z1743⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z343 7),Z4942,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1070 u69 69),(R Z5734 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2044,Z3380⟩,⟨⟨Z547,(R Z5219 u91 91),Z547,Z547⟩,⟨(R u84 Z1215 84),(R Z6844 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u109 (R u107 Z2440 107) 109),Z3757⟩,⟨⟨(R u7 Z707 7),(R (R Z5361 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7123 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2690 u20 20) u36 36),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,Z5410,Z758,Z758⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z7358 u28 28),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u63 Z2833 63)⟩,⟨⟨Z271,Z4792,Z271,Z271⟩,⟨(R u84 Z906 84),(R Z5604 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1808 107),(R (R Z7768 u28 28) u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z436 u105 105),(R (R Z4979 u36 36) u100 100),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1118,Z5841,Z1118,Z1118⟩,(R u107 Z2221 107),Z3491⟩,⟨⟨Z587,Z5272,Z587,Z587⟩,⟨(R u121 Z1268 121),Z6900,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2512 57),Z4058⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4489 u36 36) u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z794,(R Z5454 u91 91),Z794,Z794⟩,⟨Z1649,Z7506,Z1649,Z1649⟩,Z2878⟩,⟨⟨(R u7 Z306 7),(R (R Z4839 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z969 u91 91),(R (R Z5660 u36 36) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z476,Z5016,Z476,Z476⟩,⟨(R u7 Z1148 7),(R Z6150 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2264 u36 36) u43 43),Z3611⟩,⟨⟨(R u109 Z629 109),(R Z5317 u91 91),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1339 u94 94),Z6975,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2607 u116 116),Z4191⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4574 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,(R Z5506 u91 91),Z811,Z811⟩,⟨(R u65 Z1704 65),(R Z7648 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z331 71),Z4921,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5696 u36 36) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u7 Z1990 7),Z3328⟩,⟨⟨Z492,Z5197,Z492,Z492⟩,⟨Z1196,(R Z6759 u104 104),Z1196,Z1196⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3690⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5346,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z7043 u28 28),Z1447,Z1447⟩,Z2659,Z4269⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4710 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z881,Z5570,Z881,Z881⟩,⟨Z1756,(R Z7728 u116 116),Z1756,Z1756⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z363 71),(R Z4948 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5741,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2055 u36 36),Z3386⟩,⟨⟨Z553,(R (R Z5235 u36 36) u100 100),Z553,Z553⟩,⟨(R u84 Z1221 84),Z6884,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2463,Z3824⟩,⟨⟨(R u7 Z716 7),(R Z5369 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z7172 u116 116),Z1554,Z1554⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z774,(R Z5429 u91 91),Z774,Z774⟩,⟨Z1606,Z7425,Z1606,Z1606⟩,(R u63 Z2840 63)⟩,⟨⟨Z289,Z4797,Z289,Z289⟩,⟨Z910,(R Z5613 u117 117),Z910,Z910⟩,⟨Z1877,(R (R Z7844 u104 104) u116 116),Z1877,Z1877⟩,(R Z3118 u116 116)⟩,⟨⟨Z450,(R (R Z4992 u36 36) u100 100),Z450,Z450⟩,⟨(R Z1126 u94 94),Z5850,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u107 Z2233 107),Z3503⟩,⟨⟨Z591,Z5293,Z591,Z591⟩,⟨(R u121 Z1280 121),Z6923,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2542 121),Z4071⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4495 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z798,(R Z5466 u91 91),Z798,Z798⟩,⟨(R Z1655 u94 94),(R Z7552 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2897⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1001 84),(R (R Z5667 u36 36) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1957,(R u126 Z3303 126)⟩,⟨⟨Z480,Z5037,Z480,Z480⟩,⟨(R u71 Z1163 71),(R Z6410 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2272 107),Z3635⟩,⟨⟨(R u109 Z638 109),(R (R Z5323 u91 91) u117 117),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z6996 u28 28) u104 104),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2612 u116 116),Z4215⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R (R Z5522 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,Z7661,Z1718,Z1718⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),Z4930,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1032,Z1032⟩,(R u7 Z1996 7),Z3355⟩,⟨⟨(R Z515 u43 43),(R Z5204 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1203 u20 20),(R Z6788 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u63 Z2409 63),Z3725⟩,⟨⟨Z683,Z5350,Z683,Z683⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7072 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2663 u116 116),Z4290⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4735,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z887 u20 20),Z5579,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u100 100),(R Z7734 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z386 u104 104),(R Z4955 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1082,Z5769,Z1082,Z1082⟩,Z2145,Z3425⟩,⟨⟨Z561,(R (R Z5247 u36 36) u100 100),Z561,Z561⟩,⟨(R u84 Z1225 84),Z6888,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3868⟩,⟨⟨(R u7 Z723 7),Z5377,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1559,(R Z7217 u28 28),Z1559,Z1559⟩,(R u126 Z2812 126),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z779,(R (R (R Z5443 u36 36) u91 91) u100 100),Z779,Z779⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7447 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2857⟩,⟨⟨Z293,(R Z4811 u91 91),Z293,Z293⟩,⟨(R Z938 u20 20),Z5641,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u109 Z1908 109),(R Z7852 u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z3123 u116 116)⟩,⟨⟨Z457,(R (R (R Z4998 u36 36) u100 100) u117 117),Z457,Z457⟩,⟨(R u7 Z1132 7),(R Z5864 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 (R Z2238 u105 105) 107),Z3519⟩,⟨⟨Z596,(R Z5299 u117 117),Z596,Z596⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6936 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2560,Z4094⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4506 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z803,(R (R Z5490 u91 91) u117 117),Z803,Z803⟩,⟨(R u1 Z1663 1),(R Z7589 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2908⟩,⟨⟨(R u71 Z319 71),Z4862,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),(R (R Z5687 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z1974 u104 104) u110 110),(R Z3315 u127 127)⟩,⟨⟨Z484,(R Z5043 u117 117),Z484,Z484⟩,⟨(R u71 Z1171 71),Z6725,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2280,Z3645⟩,⟨⟨Z652,Z5333,Z652,Z652⟩,⟨(R u84 Z1434 84),Z7010,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2623,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R (R (R Z5528 u36 36) u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),(R Z7676 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,Z5712,Z1050,Z1050⟩,(R u71 Z2019 71),Z3373⟩,⟨⟨(R u107 Z523 107),(R Z5212 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1209 84),Z6823,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u109 Z2429 109),Z3750⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5357 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1487,(R Z7097 u28 28),Z1487,Z1487⟩,Z2668,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4747 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5587 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,(R Z7740 u28 28),Z1765,Z1765⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z4962 u91 91) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5775 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3443⟩,⟨⟨Z575,(R (R Z5253 u36 36) u100 100),Z575,Z575⟩,⟨Z1232,Z6892,Z1232,Z1232⟩,Z2499,(R Z3990 u91 91)⟩,⟨⟨(R u71 Z739 71),Z5398,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1566 63),(R (R Z7255 u28 28) u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2818 126),Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z5404 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,(R Z7322 u28 28),Z1582,Z1582⟩,Z2828⟩,⟨⟨Z268,(R Z4780 u117 117),Z268,Z268⟩,⟨(R u84 Z903 84),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1791 u43 43),(R (R Z7759 u28 28) u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3079⟩,⟨⟨(R u65 Z424 65),(R Z4975 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1108,Z5838,Z1108,Z1108⟩,(R Z2186 u105 105),Z3471⟩,⟨⟨Z581,(R Z5264 u117 117),Z581,Z581⟩,⟨(R u57 Z1245 57),Z6897,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2506 u104 104) u110 110),Z4042⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4475 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,(R (R (R (R Z5450 u36 36) u91 91) u100 100) u117 117),Z788,Z788⟩,⟨Z1640,(R Z7452 u28 28),Z1640,Z1640⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R Z298 u69 69),(R Z4834 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z944 84),(R (R Z5657 u36 36) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1931,(R u63 Z3231 63)⟩,⟨⟨Z470,(R Z5008 u117 117),Z470,Z470⟩,⟨(R u7 Z1143 7),Z6118,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2255,Z3547⟩,⟨⟨(R Z621 u45 45),(R Z5314 u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1336 u94 94),Z6965,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4111⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,(R Z5497 u91 91),Z808,Z808⟩,⟨(R u65 Z1695 65),(R Z7594 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u71 Z328 71),Z4887,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5693 u36 36) u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u7 Z1984 7),Z3325⟩,⟨⟨Z489,(R Z5193 u91 91),Z489,Z489⟩,⟨Z1182,Z6744,Z1182,Z1182⟩,(R u109 Z2336 109),Z3663⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5341,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1439,Z7026,Z1439,Z1439⟩,Z2656,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4686,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z5548,Z859,Z859⟩,⟨Z1744,(R Z7713 u104 104),Z1744,Z1744⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5736,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2046,Z3382⟩,⟨⟨Z548,(R Z5220 u91 91),Z548,Z548⟩,⟨Z1217,(R (R Z6846 u28 28) u116 116),Z1217,Z1217⟩,Z2454,Z3799⟩,⟨⟨(R u7 Z710 7),Z5366,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7128 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2691 u20 20) u36 36),(R (R (R Z4321 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4430,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z764,(R Z5413 u117 117),Z764,Z764⟩,⟨(R Z1603 u127 127),Z7399,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u63 Z2834 63)⟩,⟨⟨Z286,Z4793,Z286,Z286⟩,⟨Z907,Z5606,Z907,Z907⟩,⟨(R Z1814 u100 100),(R Z7808 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z440,Z4981,Z440,Z440⟩,⟨Z1121,(R Z5843 u117 117),Z1121,Z1121⟩,(R u107 Z2222 107),Z3498⟩,⟨⟨Z588,(R Z5273 u117 117),Z588,Z588⟩,⟨(R u121 Z1270 121),Z6919,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2518 57),Z4059⟩⟩,⟨⟨⟨Z35,(R (R Z4490 u36 36) u100 100),Z35,Z35⟩,⟨Z795,(R Z5458 u91 91),Z795,Z795⟩,⟨Z1652,(R Z7507 u104 104),Z1652,Z1652⟩,Z2884⟩,⟨⟨(R u7 Z308 7),(R (R Z4842 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),(R (R Z5661 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z477,(R Z5017 u117 117),Z477,Z477⟩,⟨(R u7 Z1149 7),Z6158,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2267 u36 36) u43 43),Z3613⟩,⟨⟨Z631,(R Z5320 u91 91),Z631,Z631⟩,⟨(R Z1340 u94 94),Z6976,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2608 u116 116),Z4203⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),(R (R Z5509 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1706 u105 105),(R Z7651 u28 28),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4925 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R (R (R Z5698 u36 36) u100 100) u117 117),Z1023,Z1023⟩,(R u7 Z1992 7),Z3351⟩,⟨⟨Z493,Z5201,Z493,Z493⟩,⟨Z1197,Z6760,Z1197,Z1197⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3691⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5347,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z7048 u104 104),Z1461,Z1461⟩,(R Z2660 u116 116),Z4274⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4711 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z882,Z5572,Z882,Z882⟩,⟨Z1757,Z7729,Z1757,Z1757⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z365 71),Z4949,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1076,Z5745,Z1076,Z1076⟩,(R (R Z2105 u43 43) u45 45),Z3388⟩,⟨⟨Z555,Z5237,Z555,Z555⟩,⟨Z1222,Z6885,Z1222,Z1222⟩,Z2472,Z3825⟩,⟨⟨(R u7 Z719 7),Z5371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,(R Z7192 u28 28),Z1556,Z1556⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z775,(R (R (R Z5431 u36 36) u91 91) u100 100),Z775,Z775⟩,⟨Z1614,Z7428,Z1614,Z1614⟩,(R u63 Z2842 63)⟩,⟨⟨Z290,(R Z4799 u91 91),Z290,Z290⟩,⟨Z915,Z5615,Z915,Z915⟩,⟨(R Z1893 u45 45),(R Z7845 u104 104),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z3119 u116 116)⟩,⟨⟨Z452,(R (R Z4995 u36 36) u100 100),Z452,Z452⟩,⟨(R Z1127 u94 94),Z5855,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2234 107),Z3505⟩,⟨⟨Z592,(R Z5294 u117 117),Z592,Z592⟩,⟨(R Z1282 u91 91),Z6925,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u121 Z2547 121),(R (R Z4074 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4498 u36 36) u100 100) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z799,(R (R Z5469 u91 91) u117 117),Z799,Z799⟩,⟨(R Z1656 u94 94),(R Z7568 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),(R (R Z4846 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1969,(R u126 Z3304 126)⟩,⟨⟨Z481,(R Z5038 u117 117),Z481,Z481⟩,⟨(R u71 Z1165 71),(R Z6534 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2274 107),Z3641⟩,⟨⟨(R u109 Z641 109),(R Z5324 u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6997 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2613,Z4227⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4658 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R (R Z5525 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z7668 u104 104),Z1729,Z1729⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z336 7),Z4931,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1044,Z1044⟩,(R u7 Z1997 7),Z3357⟩,⟨⟨(R Z517 u43 43),Z5206,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1205 u20 20),Z6789,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u63 Z2411 63),Z3727⟩,⟨⟨Z689,(R (R Z5352 u36 36) u100 100),Z689,Z689⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7077 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2664 u116 116),(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4739 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z888 u20 20),(R Z5581 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1761 u100 100),(R Z7735 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,(R Z4956 u91 91),Z387,Z387⟩,⟨Z1088,(R Z5770 u117 117),Z1088,Z1088⟩,Z2151,Z3427⟩,⟨⟨Z564,(R (R Z5248 u36 36) u100 100),Z564,Z564⟩,⟨(R u84 Z1226 84),Z6889,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3974⟩,⟨⟨(R u7 Z725 7),(R Z5378 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1560 63),Z7229,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z2813 126),(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,(R (R (R Z5444 u36 36) u91 91) u100 100),Z780,Z780⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7448 u28 28) u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2858⟩,⟨⟨(R Z294 u69 69),Z4813,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z940 u20 20),Z5645,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3200 126)⟩,⟨⟨Z458,(R (R Z4999 u36 36) u100 100),Z458,Z458⟩,⟨(R u7 Z1135 7),Z5866,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 (R Z2239 u105 105) 107),Z3521⟩,⟨⟨Z597,Z5301,Z597,Z597⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6940,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2576,Z4098⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z804,(R Z5491 u91 91),Z804,Z804⟩,⟨(R u1 Z1666 1),(R Z7590 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2913⟩,⟨⟨(R u71 Z320 71),(R Z4864 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),(R (R Z5688 u36 36) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z1975 u110 110),Z3318⟩,⟨⟨Z485,Z5045,Z485,Z485⟩,⟨(R u71 Z1172 71),Z6731,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2281,Z3647⟩,⟨⟨Z653,Z5334,Z653,Z653⟩,⟨(R u84 Z1435 84),Z7016,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2632,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4667,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5529 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u36 36),(R Z7687 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z340 7),(R Z4937 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,(R Z5713 u117 117),Z1051,Z1051⟩,(R u71 Z2021 71),Z3375⟩,⟨⟨(R u107 Z526 107),(R Z5215 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1210,(R Z6824 u104 104),Z1210,Z1210⟩,(R u107 Z2432 107),Z3753⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5358 u36 36) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1490,Z7109,Z1490,Z1490⟩,Z2671,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4749,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,(R (R Z5588 u36 36) u100 100),Z897,Z897⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7744 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R Z4964 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5777,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3445⟩,⟨⟨Z577,(R (R (R Z5254 u36 36) u100 100) u117 117),Z577,Z577⟩,⟨Z1235,Z6893,Z1235,Z1235⟩,(R (R Z2501 u104 104) u110 110),Z3998⟩,⟨⟨(R u71 Z740 71),(R Z5399 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1571 63),(R Z7256 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R Z2821 u117 117),(R Z4407 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4421 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z5405,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1600 u91 91),Z7336,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u63 Z2830 63)⟩,⟨⟨Z269,Z4782,Z269,Z269⟩,⟨(R u84 Z904 84),(R (R Z5595 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1802 107),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z427 65),Z4976,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1112,(R Z5839 u117 117),Z1112,Z1112⟩,(R (R Z2187 u105 105) u110 110),Z3472⟩,⟨⟨Z583,Z5270,Z583,Z583⟩,⟨(R u57 Z1248 57),Z6898,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2507,Z4043⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4485 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,(R (R (R Z5451 u36 36) u91 91) u100 100),Z790,Z790⟩,⟨Z1641,(R Z7488 u116 116),Z1641,Z1641⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z302 7),Z4836,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z947 84),(R (R Z5658 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1937,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z472,Z5010,Z472,Z472⟩,⟨(R u7 Z1145 7),Z6134,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2258,Z3550⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5315 u36 36) u91 91) u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1337 u94 94),(R Z6972 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2596,Z4114⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z809,(R Z5501 u91 91),Z809,Z809⟩,⟨(R u65 Z1698 65),(R (R Z7595 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u71 Z329 71),Z4892,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5694 u36 36) u100 100) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u7 Z1986 7),Z3326⟩,⟨⟨Z490,Z5195,Z490,Z490⟩,⟨Z1184,Z6749,Z1184,Z1184⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3670⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5342,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1440 84),(R Z7036 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2657,(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4687,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z5549,Z864,Z864⟩,⟨Z1746,(R Z7718 u104 104),Z1746,Z1746⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5738,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2052 u36 36),Z3384⟩,⟨⟨Z550,(R (R Z5223 u36 36) u100 100),Z550,Z550⟩,⟨(R u84 Z1219 84),(R Z6847 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2459,Z3800⟩,⟨⟨(R u7 Z713 7),Z5367,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),(R Z7133 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2735,(R (R (R Z4322 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4431,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,Z5415,Z770,Z770⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7413 u28 28),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u63 Z2836 63)⟩,⟨⟨Z287,(R Z4795 u117 117),Z287,Z287⟩,⟨Z908,Z5611,Z908,Z908⟩,⟨Z1871,(R Z7817 u116 116),Z1871,Z1871⟩,Z3103⟩,⟨⟨Z446,Z4985,Z446,Z446⟩,⟨(R Z1123 u94 94),Z5845,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 Z2224 107),Z3500⟩,⟨⟨Z589,Z5275,Z589,Z589⟩,⟨(R u121 Z1271 121),Z6920,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2535 121),(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4491 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,(R (R Z5460 u91 91) u117 117),Z796,Z796⟩,⟨(R Z1653 u94 94),Z7509,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2885⟩,⟨⟨(R u7 Z309 7),(R (R Z4843 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z998 84),(R (R Z5665 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 Z3301 126)⟩,⟨⟨Z478,Z5019,Z478,Z478⟩,⟨(R u71 Z1158 71),Z6166,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2269 107),Z3632⟩,⟨⟨(R u109 Z632 109),(R Z5321 u91 91),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1358,Z6986,Z1358,Z1358⟩,(R Z2610 u116 116),(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4583,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z5511,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z7656,Z1712,Z1712⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4926,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1027,(R (R Z5699 u36 36) u100 100),Z1027,Z1027⟩,(R u7 Z1993 7),Z3352⟩,⟨⟨Z499,Z5202,Z499,Z499⟩,⟨Z1198,Z6767,Z1198,Z1198⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3696⟩,⟨⟨Z679,(R Z5348 u117 117),Z679,Z679⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7049,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2661 u116 116),Z4286⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4715 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z884,(R Z5573 u117 117),Z884,Z884⟩,⟨Z1758,(R Z7732 u116 116),Z1758,Z1758⟩,Z3018⟩,⟨⟨(R u71 Z366 71),Z4950,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1077,(R Z5748 u117 117),Z1077,Z1077⟩,Z2136,Z3390⟩,⟨⟨Z557,(R Z5243 u117 117),Z557,Z557⟩,⟨Z1223,Z6886,Z1223,Z1223⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3854⟩,⟨⟨(R u7 Z720 7),Z5375,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1557 63),(R Z7197 u104 104),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,(R Z5437 u91 91),Z777,Z777⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7444 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 Z2843 63)⟩,⟨⟨Z291,(R Z4800 u91 91),Z291,Z291⟩,⟨Z917,Z5636,Z917,Z917⟩,⟨(R u109 Z1899 109),(R (R Z7848 u104 104) u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3120⟩,⟨⟨Z453,(R (R Z4996 u36 36) u100 100),Z453,Z453⟩,⟨(R Z1128 u94 94),(R Z5858 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 (R Z2236 u105 105) 107),Z3506⟩,⟨⟨Z593,Z5296,Z593,Z593⟩,⟨Z1288,Z6926,Z1288,Z1288⟩,(R u121 Z2548 121),Z4079⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4499 u36 36) u100 100) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z800,(R Z5471 u91 91),Z800,Z800⟩,⟨(R Z1658 u94 94),(R Z7578 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),(R (R Z4847 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1004 84),(R (R Z5669 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z1971 u104 104) u110 110),(R u126 Z3305 126)⟩,⟨⟨Z482,Z5040,Z482,Z482⟩,⟨(R u71 Z1167 71),Z6713,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2275 107),Z3642⟩,⟨⟨(R u109 Z644 109),(R Z5325 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u84 Z1431 84),(R (R Z6999 u28 28) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2619,Z4231⟩⟩,⟨⟨⟨Z88,(R Z4659 u117 117),Z88,Z88⟩,⟨(R u65 Z845 65),(R (R Z5526 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1730,(R Z7673 u104 104),Z1730,Z1730⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z337 7),Z4932,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R (R Z5705 u36 36) u100 100),Z1046,Z1046⟩,(R u71 Z2016 71),Z3359⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5210 u36 36) u91 91) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1207 u20 20),(R Z6801 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2423 u43 43) u45 45),Z3729⟩,⟨⟨(R Z699 u94 94),(R (R Z5353 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1484,Z7078,Z1484,Z1484⟩,Z2665,Z4302⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4740,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),(R Z5582 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1762 u100 100),(R Z7737 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z389 1),(R Z4959 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5772,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3428⟩,⟨⟨Z573,(R (R Z5251 u36 36) u100 100),Z573,Z573⟩,⟨(R u84 Z1227 84),Z6890,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2487,Z3983⟩,⟨⟨(R u71 Z733 71),Z5380,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1562 63),(R Z7248 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u126 Z2815 126),Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R (R (R Z5447 u36 36) u91 91) u100 100),Z783,Z783⟩,⟨Z1637,(R Z7449 u28 28),Z1637,Z1637⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R Z295 u69 69),(R (R Z4814 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z941 u20 20),(R Z5648 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,Z1924,(R u126 Z3201 126)⟩,⟨⟨Z459,(R (R Z5000 u36 36) u100 100),Z459,Z459⟩,⟨(R u7 Z1137 7),(R Z5869 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 (R Z2241 u105 105) 107),Z3524⟩,⟨⟨Z598,Z5305,Z598,Z598⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6947,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4099⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4539 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z805,(R Z5492 u91 91),Z805,Z805⟩,⟨(R u1 Z1672 1),(R Z7591 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u71 Z321 71),Z4866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z1976 u104 104) u110 110),Z3319⟩,⟨⟨Z486,(R Z5047 u117 117),Z486,Z486⟩,⟨(R u71 Z1174 71),Z6733,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2284,Z3649⟩,⟨⟨Z654,(R Z5336 u117 117),Z654,Z654⟩,⟨Z1436,(R Z7022 u104 104),Z1436,Z1436⟩,Z2651,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5530 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1736 u36 36),(R Z7688 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4940 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,Z5714,Z1054,Z1054⟩,(R u71 Z2022 71),Z3376⟩,⟨⟨(R Z540 u91 91),(R Z5216 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1212,(R Z6834 u104 104),Z1212,Z1212⟩,(R u107 Z2434 107),Z3754⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5359 u36 36) u100 100) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7112,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2677,(R Z4315 u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z4772 u36 36) u100 100),Z247,Z247⟩,⟨Z899,(R (R Z5591 u36 36) u100 100),Z899,Z899⟩,⟨(R Z1788 u36 36),(R (R Z7746 u28 28) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4967 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,(R Z5783 u117 117),Z1103,Z1103⟩,Z2177,Z3446⟩,⟨⟨Z578,(R (R Z5255 u36 36) u100 100),Z578,Z578⟩,⟨(R u57 Z1239 57),Z6894,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2502 u104 104) u110 110),(R (R Z4002 u36 36) u100 100)⟩,⟨⟨(R u71 Z742 71),Z5400,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1572 63),(R Z7292 u116 116),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2825,Z4411⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30173 ok30173)
