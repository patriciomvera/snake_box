import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 891789699013197836) (lf 57349)) (node (lf 88521290514576) (lf 105558217064472) (lf 7674737337554715590692) (lf 88521290514576)) (node (lf 99135754527527676485877768) (lf 1144019866924826688) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438324327) (lf 138004682096688) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1138699) (lf 139647305891864) (lf 855765297221992468) (lf 1138699)) (node (lf 102816082665643) (lf 7822257242551085383708) (lf 114361557975088) (lf 102816082665643)) (node (lf 16040714439) (lf 125351439925324) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 7010438362724686807048) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111379) (lf 105558888153099) (lf 936831191234248726) (lf 1812111379)) (node (lf 16644571321) (lf 9371783753541599313964) (lf 999906876395864132) (lf 16644571321)) (node (lf 66526426865689) (lf 1130485978969063432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277077) (lf 882780298319101960) (lf 3277077) (lf 3277077))) (node (node (lf 711654513434574986) (lf 126450683035659) (lf 747685502295261216) (lf 711654513434574986)) (node (lf 13356277955) (lf 900822185827434554) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206628) (lf 1130496975293464602) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227975) (lf 675616913140924428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 3375485) (lf 7305586274501646270484) (lf 1335431)) (node (lf 12013854883) (lf 1117002666804314136) (lf 972868784883105830) (lf 12013854883)) (node (lf 972891882211803272) (lf 1117002666804346952) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1949904) (lf 1130514570432561222) (lf 1949904) (lf 1949904))) (node (node (lf 81000834017446539126980612) (lf 85771235967004) (lf 891794097059708948) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 900805693153017884) (lf 936859778536783920) (lf 11068532857727317475340)) (node (lf 6107586579) (lf 1035944469373599828) (lf 6107586579) (lf 6107586579)) (node (lf 2056381) (lf 7453178234893030866952) (lf 2056381) (lf 2056381))) (node (node (lf 1946361877) (lf 1117002667811340360) (lf 891795196571336726) (lf 1946361877)) (node (lf 9224227823600260169882) (lf 9150485875051465343020) (lf 1071978764487688286) (lf 9224227823600260169882)) (node (lf 12765696389844703002650) (lf 1130522262853320712) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 7305766411889671651336) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 1144040758250029158) (lf 972878685319921696) (lf 121506572230805)) (node (lf 117111478853827) (lf 102261695627322) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1130507970812559392) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 6272613637970259607564) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 85771235328024) (lf 6272613642368306118676) (lf 2483200005)) (node (lf 125355399856260) (lf 1144030862041055256) (lf 7674728331454972461094) (lf 125355399856260)) (node (lf 44535388921869) (lf 1035937872303833160) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 94564040146955) (lf 720658406972850198) (lf 1433745)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 999906881764573252) (lf 3154468903)) (node (lf 117112149942421) (lf 139646433181782) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443678942) (lf 6125057697579801018376) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5838659603) (lf 116554004594699) (lf 720660609754202138) (lf 5838659603)) (node (lf 106115691405487) (lf 9371900847131911159852) (lf 106115691405487) (lf 106115691405487)) (node (lf 17047478478) (lf 137998105378828) (lf 17047478478) (lf 17047478478)) (node (lf 3211569) (lf 891787499989942280) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 954848888546885656) (lf 7453232293481722200100) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 900825483691229248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 137999715991588) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473755) (lf 738667311682322444) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 9328836632) (lf 7305649324896429572116) (lf 581639)) (node (lf 7046832167) (lf 1144040757645852696) (lf 999890383721447462) (lf 7046832167)) (node (lf 7449747535) (lf 1035944469373550668) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 6124985639985762959368) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 102263641817146) (lf 738672809240461334) (lf 5435957261)) (node (lf 12550824099) (lf 9371972895929856196636) (lf 7453376422963449479230) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1144040757645852762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 7010510420318724866056) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 9328869462) (lf 936849887898239002) (lf 48930482233353)) (node (lf 175926223028256) (lf 9150620983040286703660) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1130491477466808342) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 6051198665889813790732) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 1035922479140667416) (lf 972867685371478052) (lf 14966579355)) (node (lf 57729796874311) (lf 954868680159297600) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 138001058709546) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539301) (lf 101164465389580) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286727) (lf 3506547) (lf 909804097522712588) (lf 286727)) (node (lf 105563922071696) (lf 1026926274868150296) (lf 936838889426518052) (lf 105563922071696)) (node (lf 110514274869385) (lf 9371972915721065496640) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 134704671424600) (lf 17114718439) (lf 17114718439))) (node (node (lf 614411) (lf 85767007469579) (lf 855785094202769428) (lf 614411)) (node (lf 837764100167843978) (lf 9150422815860589019164) (lf 909831583300042800) (lf 837764100167843978)) (node (lf 44535523156041) (lf 1117019159478976588) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905573990584) (lf 7674521149379438624776) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10134659219) (lf 105562445267008) (lf 972878684648833046) (lf 10134659219)) (node (lf 1414197357364863018) (lf 864785692495446060) (lf 8191327255104513048646) (lf 1414197357364863018)) (node (lf 66526426767385) (lf 747672313188892680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408153) (lf 972852292208689160) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 136348502523994) (lf 8191102054232423186464) (lf 1286173)) (node (lf 13624729795) (lf 900822187169611834) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1130511268944838682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424585) (lf 6051225687487578062860) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597579) (lf 3473789) (lf 675621314945531924) (lf 1597579)) (node (lf 8338730055520019054755) (lf 6040420376) (lf 891813892429758502) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 1130534361642156102) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 837764092583575559) (lf 8191327227616722354196) (lf 95118293049477)) (node (lf 130303739076749) (lf 900805694495195164) (lf 1071967769371164720) (lf 130303739076749)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 1126034063100707004) (lf 6051252706886319079432) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5704425477) (lf 9060401228) (lf 8191327228716233981974) (lf 5704425477)) (node (lf 12953559213) (lf 94564040409132) (lf 12953559213) (lf 12953559213)) (node (lf 14832795804) (lf 1130484879725854732) (lf 14832795804) (lf 14832795804)) (node (lf 3408169) (lf 855758702970912776) (lf 3408169) (lf 3408169))) (node (node (lf 103914654638229) (lf 136348770959466) (lf 7305793446681575456800) (lf 103914654638229)) (node (lf 117111478853765) (lf 102261695660090) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 1130525562998865952) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 7453205258689818394636) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 102258473893899) (lf 7305631310497920057364) (lf 11074084997)) (node (lf 319523) (lf 7114244120) (lf 7674737338654227218470) (lf 319523)) (node (lf 59928820162629) (lf 8486529204579442917448) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 7674566193072293806102) (lf 1695883)) (node (lf 7449600047) (lf 85767947468828) (lf 972886383511928902) (lf 7449600047)) (node (lf 121510330671253) (lf 1144039658134208598) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7010501413119470108680) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 116557561413716) (lf 7453232287984164061210) (lf 86871553228934)) (node (lf 140200686117023) (lf 94565114232876) (lf 140200686117023) (lf 140200686117023)) (node (lf 139652943691934) (lf 1130488178797658132) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391797) (lf 8191264170624869285896) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 1035913683047514136) (lf 747687705076613156) (lf 2080595991)) (node (lf 127007486189767) (lf 8412616123096857378880) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 138001058676774) (lf 7047274597) (lf 7047274597)) (node (lf 3277151) (lf 7969741114352389636108) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 125353386082328) (lf 8191093040436098662420) (lf 1630343)) (node (lf 7046733833) (lf 7084324429206577840156) (lf 909820588183650346) (lf 7046733833)) (node (lf 6375989319) (lf 6040502348) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 7453151213295266594824) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 1035930177937129530) (lf 7453232285785140805654) (lf 3288604689)) (node (lf 2523156) (lf 1116978477548781596) (lf 8191327250706466537534) (lf 2523156)) (node (lf 66526426882133) (lf 1035953265735155812) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7674593206973476683784) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421438472) (lf 126453166162006) (lf 8191210137324945391642) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 9372062976718496792620) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459491) (lf 137998776008726) (lf 7181459491) (lf 7181459491)) (node (lf 3162431) (lf 7010429357724455305228) (lf 3162431) (lf 3162431))) (node (node (lf 1318945) (lf 864793387331960856) (lf 882806693040783396) (lf 1318945)) (node (lf 57729259986953) (lf 9150539929242110165056) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1130514568553513002) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 76972793659404) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 8781650055176219508748) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1144019866924613656) (lf 1071946878650482724) (lf 2886000675)) (node (lf 119311039013061) (lf 1144019866924957760) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718383) (lf 1130512370872401982) (lf 17114718383) (lf 17114718383))) (node (node (lf 1663115) (lf 85767678558219) (lf 936849887495585812) (lf 1663115)) (node (lf 26941055131661) (lf 864776896402423836) (lf 909834881834975280) (lf 26941055131661)) (node (lf 14027448521) (lf 1144050653250650188) (lf 14027448521) (lf 14027448521)) (node (lf 1007707) (lf 8781325793804024987656) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 7453340372176197894166) (lf 10403111059)) (node (lf 105015911276715) (lf 9150449846254446313516) (lf 936859780147445834) (lf 105015911276715)) (node (lf 16644776148) (lf 138001058430984) (lf 16644776148) (lf 16644776148)) (node (lf 3244315) (lf 855785093397463048) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 139646433181707) (lf 101165807566880) (lf 18143888187405)) (node (lf 15235375299) (lf 1035930175722324026) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 1130525562596212762) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 7231817308207136849932) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 6272586620770541846548) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 136347495530520) (lf 999900283486847014) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 9371900862525073948744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666398940256026706) (lf 138002266128458) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 774704907479523466) (lf 94563100622859) (lf 6125012669280108625942) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 85767947386908) (lf 130849266532400) (lf 1062952877763674252)) (node (lf 1531272257522515988) (lf 9371981933915436531796) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 828750301493461000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 126452897726540) (lf 6125039693076896153626) (lf 85771907383428)) (node (lf 1564735) (lf 1116987273641558060) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1130493675819008012) (lf 8523604059) (lf 8523604059)) (node (lf 3260715) (lf 7674728314962298044424) (lf 3260715) (lf 3260715))) (node (node (lf 121506572181645) (lf 1144050653854679160) (lf 909815092638990368) (lf 121506572181645)) (node (lf 954873085387358340) (lf 1026922976736215098) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 127008828350631) (lf 137999715532836) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 6125057699778824273932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 109960223064088) (lf 8191075026037589147668) (lf 13221601413)) (node (lf 1035923583015338118) (lf 126450683035672) (lf 7674755353052736733222) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 1035937872572366920) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2040053) (lf 7010393326728413020168) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 1144008871808172043) (lf 6125057705276382412822) (lf 1433759)) (node (lf 12819226791) (lf 1116978477548617756) (lf 999910180299456586) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 136347495776342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 7674584199774221926408) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 116555346771979) (lf 828755800259641370) (lf 13745439023113)) (node (lf 1144019871287689390) (lf 1035922479141044268) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6376005665) (lf 1130496974890811412) (lf 6376005665) (lf 6376005665)) (node (lf 3522869) (lf 8191291192222633558024) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 837764092583575576) (lf 7674611236765148987428) (lf 6375596055)) (node (lf 1035941177416278150) (lf 105558888251456) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047258185) (lf 909818392448942118) (lf 7047258185) (lf 7047258185)) (node (lf 3440993) (lf 7010528436916257636364) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899151881) (lf 7113736199) (lf 7305658332095684329492) (lf 4899151881)) (node (lf 58827831877675) (lf 774704903586414620) (lf 999900283755282474) (lf 58827831877675)) (node (lf 14027448523) (lf 136347495612492) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 666607518621007880) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715085) (lf 102263910383674) (lf 765694403246637078) (lf 10805715085)) (node (lf 7986470935) (lf 7379535393577343860780) (lf 8191246189211708604484) (lf 7986470935)) (node (lf 66526426882121) (lf 1144039658134257764) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 8781397851398063046664) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 136348502523990) (lf 936833391868379162) (lf 85232590831888008332066826)) (node (lf 106115624304800) (lf 864793388808405050) (lf 106115624304800) (lf 106115624304800)) (node (lf 15504007363) (lf 1130514567211335702) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7674512144379207122956) (lf 3408193) (lf 3408193))) (node (node (lf 4362346525) (lf 102260353220632) (lf 972878685588357156) (lf 4362346525)) (node (lf 57730333745221) (lf 1035933474257289280) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693645) (lf 138000118644778) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 101164465848332) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 6124994653782087483412) (lf 1335429)) (node (lf 11476967587) (lf 109957203165208) (lf 855775192826642470) (lf 11476967587)) (node (lf 972891882211819716) (lf 109957203198024) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040960209) (lf 1130525565012131902) (lf 16040960209) (lf 16040960209))) (node (node (lf 42333143932933) (lf 85771235835932) (lf 7453367392674450538516) (lf 42333143932933)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 909835981346619440) (lf 26941055082509)) (node (lf 5839167571) (lf 116555346788436) (lf 5839167571) (lf 5839167571)) (node (lf 1007725) (lf 828747002958528520) (lf 1007725) (lf 1007725))) (node (node (lf 14161240211) (lf 109957203165195) (lf 7453367393773962166294) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 900814489514475564) (lf 8191327260602071187536) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 1130512367248523272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 936849886690279432) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397525) (lf 126450951569419) (lf 936836688792387616) (lf 88521223397525)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273482311) (lf 1130494776672829472) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391821) (lf 8191048000041778364428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 7453178241490100633620) (lf 4630585349)) (node (lf 125905692565637) (lf 1026937269984591896) (lf 7969849215037097885734) (lf 125905692565637)) (node (lf 13624688778) (lf 109958277021768) (lf 13624688778) (lf 13624688778)) (node (lf 2007219) (lf 1130534362313244752) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 8191048005539336503318) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1144000075715411996) (lf 999903583229689918) (lf 3288719403)) (node (lf 121510599237843) (lf 125351037190230) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544365527102) (lf 7674566185375712411656) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 116558702747780) (lf 136347495530507) (lf 7231844337501482516506) (lf 116558702747780)) (node (lf 4228341807) (lf 8412670155297269645356) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938767) (lf 101164466003980) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 7453376393276635529224) (lf 3440941) (lf 3440941))) (node (node (lf 8117414157133615939724) (lf 837755296490422296) (lf 747687701318516772) (lf 8117414157133615939724)) (node (lf 1026937276696404100) (lf 9371981919621785370682) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846534) (lf 1130512369127571492) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490135) (lf 7453223273088327909388) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 116553869885451) (lf 738671705970737172) (lf 1105927)) (node (lf 3288653861) (lf 1035953265466703896) (lf 7969930279830390702118) (lf 3288653861)) (node (lf 1695823) (lf 9372062992111659581512) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 5534689829625983565832) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 954865384912748602) (lf 7231862349700968775702) (lf 1187857)) (node (lf 4362477613) (lf 1144000075715526684) (lf 118759604682840) (lf 4362477613)) (node (lf 48934106488855) (lf 1117018059967332442) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 8781388844198808289288) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 1144030862645379156) (lf 909811792090628122) (lf 48929945346057)) (node (lf 1144019321196232862) (lf 1026915280154820652) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193520355377184) (lf 972858891627593748) (lf 193520355377184) (lf 193520355377184)) (node (lf 3506487) (lf 999873891047030792) (lf 3506487) (lf 3506487))) (node (node (lf 12819112095) (lf 954857684640038936) (lf 101166076002340) (lf 12819112095)) (node (lf 48933166964805) (lf 105560230428736) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 91267720347686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 7969759128750899150860) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900799099506311300) (lf 136347495104523) (lf 8191102047635353419796) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 909820590197129258) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7114276940) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264484952) (lf 6124994647185017716744) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14027071633) (lf 1144016569262653498) (lf 101165136478230) (lf 14027071633)) (node (lf 1573049) (lf 8412553061706957799468) (lf 7969930296323065118788) (lf 1573049)) (node (lf 8120901717) (lf 1144050653250650218) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 7453250292487068925960) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 139646433148939) (lf 828752502127362080) (lf 102815008792731)) (node (lf 4765294659) (lf 864793390150582330) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 1130534358420930582) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 102261695397912) (lf 7305793448880598712356) (lf 87045020344130017658339344)) (node (lf 48933703852041) (lf 1026926274868363328) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 138002265882672) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 882782499758440460) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 7674755338759085572108) (lf 155653)) (node (lf 105563922088092) (lf 954868679756480536) (lf 7969885242734605287460) (lf 105563922088092)) (node (lf 99135754527527676485861384) (lf 8486529200181396406336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324303) (lf 138001461477438) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 106507) (lf 774704907143184412) (lf 909808493555744788) (lf 106507)) (node (lf 102815948431523) (lf 837755298369716252) (lf 118759604551728) (lf 102815948431523)) (node (lf 16040845519) (lf 1117018059967332428) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 7231799291609604079624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 105559156588555) (lf 972859988790083606) (lf 1812127763)) (node (lf 16644571321) (lf 7379562415175108132908) (lf 7969930297422576746566) (lf 16644571321)) (node (lf 8120901705) (lf 1130488177992351752) (lf 8120901705) (lf 8120901705)) (node (lf 3162391) (lf 891787497708060680) (lf 3162391) (lf 3162391))) (node (node (lf 837756402579759242) (lf 9060565082) (lf 828753601639006240) (lf 837756402579759242)) (node (lf 13624713411) (lf 900822186095870010) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 137999044444186) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260743) (lf 7453160222693544607756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 3391869) (lf 7674521155976508391444) (lf 1597575)) (node (lf 15235080355) (lf 1144024264971190296) (lf 999890383049981990) (lf 15235080355)) (node (lf 1663051) (lf 1144024264971223112) (lf 1663051) (lf 1663051)) (node (lf 1933520) (lf 1130517868967493702) (lf 1933520) (lf 1933520))) (node (node (lf 81000834017453136398098442) (lf 1116978477548142603) (lf 7674755343157132083220) (lf 81000834017453136398098442)) (node (lf 11068532859376786243596) (lf 900805693421453340) (lf 972888576092618800) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 116555346821204) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 7674539163777948139528) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 1144024265575612488) (lf 7674755344256643710998) (lf 46731190542357)) (node (lf 12953559227) (lf 9371846803936382615596) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844702937114) (lf 1130525561388253192) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211553) (lf 7453340364479616499720) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 1144040758518464614) (lf 999900283084193824) (lf 103914386186381)) (node (lf 125907571876035) (lf 1116994970223034426) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 1130512368859136032) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 720652909414711308) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 94567060045848) (lf 720657307461222420) (lf 4630683653)) (node (lf 1026915284114751620) (lf 6040502296) (lf 7969876236634862157862) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 109958277054536) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056419) (lf 5534653800828964536328) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 94567328858156) (lf 828750302432985110) (lf 1695889)) (node (lf 4228243499) (lf 954848890023739420) (lf 107764488405060) (lf 4228243499)) (node (lf 121510599237829) (lf 1035953265466703958) (lf 121510599237829) (lf 121510599237829)) (node (lf 1148555360443678910) (lf 6272631650169745866760) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5838725143) (lf 116557561380948) (lf 6272631660065350516762) (lf 5838725143)) (node (lf 106115691405471) (lf 94564040491052) (lf 106115691405471) (lf 106115691405471)) (node (lf 14966964382) (lf 1130534357749841932) (lf 14966964382) (lf 14966964382)) (node (lf 3244337) (lf 8781541966586139164680) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 85767678558232) (lf 7674593222366639472676) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1130534359360454692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 747674507178983436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 9060433944) (lf 7453223277486374420500) (lf 1122439)) (node (lf 7046750217) (lf 136347495776280) (lf 8781650069469870669862) (lf 7046750217)) (node (lf 5302214727) (lf 116555346772044) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 666607514862911496) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 102260621656075) (lf 747680004737122326) (lf 2214731785)) (node (lf 12550824083) (lf 1035913683316555804) (lf 7969885257028256448574) (lf 12550824083)) (node (lf 1777753) (lf 136347495776346) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454868) (lf 125353386082390) (lf 972878684917268506) (lf 10330573015638421454868)) (node (lf 175926222913568) (lf 9371981911925203976236) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 6124985642184786214924) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 94565113888792) (lf 90166933192740) (lf 12819095703)) (node (lf 44535120453641) (lf 8412670166292385923136) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 1130507971483648042) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359079) (lf 891789696731316236) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 8781559983183671934988) (lf 286739)) (node (lf 1335331) (lf 1035933474257109016) (lf 8191327236412815376420) (lf 1335331)) (node (lf 119311039013063) (lf 9150620994035402981440) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911055) (lf 122058139721822) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 85771235721244) (lf 882806691967041556) (lf 1155211)) (node (lf 837765199679471754) (lf 7379562406379015110684) (lf 972881979022753840) (lf 837765199679471754)) (node (lf 5436465229) (lf 1144040757645852748) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 7969669054559328321544) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 999900282413105174) (lf 10403094675)) (node (lf 1414197357364863002) (lf 8412580083304722071596) (lf 972886378143219782) (lf 1414197357364863002)) (node (lf 136903762026697) (lf 1130494775062216712) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490073) (lf 999873890375565320) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236565) (lf 136347495645195) (lf 747685506053357600) (lf 18143888236565)) (node (lf 14161600707) (lf 9150485882748046737466) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 1130512368456482842) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457353) (lf 6125012663782550487052) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 3506557) (lf 5903651739295679725588) (lf 1335443)) (node (lf 1351717) (lf 125351037075480) (lf 909828290939273254) (lf 1351717)) (node (lf 58829979639883) (lf 8486457146985404858440) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 1130517869235929162) (lf 1007715) (lf 1007715))) (node (node (lf 6346382602072256233604) (lf 837764092583575563) (lf 972858890352525332) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 9150485866255372320796) (lf 114356189265968) (lf 846771849111306380)) (node (lf 46734814781461) (lf 1026937270387376212) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 6125039683181291503624) (lf 2089087) (lf 2089087))) (node (node (lf 83418980732527781374738436) (lf 9328836684) (lf 972859989864153110) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 1026915279751970860) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 8781505937789120135176) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682645) (lf 139647037456490) (lf 882793494874718240) (lf 121506840682645)) (node (lf 125907571875973) (lf 1116994970223067194) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118569510) (lf 1130534359092019232) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424597) (lf 7674566187574735667212) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 102263909990424) (lf 7453205263087864905748) (lf 13221568645)) (node (lf 385063) (lf 136347495612440) (lf 7969885243834116915238) (lf 385063)) (node (lf 44535388872717) (lf 1026930673317609544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 6124949611188743929864) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 94565113888779) (lf 7969714098252183502870) (lf 1302663)) (node (lf 11745452199) (lf 1026906483659030556) (lf 999907981276201030) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 126450951569494) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 7231862342004387381256) (lf 3187075) (lf 3187075))) (node (node (lf 10134634630) (lf 1026937272333533268) (lf 7969741122048971030554) (lf 10134634630)) (node (lf 140200551866543) (lf 1116987273641639980) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943691934) (lf 1130491477332590612) (lf 139652943691934) (lf 139652943691934)) (node (lf 3424565) (lf 909801898499457032) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 85769020735512) (lf 828755800930730020) (lf 4228112411)) (node (lf 927851487757353094) (lf 9150485886046581620800) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032807) (lf 1130507971215212582) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 8191102043237306908684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 125351036649483) (lf 738671709728833556) (lf 1122313)) (node (lf 7046832137) (lf 7379472334386467536924) (lf 972870983906361386) (lf 7046832137)) (node (lf 7449731143) (lf 125351037157452) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 7674512142180183867400) (lf 974935) (lf 974935))) (node (node (lf 5436088337) (lf 1035930178205564986) (lf 7969741119849947774998) (lf 5436088337)) (node (lf 20669825044) (lf 1144000075715657756) (lf 972881980096708670) (lf 20669825044)) (node (lf 5973401673) (lf 9150621013826612281444) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 7969741112153366380552) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 9060565078) (lf 7674728324857902694426) (lf 1269787)) (node (lf 106115557171361) (lf 7379562422871689527354) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 138001058545686) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 7231790286609372577804) (lf 3211583) (lf 3211583))) (node (node (lf 2214846489) (lf 900822184887795736) (lf 891813892295540772) (lf 2214846489)) (node (lf 48933703852101) (lf 9371900858127027437632) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 1130517867088445482) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 909828289194442764) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 5682272796012252938260) (lf 1106053)) (node (lf 6644097059) (lf 109956263641112) (lf 828755801064947750) (lf 6644097059)) (node (lf 114912455598217) (lf 9372062987713613070400) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452495) (lf 1130514569895690302) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155085) (lf 85771235803164) (lf 972878684514615316) (lf 1155085)) (node (lf 59926672416811) (lf 8412580074508629049372) (lf 936856480001851440) (lf 59926672416811)) (node (lf 14027399313) (lf 116554273046612) (lf 14027399313) (lf 14027399313)) (node (lf 1007675) (lf 5903651732698609958920) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 109960223178824) (lf 7969849206241004863510) (lf 12013723795)) (node (lf 105015911276699) (lf 900814488574951468) (lf 8191327257303536304202) (lf 105015911276699)) (node (lf 136354006204616) (lf 855758704245981192) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277083) (lf 882806691161735176) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635348) (lf 139647305891930) (lf 882793492458635296) (lf 1279039888305635348)) (node (lf 1613893) (lf 102261695545402) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 137999044902938) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 7305604284502109274124) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 3408255) (lf 693635709696950292) (lf 1089541)) (node (lf 827429) (lf 139646433067032) (lf 101166210678822) (lf 827429)) (node (lf 99740291233317385788735498) (lf 109957203279944) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 1130534361910591562) (lf 2023669) (lf 2023669))) (node (node (lf 774704907278172292) (lf 94567328743468) (lf 828747003898052630) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 1026906483658948636) (lf 882809992917844030) (lf 8707709974640019669132)) (node (lf 12544182333624451366932) (lf 1117009263874359380) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529118) (lf 7231844327605877866504) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558702747794) (lf 126450682920971) (lf 6272613645666841002010) (lf 116558702747794)) (node (lf 4362592315) (lf 1144008871808434220) (lf 4362592315) (lf 4362592315)) (node (lf 6376087583) (lf 1130494775330652172) (lf 6376087583) (lf 6376087583)) (node (lf 3309867) (lf 7969876220142187741192) (lf 3309867) (lf 3309867))) (node (node (lf 6936696433977169445004) (lf 1144050653250650123) (lf 936836690403262496) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 9150611983537613340730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 101166076616740) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 6272631652368769122316) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 9060319256) (lf 720657311219318804) (lf 11074183301)) (node (lf 126455045701766) (lf 7114276888) (lf 7969903258232626429990) (lf 126455045701766)) (node (lf 12249124497688531386380) (lf 9150620998433449492552) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007269) (lf 7453115184498247565320) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 864793387331960843) (lf 6272631657866327261206) (lf 1695903)) (node (lf 16040452263) (lf 1144000075715493916) (lf 999913478834339920) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 139646433312854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 7969732104954111623176) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 116557561544788) (lf 7453250302382673575962) (lf 48929945346069)) (node (lf 1144019871287689374) (lf 94565114265644) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 5973352481) (lf 137998641790996) (lf 5973352481) (lf 5973352481)) (node (lf 3359031) (lf 936823496263729160) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 864785690750451736) (lf 7969759141945038684196) (lf 6375858207)) (node (lf 1035941177349128326) (lf 105559156686912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 1130514568285077542) (lf 8121032777) (lf 8121032777)) (node (lf 3490145) (lf 7305676342096147333132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 9060565016) (lf 7453232284685629177876) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 774704903854850076) (lf 7453340383171314171946) (lf 58827831894059)) (node (lf 14027448519) (lf 139646433149004) (lf 14027448519) (lf 14027448519)) (node (lf 139654621749478) (lf 5682272789415183171592) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14026940557) (lf 1116994970222805003) (lf 828755799991205910) (lf 14026940557)) (node (lf 170432221659174) (lf 837764093791649836) (lf 891820485338775620) (lf 170432221659174)) (node (lf 48934106505241) (lf 9372063007504822370404) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 765686706665242632) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 136347495612427) (lf 6125057710773940551712) (lf 85232590957989897477251082)) (node (lf 106115624272032) (lf 864793389076840506) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7969660049559096819724) (lf 3440961) (lf 3440961))) (node (node (lf 2214797329) (lf 102260621656088) (lf 999900283352629284) (lf 2214797329)) (node (lf 48933166948361) (lf 105560230510656) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1130534359763107882) (lf 7315693613) (lf 7315693613)) (node (lf 3506539) (lf 7453340366678639755276) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 6272568606372032331796) (lf 1597573)) (node (lf 12013838499) (lf 1026930672914726936) (lf 891803990382477350) (lf 12013838499)) (node (lf 936859236700815496) (lf 1026930672914759752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973843152) (lf 138001460822078) (lf 15973843152) (lf 15973843152))) (node (node (lf 42334217805837) (lf 1026906486276390940) (lf 7674728321559367811092) (lf 42334217805837)) (node (lf 59926672416781) (lf 9371810766343270563868) (lf 936857579513495600) (lf 59926672416781)) (node (lf 6107603027) (lf 1117009263874195540) (lf 6107603027) (lf 6107603027)) (node (lf 25502367852) (lf 7010456377123196321800) (lf 25502367852) (lf 25502367852))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 7674728322658879438870) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 8412616112101741101100) (lf 972891875701358672) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1103492968507588616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 972878683709308936) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 126453166194790) (lf 972865486348222496) (lf 88521223397517)) (node (lf 55531042054213) (lf 9371900854828492554298) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391796839) (lf 1130496975696117792) (lf 65428391796839) (lf 65428391796839)) (node (lf 3457357) (lf 8781343810401557757964) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 9059893259) (lf 7674539170375017906196) (lf 1409392645)) (node (lf 94569074278532) (lf 1035944469373550616) (lf 855775195645329446) (lf 94569074278532)) (node (lf 113263322349706) (lf 1117002666804428872) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056439) (lf 138003608305758) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 954857688331354156) (lf 693636812966674454) (lf 1187979)) (node (lf 3288719399) (lf 954848888681562140) (lf 891820490707484740) (lf 3288719399)) (node (lf 119311307530437) (lf 126450683035734) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 7969714090555602108424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1677910035) (lf 136348770959436) (lf 7305631313796454940698) (lf 1677910035)) (node (lf 4228341791) (lf 8486457131592242069548) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451415) (lf 1130507969470382092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 7674737322161552801800) (lf 3457325) (lf 3457325))) (node (node (lf 8117414155484147122316) (lf 864776894657298456) (lf 828753601907441700) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1116994970223198266) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 1130514568150859812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 7674584201973245181964) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 116557561364504) (lf 828752501322055700) (lf 73735)) (node (lf 2617548809) (lf 125351439925272) (lf 936839988938145830) (lf 2617548809)) (node (lf 5436465227) (lf 116554004594764) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 5682263782215928414216) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 102263641784378) (lf 7453223278585886048278) (lf 1140957193)) (node (lf 3288702993) (lf 8486529180390187106332) (lf 122058139566174) (lf 3288702993)) (node (lf 47834326425623) (lf 1144039658134208602) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 6272640657369000624136) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 1144030862041055243) (lf 84669375053850) (lf 18143619751945)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 1585318751787155488) (lf 1130525562193559572) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3522871) (lf 1071931485487693832) (lf 3522871) (lf 3522871))) (node (node (lf 14966595743) (lf 94563771711512) (lf 891802890870849572) (lf 14966595743)) (node (lf 57729259987013) (lf 1116998268757835840) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 137999850209318) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 8191120057635816423436) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109960357789828) (lf 136348770959384) (lf 747678908983590932) (lf 109960357789828)) (node (lf 90068884532267570048622602) (lf 9371720694350722990108) (lf 999892582744703018) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 136347495645260) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 6272568599774962565128) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 936836693155217544) (lf 900825487650652224) (lf 882787994900496406) (lf 936836693155217544)) (node (lf 16644571321) (lf 8486340038001930223660) (lf 8191291225207982391364) (lf 16644571321)) (node (lf 5973385241) (lf 1130480481410842632) (lf 5973385241) (lf 5973385241)) (node (lf 3293455) (lf 8191120055436793167880) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 139647305891926) (lf 7231862355198526914592) (lf 102814874558611)) (node (lf 5033730115) (lf 9150449853951027707962) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 1130491477735243802) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195205) (lf 5682272791614206427148) (lf 3195205) (lf 3195205))) (node (node (lf 106113677910173) (lf 1116994970222805016) (lf 7674728330355460833316) (lf 106113677910173)) (node (lf 57729796874249) (lf 1035933474257322048) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941677) (lf 138002668585008) (lf 1941677) (lf 1941677)) (node (lf 3309935) (lf 7453376395475658784780) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 7969903243938975268876) (lf 286725)) (node (lf 864779649745649808) (lf 105558888153112) (lf 891802893152731172) (lf 864779649745649808)) (node (lf 114912455614661) (lf 1026926275271098432) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538450182190) (lf 111063023444042) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 221195) (lf 837755301926486044) (lf 972858889278455828) (lf 221195)) (node (lf 783720904639398026) (lf 837755298638151708) (lf 122058139484208) (lf 783720904639398026)) (node (lf 8781650092566125297862) (lf 1144039658134208588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905708437688) (lf 7305586267904576503816) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570224147) (lf 1035933476740448320) (lf 82470351798294) (lf 5570224147)) (node (lf 1531963) (lf 864785691555921964) (lf 8191291226307494019142) (lf 1531963)) (node (lf 5973286937) (lf 1130491476527284232) (lf 5973286937) (lf 5973286937)) (node (lf 3227927) (lf 909801896485978120) (lf 3227927) (lf 3227927))) (node (node (lf 837755303000948874) (lf 7114276875) (lf 7453232291282698944544) (lf 837755303000948874)) (node (lf 14161584323) (lf 8412616119798322495546) (lf 14161584323) (lf 14161584323)) (node (lf 13134568224772871192612) (lf 138001058578458) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 675616916899020812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7969669061156398088212) (lf 1204363)) (node (lf 12013887651) (lf 116553870311448) (lf 91266444820518) (lf 12013887651)) (node (lf 50033081294923) (lf 954873077937373256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007735) (lf 1130525565549002822) (lf 1007735) (lf 1007735))) (node (node (lf 86321394720901) (lf 1116978478823964700) (lf 909808495569223700) (lf 86321394720901)) (node (lf 95119232770189) (lf 8412616103305648078876) (lf 999910174259494960) (lf 95119232770189)) (node (lf 14295916691) (lf 1117009263874228308) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 8191047997842755108872) (lf 1941693) (lf 1941693))) (node (node (lf 5704458261) (lf 116553870311435) (lf 909809595080851478) (lf 5704458261)) (node (lf 12685107373) (lf 954857684640301100) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388194831515674) (lf 137997836943368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 7969849198544423469064) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 136348502524010) (lf 101165808025632) (lf 121506572230797)) (node (lf 125908377182403) (lf 1144016568389910586) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 1130514567882424352) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7231844329804901122060) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 94567328481304) (lf 828750302298767380) (lf 9463472261)) (node (lf 125355869642884) (lf 125351037157400) (lf 882796793409601574) (lf 125355869642884)) (node (lf 42336231399437) (lf 1117002666804461640) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 5682227753418909384712) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 7010483406417541988374) (lf 1302667)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 909835988728627270) (lf 4228243495)) (node (lf 121510599237781) (lf 125351439925334) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555360443547838) (lf 738665108900970504) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 84023517438318590189256710) (lf 116557292978260) (lf 7453223280784909303834) (lf 84023517438318590189256710)) (node (lf 140200686117051) (lf 1026915279752052780) (lf 140200686117051) (lf 140200686117051)) (node (lf 17047478430) (lf 675621316220600340) (lf 17047478430) (lf 17047478430)) (node (lf 3309873) (lf 7674755336560062316552) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 85767946993688) (lf 7969741127546529169444) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 900825484362317888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 828753600296828940) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 6039994379) (lf 7674584206371291693076) (lf 1237127)) (node (lf 3288637449) (lf 139646433312792) (lf 101166478655530) (lf 3288637449)) (node (lf 6375989323) (lf 1117009263874179148) (lf 6375989323) (lf 6375989323)) (node (lf 1040503) (lf 828743704423596040) (lf 1040503) (lf 1040503))) (node (node (lf 3288473609) (lf 102263910252602) (lf 828753600967917590) (lf 3288473609)) (node (lf 102266595197074) (lf 9150620974244193681436) (lf 8191246185913173721150) (lf 102266595197074)) (node (lf 5973401685) (lf 139646433312858) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 7305658325498614562824) (lf 3227913) (lf 3227913))) (node (node (lf 10330573011789929414664) (lf 126452897726550) (lf 999900282681540634) (lf 10330573011789929414664)) (node (lf 106115691421881) (lf 1116987273641803820) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 6272559594774731063308) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 1116987273641295896) (lf 1071946878650023972) (lf 14966579351)) (node (lf 57730333745223) (lf 8486457142587358347328) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261412394) (lf 1130511270018580522) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408231) (lf 909804095509233676) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 936825695286984716) (lf 548883)) (node (lf 2885984291) (lf 105560230330392) (lf 972867686445547556) (lf 2885984291)) (node (lf 114912455614601) (lf 9371981922920320254016) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 138004682702958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 954848892238331932) (lf 891813891221798932) (lf 1269899)) (node (lf 1417261) (lf 7822284264148849655836) (lf 104460584468528) (lf 1417261)) (node (lf 5436448841) (lf 136347495776332) (lf 5436448841) (lf 5436448841)) (node (lf 1040507) (lf 8191029983444245594120) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 101165136936982) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 8486367059599694495788) (lf 999907975907491910) (lf 11585104751532957843482)) (node (lf 136354006204616) (lf 1130496974085505032) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162395) (lf 74773770403848) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 136348770959450) (lf 7453250305681208459296) (lf 18143888236557)) (node (lf 15235342531) (lf 9371846811632964010042) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260036) (lf 1130514567479771162) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490121) (lf 6272586616372495335436) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 3539325) (lf 6051225691885624573972) (lf 1597587)) (node (lf 3020202019) (lf 126450682920984) (lf 936849888703545382) (lf 3020202019)) (node (lf 58829979607107) (lf 954873079279550536) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 1130522267282505802) (lf 1007699) (lf 1007699))) (node (node (lf 702640716170477700) (lf 837764098019508268) (lf 999880488116797460) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 9371846795140289593372) (lf 999917870841004080) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227967) (lf 6272613635771236352008) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 117108525670547) (lf 6040420363) (lf 999881587628425238) (lf 117108525670547)) (node (lf 12684992669) (lf 1035922479140929580) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 1130491476795719692) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 7305793433487435923464) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638221) (lf 139646433312779) (lf 7674737335355692335136) (lf 103914654638221)) (node (lf 125908377182341) (lf 1144016568389943354) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563297027211302) (lf 1130494776941264932) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473749) (lf 7969714092754625363980) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 105562176487448) (lf 7674566191972782178324) (lf 10000375941)) (node (lf 843815) (lf 139646433148952) (lf 8191246172719034187814) (lf 843815)) (node (lf 59928551661581) (lf 9150611991234194735176) (lf 59928551661581) (lf 59928551661581)) (node (lf 1728691) (lf 6272523563778688778248) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 94567328989228) (lf 8191075027137100775446) (lf 1433735)) (node (lf 12819226795) (lf 1035913683047989276) (lf 108864000032838) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 1117019159478976598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 7305649318299359805448) (lf 3195139) (lf 3195139))) (node (node (lf 10604437638) (lf 1026937269984591883) (lf 8191102050933888303130) (lf 10604437638)) (node (lf 140200551866527) (lf 1144008871808516140) (lf 140200551866527) (lf 140200551866527)) (node (lf 6376071249) (lf 1130493676355878932) (lf 6376071249) (lf 6376071249)) (node (lf 3473717) (lf 8781559980984648679432) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 1116978477548142616) (lf 7305676355290286866468) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 9371846814931498893376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 1130512369261789222) (lf 7047274569) (lf 7047274569)) (node (lf 3375457) (lf 747674510937079820) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899020805) (lf 126452897726488) (lf 747678905225494548) (lf 4899020805)) (node (lf 1333122666856742920) (lf 774704902915325980) (lf 93465468076074) (lf 1333122666856742920)) (node (lf 7449862223) (lf 126450683002956) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 7969660047360073564168) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 102263641948218) (lf 8191102048734865047574) (lf 5436219409)) (node (lf 20669825044) (lf 9372062967922403770396) (lf 7674737355146901635140) (lf 20669825044)) (node (lf 8120901719) (lf 9371981942711529554020) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 8191102041038283653128) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 7114244107) (lf 882790196339834906) (lf 50031738724379)) (node (lf 106115624304824) (lf 864793388137316410) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 1130507970141470742) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 102259682131992) (lf 909828290805055524) (lf 35736342732825)) (node (lf 57729796874309) (lf 105559156768832) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 1130522265135022122) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 972878683977744396) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 5903633724897170210836) (lf 1138821)) (node (lf 6644129827) (lf 954873077803057176) (lf 7453250308979743342630) (lf 6644129827)) (node (lf 119310502109321) (lf 954873077803089992) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452463) (lf 1130517868430622782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740957921293) (lf 85770967400476) (lf 999900282278887444) (lf 24740957921293)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 972885277557686320) (lf 24741897609229)) (node (lf 114912791167120) (lf 1026937269984608340) (lf 114912791167120) (lf 114912791167120)) (node (lf 2089211) (lf 6125012661583527231496) (lf 2089211) (lf 2089211))) (node (node (lf 14161207443) (lf 109960491614280) (lf 8191210135125922136086) (lf 14161207443)) (node (lf 105015911211163) (lf 7822320301741961707564) (lf 972888577166475338) (lf 105015911211163)) (node (lf 16644776136) (lf 1130507969201946632) (lf 16644776136) (lf 16644776136)) (node (lf 3293467) (lf 891813890416492552) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635340) (lf 125351439925259) (lf 891800691847594016) (lf 1279039888305635340)) (node (lf 46734412128323) (lf 1116994970222952506) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820014244) (lf 1130534358689366042) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293515) (lf 7453178237092054122508) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 3441023) (lf 7231817312605183361044) (lf 872488965)) (node (lf 6778363941) (lf 116554004594712) (lf 1071957877524906022) (lf 6778363941)) (node (lf 113263322349706) (lf 1026930672914841672) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056437) (lf 1130525566220091472) (lf 2056437) (lf 2056437))) (node (node (lf 139275) (lf 954857684640038919) (lf 7010456384819777716246) (lf 139275)) (node (lf 1062952877763625100) (lf 85769021128732) (lf 891817192172601406) (lf 1062952877763625100)) (node (lf 1531270608053633044) (lf 1144030862041235540) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902529086) (lf 7305631303900850290696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558232961156) (lf 7114162187) (lf 828750302701420570) (lf 116558232961156)) (node (lf 69823350956091) (lf 954857684774584364) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523604055) (lf 1130496974353940492) (lf 8523604055) (lf 8523604055)) (node (lf 3326251) (lf 8191237149027105013768) (lf 3326251) (lf 3326251))) (node (node (lf 8117288054694580748428) (lf 1144050654123114616) (lf 972865487422292000) (lf 8117288054694580748428)) (node (lf 8412670170696942895236) (lf 9371972912422530613306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 1130507971080994852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 828752500785184780) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 5100470283) (lf 6125057704176870785044) (lf 13221666949)) (node (lf 126455515504774) (lf 136347495645208) (lf 8191264187117543702566) (lf 126455515504774)) (node (lf 12249124496039062568972) (lf 1117002666804592712) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007253) (lf 8190984947447971807240) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 102259682131979) (lf 738672805482364950) (lf 1695919)) (node (lf 16040583343) (lf 1026906483659063324) (lf 114361558171728) (lf 16040583343)) (node (lf 52232775721031) (lf 1144050653250650198) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 8191093033839028895752) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 1117009264881107028) (lf 7674611231267590848538) (lf 18143619768329)) (node (lf 9371810785588751483038) (lf 1116987273641672748) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 193520355442768) (lf 1130507970007253012) (lf 193520355442768) (lf 193520355442768)) (node (lf 3408183) (lf 8191327221019652587528) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 900814488306286616) (lf 8191120070829955956772) (lf 10805829787)) (node (lf 1646665) (lf 1026926274868248640) (lf 1646665) (lf 1646665)) (node (lf 61030211084387) (lf 1130517866820010022) (lf 61030211084387) (lf 61030211084387)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 9329000472) (lf 7674593213570546450452) (lf 79174032212100)) (node (lf 58827831861283) (lf 8412490002516081475612) (lf 7674755355251759988778) (lf 58827831861283)) (node (lf 14966989007) (lf 125351037190220) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 5903633718300100444168) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 1116994971498381370) (lf 7453250300183650320406) (lf 10805715081)) (node (lf 170432221659158) (lf 7822257251347178405932) (lf 7674755369545411149892) (lf 170432221659158)) (node (lf 66526426882073) (lf 1117019159479009382) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 7010528434717234380808) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 136348770959446) (lf 6272631663363885400096) (lf 85232590957989897410068490)) (node (lf 106115490054304) (lf 8412580091001303466042) (lf 106115490054304) (lf 106115490054304)) (node (lf 1035953273856082082) (lf 1130525562327777302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506497) (lf 8191020978444014092300) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 1026922976333217816) (lf 101166076461092) (lf 4362346521)) (node (lf 57729259970569) (lf 1116998268757917760) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 138001460478000) (lf 7315497005) (lf 7315497005)) (node (lf 3342701) (lf 7305793435686459179020) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 675621311187435540) (lf 1138823)) (node (lf 15235063971) (lf 1035937872303685656) (lf 909818389160394790) (lf 15235063971)) (node (lf 972888033719779464) (lf 1035937872303718472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949932) (lf 1130534361105285182) (lf 1949932) (lf 1949932))) (node (node (lf 80999653353768227677749252) (lf 1035913685531148316) (lf 7674737328758622568468) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 900805692481929244) (lf 972886377069330480) (lf 59926403915789)) (node (lf 6107619411) (lf 1144030862041071700) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 7231817306008113594376) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 882787997316579350) (lf 1220629)) (node (lf 9224227824150619963546) (lf 8486403088396713525292) (lf 999913473465630800) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1130514566271811592) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 999900281473581064) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682651) (lf 1117019159478976519) (lf 87967909937184) (lf 121506840682651)) (node (lf 55531042086981) (lf 102260621885498) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 137999447097376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 6051252709085342334988) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 9060401163) (lf 6051252713483388846100) (lf 2483134469)) (node (lf 125355869642914) (lf 116555346771992) (lf 7305793449980110340134) (lf 125355869642914)) (node (lf 44535388921925) (lf 1144024264971305032) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 94563771711499) (lf 6051252714582900473878) (lf 1187975)) (node (lf 4228259887) (lf 954848888949997596) (lf 909834889216999492) (lf 4228259887)) (node (lf 119311307530389) (lf 7114276950) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310388927) (lf 8191075019440519381000) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080579607) (lf 139646433067019) (lf 7453205266386399789082) (lf 2080579607)) (node (lf 8523341883) (lf 954857686116761644) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 1130514566540247052) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 7969885227341442498568) (lf 3522861) (lf 3522861))) (node (node (lf 8117414157133615890572) (lf 900805692213133336) (lf 7010510435711887654948) (lf 8117414157133615890572)) (node (lf 56630687899719) (lf 1144016568390074426) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 1130517866685792292) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391835) (lf 7969732107153134878732) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 9060401176) (lf 7010501419716539875348) (lf 188423)) (node (lf 7046750245) (lf 1144039658134208536) (lf 8191327237512327004198) (lf 7046750245)) (node (lf 5436465223) (lf 116554273030220) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 5903624711100845686792) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 102260353220619) (lf 7969732112650693017622) (lf 2214731789)) (node (lf 4362477585) (lf 1026906484061798428) (lf 1071978769453793374) (lf 4362477585)) (node (lf 52232641372183) (lf 126450951569498) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 747672308155727880) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233365) (lf 9060434006) (lf 882806692369694746) (lf 48930482233365)) (node (lf 35738356162593) (lf 9371972904725949218860) (lf 35738356162593) (lf 35738356162593)) (node (lf 193519952724000) (lf 1130534358286712852) (lf 193519952724000) (lf 193519952724000)) (node (lf 3359035) (lf 5534689831825006821388) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 94564040146968) (lf 909817289648767012) (lf 10671579287)) (node (lf 40136939708425) (lf 1144019866924712000) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 765688909446594572) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109960827576454) (lf 139647037456408) (lf 765693303735009300) (lf 109960827576454)) (node (lf 90068884532266470469812234) (lf 7379535384781250838556) (lf 104465953177648) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 139646433181772) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 675614714117668872) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 105558217064459) (lf 891795194289455126) (lf 1204243)) (node (lf 16644571321) (lf 837764095804915756) (lf 936856481612562500) (lf 16644571321)) (node (lf 66526426865737) (lf 1130484879457419272) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 101164196954120) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 125351037190155) (lf 7969732118148251156512) (lf 102815008776339)) (node (lf 5033746499) (lf 9371810782835944980538) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 6051207673089068548108) (lf 3162439) (lf 3162439))) (node (node (lf 106113677893777) (lf 1144016568389681176) (lf 8191237164420267802660) (lf 106113677893777)) (node (lf 57730333745161) (lf 105560230543424) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 138003608223792) (lf 15906676909) (lf 15906676909)) (node (lf 3342703) (lf 7674737324360576057356) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 8191264172823892541452) (lf 548869)) (node (lf 105563922088080) (lf 105559156588568) (lf 8191264186018032074788) (lf 105563922088080)) (node (lf 119310502125765) (lf 9150611986836148224064) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538181550126) (lf 138002266783818) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 900805696709787676) (lf 81370840170516) (lf 352267)) (node (lf 837765199746654346) (lf 837755299711893532) (lf 12348882992) (lf 837765199746654346)) (node (lf 1712209) (lf 126450951569484) (lf 1712209) (lf 1712209)) (node (lf 1121531563521802424) (lf 7453160220494521352200) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570256915) (lf 105560230330379) (lf 855785094336987158) (lf 5570256915)) (node (lf 34638576050203) (lf 864785692227010604) (lf 936857581124190278) (lf 34638576050203)) (node (lf 8120901657) (lf 1130493675550572552) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 936823494652854280) (lf 3277079) (lf 3277079))) (node (node (lf 837756402512576650) (lf 9329000538) (lf 7969741125347505913888) (lf 837756402512576650)) (node (lf 15235326147) (lf 8486403096093294919738) (lf 15235326147) (lf 15235326147)) (node (lf 13134568226422339960868) (lf 1130507970409906202) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3408201) (lf 5903651734897633214476) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335435) (lf 3441021) (lf 8191029990041315360788) (lf 1335435)) (node (lf 15235113123) (lf 5771984920) (lf 855785095410728998) (lf 15235113123)) (node (lf 58829174317131) (lf 954873078205808712) (lf 58829174317131) (lf 58829174317131)) (node (lf 974947) (lf 138001997692998) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 1144000075715018763) (lf 936830093333495828) (lf 95118293082253)) (node (lf 130303739125901) (lf 8486403079600620503068) (lf 111057654333488) (lf 130303739125901)) (node (lf 116562394103954) (lf 1144030862041104468) (lf 116562394103954) (lf 116562394103954)) (node (lf 1810621) (lf 693629116385280008) (lf 1810621) (lf 1810621))) (node (node (lf 5704491029) (lf 116557561364556) (lf 936831192845123606) (lf 5704491029)) (node (lf 12685107357) (lf 94563771973676) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 1130534357481406472) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 8191210127429340741640) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 136347495776267) (lf 7453340377673756033056) (lf 88521223348365)) (node (lf 125908377215173) (lf 1026922976333479994) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 1130517866417356832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 7305631306099873546252) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 102263641554968) (lf 7231844334202947633172) (lf 10000343173)) (node (lf 1368103) (lf 126450683002904) (lf 7453376409769309945894) (lf 1368103)) (node (lf 59928551710733) (lf 1144024264971337800) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056371) (lf 5903588682303826657288) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 7453205264187376533526) (lf 1433739)) (node (lf 7449468967) (lf 9371900838335818137628) (lf 936857586492899398) (lf 7449468967)) (node (lf 119311307415701) (lf 1117018059967332438) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555359906676926) (lf 828752500516749320) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 86871553228934) (lf 116554273030155) (lf 828753601236353050) (lf 86871553228934)) (node (lf 140200686117039) (lf 1035922479141011500) (lf 140200686117039) (lf 140200686117039)) (node (lf 139652943691934) (lf 1130485979774369812) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375413) (lf 7969903241739952013320) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 1026906483658555416) (lf 8191102056431446442020) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 900825484630753344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 137999849750566) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244383) (lf 7453232280287582666764) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1368199) (lf 9328869400) (lf 7969732111551181389844) (lf 1368199)) (node (lf 7046832165) (lf 1144050653250650136) (lf 891806189405732906) (lf 7046832165)) (node (lf 7449731147) (lf 1144030862041055308) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7305577260705321746440) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 1026922976333217803) (lf 7305658333195195957270) (lf 5435957257)) (node (lf 2523172) (lf 9371981903129110954012) (lf 7674755366246876266558) (lf 2523172)) (node (lf 48934106603593) (lf 1144050653250650202) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7453232278088559411208) (lf 3178765) (lf 3178765))) (node (node (lf 10330573015638421454856) (lf 126450683002891) (lf 7453340374375221149722) (lf 10330573015638421454856)) (node (lf 106115691421857) (lf 1144008871808679980) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459523) (lf 1130496975025029142) (lf 7181459523) (lf 7181459523)) (node (lf 3522875) (lf 666609713886167052) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 1144008871808172056) (lf 855785095276511268) (lf 14966841503)) (node (lf 48933166964745) (lf 954868681233039424) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 1130512369530224682) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424615) (lf 972854491231944716) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 8191327223218675843084) (lf 548899)) (node (lf 6644080675) (lf 1116998268757737496) (lf 999889284209819684) (lf 6644080675)) (node (lf 119310502125705) (lf 1116998268758081600) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718415) (lf 1130511271360757822) (lf 17114718415) (lf 17114718415))) (node (node (lf 1400971) (lf 85770967367708) (lf 909828289731313684) (lf 1400971)) (node (lf 26941055131685) (lf 864776896133988380) (lf 891820483057057840) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 139646433312844) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007723) (lf 675614717875765256) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 7305766419586253045782) (lf 14161191059)) (node (lf 1414197357163397146) (lf 864785693569187884) (lf 8781650087062056714310) (lf 1414197357163397146)) (node (lf 14564360392) (lf 137997836484616) (lf 14564360392) (lf 14564360392)) (node (lf 3195163) (lf 1071931485487235080) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 139647037456474) (lf 8191120068630932701216) (lf 15944730714125)) (node (lf 14161633475) (lf 102260621803578) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 1130517866014703642) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162443) (lf 7010456379322219577356) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 3359103) (lf 6125012668180596998164) (lf 1597603)) (node (lf 368677) (lf 7114162200) (lf 972878685722574886) (lf 368677)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 864785690750451723) (lf 5903651740395191353366) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 85767678951452) (lf 118754235842608) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 1035944469642133588) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826975096895) (lf 720650710391455752) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108525670533) (lf 125351037075467) (lf 6051252716781923729434) (lf 117108525670533)) (node (lf 864795044787617948) (lf 94565114150956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6376087631) (lf 738667312957390860) (lf 6376087631) (lf 6376087631)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682637) (lf 139647305891946) (lf 891800694129475616) (lf 121506840682637)) (node (lf 1026937276696404162) (lf 8486529196882861523002) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143526567) (lf 1130496975964553252) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 720652913172807692) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 105557411430411) (lf 7969714097152671875092) (lf 11074117765)) (node (lf 95668720124038) (lf 125351037190168) (lf 891803992664358950) (lf 95668720124038)) (node (lf 12249124497688531386436) (lf 9371972920119112007752) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224480056518695862450) (lf 630578717843881992) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 720658410730946582) (lf 1695879)) (node (lf 16040452267) (lf 85769021210652) (lf 936859785516154954) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 1144040757645852758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3219847) (lf 7453223270889304653832) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 1035944471588290644) (lf 747682207518474266) (lf 18143619768341)) (node (lf 864796144299262110) (lf 1026915279752085548) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376071201) (lf 1130494775867523092) (lf 6376071201) (lf 6376071201)) (node (lf 3506485) (lf 7969930263337716285448) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 1144000075715018776) (lf 7453250307880231714852) (lf 4228112407)) (node (lf 1035937878814244998) (lf 954868679756578880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032805) (lf 1103492970520854566) (lf 8121032805) (lf 8121032805)) (node (lf 3408225) (lf 828755799320117260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677860873) (lf 126453166161944) (lf 7231871355800711905300) (lf 1677860873)) (node (lf 1400875) (lf 7822194192156302082076) (lf 909828291207708714) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 7114244172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 102261695397899) (lf 747680008495218710) (lf 9731940489)) (node (lf 4228177943) (lf 7084387488397454164012) (lf 7969885260326791331908) (lf 4228177943)) (node (lf 5973401625) (lf 1117018059967381604) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 747672311913824264) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 9329000534) (lf 909811794104107034) (lf 85231410240267290920763402)) (node (lf 869299194305118368) (lf 7822284280641524072506) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789603) (lf 1130512368188047382) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 7453151215494289850380) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 954865381221548056) (lf 936849888569327652) (lf 2214830105)) (node (lf 44535120437257) (lf 1026926274868330560) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 1130525563669954602) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 999900281742016524) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 6051207677487115059220) (lf 1204357)) (node (lf 11208532131) (lf 109956934729752) (lf 101166210220070) (lf 11208532131)) (node (lf 119311039013001) (lf 109956934762568) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144045712428351662) (lf 1130522266477199422) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42333143965709) (lf 85767946993675) (lf 101165002719252) (lf 42333143965709)) (node (lf 59926403964941) (lf 864776897476165660) (lf 107759119401008) (lf 59926403964941)) (node (lf 1728595) (lf 1035944469373567060) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 693629112627183624) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 109960223211592) (lf 7305793441184017317910) (lf 12013756563)) (node (lf 102816351084699) (lf 900814489246040108) (lf 999910174930747466) (lf 102816351084699)) (node (lf 136354006204616) (lf 1130511267736879112) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375389) (lf 909828288926007304) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305586188) (lf 1117018061242564708) (lf 909815090625511456) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 954865381624414266) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130493677161185312) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7674539165976971395084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 7305604288900155785236) (lf 1409359877)) (node (lf 125905692565667) (lf 116554273030168) (lf 7453340380972290916390) (lf 125905692565667)) (node (lf 13826089098) (lf 1035937872303800392) (lf 13826089098) (lf 13826089098)) (node (lf 2007267) (lf 138002668781648) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 954857688062918700) (lf 7453178242589612261398) (lf 253963)) (node (lf 1433647) (lf 1116978477548535836) (lf 972881985465417790) (lf 1433647)) (node (lf 1531272257522401300) (lf 9372062998708729348180) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 14093884496544902398014) (lf 7453205256490795139080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954848892909928580) (lf 9329000524) (lf 7010483408616565243930) (lf 954848892909928580)) (node (lf 8523358271) (lf 954857685043019820) (lf 8523358271) (lf 8523358271)) (node (lf 8523604047) (lf 137998104920076) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 882780300735184904) (lf 3375405) (lf 3375405))) (node (node (lf 8117414157133615939732) (lf 774704900767711256) (lf 999887085186564128) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 1035930175990972474) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 1130511269615927332) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424599) (lf 7305649320498383061004) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 9328754712) (lf 6272631656766815633428) (lf 13221798021)) (node (lf 1035923583015338118) (lf 139646433181720) (lf 909818391173873702) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 1144024264971468872) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023543) (lf 630578721601978376) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 954865381221548043) (lf 828752501456273430) (lf 7600842271574581133446)) (node (lf 1071961176664260774) (lf 1116978477548650524) (lf 999917876880851032) (lf 1071961176664260774)) (node (lf 52232775720983) (lf 125351439925338) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 738665112659066888) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 1117009263874179083) (lf 8191120065332397817882) (lf 48930482233367)) (node (lf 1144019871287591070) (lf 1144008871808548908) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520355442720) (lf 1130514567077117972) (lf 193520355442720) (lf 193520355442720)) (node (lf 3424567) (lf 972852293282758664) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 94563100622872) (lf 765702103586127908) (lf 10805829783)) (node (lf 44535120453701) (lf 1035933474257207360) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 1130525563401519142) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 7674611223571009454092) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 136348502523928) (lf 7969741118750436147220) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 774704904928591900) (lf 8191264189316566958122) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 126450683035724) (lf 16040730831) (lf 16040730831)) (node (lf 66528440295513) (lf 6051207670890045292552) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14026940553) (lf 1144016568389681163) (lf 8191120063133374562326) (lf 14026940553)) (node (lf 170432221462550) (lf 837764094731173932) (lf 909834883848290372) (lf 170432221462550)) (node (lf 5973385289) (lf 1144040757645885542) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 7305676339897124077576) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 139647037456470) (lf 738678303040503840) (lf 87421711769747)) (node (lf 1597507) (lf 8486367067296275890234) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 137998776467478) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 666609717644263436) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 1035930175722176536) (lf 7453340379872779288612) (lf 4362346513)) (node (lf 57730333810761) (lf 1144019866924793920) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429720636300764741676) (lf 138001997414448) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162479) (lf 7674728317161321299980) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 828744804740546580) (lf 1204359)) (node (lf 11476983971) (lf 109958276907032) (lf 936839987327270950) (lf 11476983971)) (node (lf 972891882211819656) (lf 109958276939848) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15973843152) (lf 1130514570298343492) (lf 15973843152) (lf 15973843152))) (node (node (lf 81000833945388945089052676) (lf 85769020735499) (lf 8191246162823429537812) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 7822320292945868685340) (lf 108858631045168) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 1026937269984641108) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 7305604282303086018568) (lf 2056413) (lf 2056413))) (node (node (lf 5704425491) (lf 109960223342664) (lf 7674737329858134196246) (lf 5704425491)) (node (lf 9224218816401005428890) (lf 900814490588217388) (lf 999917871512141912) (lf 9224218816401005428890)) (node (lf 12765696389844703002698) (lf 1130517864806744072) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 101164197412872) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 855785095008075808) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 1026922976333447226) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 101165808181280) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457359) (lf 6125039685380314759180) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 136348770959367) (lf 6125039689778361270292) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1117009263874179096) (lf 7453367402570055188518) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 1026930672914874440) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023635) (lf 138004682096744) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 94567328825388) (lf 6125039690877872898070) (lf 1302673)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 936856486981271620) (lf 7449485359)) (node (lf 121510330785989) (lf 136347495645270) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773386943) (lf 720650714149552136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838675991) (lf 116557292945492) (lf 7674566195271317061658) (lf 5838675991)) (node (lf 96114251527134608856825886) (lf 9150539918246993887276) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 1130525561656688652) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 8191246156226359771144) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 85767007469592) (lf 7305658340891777351716) (lf 1302559)) (node (lf 47834057990211) (lf 9372062984415078187066) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108012517094375590) (lf 1130525563267301412) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440987) (lf 8191093036038052151308) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 5771558923) (lf 7231862348601457147924) (lf 319495)) (node (lf 3288653833) (lf 126450951569432) (lf 972868785957175334) (lf 3288653833)) (node (lf 6376005711) (lf 1026937269984591948) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 6051198663690790535176) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 102263910219834) (lf 8191093041535610290198) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 9150611967044938924060) (lf 7453367415764194721854) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 1117019159478976602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 6040502283) (lf 909828290133966874) (lf 48929945329673)) (node (lf 175926223028272) (lf 1035922479409578028) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 5903624713299868942348) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 1026915279751708696) (lf 936838887815643172) (lf 12819095707)) (node (lf 48933703852103) (lf 954868679890862144) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 138000118186026) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506533) (lf 8781415867995595816972) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576452) (lf 139646432641035) (lf 7674611227969055965204) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 837755297698627612) (lf 111063023042608) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1035953265466703948) (lf 14966972615) (lf 14966972615)) (node (lf 206716307046488) (lf 828744803935240200) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1543675923) (lf 105562176667712) (lf 909809593067372566) (lf 1543675923)) (node (lf 2031801) (lf 9150422824656682041388) (lf 972885278631592004) (lf 2031801)) (node (lf 48933972287513) (lf 675614719150833672) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227925) (lf 855758700152225800) (lf 3227925) (lf 3227925))) (node (node (lf 6862900449933387776138) (lf 126452897726554) (lf 738678306798600224) (lf 6862900449933387776138)) (node (lf 6644392003) (lf 7822320309438543102010) (lf 6644392003) (lf 6644392003)) (node (lf 13134568226422340206660) (lf 1130494776270176282) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211591) (lf 6272568601973985820684) (lf 3211591) (lf 3211591))) (node (node (lf 864779649745649808) (lf 900825483422728216) (lf 882795693897973796) (lf 864779649745649808)) (node (lf 99135754527527676485877828) (lf 1116998268757950528) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 16845176880) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8191246158425383026700) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p35953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5124396472b903a1caaa52d4d3294a34d2a6ccde92736379aa6bc0e501be33eaa6ac25904be341aa69c299052236baa68c049299f09646cb54cd83c6532a392c7250dcb203437254cb80ca0532a64cd1d27363462a61c0d901ca342c03194c2a98f17746e954c59ba64e6c6e654c381ca037c68594371a65530634a84dd0a96375aa5fc0ed017152f617393db061552ee418875ca97303e4103546781ca037ca33948119f552de0698358a96b024421b54b381d2039468254b185ce52be9fa867aa95b152c6f754ab811602baa54c1c3039235eaa53c4d7197952961478d30800f011c00354a39ba6169471054a1903e1ba29a5c6310d364d2c400549f8dc21adaa4ec0f32937013c0555499903e1cb203bc40d00ed525e23f947ca92b07040c680b9013e524e379881d0dcd524604580450155523e0328077291b1a8434f8045008e06eaa40c4712901522e233846b1c411b663c280b90db21bf2a44c6f70171521e05c83c30dee52164068780a907017c0308dcca903022c21b547f86fa13741e3547d8d2a152aa3dc02b051551e6a2a8d9ca8ef119c23594759bf24e6c6fb542d811a50b2712d39b1c4951ce07684610dad51c622c86d6a8df011c03a546d901a1c123a2c705101a1bda36bc0b90df60b7c36b8744a8d74d8c30f5469810a021c6c0546781da039468f5465809e08eaa14c08b034e50a2381c81d0e05518e02280ae8d9f0174367542ba8561b8aa30c2d128bf019c127545d8ff21c4aa2dcdb71a0e0f746dc54598d2e087c1455457811602b2a2ac19b288d514e40f870ea8a31a8434e869705620ad404782cd2899513e15a944d84320a2aa25c47b0a951df640e877ca893207c37a54478d2e51160468182a8871a8434b869506ea0d42369c6970d2a07641b483548d9f040c05c86f50dee1b3c369870f0e0a05c42968144a8831a541ac543f81de01d2a1ec1df280d50ee0848146a8731a5c122c08f04894dfe048937ea86f011403a543590661fb641287eca85b1a5ca164245859a0a1a11ec23d00320912a19c415282d50c6046942ca85f152c71e542d8222061aa15c81d0de550a602680aaa84f11a42328e29273638caa12c6970d2a032c0668358a8471a7430e54218d2e1a54a0fc0bf01820d62a0ec06728370b44a0cc217049d505e031807aa82b4ce433c541380d20e041e754118036503e017823aa81b012c9ae540b8cc21ad4370c82f0dc22086410869aa81303d403a54078d2e50160468186a80711fc2a5533b89e22d321a9c65926750d461a980d106a11d6e30486c28dbf1b7c3ad53dba7b61d72111c2210446193aa00c6510a161a0a36ec7af0cfa1b7440c53ff8caa1aa29fec1ef0aad4fee0b68192a7f319649ef53cba7961d729fbc2e927eb20443a4c8250e911e86408867c8db7204c36d877306bd1b2e36587a1091d4fce07c8204a7e3199c1de84dea7df03542a453eda70600c29f5c6650d6d4fa60fa83608edf1b843b78360a7cf0d8417a93e58ede1d4e4188752a7c715549f0c7a9104a1f3a9efc68d0d6d1d2e3a583610db61dca9eec82f27b720c43a353d985d24e1634d93850e954f5e243861aa7ab04fc17a53d3849a0bca402c8050c611eae40a87aa8f771eec4188716a7a31a5433686c28e171b7438553cf8f4e4f3641887baa79720c440753c98ca21a0a9e3c6db0eae0bd29e2c6310f7e205440253c389be4f063d387b390621eca9dfc69706360c7417082848e371c6c9dec8150e954eee015802d0ae94ee611382cf05094ede33584ef027e13829dac32b0d514ece1658284a76315549d7c813102a1f429d6c6530b1a1a8c26553ab8cca0cdc17953a989ce4e9e24c84aea74b005c01683b0a747086c10c9394a7430c6c9ca808f04320b34142539f868a0c6a9cec6a7040608040ec836ca737024423c838908754e669cc8f4f07c23cf29ccd38d1ea60f9479d5397826200ac120431f8d2e0c9418f53958d2e0c7a9c9c0bf0186150a3b4c2bd05be0cfc39f881d0ed14e4634a83290d514e3e06180d304014e361fb83df1e814e2e03483ca800f018c07a80768003001c001800108ba0f7c26c83c1028a4e263c187078ff21c1a9c3c69b0fb64e1640a8826a707086c10e864ea70301a423c83caa6ff11ec21d537d8cda15029bdc0690d0619bc1e95379882e01da9bbc48301ad4dd608784a6a6e711d49b8509fa152409c26c909ea6e3076c2a1536f81ea075c100536d81ea4dae031807484131a549b193668407082405f82028d13194434453698d2a1a5c5de53679a3a146c691536583b6080221ac091070610d22a2c47300d210141c083cc8a8315140698540a6c7076c9b0c4750a8d4d7e0318473081a0f329aec06301ee104c03b443588e210d29adc473081a0f2a9acc69b06be208c4128770a6af197c9aac5070cf94d4e19686a8a6a31a4421485ed269f147c9a6c69b0f764d2e4188820a6930b3c14353478d2217b421485e4a68b19ec2c0934390221f6641287d8a6830a7c99fc69b0e761ffc414533d8d2210a4292533b8cf61ad499cc80f266f20c441753358cba13d433e533382320602998c6490c7e16fc2dc932f85a6093a996c5d30a0619fa995c65f0cf94ca625184a500614c9e34983330611095e10f82cb04ad4c96348852d093a147a1ffc4eb091a0ffa991c4ed0a062f121ffc3bd07fd) (ReplayFast.packedGroup 6 0x360aab3c6951bc637a4358851b19c155962ee8ba8aac703946b44803904a200c31855618d2a1a5c19983371759557e34a869718020cf45b94b718a762dc25d2c13f174936e66dc955d84be55661318dfeaaab014c098551781a602fc24a545b8c2e3802a13c087010602246cd8d351bd252042a88deaa83301acaac4ddb85860ae46fa4dbf8b6a185a6cbcd9703c255546eb955b1b7e09a471d4d979b2e55546dccddb04d6371a0cfc035006e34cc0cf8d4e9b2f034c06880c50d2a365c232846d08d2509c30b85b5086e38826cbc1df1b2e36e41348e1a9b73365ca998db92ab9389e1648df29b7336e43c0880d0dee07540df805b00d6021c16195590171365e6dc8781101a1bdc0ea81df037e016caad95611b6a365c04382c301c602e26dcd51701a2032c713955f2832034c062805b00d636ec9cd843b1b720ddc1c184dd28b60f02ab0d5332ab636baaafce2701a6034406580c5049e00bc21d82691c61389ea99816b0306389c2ee955b1b5e55761348df0aab7034406594189c4f545c06880cb00b6093c12a82170b2e51fc7138dc304d238fa713c5b51b7209a47134dc184ca09ac6e05517a85a545aaacc0e329663672aabc46d284d55560ef9553a85a097caa7555188ca02e2aa7cdf505de35a2a24c0110172512436646fb8df609dcaa6c7cb0e655136047944caa9355246ca554b80ca052aaa4c3071be5551e21d8df8aa7f0194084953eaa8b086415855438212538aaa0c0652a7f075c0a447858eda1e12a9ed5112a774fd41735493a92602e2a9cc04f054a086411d55378dea02e2a9acddf060e37d2a99c08f1a8d54c69b48362aa5f0b4c30e47258e4a07e2a96c67505fd1b9637286eaaa570c1c13b5529893a14b42905527810e09daa92c2d906c5548e19a835eaa431a8434e82b49a8f1a5c6a3551f90661d7e412875eaa3b1fe4398551b80c6545602394088f4b1e943b686f0a9ff01a42398381079553be04e94598e661f2c377536990261dca6a4c2671b25351e10f82cb051534a66948121024a2b0a694ca3d024e272a4d7c6950a8126ae0f4837091db19ec3aec69b1022209441141838eba53f4a8183310d420dc4a2c875d11da26ac350869d03063524a1681d5280e51546a3802b1a520bbc6a7824f0596354ca7f8d5083071a54476875d067a26bc4d594fd2a061a5ca77942d03aa501ca2a81830056005c0fe807526d25454a8ccd012a2f35a41358d76aa2b1a8434e815105de33ec6878d0b049e0b2c68694ff85620a44a7f54ef91da1d749b494ef2a2a04fc0eb8d5eaa2b1d74476936913560534a77813f1abd50ae05c942b00e5544e3508370aa1b005c02281bd030951663ae869728b20234085818503321a84a7e950306620dc2a77c695067a334aa75d4eb1ac2058468054eb82b2055c68249ab8d2a0cf44d554598eba53f4a8183310d42506c6818063008e01d407a8370a837360c1358d92a6d31a5419e8a649b0b02fc065946e97430194543c109029523b65438ba11abe36146c881e50d2e23b40a64d858d2e2ea4a89936897432a1ca16869717524da434a8ba10a8253ba6b1d3af0aad2a1e34b89f9027e2e823aec75d150e361c70182f90d2e1a8434e8df506e254340ea94551b6a0ad41178afc950f1a5434b875d06a223c44768d6329d61a5c350869f1b0a35241b481b7150e04844fc4d638d421a74a6d8d851b06506c6be822f04b2358c6bf82ad05a25162a0dd4db1b065084a0d80531afe097c03a8d02aa2714ec5d055118cb219ea3aec68b0eba08aca5e550d811a1a8434e869706e207540c3818328aa00ac00f801703fa08ec03a82b11a2a0a2c12f82cb1b951ef641287bc8ebb5434345830b0eba1d9c41887790e8e20e417382330d164fac31a86430d3a163c66b853b1989543e16a9422aa1b1a2c185875d10621d1c31a86430d2a1a74173822b0466163c678550ba756096417355098cbe19ec179826106bd1dbe3b7875caa0f155c9d7867c9027205440955058df602e29aac65926a91ea641287a8a9fb0d6ca7e833726d1540e34b94fd16f153fe34a869729fe2bf2a80c5c5176153fe19e8b66a9fb1a54199833d18211ade33185350d6d53ee70984671c3953e6046869705120a1c01580d1280d53de2088622a9eb0754a2a542d83ba50b20cfc08d0d2e042c0cf8184a9e70cf4185542981e250a2417c831105e4fe2a78cd810bba3632a21d4432845539e02494e6a6cf4d9c68154ed8d2a0b5434b8358a8871a5c16a869506b2358c0ec9442a9a311dc06b54c385720aec6e254a98906151a6b1cd63284653ac16a86d329da52a4a1c94690d2a1a5ca12835106b20d6c0f394d11aca3714a618dd700ba0ae436b94c588d21194a6254d1849e006410b94e729a234941328dc0a9df14ec6ba54ed8d2a1a5c0f18358a9d7508c16a86950d2e5392a74c2651b5953960ef8358a9b7042ca1e54d184ce09ac6858d07042e08ea6a5cd4b29a234a40c58d2aa9a306440c68d489a97352c6bd818f1a59358ea6d942305aa1b4ca738017008e0124a68943d29c6539412c8d4d029e358aa72c25929c9539e031869d00ea03dc31154e58d2e27444ee8049291a35f40b689b6a9c701940f18146a8e31a54a388616a9c310eca6fc4710c3d53761b480f503fd536e12f82611a4952a6a548d5f03823582a69c2790172)) (q (ReplayFast.packedGroup 6 0x365c35784591b46003c37e84271c22118c70944278dfa38ec34b83072ae6109c5d44da38d5e11640f186951b4655b42a58e189b475064ac08e251b2e38ec0f186a10d2a1a5c183948126c60dc45b9835d1b455206a4095891c4952063578e2504be5312a0cd5811c4a365c357845908c65064357846908c638ec18395a704de1a8434e86971c5e52041588d3f28fb0a4457b4e258d5e078c7128df728ea1194ae85477aac2557a712c6af08c611a46fc84371bf9365e35781e31b2e555c70a8e3908d6119cae18e249c7337cc0478d4704be377270ec6af2b8a38e423395b9273638aa70ad4771c01365e35781e31b2e3854a6c84652b3a37ba70ac4692b4610dc6f74d9788b2567a6a0cdfb1bbe0b3c70e46afa8462384a1195c51c2a021402d86af1b2e54ccab780b90dea207c396870f2aea55c416980671c7602140f18697060e23940ba800b04ee0a44ac0847701ae03cc1358d409b5b531c6ee4d97a846571470a86af1b2e376c6d6947c9b2f571470a8d972b7e1abcae395ce9c2b072c0e08e152b75365e6cb947d1bb61abc6d6ce3b010a016c34b80b90dea207c387872d04be372c18388e502ea05cc005818904ee0a34148828f1a6652746d64d9787761abca3e8d972b9d51f635795c504be3752357d4230d5e23860f194ec8d5f508c6fa81cb0d5e54cc47046afab8a37ec23b8df5039638ec04281e300b61a2c34a86972b4202e437a881f0e1e574ca3a959f28fa377ca9a86af1bf9574e6fa81cb2b8a37ec1dd8d9711c323846ef55d1a92e37f2ae3c1e32b3d2386042805b1bb602e437a881f0e1e09bc71d81e30d2e54d4470817501fa040cae355cf84be3712ae6cdfd09ba35a2ae5c189015957266fa95c11c01571e0a48d68ab8b121cac055c3a92e56e2ae0c6950d2e0c1c3588bacab7f11dc2408e22ab7b176c2eb934a9c4f0df47134b9d8d2a1a5c5ce55bb8396073470c55b988b252d471455b7831a37fa357cba9020f2eb40ba85d90bbe1abc083934aab6b1dfc3c8c81f0f2156ce02b83b2ab5f00b421c474581721d140a24e3b9c761a540f195af0a95385634a8e1526c63682ad8c09108755096a1280d6ab5f38ec241957f88ea55faad6c6011721368ea4b8da2ab3338ac71c85dd2b3156ae34a8d9d26c637ea006c70f0e5a1e4400655998776190c31d86972b323752007c2d3001d56a61ae8b78ab4f1a540f184590a8d003618382c30396021400655a588ea120c71c4437812211ec21b547d83c651f2ad1c3bb08c611746f48d971c55568615e82c51b8d567e34e82cf1c3a188aacec69503c652a2acdc695295156662e195978b4a2edaacac27f001605baac9c5db26955646335934a9c7738eca11558f88e252d2ac6c09101aa10daac5c035014155fe34e861a9c7755fc6fe826b1c75562612f8dd6ab0f116c02d837d07c60f0aac2c0e501b634daac1c25f1ba555fe28d957f2b031a74311557f88ee52d4ab9d5731bf1387634b808f0516008470e55659a7a0ac4577c29115dd3876350869d0d2e023c143828b01ae086470e55639ba6098c71854a7851e510aa0cd4b51c25387607982b49c2f1a5c6dfc08f059e0a2c017847d0875365e23b86430c761a540478d47059e35b62df86168dfb024423e843683c7365c0f180e51b06078c0728db901a6034434b941903b2076cab194b51b7e55fcac086fd1c3238bc71e83072ac91bf634a8dbf0d2e1bf45cecbad0a6a2e7237ed58101a2034c6dc81e301ca558cabf8dbf296a50640ec81d7060e35b470e8e130bba1bf4a538e168dfb50640ec80d303c6039cab19581060e385437e8e10ab0303440698db903c6039407395632afe36fca0c81db03b2075ca9980cb0d2a378c6f38d671bde37cc6f586b11982135c6f6840b188e0f2c1c08de507ea37c2abfc00f1bed1bf605f86fcaafb38f426e8d78aad7146c6fe5563a832076c0eb81d903c603946dc95330d2e558c6df95351bfa13745ce4dbf83c60394a0c81db01b636fc69b8dfd290255aa6dfd41903c6034c0ed80e7018a38d428d8dbea83350640f14427884e2e3a37ec40b092910b637e80b8801b1a2c34a86970bba14740068bbd04f609fc21886ad085955ee6ba851b1ae1551e2638516a9e305440a2545b830653c46ca4e278bba10ca6ffc6950d62146c56c4dc18586389a6dfc4371c55078e6dc8d97037e034c068805b0d2a37046c18dbf1bea07640f181e7284636746b48dfd0c2e003c0aa81030b2e37fc6fb83e908d213740a29389078936fe6dc8dc101a603440628dbf28ee38040078df708c610dc6fc4dbf9b7254cc6e08ddf0586365c6c1830728d206fc06980d100b61a2c34a869701721bd440f870f0e5a1e44a2d8df7273637e4006800f1c0217745de8ba904fe09ec21886ad0a3a10b610a85f52695003e34a8dbe801b0b0c183800d001e05d4216827ea8b7365c6dc953328d237046ef82c3037e016c05c86f7101a1e0406980c51bfe0fa4a2d83c306ee0df4aa3545b81a6034434a85970b3a516aabcc28f1601522e178934a85270a4c9a54e29a91638a42318e32aaef1bcc05c5575aa6609ac6f8557384d638c2ab8c26b1c352bbe1ae830715dd55be6ed82bd1bc537066dc955b1b8155b623284691c264e6c70842c7aada0b1c1648dcaaadb37741628e1c9c4b3894717556b8a3637e2ab4cd7f04be) (q (ReplayFast.packedGroup 6 0x347c2a88d048e0337ac6cd85511bdd078e0f18dee8dfb12749a846f388ea035a357c01900e90286a4980a08c07146cabd82ef1bad121628e86ad2b7910ee01b8d0b1a020bbc68a4427806e190c31d86971a16345468e8d27060e17745d49367292e170cacb8d188797052400b9408820f1cb4387851b006e1a2c34a86971a1634541088307020e09fa163c6950df21fe43e494ad006e34346f48df308ce36046f186950d62146c0f1853f14ae13bc9b78ded081e523a0f1cdf30c8618ec6f385c31b2e559a03fc04b00fd067e022943e80df1fe43804037806e543c34b81e3288200de03780371b0e1a5c04681e3030e007c015955d1b964cbca1140e388b2118c0078e10806f01bc0f18695006e038c03395330db21bf40cf939b012201bc0f1869d0d2e0b1c6c58187005a5382163c09103c61a5c1e582c72b5e061a163c06f03c6016c34a8d831abe51a46ca80e508d602e437b880d0f020b1cad88377070636241ee83c109ba152c6c843cb83c60b1cad8802d02910b1e34e94de833f512c36540e3806e4e6c21180e328ea097c6e640e3806e038c04881e30d2e1abca168187005a10ec24284711ae60bbc6ea40e380de078c23e95b1005a501cab4403780de060c213819f2a6650aca168e25084e067ca99942b0d2e02340f18187021600b401580e3285a3704301805b0d2a0b1c7108d711aae37a401b8151010e0f2c05c84592aae152c71743cb80ce016c379881d0dc60f2a163c427033e54cca158697011a078c0c3810b005a00ac071942d00de060c3668dc10c06016c34a8089058e02e422c846508ce50ba163c06f030654cc5ce806700b61bcc40e86e3058e17746f38d51006e05441e5c07307aa093c06a83ca858f09ac71f419f8c0601bc0f186950d5e50b40cf81cf0d96500c6b7419f8c06067cac19474833f109c16386af12ce09bc0cf8e1508ce38e20cfd4f9051a02240f194470312038ca16805b01721bcc40e86e71a56097c0cf809d1a660a94a744d2b9ad20bbc6e34967a8b638ea301c42700de060c3019533285650b40718e251b8226bca158697011a078c0c3810b01fa50b41dd8e2900de060c02d8967011202e437b880d0e0a2e7469585dd2afa53c46ae4d2b80b635446ba8dee973b38746bc496780b637a46b88d571c5e021c0a884dd0e891b366fc8ddf0bba3802301c42700de1abc30186cb173a1214a0c4603884e1abc34b808d03c6061c015942d0d2a180c2a58427058e1abc046942d01c61a5c0f18187005603f40858603077638a402d86cd01721bdc40687051a82554c35746cd8c760eec32185c3011238cc6b88e2f294613744b346038d2e03541458da2884f01bc0f18697084e180c6dc80672b020b4c0078d8b011a511c0c380d702161a8434f86cc8d5f01bcab44603884e078c350869f0d2e1abc0469447030e007c08586032b020b4c06b86cd81f203cc0de4603884e1abc5ce80e30c060b3c3669562973b01bc0f186950a961b2a071c1e301c60394a3c95848d9b0df423180892b421a5c04681e3030e042c07e942d00b602e437a86f7103e20343668705173a34ac6a0cd651a9e5304a784d2b8d2e02340f18187021603f402d8211002200dc12f8d52973b573c6ef46af80de506a301c3bb0c8618ec34a8d6c884f078c34b80c9019e03542408427030e00ac3018df704be093c6e646038d2e035406481e3084e061c015828b0db2042ca16806f09061b2c23b80cf0c0609442cb86ae8db3376cab78dde8d5f350471b826b1bf5180e23b86af0c06558a357cdd504be37ea301c37d08b2568403784830d9611dc301805b0d2e035406481e3084e061c015828b285a042c6b3808701721bdc406878103061a841f18d410db21abc1e085972ac251dc22095cd28e20dc41389455173a34fa213c06f09061b2c23b86030902116406180d50192078c02d8d831b1a363c6c88d8b057a02243578427087a11042cb8d891a560144057828d0aa251c46bd835b040d516ea16806f030617746b34e3ba85a38eaa15c06f28b550961dd85b8a8330354064806f0306078c34b84752b4a11ec6c78e2b030e1774015828b1bd5368e03781831ace38ec2ee8da29c7735e46d6c2ef1bb9359e6e282ef1acd35061f180e708b20354064805b084e35046b88d57010e00dc0a8942a890b1a5c06a80c903c6061c015828b285a01bc0c1848508f636b4712c1cf1af235c470ec5dd1acd36b66e0806f030638746cb8dad0b4a0bbc6bc4e1d81ce11642138da39a8e374a242c3bb0d2e03240f18187005a121c21c84849b2f37cc2d28dc49aeb1374a7846d980de120c365847d08b21b646c68dd3285a351e1778d708efb1df437148e1811a23826a0c06f03c61a5c6c68de911c351ec0c346d980de060c21486ae8d97073c0e98d75285a3642357c08907c6016c05c86cb0de5109e02d80890db2561a037c1e3084e036407280e700de56146fd808b28460b5423b942480df109c07380e501c638ec03786af2b5657246fe46af884e0394ac28ddf0116351c6e3842701ca5562037c6af08ee109c07281e301ce35040378df48d5f109c301c0e701ca37ea037c307084e38ec34b806f13e5109ea1188e10d5e38ec35086950d2e365c21395571c2a38746d1830717522eb43018e3d26c60dc46d58e1986ba2dca6d1c6af084e53ec9cd95b8884f) (ReplayFast.packedGroup 6 0x119c16380f1011601dc16b869700ca035c0f18427060e17746b682db1751078e01b8d0d03c611cc6b642c780be003421580772b42072c042803716021bec69a8d0d03c6037c07a8d6d08e60b1c05c443b806e1a8434e86971a4e37ccaa48e3d12ce146c1568dc3051e2bda215c0371a1e377c69b8d6c801b01dc3508371001a10ac6e98df91b4a0d743568e2f03ca351a215c00d01a20314350837100ee1a5c24281e508760a1c36682a508563664a678d9c88570a34a3b851d2b42072c042868b11520d740749503085612242ed85d70f92522c6b247c980be1b5a244cddd04b2370a21dc6a106e210ec2448d9905de3582244c35d2a062e746d685dd05de3712242c6a106e201dc3e484851b3a38042448dfc8c071a5c5b98b790a36177471e400d8d420dc403b95a10396021434a800d1ba637e47198da506ba180c3568e2f15de2ef42a546ad806e34740318da51c661a8434f86950d2e1ac46008b7d02da2a6ca4681b901de15442a78e2b26f238b2301cdf91b4a0d7401b8d1d00c61a841b8869d05ae37a43018307011603bc3568700801b01dc0068b71090a1a54abf854a977b017c047869701aa11d4143828d054a51cc12c8dbc890b1a841b88077090a357c01b86951a4e34149b38d2306ba1ac460044858d420dc434f81b90d9a033406084850d421a7c0dc8bbd1b5636a46ff946f1a951216345869506ba34ac2448d3f031a2a4454d8485152d34ae71e8d430a3606345484bbd806e349c6828d2b1a452dc635083712b42072c04280370d2a343c6e38d9d1c2a38042448dfd15de0114077854b00be00dc687806308ea11fc6fd8df71aae0df42d286f7101a1e0403c83d507852bbe34a93ef0d9b023c350869d0d2e513c14344898d2a146c3588c0103ea295a006c6a106e201dc34e82d708761f242448063001a022c07786ad81ae09de23a861e801b01dc350837108761a7c34e8697056206e43568aef0f921a549b080770d420dc421d869f03721ab4183869d056234b43e486950a96084402f83072b42072c042845908fe003440f86f51aae5664711400d860e0214396800d04ee0a446a146ad8d421a74158868b0d2a37cc6cd8d3506ba06345488a6915362a5c28e85ef0d5a564a244c0370d2e349c6868d050bba0c1cad4443b8d2a1a5c3669535177a0cdc5bc40778d3a1a8403b808f059e1a5c143828b04320ad40108019087650fc34b82cf011e0a2c10c8106887700dca1f8d0e820f00dca6a8d0a80ef01dc6e98df904c238c203bc695020e034c0688617017e032c321863b0d3a12240eb81db160201dc21d4b019ace1bec21d8d371ab9122634a810701a6034430b80bf0196190c31d869d0f9207942448d4100ef011431180770b7d12263508371020e1f240f2869d0d2e0ac424488a916022bbe6cc8aef1a652c0613082ef1aed22a6aa78dc68913377c6e282611be1041ead081cb010a00dc0838d1d1ba637a402f8211060e22a46b48de91bf200dc68e86a10d2a1a7434b82b11a7a0a4406f8af704ee2c04396881f0dea02e429e8e2f26c638ac22e8af31c4212242258af10812387a454cde9060e37e4350869506e236941ae94a90e031a5c5b9869516fa2dc471746039bd237e4350869d0d2e5592083c6950e0235cc9b18d751a6e1bec6b4810685b7018c34a9363029a180a083c69526c656840e58085006e342c21d93671a46017c1088465020e207c37a80b900ca0c1c0e58085028e03f40ba87130ff21cc416d82768df70c1cad081cb010a1a8434e8697056235e46a9829101be2bdc4548afd0a3610ac6eb80b904221bea6bcc0370d2e4d9ca3e8cfa9a6f0c1c07c869526c600dc350869d0d2e343c6fe851b11ca259c1568db115ee0a54a318d369aeb00dc68680f9040252349b64b6d860e0d745bc8b7308522db26b9c70108ee1a542a587c88df31be405c47c98d420dc43e48d5f150b1a8434f869d0d2e0ac40dc8d73060e2a14696851b1b522bbc69f4d2d8d2e2dcc57b835d052234b2542c6971b3a34dc6fe818d0a362a126b9cddf1a6a366c6f7818d06ba146c54847c9806e1a5c6868d0f1a0a4d9c1838e188e031f243808dc5060e35cc6b48dc71b8a3754350869d0d2e0ac4699844105222bca6b9c7011b8a0c1c6e386a10d2a1a5c1b88d9906ba2dcc28d94a91bad1c063e487012b3635b26b8c45b297d35be57b842915e535b66ae8d69808a4db26afc04500c650fa6aec6a10d3a1a5c1588d5d060e354c6af8dfb1c6a0a4428d8af69aa71a8434e82b10d2e34dc69f851b1aa62bda6afc69708822bcc5c782912ad53576350869d0562377c69a8def1bd6146c2208b291aa752944b3c04926d91c063e495a10d2a259ca5480ef00be072c0428701060e08446ae86f5103e1c3c3968277051a52446a9818902e605bc081957a9abb355c6fd8da71c6a03a4aa84d5788b602e407680eb1b39354e07780630d421a7ca48943b036d259e35083710d3e1a540dc94a90d421a7415886970e020c1c4b3851b150a2e3c5b98af7013607c469647c9ab42072c04280371a16347c6868d0f00be03b422d8307042202e437a881f0e1e1cb413b828d05220a3c67d8d070116013c3e4942901e233f40558101031205ba3e4c69529521f226a0c0371a160bbc6804d2bab6e33ea4b3c6971a7e36a471a818d088229fa3e4c0371a46)))) (q (q (ReplayFast.packedGroup 6 0x21407e810902de063c8414075841602b403a83ca836706d435381b28d0736140a343cb84c249e203ac3cb05b601d4301c26122dd01d615e82110a7a019412c8147017e361403a8519009209ec08090628a7b03f4084827b0a3314640c6818b1edd14667d4818f20950f2e03281d707950cfe148828f1f7109ee04381cb060e180c0b740ad857a48548a4808703960c1c056918501d20b6c7e38291031a09ec39987cb0dde1c5419f42f1810e1c9c39187f9103e1cc4387959485b70114032943e815b021c03281d7028e009400b80fd021241cc0568fc701be0a4401d818f015f53bc13d40ad81ea02b407a8087031205bc38987f90e6202bc13d420b84160b6c91b928922ce49cc888805f057602140e4821105e2469c0748d5f1fe60a440c682790e5a1ccc40f87cb0dea1bbc05c809d006600fc03dd2df00c601ec9ae840925ce117497042f184b2259c8fb42db85b6487417790fe85b7357c16d82f105de43d2178c2bd010e084417790b71f06072c18380df052209fc39987cb0dde1c5417890c7031a0cfe04e800302dd0bc64b3825921b50b6e15e8063242a45248748fc7010e072c1838103052209ec39987cb0e2a05bc0c6818f230a5454839420b84161a0a149c08b01e202b2057c28d015d082e35782db243a4854773914921d20af4043830700b603940e5810305e21b340ba816f0a7a46140aa835d031641cc149925504161cb440f876b067e1aac2a0420b809a021c15e827f04f6082c106828d04764702149c103010e374428c868b04fe09ec10a82928a7b0624072805b010e0af407886d90e5a207c37a853d0172495422c93708a7b1cb440f876b0dea14f236cc087011609fc13d820d051a526c8e0468b8e5e1cb4406881f0e0a1bd434581448d9b0c1c04382bd0e261fe4398827f04f6082c106828d28ca4702357c68305b6487490a8ee722923f1c15e8087060e039401a829104f61cb4399881f0f961d04377809d031206348c286af057a0b7a29ec0e500b60af405c853d067e1abe1ad820287a701a41e946ad84be3be2345c53901711a0e91b92890c6b097c7914603887609fa2ebd38f0a9110eea8e871285b70bbc87f825f1d0d093e93f825f1e2d082629a8b42830f1db43cb41838dce038e40e870c801b0b6c703800d05b6380a006c00d05b608240ea816b0306038ca998697011a061c00f802b049e0b4c21d40e3801a50b416d80e28413003416d820909110b6e006808d006e1a5c16d81d5030e007c00b94091a3a345404481d5288e06640c49455285a00dc34a8d0f1a02535c67d8cfd057a01740e7803b0bae0274374881f0dea35c405c8d1f08ca4d8c69145d7806e0a3414894f91a190b6e350837105f108262eb82db00c61a8434f8075287e02fc10445d782163614a034489806e344221dcde10bba383216dc047011a1a8434f86972a1908260de944681c735ac1778dc880ef08cc9a2400f80ba017c6b2400d801a00dc68194e71b0635246be400d81c600340078df5006e345407a95331bc6384c03386a10d3a259c03a8db5055a011c022948d00960a3c6aa8d3b00ee383a071c00f001a019c071820901ea01d4a4682028413003c07180f5001a019c350836d00fa01d400c820900ce18d4321863b05fe094c341840f0b710826071800d00ce003c07a807500324cba071c0e3060e003c0069533006e1a8434e86971a1e0b6c21d820916e60b6457b82ad090b085c2334209806e0824ac0443b801a119c00c843a85b700dc34a869d1a4e51ac16d443baa6610ec078808b006e343c03386a10d3a1a5c1698467042e341c156828f01562bdc0fd937726cd119e169945e887700dc6878d1d0d421a7434b82b119f60a446b78afc81c7003c006953300ce00dc68680f51bd2377c350869d12ce01d41568047008a52340258d511a6a52946f28077831e1114536400f801a54cca3480771c26508c6fa8da101d2070401b8d152a661b6434a82d3001e038c708806106fa02e437b880d0f02560423b86170b2e386c1e183db281a383a03bc6a106e20034a9980771bf236946f4835d060e26bc380442b817e030c2a54077801a1a841b8842b2b0226bc07b86a106e254cc03b8a84885754cc01b86971a1a343c5b68d0485af0f84a43407780ce50da007c481001d00360068d8300ee35fa163c08f269101de1308d92801b003403b8dca83c70b3c30b414d80c6012403c40779bea098470d400d80ee1a7434a800d28d605320cfc51d269505360068077006e053468e8e331c5e1ac416b80371a3a259c0cf414d829a003401b82c703c6348c16bc0f500c6023c34b896705ae01d2213c0f1040d0b1e03b814d058e109c6f783070bba53f43014427829a078a16dc0371a1a4d9cae08d22858f38f40f1c51b28ed05360068037029a34746e98df912ce09646dd419f9b7637e435086950d3a1a5c6f482ad060e55e20a6c00d006e078c1638d0b00c6067c0a642c7858e05346b4953929a9053604786a10d3a1a5c36680cd018203440a68967056a1abc144414d829a3502163c08f006e1a5c68780f512ce0b1c16bc019008a548414442c7806e4dac68741e3801a01dc01b842b08760b1c0f18d0b1b8a375c6b682db2b810b1e350800d0d3a02fc0eb81fb160235044b382ad2921078e03b800d085610ec23382c703c635a46a041e3801a) (ReplayFast.packedGroup 6 0xabe72986f7055e39a267ec7770d350abe01d809c85570abc35282aa8e571afc2a446ffa70e1612376c0f129550a4e16a80d6800b01d41499185000a341a375d3cd0a3d002602780f328ad001607481c10572357c7e38291031a00f48e08049000a505c9b580bf01ee494400490732a8643a402e815724a61054207923f248e00fc225845d014100260a78cfc800b0ae40748d5f1f8e0a440c6803d238201240e080870012550ca0b8d8526d643a406080f700ba4944297809d000a00fc13c923f29321024a9b845d248d14be08181c10dce1bb4071872702de07e4182835b069d002615c80e91f8e0a440c6803d0382021c83981010076027437586e70dfe038c395812b02e209e424d82e700121d1c3ea93cd0a5e147a685c0f3295500f601e820d1a0b0274a2c827885270ae41498fc70522037c6828d079dce09ac92b4d05aa3641cc0c7803b013a1b9c3958279041a259c8e04d038d361ddc1b041ad835a06bc3544d01870e0e14327429381e2374c6e78d691dce09948e08293055306b40d786a9009e0aa2149c04f05250aa615494aa99fb532c8744cfb85ce2ef61798b9d8ea61d1a5bec04726d52de64058b718fa615525b6c0f909292c062278aef8f3a202a543c801150b4ef417349af84c64a9a454c3d50a2920c602681a705251a2e0e8868a8d9f073436740a181060282416c68d293d20ae06e94949053021ca9548278112389a412c46528fd0d4e3468352904719449bd481f8a4e4e7240ec053272d205634b93a0901b020cac548098d2652f2402c69329e500de01b93668fff014c11d47fd8d1a4faa3fdc3f9271901ce34b939e80b7016c03945e58d1e17922f3c68f0bcd178e34785e28bc31a3c2f045238d22148a28fc6910a3d05be042816e84fb021c13e4279810e09e20b8c08502e105d60428174878701841e1409d81060272218c08908610f0603083c0878f01841e343c580c20f120b9c08502e5051602e8144885f0224217409f8106027a051c083014509fe043827e8867022421946b38d1a1aca184c6930611149634885248a431a44290430f8d260c3a186c69306190c2e349830a8d6b1a3435a46b98d1a1ae23fbc81510091f9e40a87e68f6f20543db4789902a1e223abc8150ead1f6e40a87da8fe320944044799904a1e6238cc8250e311b4640686d08dff203437f47d5903a55da364c81d0d911e3e40e87f68ef320743c747778ef21dda3b3c7790ecd1d463bc87508e7b1de439e471f8ef21c7a3e9c7d50fa51f0e3ea87c28f731f543dc47af8faa1eba3cec7d50f391e363ea878c8e3b1f5438e446f8ffe11ba3f5c7ff0fe11fa63ff87e88f371ffc3cd478b8ffe1e2a3eec7ff0fb91b5641886d48fc720c43f5476d90621f8a2fbc76d0bed1fe63b687fc8f971f2c3fd47278ff21c9a3bdc81f0ef51a6e416869a901720ac34d480990461a6a403c8290d352006413869a8c63202c31847f5901218c23cfc8070c611b5640086308bef1fd42fb446f8f3e11ba008c6d500211b4636880108d931b2400847c9859a0d14145468383821a0a3cbc6912a511ade34686b68f030764a6e476b8cde50023adc6950eb51d0604793b88e77023c9d9473380d24d6a059c08b0165163e329858e8873024421c425380ce094a128c06704a1095603382548517023c1454285811e0a12143c08f050d0a2604782888d8f1a5436346c38d2a1b0a18dc69706351b0634a86c08d8b1a5436244cd8caa13321e6c069079901f6031807c8157022c05540b1811602c20a4c06502911636329858c8b2b194c2ca45918ca616422c9c6530b25134e32a84d2899f195426744cb8caa132a268c65509a101e603180788d0b194434246878ca21a1a190c69706410c7634b831c86331a5c18c472d811a4cca0c0c08d030105fe046817e830b02340c243cf80d20f3a1e8c06907a11b2e0e586ca8e2700dca64470f8cde4f22386c3892701095e03382568e0b00dc6934701806e348a37dc0371a411bd601b8d1e8dd300dc68e46ad806e346231ac0371a2d14f601b8d0e85b700dc68642c5806e342a105c0371a0d052e01b8d04828f00dc67e40b9806e33ea057c0371a0502b601b8d1480f700dc6924075841601d491b928922ce49cc02f82bb010a084408491a7038203a40568ff30522063413c872d0e66207c3e586f50dde02e404e8033006a00fc03d8f22815b4a2416d863480eb082c03a8147015e456490e92691fca02140e582c5060e084413f87330f961c5405695410dd102be08480af0d9a4522057c0af0d5a0af403282110a7a052a057c085057a485477391851f8e0c1c072818d006a0a4405746f79cd2063c72941b580ca50ea0a3c20b036a456490e9269010a072c18382c5042209fc39987cb0e2a051c374d1970d062e848414683810a04040c5816e828f01940eb8147002e03f434141b580ea06d436cc6ad24290bc63a6827b8ffe1cea0dac075041606d4178827b0d9b097c750427b80ca09ec54386cc84f70af4108810104f6062c12f8eb68d9b097c73442f1857a01947739149230a03940e5830706ba0bc4543907285e3056c0c582f103f11abe19482ac8d0703c404595cb04f506d6105810983ae532a03ac20b00ca01d48ac921d24d202140e58307058a084413f87330f961c5416d8fe5015a55048cb818d04f604043419082815b)) (q (ReplayFast.packedGroup 6 0x35e42574de78d4e0dd26f2d09322c6063c7f6429d8e921fc414e82ec9bc71a342f78601281537862f78271104252ec1844225844a089c3274ddfa64a13b42968ddd8f7a376e3e785569baf021c15c95048867085c12843c788c60df41e395b50865375608187449ba709ac9194dd18cc21ad26e7c1d901ad373624083d0905f20bc4074dcb8ac616126e4c441087a3daa6e3c75d26551a1e17c86869b8b146c2174dc380a604d26e0c1c9020605ba6dec7d3101536e604782cd01ad36d608b94048e8b01743a24db180ae00c26d6c20d052a549a6d5c46b0b3a0f0a6d4c0d50186094400c80789b4f077408881489b4b077c18a82cd069d368e31386b28ee74ef43b94da1867a3676995933927bd366e41985651005366621e85549a4b0cc46924d978ac216026c9c49909ca12c26c8c7d3106d04e6085817e826704e400b81329b1f1f6c3f74d898bf2188a6c3c5f90d513616328832d0bf61aa21dcc68d100d0ebe1d7801b0771360e9e4863d0b1d35ee3a882e69af31ebc4054d77aa160d7a6bac5eb1a4135ce11582e68bcb17bc41087e30bc935c619b82f49adf201c3f585e69adb19242c7858d00ae0e141d84d6b8fc61cda6b4c085010e0c3a6b3c7cf0aa935961d393ac9ac314c42914d5d810a022468f849b0f7e355e3d584b09aab196433e4d53859a0d526a8c56f0ada00c26a4c3250d51351e30880d69a874da41b0473d8e7a0a824c0c7eb100d24ce499898093330cc41b04933933217b4499498193321a3c0428089010e202c41087c30fc6179c31785251301350634d86250cf934fe349882129760c3a69dc75d0cf134de3cd87c09a6708641424d218112021c6904d2d8eba19f2695c085010607c40ca4d278f2e348c3df4d2583d20dba691c8130cf934862b185e69a3f126c2924d07811603c406b4d05802e08ea071c381080e4e2a04ec1f901c602724d7c05128ad074e0e981c9135d074e0e990b503a245a20e9c1cf0396074c85c49af839a072c88a46f383b603e4379477d80720f741e1877d00b51cd639a929d07e64a3a39ac3dd07ce4a52393d00b0b4a3fea390c05129551c0e20b807c8ddf11d42a146cd8aea193a364c0d1040d1a2e29386a88c0b0e341c5864e8c0706bca2b45399a020ec2297c4730799122e09a8527037111be3fb87bf0a3d102630786c085e30bc414f43cb805604c21dfc04d29550cfe06a84948527079c1a74211a8a61c8c0fc40058686035a000c001000a49fa0ffc0570761038ea508722800b0004002926e80eb1e6c227405f88fe0f4a01ec47f07a10016000915f000a084415d803d052209e4aa680df010e017c00081ff038206346839505079600cc01f8f17257a5034967845d258a1024a0b403d80020cfc7f5400388fe4e2a000c0751a3e000c90e9269052626bc7f2921d058245648cb818d01ba00f48ee808500be0124071954321fe4daca0b80f7254200040ab92a3082a103c9489299007e0efa000c04926d603dc95080c1282e361406e818d038214bc237803f2522105420492a300024a62237c09d013e0a34225823b047a4a4401583a70269038e7f2921d058245648cb818d01ba00f48ee8049010a017c841803b01c605749b59417254603dc20a840f25424a4494c83bf8896117441540e3a43a0b040e082110202021402f83310e421c0c07186c90faa05c41df8145299a43fa1dfc45906ee0efc29c9299254a1ccc0f3854b25421afc23092a8807b0a5401e4293852626ba1e5c03501b63412149c36903b203d410340039a3e01d400286cd0c06097c00183ca84ff112c04f4003800611bc149827f00760984852954322490a4e23780330422070404280e903d20aec02f814f02ae122c7298e691e8e0a4401f82791e5e52642639537026a009401683b1082203ec1498f448917055c019827f007e0984a0b9315082a4bda237c2bb0422341c13fc2612011000e10881c1010a03a415d805f04c2348c0018d2120120a440c6803b007e09e4a4c954d2a6e1bbc051848b214a550c88c940d2245000e02f82bb0422098469180030382021407490090522063413c827f0e5e1cc439a94992a9a0c14a36945d0e4e1fe4a9b86ef028a05c40fc80a3049a1a2c24e851f06b6122c3e093cd06a21f3435585550c0a13642374d239a0e4022690ce531d0e00ecaa18e689a0f03a40c682911a091b3600282bb1a3e01d468391531f2a44f414880df0d9a259c3c09145031200f2683c07503fe341c8c64005a292001490a4d1f9abe0cfc90e89af935e3c1268ec3b3005e090268dc47327151c8639081f90db30b9c3a4877106bd0cfe6af86d91abe0cfc12f82611e9534461c083b09a1f00bc1d9445f8ca21aa221dc6a50c450cfe0029148855f4e8c11d429388b2117c22e84611e923ce47a681e700d20a4a127cd11069d01be037801083ff001403a826103fe46c4130825f04b20844127951b1e950aa61c083d2849f0ae41278feb211e0a4406f818f00763412127c2b9049e09e4aa686ef0552037c80442a9855e4db44b38781006610ec7dc424f85220cfc4b38e5283ff097c68781ff1ad2093a0ffc25f04b20da407881d91abe07fc3748d1b05523b3a21dc189013909fe0b7843b04fd346602794569a2f4e0c1214d1580924daa688c2d50d81343e6af8eb69a1b11cc1e94d0786d20be237bc04528ad) (q (ReplayFast.packedGroup 6 0x4f9a88cd3e506c109fe08b810d036d060e07081cd031e146c13f8183223145961bc83d90781457e29384caa1eb011487a5151809650ca8a4c01b004600a40179329099d451624083cca26b467412f918aa247034c0618206a23304040c78170a223088ca2f41758a3605d287fc36906d60c6287bc3910c9d43d60778078a1e70eb40298592a18f201c3f585e0a1731fac3e050b78fc61d1a858c3230635429685289c7024a2afa852c121024e28e2847c8110fb215fa3ddc521032b1eec0ca50838cda4f22839c69706461aa2825c609208319c436050318bea113a686c41d1a1a108280dc047282d12ce1cd9013096618bc2c28e2f05d1404e3d88fed8ea20baa7f5c5630afd3f3e3148e149f2f07646dc4f7b8bc250d43594f4d8c5e12ac2c243bf8d4a1a8c0dc83bf036d38a62b5858c9c4f14c428f499387460eac018493b866e0d8247cc0510165230e701833b8676230c47a88ad1c4e38a440887f111bf1a3c47848c38676212c34280c9018e19bc336937d11be23ac47c899311e2185c30092dc91031ecc270433b8676212c048808f1102233c4c6893b118626a27a3c6691d4315949a5497b86621d6e338875a917f0a647e74881909622044bd80c9018a022c04788bf0a863fbc9388291250938662f68e1892f7212c440897b0d0939a62b0934a92f719b44b0c9610a6225ea440c84b110238fc4c948819096220471fc66d0d0922064258e0d0192031c06283590a92220271ec66f0d092206047808d22ca4ae419e8307110204fc87b49938a5a14d44c94e3b827e442a71cc02728bd388e2778dd59b7a155a46cd34d0f2d230e138842924dd216e3fa88458f5e12ba19dc84511b20cec461885a92df08d4173495388524c92461c693118621049ab88110fe217bc45048c38d26022c046832b0a4e06ec08e93d90a4e0cac2f493fe90b71a4c42d84f91185216e42d85ef12a5230e349932b102221843f8433b9c1a212c19d88448ab3150c363433b8cbe1a4c048808b0102023c046886110161fc43e9881126ae19f4276896f04e237848a890f31f9e49bc19d8339012a06346ea845b08ca1562430c5f510c122ee2989164910717fc19886c2908b383445d884b1c1a230c4228527110605b471c4845918602344228e23110605b4859813f117d38e64418845018a02ec046820103de44d2711c08b011a0cac0dd811d27ee4d5a45dc845004a0054047808d117604d409282e90e8e1d4c71188be9c6f0ba43a8881b0cf938d62f688cc9c6717fc36142b381160054047802704820aca718c5811c5f1f743a64e038652022c0478e029c5b04841744e2b823a06ea714d32b09da237a713c5ef11e137f681e818d1ec125267bd8f8b05de3e3a49bc74905cd249e2b185809097212c17f48e5811e37f4472818d031e4102472cdfd0116023c7b2818b1f41236606380c501221a541ac800c90b7216c3ae935690c317bc49b484b9c1a031c013945f10c20244195848b06d20034328808b011a212c29386a9037604742f482e90ea24ef446c86910d3523662f488e50d262002425c08b004a00540478027011a04d40dd86a3056208ec425894910ce230c092822f202e4154177905c9097249c42588d9128704941748e111c0d249e49382e905ce250c092822f1089250e11788ba924f1a443a889431c4e04944938e1f1175389e3a8869110ae211470fc5f50d353876214851e92871d3c3d780910116250c42d8857108a126c11784b520c611147b049438e9e1ebc3a38753011e023471189431c0f13ec443c49b09612186063802728be38344308e1d110e009400a813101764dac06281211096219c0b68e291c3e389c1008e069c5302ec00a936b011a42c473982632175389e177825b1011387e045808d1d2a391417781911d360da47494887802a02ec9b58841110e224c09f889311320324062854309de14b48944e1d804a00540988e0d011e023470e888510820ba43a387531c46224a443c8990192031428588871126150c038813f0a5a3a3270ec025002a04c4063802728be383470e8e1f1095387601280150262031c013945f01764dac062820103de3872430c861111b2234090812710b522364208125111921864308025002a04c4706808f011a216c46c82e90e8e1d4c4a18e238cd604fc71182f490c3009400a8131018e009ca2f80bb26d63834047808d10c2221442082e90e8e1d3c3a987af1c4e38747148e59027e224a714c15502c2388c17a86290961387681f8e1d1cb9389e05d80c5040138968098f5d031a4052711d01b060e404a710c66b27a9387e046886705d205b43a39013205e52ec177830a90c3009400a8131018a02ec10080c7004e517c174874f0e161ebc6c9886109f607bc0b4903f1c3b098c8294e1b84e210a493990f505de485270cc56304e210a42f34e158962384e1748e118ea21ec2245c08b004a0054046848b0365383e00a80270475383606280250291381e045808d226240bc0c88f8a9c0717ec1584e018fd61d8a6ffc8070fba15fa6fec08b011e02347c69133032240c26fdc015004e09024c0c9810bc537c66f8867a9bf31a4c3f84de18d2637826f9c65f1be537de9e388349beb37c417a4df385ea19f46f8c6df10351b962988520806b00d402d86e5101937b632f833327cd37ae0c8818b1f2d355e6ab88009af3) (ReplayFast.packedGroup 6 0x4f1ea5782e8a7670f549d953c1a94e0b6a9dcc01f0026195409a4ed1898e3b429d9c02300260ec29d0d3a107f20fec98553a1a6060ff4983537987f64282853c3e3214d084e10986d48b830f5406780bd00c64dbc2e093791cd7125473553798b824dbc1ea806900c64de48cb8f3aa73f0f6c798539d8ac617ac2c053978ad6163a93cd2791ddd4de61ea80cf017a170424a936f1086018c9cb93791e9d4e5e031936f07aa210caa38f3107b63d4a415c08510554e362b0857e8b8317049b783d5019e02f40349397271a0ff41fa939d108601a4aa3919725d94e7624a9302a71b0f54421937927194e5e1ea884307ba0fa41f393970a2a4bfa9cbc3e707d217049b783d51086033c05e9547092a4c6a2e0d36f07aa033c05e85c1214f0fa424a90a6a6ef1d2417645c180d2019c8388263214116f62e0863d0b7944ee1ee92be9f4f008c009938107653e4e7c9913b031e3e9a7c9c19103163e4a9b7d36f07f60fe49bb83d5271b210c034851526154e063298d86a6f71964359536f90864dbc9bcc50309d625c29b7c06926ee018c9b78f3ca6ef210c03183e107c60f7c4548f569d2708cc1734e5b9c8a3974720818d1cb539167228e47031e3a4a722c191031639129b7c3d5108614529b3c0cb017a081c783535d92623c5296ec06900c63c541f08f1ea5b701a40318e7107c2399a6edc7a91bb54aee034806500c63a3c1f08e84a54f01a40318ebf07c23ad2876c3bd1e81246e11788518bde2a1a421d0ed1086121c03480630046004c48d92a710a2142c20d8d89076d4a9e48d907910854a262fc858ca3870ca41ba5079891a214a783c06500c64b7209ec5e90d5104ee09e813b289124c61f183ef2575246e87680cf0196246c28589310a8641e2498d0ed1236142c03480631086121c20d839312621a0478380cf0196150c95351058bfa4e42783c06504c6097c882801f002604d4783806700c641ec0a88eee9e0f007c009813500c60084783923704824d740a8825b20d53c1e09f92e6926343b427186850cae19bc94492a320f224c42d092da9263253c4b28499027e470a48dd0ed1086246c78390ef07c6018c1f080671dde1a040098021126248dc120935da4f23b5a498c06321de0f8403383e31dde12341268930a1df01a4033806300e23b947a082611e053c1e42180630d0a4a2495183e307c23d6248dc06500c63c1c033891b21de39e413590e2a69317f4354491b80ca018c0098021049a247433792371236090411990e104c639da876c843090e01a40328063269243b420f93c910a24a24489813f22514d6e09284b6a1db4d2442190ed00d2018c7aa83e32611434626c90d08efb0de43be53499086121c0348063083e4b828dfd1bf04ca486a999c25904b63c22997ce2f05cd4c8612f815f20b14c3e73e81531cc543b694493c8908743b4944884327914b8697084ef0a0a244a970c85109d62172944c0cf01964b82876c84300ce4c3c98a90ed249b4974131931ea1db019c032924d21da210c987870f09de4a22926d30f09b2210c98a806700d24934131930ca62b01a403280631eaa3a3426c8f3ea61f210c987806500ce018c92e8eed21da056442e530fa79219bc973c24d12c94b863368548a43f3c6c0ab8e7e9087033c065921f0a92210a96ed2c525ba3994032806325bf053c73f52dd80ca4b140318eb0a58b4b140aa815b203d4b16822815121854a76744814f1cd53b4600f80130269210e421929d258a1a048cb8ed0a58b210c06780bd092a4b4a954c15523454a9606580bd040e0cac1004ebd80ca018c74692a51d794a9e0318f5904c23c2a952c14f1cdd41e6033806500c6007c0098eed21da054409a9078a4c74a94930924d0b3a498a952d2a5261a167c98752a58b42169499052a380d24b2a94ed21f09c6033c065887d253a4a8c342864110ba1524952833116e21ff2952d2b9067a211c191831b06de05ac0f4855b0f9e218c3de8796a547487c43e80cf019a032c4268357066e152495c529da43e21f434084e30cca4a74950cb710d654a7603480670bfe1704436860110e54a6619b87fd252b0d7c948c777107149e612c8f0c96e32dc441b525b8e920ba2811c15502b6408a90fc8430cda033c05e9279092a3b42783c13f12253b460338063002600847688241246e487c7a98ee904c23c1a90fc06700e22474126925b04d6487a93cc66d00ce004c0108851232e3b4493c824124fe48dc92d9289849a21b293fc06900ce0fa41319248a4f301a403380631e763d4c77485a10ba221b491b8868a34f0984762484389c6142c8d38411108549ce75582611d5d46de131826b230146268c48ebd04c646da92ac34524dd252e1a288b786460dc2421c8430aaa24dc3e74843803e004c09a822b1296210c09288b6929708ac033806324aa096c12e8e70916f08ac1178233116e48fc4a5526f8a861b1292ad07b20aa099c8364843845e08cc421923f10d1494e8438e6304c641b2928c1251c2645ba8e1c4e1278212ba8d3ced11b12469a768c06700c6494492991c304c63b42929c06700c609741348ee8a4a3019c0318f5324b6096c904524784be096c8ec523f8bfa165291bc06900ce48562b585bea3ef200c6b351a7802600841205197819e02f424a4e25824238928c2c49922de4f049db516f824a364a8b4c1c90396))))) (q (q (q (ReplayFast.packedGroup 6 0x500e27b84f918994fce0f78a08a7d7049c80984b6a7430b3c30e52db843e0b2c14552bb881616f293fc66d0d8949de27b84f909ca30ea93ac4f709ca285a934c4ed14694876a8f86b4a3ab1a3c2f585631add470634686591a5946de3ae867ea32f1974696518d89323d1a8bac4ed1a59450e0f88dbc9b4319946d045c18b8a170289ac0f500f9429e8db91349f67192c9d04f058bd64aea77cc48724fd372e1f492da9b2b500ca044175839a05d2414c2c31051209e2318826904b01844124d8d8442094a6c5c5eb1b95360619b87fc9aff076c9f9460381e2180a406c0db101901ce19180728b8702140448d8d2736362c0438d812a6635fc70b8d950c8618ec2e14e358d2e0614016944501a656c40ef800c91bf032c03180690d5a033c34a90a70a961c02465c1e1232d23162fa8e3491631a4c46f473783c21cb2229c4530e6e020c04485fb0bf222c411e8fb8916317e42fd88c48e6f1cdc2298083010e17ec2fc823d118a3eca39ec0d52b611cde2fd873b0e6e22c406a82cf2b620e2439e48b18e760a1401795b108fa11e439ec68f0bd2022404385bd28b624ca229c73d1196114c07980f10bf6022404388b101821cec7824ecf8c5e1492458d27724ea15448c644538e6e17ec45885e90bf202c434780850112020c0438ecf24ee454c0cd918d0aa2114a767d4ab009e011439d88c501124774767825f2381232e39e9143018603ccad8802f003617ec77c80b30bf2090c46551438bf602c4a5580190036013cad880d508e20a14465c085010e17e4462914323aa47440cd855122e92316119822f11891cde2f48083010e232c2fc8995046a0a8439b93cd289d3be606080c3050a230601795b08e7b17a404280890106021c295873d119617e44ca823505421cdc9e6852313091cf629585e90106021c3478437243a3be4115869b0e7a230277cc0870112473c0418fd50bf649a49f580ef1df14fae041808701123f54a5580451df3099477c521d886e17ec39d921d01823c1614282190112020c9f580ef1e0948762fd873b086e17e490e823d010602249f5cfb927d609647f2521d8e7652ac022804f1e0b022490e8f051d9e097c8ee4f0584b2096c782521da38248741328ee6a8b715946b745c38b4a170c499545988fe038a690c71b05d123062f48085011217ec2fc88c51a421fcc3e185231181232e2fd88caa8ab1a343488990a89f02244b693251309512e27284aea88f1a4c40354418c820c62a1fc235054135ae10b945e88a7201c3cd8452916317e449785fb0bd2020c04388b1046a24d41508d6b1a4150ee33186b2a86f18fc9e454158b9208c42f98d96a817172411885f327cf09b46cb87d90e514ece015801704814e8618d8321064a1d029cfc21704a54e6632585bea5bb03cc058472b8906079c395413780a604da95dc39d1b9549fe1f1909ca37f46fc9cc47fba37e3d4c3fd8f56a37f4f9c9d051978232501237bc0ef0ded43be5368a75073a29ba847c64f1a023e9e2b980309cd71964a0a86b29ccf0d641ab832327291cee10f873a929f46fc12f90ee82230444a71477b845e08cc53a439f87d6112c01f845d06f213bc8b2877f0ef613ec1cf48a9810a040c0e494488da701f4a0b80c300364e2a2bfc5f10afd170632d8561211e19ea289c4f909da24fa0c1c06500c6060c73383d5019e02f428985c1092a3a222e0c1832575144e03283e307d2502c89341838b82060c0a888a88307060c73383d500c6465c9cf43b5893612ba0c1c18307aa4b7493f8e670b82033c05e8063276622a40a886d3076a144c24a8eb88a27130c1ea8fa6876b008c00983b5129e48dc34085128da7018c369814a929f019c0318e6b129e16848cb8ee8929f04944a74e6b80c6465c7a948a99cce39ac45492dca7674b741ea85150b82053c7338e6b9cd6210a953c6b3267219f20c1c1831cce4b7493f93b309860f5495386d31f4f4a947d352a787c64a9a6decdbd0ab950ce0e180e90e8950be11d8592807700ec0c8809d81ba02729f5c08301123f1a9bcc84310ed4b7673383d5232e4faa93fd27f00c6502c96e8f18a4ff399c1f483e307aa033c05e849525a9399e1ea8e67232e01a4033927f249e097c94f527f87f649fa84ed09d07de0fd4983536f866a20ba877c25b23b5060e2a8936e8087010c0c150798c921342733c06300d20f548cb8f3b21de41e22e0c3d5019e02f424a85c11cce01a4031939f26f23cb29cfd2db1e6e0f5c7a953799e760fb47a052db87c24e7a853c52b019e032c03280630046007ca8c95b1280e137401b895c9ccf429c1fa83ef1cce0f540349197260d429e73385c100d2502c84ed2ed07f64bca768c5f91c5139ae26e885c9ccf0fa41f183dd0b820f5406780bd092a4bf22e0c5c107aa033c05e80230026399c1d884c7214e018c1ea802300260ec426380cf017a4b6c7354e6780d2018ca058ed1213a4de47334ed19da21702a15c271264d50a61938180a837197433e45c18b82502ca0d93eb00d2018c79d854d1e79506e9f38069274150661f283f11e591b4e06780cd004656c4369800ca8170f548cb53eb80d2018c9f3939927d60f7c7a95409a8124bbc1fe92f2a8130fcc1fa930aa8070f741f483e725fd4fae034806327323d5a2c3ce2f0b0d4f9e1f383e907c64c6a417c82f2a214f567a083d91e6d) (ReplayFast.packedGroup 6 0x29242148a26884f06dc21381baacaf1a443478ce2acab14b49a856538d221a3c5fe4d4190363502b28c1e128fd593e1a2964da77e0c7416786c2ac9703542a1564986321d043275647868a1b12b22c4291c4d40c6329869705c215bc3274aef95de40c2b21d6430bda17bc599564396ce17d464756418d2220849e688010f6e14b4992849d08524edc519563f89da140c61e563d8a5a359c992563ba66a334ab1cc5052b1158deb1b85ed0bde2cc2b1bcb650bea3232acec26f2b39361e29383270ca61a5c6c35635a5a24b042228feeac6707f41b8563196a617d463c562f961e17d45ec54d5892e5352b16c53517d958ae2fc845eac5305ac18d56278c7e12ec9e45295a52a1ad2a1dc53b287558966b98590ab0f1634ac38594ac4716fc2dd962189024e2aa3fc0d103ce4efa713c68f10424f3440387eb0a623584713816b0c5e18a42f3882d04de51fab0fc11d1c6d5356a6a84d0ac3b4e0c11d561b8d1a1a446724e2b9002201c9de827b05d60a840498e2aa68b1a449a256198fe2585e3b88362ac2b07c469081969bb713946ed56138a6a4ff2b08c29905d9583e3a487b4ac1b0e0c21c560b8f6e1efa312d3d90c4a38dab04c5f11015581e298882cac0b07bc0c9560396ce17cc67856018bf63522717ce2f1b2d57fe2768503187157f62f995f0abf7127428f51c7a38e098c76a55e1846a5782a77c53129dd57e619b86b68e9704840f6874aabef4c9466a55f597fe0cdc67355f38a623602af8c235150d57be33295ec82d301c40b455ed866e20b2af5d39506360b3414255e9823a4f62af3c48d0aa9579618e826f1add578e0b5947f86620c72976c1f128fd0f961fb83f107ca4bb2af0c8012bb34ef43ed82eb2bb21612aefc055076501de32c8076abbb07d44e655db8fc2362aaecc393023a1342aebd3370ff901de2b18076abab015c02984d0872317e41c855d385b24d62ae8c5f90c35317e2f685eb18bd51c6a388284ab9f19042df55af8bd656baae6c8012b974ef4ae4c22f05cd571e29894348db71b6c33d55c5ab1e52d423e8620ab874c9464d46d9866e1b62ab5c49d193550d6ab594352b49570624c8cbeab7f17ec30d55bd873a521aaddd3871fd5322e7a38c8aab73049425854718ade51c2adbc6b327ae1552adad45f0b7d56be2b182330b0156ae2f7880aab5305ac1379394ab4f196c69655a58c0219843595345893635e23d0c8030f4108c61189344ab4717ac8e0555f824a557aad0c1f10e95567e5a6813f13cd56760b5831cab3751dca5a55998d1e2a1aacbce13096d43de34790f6ab2b14d4359559389c6420aac5c6690da956260fa8dbcab0f192c40a55858eee5492ac1c55f0456163aac0ce131b2555e6abc880aaaff04944de557d846a55eea9d932aaaf31ebc8b755778ca241caabac66d0d81431e2ff90c6aae74cbc2c255478cb6551aab8c4870c4143de1ce85ed101620048ea879d0fb6115414a8f04871f0e3c87b4fed9fda1a6aab7c8070fd655aaab6c22b272d50be2f5942e872300bc00d8390aad7159430085e0aad311f406b4c81990217cc2f88b2e99032d642fa8c80aacf08d4782542f8bde17b459553a1a7420a121c8c391070650baab2c1f11a05558e2768c988fc33fb43f05561824e13e4aafcfcf1c6d557615682b1009e515c0798622aab309641af555789ca31c23a5c3370e95554e2f685eb19054f5e2ff93d6956717b42f58ab2a7eb4fd433c547788e251daaa8c2331b2d3d367a684aeaa9f1904039554988e256c2aa3c5c50cf555063a787510f5e1a6c31684b48b8317c42e0548b8bda522a6edc5351bb6364a6abc4991aad54e61ce85f11af154d629a8dd4aa631064025841ea8835104362552b893a4d2aa94c337194d547624d849919715456331882caa1f194c6a4550d8466542e34785630bd654169c38580aa071a3c2b185eb218d53f62768cbca9f705b45525377a6ee19f26a4c6971a914fce9f98a92a9f3140c2838a1aa9e7034c1ab54f183e2272aa77c535197153860f694e0a9db1f3c9fe4d238cb2348aa74c32908bd350e1998d42a9cf060c49149218306248247dc18311f5538619b8d42923f060c48f54df8cba45d239ec02b005a1cf414554af81a2034ca574d678f7a359aa6ed32519995366016801b0269535608e82e8a99f12643fb54c9824a0ba2a63d5310cf953162768c94a983199419b86b4a7b74f6c18454bf8d264f62a5ec7af0fbd3b3e4108d6f279a3b3a113c2270432163aa57c8c1051551a6a348834a95b4f7435a53c58aca4f1270ac4e31c2952a611583930b251d2e3a582e8a8b71a34a2d549f99f2338c346949ea94f18bc6b754a58ad6525aa51c1f1032d527e9a691bea93b14b48c2549ba8be16f2a4bc66f0b7152563a382e6a5034a048c885512509524e12682f6a92314c429a8c92a91f049c09289cea4eb13ec93a548b8aca35ba9bbd377102146fe24d8e268ff746fc3fd54878936347c9e784ae9377049c09289baa90314c467140778b9e01daa3fc36326d219ea3e6c55b279a1f32a3ed3bd0f7d51ee00d8240a8f318cc354547788fa187aa3ac30f27b60b9aa39c7f70fde179aa38c2190b2551be27b84e51871350e6a1932aa8d708e42c9546990265442a32c7f70fdd518e0ea80d6a8b71fc44089510a89f1684735540989ca33426b7c68f1add)) (q (ReplayFast.packedGroup 6 0x57245a14983ab922cda45acd87002204a41939651116a318c4c18c78916b0c9c15785f9011a05ac0bd8c8b1c524e5c45a866f00ae0e8c91b967d0061322eb0d8c8b2c36590cb1896a10bde1b9424d8665278a2cb245ac5f90cde3b4445a93969917202c3e1869b0ea21fc4419940f2062202c3e187f11066126c6b68c8aa81f319c6b68c5ca75314ac198927e997b328c65e925114a5463637680510375261e64c8a3d0e23127429693b68253361c09487112c625a842f685ef1286275a388c1290d1e17e400887111b0e0c9c2a68179130e4ea408f854324fe412c198918d17c22fb4abc8a06a31b1a3c3f8877106c207d451b8a43231a29429d4c5f910021eac34d87512b9a2cdc58c8b43281e4ea2a4ec48d2c71503e1c994099ae6165299ec69b0ea240c6ae48b28930f0c9c347854d02d620843f1880b0f86261c703c429267a148c317852b0bc217fcaba498790161f0c193854d02d61e5c34d87512b922c9a094cd87025258c4b5089830bea2d24a4e89e2930731bca4e8a2e82531a5c19380112c5617e43888d872106138c7038ca317fa260c5a98987206204a465e8da70342294c09f81251a8a55e2818cc792d26310c3b887cf091a1554295927f06625a1a703cd87064e1a44400880b0a9a1eac3e1816b0f2e378e64c816f1491366e4c9858c9adb389c29886e50852569463047118022361c19385f90e2219bc91b8ed1272e015c45a83a32cbe59f4b2e48b580ae35b4818823a8e230c9c388961b1b0e366c405854d0f8605ac45a899d19c2329c8c68cc0933b1e5c639969b193922d640587c30fe220cc45a899d1bc62fec8c68bec9bc70cdca6086b70c0232ea6cdd61b2c8658c4b5085ed0bde14c424d8665160a2cb46cd8d809b33015c6a0d40f0761267659b8ca117c254a46f148b59c4e1b9429884291b022f3a388cd87064e17e4b0d88b50fe2202c2a688330f8605ac3888ce50f2e334a388c7110dca2ff4afc8cbc916b586cb2196312d4258bc24d85310cca360441987491006560c1734711994657cc5f346138cc230da2b4c02b005e129a157d6890bf2561c2c78057055d1536b4485f90b1e14ce1158a86895b0b6494c44a1842e16fa1cac7f110661aca116c3452c9d0836346868f19f105be0928e0682535a54ac382e105c6264a08fc60f0922186a008c0112c6e047c6c38ca50252139465f412999c6595cae08d791e8e0e4c7688cde823f595cb1b880b0f3a128424d811f281204a421493510a9a113c2569668825358dc40093bd2b922cc208fc4a10936595cb1b880b0f861ebc9a284b1023a047c09488b5117205bc5988429264a2d2a0b7d6572c6e202c3e1849b072620049de832703120c147a38569267a0e549a8816b010a14ac299820d02de1904388822d246e38a435186c10d8a06dc0dd86130c2a0d34683422d933a08b22b4c569191122e6b2b963710024ef4ae48b64916b1284b2b96371016208499b87c3064e22d4b4e96a3085246fcafb48b5a68a595c40587d319f23234a4f85311b3112866c396572c6e202c3e18cb318ca10a4ae14011802258c425084f92d4e58c45a988159a821d44ae445698ad65892250cd872c625a44ae68b36893f1404aaf4011a9520042106c327102904ae29586c480df17e49cb40118d22361c19381892d425aa4b5696af08525ac4283869110024ef418294a7117222d432f82e727b20104008862f093e12846b7812b041a01ba008c69110024ef4173804110161f0c9a585690021529e21496b10d2220049de88210fc6202c3e1879d05ce08aca5383930b22157c31e96890bc205ac2ff85230a561b02b58c6911b8d5abeb5096aead5b5aa46c396a10d225ac421496ad2b9a2d02b58c6912d5f573459e56ad864e389ab55c79719315aa66c38567ad421a440e6d5cd164904060fa836280231a449a887f7267a07342b3810100211b4624d842909ee0e5c24684af089e1e6c3d6422d8da208b417356a78d1e371aa54c4f90d225a9c2f4865f29515a9e34884f91b8d1b7632f86dcad4b17e42ca54a78852113c22a854d052a529c28f56a3991a324471386650a62067c2ed86b2a953126c33e88110e921ea440182e7076a157ca5446dd8dba0ed2008c16f28ba0042ab6c5f92ad94ec69d8867cad435a842fa85ed16795a8663185ef16492056b4488152bd6164c00c86a30dd95a7e24d85208ddb06dc37681baad3b1b9468f8c91085233e2b4dc49b26795a6600c802f07615a4e3d487f10d2218b43479693095d5a5e30785428c5334b43148d78ad2b5a2440a858eac371a3cb0d4d7b9af63502b18d6310bda17bc59446e589361b92b49cc79072e310ab48c6910d1e328ab47c50318615a362838a40ad17197c17956898c9615bcaf5568785b20d7ab42c503178551fe062947ead0712646bc5681811a0074b36567f8476163ab3ec02b094e40c2b3dd65b063149de93b9661147e13bc64d56798a6a4612b3bd22f1e36097c94156518cda0d14b2393d10906150c0629650aceb1234b1e5673a96a59c623d847d2ae959be28a84caacdb0c6c18e808f2cb559ae4f284ef169559a6b2b93d8accf0234047831caccb120c9b8566394aa13bc65f56618a0e13b42818a16acbf02ec062820709155976193965b006205ecaf5565b85c20b8c018564f863a0c6c04786412c9d553eaa79646acb3) (q (ReplayFast.packedGroup 6 0x1a0c346832710024ef43d589831bc61a343f888330a621ff419887b506e207a44c384e51ba9260e4b78b528d071a3419385eb0ac620044c196451c4e067c3418b2693071a342f588070fba260c5a18c932ace31a24c1c68d10024ef48188983073a22d627296828423082425486510022586c108852720e617a43f888010f6a22d458486510a4e41cc2f4964113392c26669871114c926763418b4c916b2d5c341c23515090846b0d835b03120c14b15882110024f343d5868310021eac41093cd0ac622d4584899d093605bc5b3821126a231ca5b3c52d0a362d3487b8c728d0733946698cb50f2e14b48b7821190021eac3f887cf09ca364c6ea85550d060704075821096133274580c49d12a719ac3fb48b59982329c3efc66b299d1e363c687de8dcb1f6c3e8420980220824b1584a92c360c9c37288b512a653bc5804953990a33c4b278cc8916b336c65c94ef0cc657b2372cc0518122f54b228bf88413004425482092c56586c37288b512a614c4580c7f1106636024a9d61b10424f345808b6712a62d32580d61b2be122d6b1586e52c361fc441995f31169067e41093cd0cc6067c3cb48b5ac3622d2372d61b064e1b9458095f12c8a2c3a580cbd917a2158c331952a84130044b1584a92c362c04584962b041257ba584d61b2be22d5a580d61b18022f4c5fe8b09046a56ec3f8880710661f74ad28f0517f62f84580876b178d2fde2778ddd264922d66398a330a5a388a104d5c3116a08225eec7972bc61ada372cbdd17ee3004b278c108d7314c43f886b91066368a35cc5310fe2208441993cd0fc61ae437285e306625672b1cc1251fd958b60a89102ac4b0e4c2c24e2383ea388a715c2351c5508262988208abef36049eed3dd05cd570e2988535148556ee298962cab53180458655878ac6178aab9c68f2b7551be348868f16a54cf611a932f124d4756348868f19ad42e607a81bc9c0f4fa43b982e897831d243844b37849a169a4ccd3d1090649fa368c47b0a8518ae1c795b0896742e42f044a9864e5944008962b096612a45ac95cd0d22335a254c4b309520044347862b2c561b444cc848d2c72293c347848d2c72202c3e18429264a29124ccd62b166d1b46347962b17aa202c3e18bf908524c945f7462bac56573458d45678b8e365a259c4a9002258ac25985670da22f044cc862b18f20e645a982352ae52f065fe86d18d221b444ccc801277a2664246963912de278a4ccc96f165d1b46af88b0e8acf1b4425bc691188512ce25984a9002258ac34784b70ace2f044cc848d07322004b1c87db1b1608d44ee4bc18d1e20049de87db17822c061cc8d8b046a2c222b3c011095212cc25b868f2c5620049de896f163112de347962b096e159c4cc848d073210a458049998d1e20049de95f70fe21dc428281f51baa1e76295899924fd159e25b868f2c56208440093cd277a159c21493252a0617fcaba852b0d1e564c6ea81f5142d12deb1584b70d1e58ac40588010f3a4ef45e0848d0732361e214844e978325bc58244b78ac61a3c1938bc317822c0c2938235100212dc32695d8896712a42594b37ab9a2caa368d5f1163d159e4b78b1289670044b1584b30ace2cdc61f8cd7149e31d4246868f2c71159eb1586910ace381c8ea86d1091a361c52d51d59286286a703c9431455159e5ea8bc90da23012259d62b0ace2cdc703946f1886294c5a98125046a12ca703c68f1c0e4754246963913ba08d4ac351d58d0e2862703c68714512cde50396530d0f04949ec4567ac561a4424d8567073a1a1ca378d788d0f0e74368842921ee4d1427d89d48acf1a4440588010f5e4ef40b795f6896f10a4348882123aa56a470344a9864e59442b384a9096e1a3c343850b19451a1e3368686896f12a42b380112c56420c2858b372be2327a254c567002212a484184e3197a58ac347880b267a1ebc25b8a4f2af232e225bc39d2b1212dc11a812513b9159e008962b0d225894841850b0ace261c3d988208acf159c27186912c5610a4b2488210fe220049e687cf277a4c94ae1896f1929593e24e9654ac931a44b158be317be158cb17c49d2b215896348962b2106138cb12962f268a202c1ce87af14b645bc662562fac56420cb1284e3093658ac4a1934526a20e742968a44ac5750bc640562589c6126c348880b10021ebc9de84b1024a57de515896f13ad570e4ec8b3503ea56de2968556ab5718141e94e07a79a1f8c70355898d1e561e9c38f04809b06dc0dc804d0269561651986d11445560e1699110aabf163402b823aaa531a5cb2442af855e30942778a14a9531a3cad554a78cfa4ce435a549f8cba349aa07c0d309294f162ff852b2ae948de06a82cf0ab1045608a954a9b0f13ecac44d67ac164c92645c7cf1066322a631cd670a3d22d60fa95850d3514869e685208a9b07d46ea42af89d6141451a41298a1e1a22008c01102520c9cb2888b51b0e153415785f52c8658c4b508b490a6246144f142af864e0abcb0d8821279a05ac63196ab1945318e0b5961b10424f3463187970dca334a631d61b10021eac3f887cf0d361d44410933718c535b63df87ab07691536b0d88b51b0e0c9c2f688210d361fc44009337279a1d443e787ab0a9a05ac6b68983085235844ce4d6d82d65a6c631c5f918c613948b78a571917198c29a95b698c7) (ReplayFast.packedGroup 6 0x11dc30e54a78cb2529a953c659254d580e0fa855cabe70cf45bd455d891a1572af8c5cb123956b619a93df2a3e0c32735d5111cd620643e995ad0aa957be24a861eab5b1a3432c882f066a34ecad6848d0bda2e22ad6d5ad172557b6918928504be3c72af4c26504b23b7aaf1c4112bc30be434455d9931e14b44bb55d7a612168492e55d39e3e56ee943825f246556962939329006204b426644f789ee13e4b47559d89f25a1227bcc5909ee32daac8c335061155ae19989fc855f49d4157556794ae558e2968a4caa63485c9238efcaa570b9468054fd80aa04d25b7c33d16dd1d5e3ab8834a99f0434087864ea93f4d5c90b82631df94f6e173833527b551fe2969634a7bb4f74a6054698a62318aa17c65d18e54d5e130826b1dbd0d06a34937a800b0d04002533ba67613a499d850114094d0e27c9562a6772f7c27a8a02a32f4cec591450989fa142451a517589f230b42788c98a1ef126c2904fa7883e54c49b54e27818202fc1ab4ddd8ac61782693c42918e132d6346868f1969335e24d849917d92f561ce8bd4998b1904640c2f90d093046193817928fd14862908820980f0c9c1a6817906352f561cd8c2084630d2c30886c28413126cab5419f8a4e1332008c19f041200441188cef17aa13b46624bd5802208240cf823119de2d644d2c22f2af5260e2768507148921ce27c94c484630044a178230908b260c6e34231846200440cf868f0fe22044a6f9357148908c6008819f04122d6c2f78327046233cc66c9645190508c6008819f04122d6c2f7868f064e3774008819f0412331c1188011033e08245ad85ef0d1e190441093cd19b2265c3cb8c0702d63042118c19f041200445ad8cd9064e1a3c2f78821279a301c87b8cc6833f08c417182e10c9a08240cf88450a4e2f5427184cd099604bc4d295ff0a0e0e8443988752cb526964d489a514c600c428283a118a92f560cf8bd50022320466b4bd5833e08245b290312cae57c24c1c4e32bd213320cfc9830a4e067c2b185eb0d1e08c43268bd52bc25ac45eec4ed0a0e276a4c1c19f0bd62f545ee8e2b2d61067e10485630bd61a3c0cf8b4b0cd654ac5aa419f833e149c2b185eb0d1e08c432695e091b34cbc2c042ed8ae23e9a118c23111b2349c2768e270d2257f45a4423191b2349c713823105da17ac27683272c8a2c9a176c5eb0d2257c2118c8d91a4e141c2768e270d2208c429389db0bd6138c11a8801277a1f6c1768d8b023a260a87bd6290f2d349e6938e2711b20044348957d169232048cb4d279c4e23642f596b080e71974039816b1a4d367632c8d9c80ef17ac03b4d238d6e348c41a4e2b89da13e459a48819102203a713c8d92c622f526f1d32f1b152f5632f8bd528de45d45a14bd5aafa2f54a7e49838726134a46cc983041223640b58e2691b31a4481888d921ee378a46cd0310c5e158c46c8cd09bc71a446f14e278412260c348819f0a4e40c4193939504de38ac2b18e2721ef08d4b178b4a9c5740c47158b649c4f1a441048de3a0622a1a4c1c19f041240c4b2b8b5519c632fc11a85630a4e260c4004da383ea04fc861492789da527a3efc4ed0a0e290a35cc47f0a8508c60cf8da3002208c435c961b0fbe339440087ab02de29923efc4f90b9e08cc49346b98bd6580a118cda3196a158c69b8b41033e197c2e78230833f1f7c10480111b4608346798cad19de2d6c2f7832719b2389c35c85db033e331a3efc20920621f7c6f147f78cca1fda818c5f30bd62d92782c5312bae1e9a711c1f51a05378e1048da3041a2cfc11a8d37150d368e6d18011108a378c8ea84f91c2358ac6e34de399561a3c48d8b389b4721141048011064e2d6c6568cef0d1e17bc6d18ddd845a05ac66c934d0f2e331a6d1c01104122d6c6778cd90936301c34785ef1e8e1d6c6754c11864e5932603cc070bde1a3c19895d28ef3182430e46e78ef21b9a493c9270cfd1e8632f87a091b3595cac8856311b2338a422c0112c56304442284f919af35ec11a946f1b8d211660882090fbf1f7c5b28cd1046a139424c82e7191a1d3c1ce88448fbf0824608868f0ac620049de82e7046a1f7c5a54c118412304466b8d378be617ac59e4cd799ae08d459e8b350d1e537a66bcd7b09da566464c4c11967e32cc5eec5f317ab1a3caf84927a686249a5b3ce1109691fd633587f49613142c623499d8c2258cc06b4987a97a3c12227cd37089d1bae37587d68d670ba4b0784e0895349fc4cc85428543143c841421185f238fa104c4a900220824b0d821129de0a8466b8cc5093a32043f887b5276e296a150c011041212a4108961b285e1994a77880105424ef4ae48b4e85430c9c71387f12c8a20cc35985db033e31aa108d61b1992336c6788b5d093a14b42f787f10f6a4edc52e42098022082410884a90a820a824c1c9530d07125caec42a18d1a1944341852720e617a440093bd0542260c4c3896f1691261e298868d10424f343f888330f6a0c9c24e879717ba05ac1378e2b276e278a150c68d0ca21a0c29390730bd220049de83270ac60a84b228e27033e25bc59342a18d1a1944341852720e617a440093bd054225bc5a142a18d1a1944341852720e617a440093bd100e09ec3ee87f110661f3c33185350d665714818823d0466362c9038445087a17742aa82a109de2772341c6831902)))) (q (q (ReplayFast.packedGroup 6 0x4e969d294fc8c2b19c430a86c2a95b17e43bc5483824e0ba21d8c055076151de07c94d0a88f34849fd5409824238da6a3c60f1a8d4f6e1a4834701ad4dbe0f88556a6a7424c78d815122114c7e29887fca5c3029c15a52c59b2a3cccb418f56a3bb4c7c98483e91ea935b631f864102352bee19380c5018e0d5cb40492181de52aa48fc56d074a16322d9d69b0b290d4e0ad814f1cf908de2d9864e80eb247c03a85f906a64e5c11b822b1ada3b441d683a50a4e0cb457d96312cbe477426395a512424b84abd51dd865a06f48918b6d0c4247741584cfd894a50121a9cafb06a601d4b18832d258a33f411b8afb1ada597c11c85272cdd4b7e21c800ca58b2bec6b682fb2872122429386530bf24d4c03a526b8ade08dc2c74353a9ce24840c195f106a5247e6b68527123d089e113828aa3bb18341454d6d80ea17e47f39397046e08e457d9631065a505c1818d6d065a145c158828128be49dcb3b46c981821b228e5c1d5280946feb478c12a32f07640d94fd98516030406a82cf1fb142dea5a800c9fb31254310491f80ea17e4a87491d8ade385a1a9c18306a6247448f4e6b806205ecb364d6d85620a2c06080d5059e57ba67ec5f90569302e9068f5704b6497a1a0c53516f10bc66b691be85b709c469f407585b63b442fc939704560d0457d83930022586cb30963724d601d41784bd9866a52b4173429f84e20a7a16dc01106820b6c8cb963f17b10b6e0088afb05b659841a04b07a58a3ac496f8e6485e3304c5b4964d05b208bc17895c88fcf174c8db42db85b61f9a2f2c2712b9242dc2f142db960e1a346078c0b16f62f6c5ff82710c0210a42f240b98a7a0b6c05c4b2383c206ca1a0c34100222bfcb218b232b9a2da2591d64300222bfc40a8b23236d2f666488bbf045e17d45c9c693150d2bfe348869317592bbe1d284a309a10d0657d85f906823b449cb8393045600443468b512c6e49ac03ad3db15de58dc5908b6516622bfca23848d085201d25b0c5f50bde2e4a5a8d53b1aa90d06008868d15f60d043f3926b160f1a341178b6086830d042fc8d5510221d24a04434180221a3457d839306821f9c93596370d1a2bbe5778cfd23952bbe5dd8b95175610a4577434187262bec6aa881b0eee20443af874900222c1c1a08b512ca60cd41af82e7051e0c225a8ce6b16a20cd4a3b4b51a3ba14c45c743419fb24dbc1a08335294e14c45a84b079aaa205c3c58b07238217d42f78bd8960f3f645834aef97162e5424685f515dd49ae5888bdb24cb08bc17385f5270947762fa945a961b09bc1844b07960a2c0c58683ff160d473e046808f27291f9eb2287e696c321445dd83352d091f9e57f8b1116c22d9419a86610aca180435a8833106a20e43a487e70eee0b9caac85a6a3970cd4b434fb99f72477414891ce917f499445f91caa3a757a43104b238ba62c8a7f3c5f911f53f66b20965c9f7b3ef49358fe7052a47827decfbd051e0a647ec4fbd9f7a0a448e954778cfe206c3bb9686a7830cd4185420b8a7a00349e0820aa8eb0124a0b54438bf23b446cc9396a873012ca0b48fba47657a430e4353a9ce23ec490833706a5385e2fc858e95f70cac1ad96310bf2194c57d852720e61aa4a1c828d056a51441588239046e0034a99828b1c2e1cf4a0b8423273652bca3b9483056e1c14a02853d015a1c4c2a3846b0b86535c36586d6a873194c2fc832b0a4e1aa4a3a81fd00fa02e429e82db001a51dc1c8c3912b610b6ea1c944305220b6aa3ac65306561aa432190732d5651d42c9555f84320a22a3ac32b037206f4a1e87fe95f7583c57d421b8c96086caaf4afbad520cacb1885f92d5e51d411b8afb05614d061389340a8eb49dca3a56b181820354af7558583be5012a3ad6a91a0a370cb548d052d5e08acb1881b302d6501405f80d303ba053424a8517209e51d4b58964314ca2904ac28a56a8eb27ec53189e504e251d2b58c5f90c3617fcae192a69a0b00ac68256afad3a0042693ccbf1a4e3342b56c0570b195aae46f81b9037a0234a1e810b29b6015400683830061583e0fe960ead535a8c2fc93972bd248eab51c5f90c39413eb51904f1cda055481256a781fe0512b51cebb1d16056c8654ebb829e054475d569d85fe470ab4dc3b10ada163ab4ac2ad15f70dc457bc2cd05150d0657d8af70a620d029e0c245278150f6017802b280a50f40699693ab620032b37d3292cdd59f62988535197d4f6e5aa8bab27b6338a48ec60112392d465a9860116a159261688250ac6358c4b2485f92cfa013c11d856f0b195a4616a861682ef05dc0db81d702355936b268b689ae319946b8568f86662efab44c33506c15a16b349686ad070f6c79e567dac925a92ae0c2092b823292b34c9370ee159762e58b1c9beb19646fa8d54a7b709c49ed55f3866e57cab29c5d30b962e1aa98c22f28e9491ea988ec7248e46eab28cbe9066a2e62b27c0c1017e0d52b26ccf904e22efab20c5d32c815926b1895a91b11591659096418b9a2d829b7d36f254d56a60288d0aa6df56a49b78afb95f6180457e5197a32e2da2ad4d5a9161d57a606080c30c2d54c6af49530ac6b11d424a5631814e583e2fc923aa51b185c310523bac1e188a794d28d1e52097c91d52239e06137473e4f0b9e16488c1358eec9e1709841318f0aac530b4c128560f892a) (ReplayFast.packedGroup 6 0x2682436c513027e033c065854900ca58fc17f910a8f0b019475e878520a20554813478582a2056c866407383ee007c009813500e658fc285965c80e7144c06780cb0a92210c03947258cc637dc35b451390ee593442141f7819e032c2a487250f0a21b46aa880f266e07dc29a85130d6d07de3c2872510da07dc06780cb0a9257640c1806900ce0194031930924ba44a47aa90a9254e3674a27846b078a03fc0e781510f061c1c0a2486da68e1e16392878510da14d4277937890db016c43647858e4a07dc06780cb0a92016c3c2886da79225c23c2c06900ca14d442193152252427c0a888768e4b07dc02d897700ca018c43e84ef209e07a49e489b1283620643e995d90aad07de02d81f712ee1c9443e8785279226c23c2c977019e032c2a48065283620643e995d9262a44a40aa85568e4b13bc43e41f7819e032c2a495d9108607dc4b887250f0920f687392308f0b04749fc925b10651c964b5851283ef576406780cb0a9207dc06780cb0a924c54421806710ee13bc92642c9a5ae136496541f78cc613b4033925d00ca44a4034930909b6220202dd68100b64d1c02d80cd12e104f69489688819b13bc43b405b80b604f40fb80cd10860b2406580bd00ca1c92164c13d019a210c4b840cd80b604f40fb80cd019601a403382c912e219b4337835712ca25dc19b818312461e1497192390b424baa3c2c66d00b6032c05e801f0026142c3408135040e3c1cb26472590ee081c17e8da285930b2409e852d131118ce03480652592137488442c980b604f416481f68b834b6496485a1245d0b2633680cb017a0194103964d03ea04fc8618681219507de48588430cda243c29a88fe827b016c09e884d0cea195c17e961f26cd04f609e81f710c614b442e41f78cae19f440d87770cea016c06580bd00ce018c0fa820706c60bf4758825f230507ce199830a83d7206c3bb88190fa607dc2ad80ed06c504f602d81eb027a1aac05e80cb040e19d4067806500c6152417e910b25523c720f5c13d00b6213419b8d9c827b19d402d813d05fa07ac9b3885c83d7195cb0f413d80b602f406582070cea195c0678543027a19c417e806900ce01940318e0b22164b2c9188f1d2346136c0aa886d0b461e8209ec90f10fa19f40fa8d6280b7255409e805b03d625dc4c7887d093a4cd440787b3276d07ae2e080cf0196016c2a4813d12aa19d432b80590e4a20f4319885d0a2a19f46ce92a710320b243e985570aaa07ac0f98461085a1e141ea86730b2e0f1417f92a28e4b19d4392807380ca01ca392c64110c636744938331067a05ac85888468c67144c6ce45c1a68e2552289c06700ca4974177912880e70bfc71d405b80b6032c067854280b72554289813d00e602f400985c106520cac055805a842705b43cb405b8306195c33e88190fa6155c2aa80eb0196007ca02880f0f660d6cabd8e370082084c19881c50c662254447849d09c24edc177805a8c67019c032818b03222522109c6570ce219f4407875310321f4c40886330aaa03ac10945c18cae19c433e88190fa6203c3a988110b820cc42aa855701d618cc109c6910f661d4c3de875f0e92016417982f5049a2594474849d264a1e5c17482e70612137c109837d08c6010416088a88c674f4c4bf45c18cae19f440c87d30b81016e03380631dda453402d818b0e4917064d585568a2719c427685c112c901ce338813d12aa195c31986410196007caa7816b030224a44b185270a262514039893e92c75804008492980d2018c27c867d1022203c40c87a90f7a1ecc3e9969f0aaa25744bf848709324e9c9f883930836245a09ec9551be204f4aec4105820a03fc25845c18306244c034806309c6144c494841d0306244c1c983a70b82258a09ec13d268f13b44b5c50710b904f609e865728122174973888e827b14ac32b867d10220cac3f68749281221744ae813d11b60d14a2086c704de17fc4b59347125104f632b863311be1a4c1748125127e34b4293813ca81314b409f8862a5cf141ca044df1abb2255432b86712926259497385cb1be20bdaa49c6710a5a25fc4aa84ed0cae19f44078753292553f624c84dea89f1694a2748819b3a0bbc440941aa1cf0194177910a92ab439cb40897129fa2554032801f002621dc09a8511027e04948125681908619b4aec566f87ba4bf2aecd5d90a6a59bab2ec1831245593643e853510b9439e034806700ca060cb2688430cda19bc491850b2d0214d4b2e89a1049a439c875568192ee59be298895cacbb01a4033853509ba135c4d0824d2495248e489853512455936033806512e20bfcb2690e5027e21dab26c2ff10ee0194031964d1cfe594e131910cac9b04fc4b856458a4e4ed2b20c3a7251158fe4d8853512e1541e27c9506ac6305440a78ebeac2f1a4c36a50e789aa439ab08c33305e5583e2f587d90fda365ca73822b04de0ab2af8c5fb0c3957be40895878f524e9aaacc5fd20f341e42c9553b8bf2543e1d38e28a9fb144c27289549bbb17ac6ee54e78bd6561aa1ec69527013fae2f58feaa4d717f49354aff8d1a2bfa990c697287904ee02e813a9e8f1a3c7a35169838245a2367c0850d9d0a7612d932080730fbc01c805a8537539c34c829b053a585aa73c7f110021dc49de961106c536462aa8d9127bd535e2b8938aa9a319b436082d524fd)) (q (ReplayFast.packedGroup 6 0x420c38786169e73023c77b80911e723d0c2ee89a9294a266a90fc02f005a0b928e4c4970c5e589454a51bb8bf6117a4a9c5ed0d1e127421489530fde17828d1c527065650f28b2c68f0bda1fc28a6c5cf1d9d45062fe83ad28d5053607a814ca2730d1446146278be2189a884c65f2961439eadf80108ebb1d74aa350cd82422aea077c41d01de26ba865c5612b1537fe2b08dfea16b17acab950b1a80630a2856c507147542a60928ac4a143124c311509f8c1a51da81bc60d0c3903be07980ef083d40beae19566a04f08cca9e4b378cd22cda810c7850c3940760ed81d52a9d3e9618b87372a51169e334824d2b92169c3b687469f231954196868a9f170d141b64d0f8032343a783c2d122213b3e11986269d7b17f42c74e3b9c7249e476b4e399c72097c12d91e29c73472413292249c3b1a8434e82ad0415382e35186a503710086017802700420064193967a9bef472412f8ed69be314c49bd4da38d461a9c15844db8a4e136a490c045124135160278d0a95f308cc57c4383ad260e0c00646dd89f21b72375c49b0ac60e742bf84290dd5348e02a84ca96ef4e9c24c93c2960b0cf41844a9b893a387254ac52709a10b3e04782cf28ed2a3e0c8818b1f15281695a85a1244d26c6606833d16ed26ae14a84450b452686167828a931f19a41269610931311cc1e8497f92ee47d49438259246525de4bb826704ba485a4bbd1d904c246ea4b8d3db0d8925ae3478ece92cb0e642bf493ba52224ea4b1c963031e062c7d249639f22064489c494992923db24aec9451ec5256600d807892ab40d40c69046929341240c69036928b40bc0c6903e927f06440c7914092530124b0e49279136231c14a88e4924738e406b491784be3f32489d21f02c20554884490f921e05840aa9102921f244c73e4041921e0584020491382ae3c22487ced302ae39da485c32b037123fe0aa902891d342b426e90a091bf071485a48db9c6a02ba46cc40529fd223e00b888e86a70794a65405b80b60d4c73145ab80ae00c41d285aa9153021c0428f8c912b567c04d8a33027e31ca447c02d07652206017802d2a551c0e07b870290fb0124120823b10ef17f42c6486d939207d454a4869955a14c45514863843e0b2ca2f485d9ad60124060936a90a7095406894ca884f109c0eb81b6909b011c09a48478a6a211c0fa81f11385211e50281ef151d210e4218a1103de2a6a421c1f503e2273a357c5fb0d5d20ee21d83708f0b0b4c12a477d824a496a313d4b10c4e2362319c2d3086516b630485b88b472c9c2d18b310b96173c2e98b2d16562c4c76885f907260e9c3bc8b2503d62cca22dc45b091d16ae02b82428b472c9c2d18b2524a2275a2d1c5a30a161c3ca008b2d0c7e18f42e48d651655168e58985a30b9a1c3c59645a39626168c59685ab0bf2174459545ab93ae04fc328877916661c942d5833d160a2bcc83984c30ba23b4459545ab866e1c922d1c5cd1625144e2768d2289b74ca4265437f8d4e1332164c323063a0dc40ea947685830ca41b8420fa106138c3f88dd50ee21e720fbc5fb20e507ae27495ef1aa9060e035949f2b75050e3328df70ff9050667780cf8be23232066c2810021028e1be846300c202240e4842d2a6e061ca4c94a1085e549c0b680a28197088c12940bd87a600bc129407383a2135cb53406988d24592032c41701ee58d202dc15b02aa407202cc5ad09b60bda011c24d0b55004e011885d019602f4033806300d2004c47f820703ea469475882632305004e034802310ba01644b8850700e6016c46f80cf019602f4032806300264d4c7838511254a080432a85270d5217a4066925511b5033642e85070d26371a034c05905fd004e011885d00b225c428388df003e004c098813527720cac29386a90bd2047431240598046060c489885d03ee142c49f894312b901060aa90dc804701cc0119083019a016402080cd0046033c065806905fa18cc2a182c88083033402c813f008221da066c4ed01990166011806505fe4422011c0730046016409f805b108614ac36283310a5a19ac0c182f50eaa1ea48b789170a16251202cc8430a5a218a011c4e30cd6033c06580bd0046004c28885150f0a21dca0d88110e92016417e884d05ce05040a185270a86218c42995b128ae51fa0a1d41b101e1ecc40887bd0e92033c065806700c653542a188630d2214b4992880303d64b0426f8f1d2462118c2d1877c82830e9c119886880b3138c3c2887710da01060a0814300e6506c40c87d3101e1ecc3a988110f7a1d7c3a4883b0cd6016c06780cb00b2150ca0488630d8a591c348849d264a0cc442382e70aaa155c40184df08c60dfcb4583090a26083c07582c100825122436c07309c61e1443b805b019e032c6f9833124dd20f62fd939082570cc40954785827e019c032806305fe39fcb2990e48a27197471b41f780b64f22039c1f700e6144c41e878489b7136c36a483daa5a01ca3c2c4e32836203c99b80cf01961524032878510fa04fcaec910a8f0b019c29a883d0d6d144e03981f709c6144c08e897727ee3552289c1f700e625dc06780cb0a925764271885d0f0a35540f48d6280e701cc4b895d9108501ce039851303ee016c034806700ca19ac09f818310da210c29a89230a16256424c812522de351481090190f4e1b542af85a30b7e) (q (ReplayFast.packedGroup 6 0x14c43fe8143250a4b447f79271106a3704148851d0fee1c5410a85df2a9a09f2259c00b10f607bc06280bb03120804259818910f6009400a808d0262048481544b390f607bc06280bb0312080425980c9004a005428d81310242150c82844b3831202440458025002a023489e81310a3104d621485ed0966147a005c00b019200a409a83d2878f098c135906c826b0324014800b2716002c064801d011600a40128015011e009c046877f1c7a060c411876b10964e54b36840b01c604d43258369036614fc0c3888d047616441e3477f8cde3202217c295052241621e3c3c7085d1ce619191ce8df3022c047808d1f0e0c1c7d0457d8c82192c2dc418386520c8c19d409787d24272005c00b012e060a1a7cdfd2059031e7ce912f031e40f204bc097069e0be204bc01d018a032405d80c7124602440458081004a023c0468e3f1c7a05242a5861704c6484c91890e524563f148a39229246a167404b434f9186007406280c90176031c4918015004e061c11d827384c609ac13491b8830f022c00a808f004e0aac13982408307061c0c1834f11ea15267018010869f060c701800b135209a4135834e8307060c00541878016098c134818711ea15240c1c0c9018e031400e80bb12460bec0c14549a4de0d1419889b50cca33ea0c3c00b04d209ac0c3434f919e09d62f7829f150a1ce20c3c8a5030e24340f8966906c5061e4d481870bde380c467418793521a4c7019341119d05d60f8961882770cb424540df831e3e7a005c187001502667c989488017002c04c817504e604ec1a280de84e7022c04785fd0efd037e00a80270476037c10888ce82eb031c06288c3069d04ee09d80990016032406380c50116023c04683571cce5a4441383230c823ce44cf81750d0a0da42458261113a393c74b818d1d5d04ee04c800b018e009ca2f80c7018a023c04692150afa19c473340df8116023c051ce4d014639241478e4e81470a4414a8ec48133002c048808b0102023c0468793030e04ec41f89a9121a1f1c2a48e0d11ea21bc1998e9b1dea39447918eff1d0209cc138827501be118c1be81c90206028c37c94490852517404c81708a93031c047808d063a152435288248f8f002c4d4868f121a031c0478027011a267c12887c711ea0c8418e92550c961a94467858f0bde14ca3e3c86f06661684770413b8016061c3c9813b0f8e2414413927f019203142a1413b8016061c0638027027620a433688850ad656d2442d27f0a56383484184e327a21e4c0638015004e023412885f90c46121c46688ad110a49547d9967e915b17e4045808f11d623c42aa87d3295222b419682b091d7495400848cd91d6121c27181891afe450c46681f10122023c75b85d91d592336045808d1c8a23c492a81f1119a0a6c72348eb99fe34241778d129053002c06480c70f8e185cb514827818e032430b802704a220a47a147c7818e209a09dc00b030e031c18287c710de04ec413c5f9104d04ee09d8829133521be047808d1dee3c8474f48298b4205d2413c56b0cde16fc412cd6b272d1f1e71f879305f11e5611d8d828f27022c047926f067617f419482b08f0717ec3bfc32505611c1e06380c506760d3a2bec641273115262de808f011a0c847d995ce8a7f00540128131018a0524045808d1256222c42b813f1c4910be045808d0366024483190990afa249c7b743c781163724045808f20ca41fc7b889ab2135002e0c3800a85af0a6c4674187817600549b54173a34e3b02005c00b249a03140128015004e05cc0ba85a110de05241208187027e097473b41d3867a20b20bac0c70192185c063802704a20244773808f02ea3bc42ce899a830f16844b4417382e616844b485a1018a00940a4886f027e098473e4173804a0314063802704a205cc0a48e7882e7031c01382510d56032406281730a863bb20b9c08d1d2a07240488ee706fa118c014801509ba146c29f87c7290a0f041ea83db07663b8a09dce0d018e009c12880c9011e185c09d817302ea16844d1833d11d505d676d85dd1de105ce77a85dd1e5504ee063802704a202447918e8705de3b9a005c0c7018a023c0468ec3001604ec3208e668277002c76180c7018a023c046813b0c96399a09dc0c7004e56d204ad401076d002e7618597249a0184048808b010200a400a808f011a265c70683c70276074c2a48e731c8639ec7468e870a360b0c234837d05ae3a240058827085e3a4422292251d0610441d9400b8586146c18387950f26061caa6945d085a05d40b98095001620a216bc06101c20b5a2a4ce0d078e165c0458025011e02342a48e551d4a3bec18382c30e0e1dfca4c94531b5a370476a8189031e5554737470781223d241be8463005200541e183d507b60ecc79a454989ba25821e3c5970122022c040808f011a39447918e9b1dea04ec74080971e4d04ee06480c50a91025e0e4810306fa118c26e851b104a0f1c3bf878328a61e44383817502e210bc0a2827304ea025c04c813a932f265c17d926f1185265e76189b5132e00540139279121a49bc47a8241067a08cc7645279866e3c42937c08f011a3bca92ac08f011a0c9418e4ef386460c72761c609018e009ca4d4e4d9c9a3b0c14c8ef29e430c1c790524d818e009ca2f8ee5002a49327a1cf430b3e3b92926c25d04823b32912c0c9018e) (ReplayFast.packedGroup 6 0x7c7bc8f770016018c44d82df05a603ac06b40e79eee03047b382bf1ec6099c3fc40e580964daa018c0d705a622b200fcf770016018c00f80e50b2e167c2ce8f631eda095c7b280ed1ee2039c230873f1ec2012410b8433006203041bb8381071203f47b58f6f07aa10c207ec0791b52116a076c0f70a95039621680e51eee4e7c3a140e581da3db42358f7701fa3dc4a068f6b07b60de41e1948500c217fc3038f5f003e226c2de811702923d74431941d03863d9c7b28f6901ca0b0a08bc7431eed03f60768f6d1eee07147b340ed9eee002c031801f1ece09841338f631ec2012410b803107020e3443e40eb8c0e3d7c24187ca803f00b400f8f6d01d611642db40eb885a03ac7ba85af01aa226c2a140eb80560afc7b194611ed20afc7b18f6701ca22ec7ae81d10056094c165945e8073045c08c85b0803f231c01c859711763d7401586071ebe070c00f8f6905de3d8c075945f081a03b47b8401f81d600e400f802511360f2444c8f7701ae0b444568f6681d700b400b837c807300b41e988bb1eba0adc07e802d0056035422c847f08f211cc1288f751ede3dc47b181d10112039c01c8745079e3d7444e80ea807311cc7b880e711763d7402e845908fe3dd40e882b708f23dbc04487d50dc600b409f84d7079e3dcc203840f1ed600e472048c79c8223147b3489d8c0e103c44e8f5e918b09ac7bb45b788c656c47b745b18b6216dc32748bb9136532a15bc8bb056e16be015945e846f16bc11b48bb9ec60aec7b348b181ee01f244ec1571ee503ae4588e4081cf039c075889c9163098c7bb489b9ece3ddc44d88ad84c23d8a112c22505152286205898881cb03a4072889d9ebe181c720489b817e0344a2f8019042e4dac720889b1ec11fe66b58f608f9715447ba46079eee259c3a1454b881a25649af442d9ec60afe15f8f668597165c1658f651ece0b4c7bc805d056e375c3e5860701aa03442a540ed85963d940438f6705a63de402e82b701aa03440768461085a1fe4303854b8d561ac42a58f74913709a47bb489981ea3d7c07b8f71081e154c7b942c3810e0b0ca44478f9a0236c23a1cf6104ce3d9a39fcf6704ce3dda1bed38b018601e216fcf63057f09847bb41c587c209ac1338e411ec2259c7af81c51b560ddc1be8f6f0aa222620e2c73f0f1e099c7b0826b1c82259c7af82611ec650747b481c501da0afc16f828d08ba0184a429489010e1d0a3c7c26b04c2099c7208f631ec2259ca0e8f5f06ba3da23a1c73b1ec91cfe2ce83e1057e11743a1873f290a1e3c6d583c50c0e0ddc1be85351ede22669bf8f748ee75a1c3b995c88813035c6a3827784ee10223d1c68f0f45224e4e084f9139922364ef888b8bea28aa442c5f30be22cca43dc5f113ad21be4d883331771219e60483331769218619b833d16e9215e19b89b0908355ac508483fa3423ac40ac90c2905357cc8df4827866e13e45b7482582b2057c0b090149047208c14a828f1f01208e7be829121a92036a478a408fef1fdc090812514dd1fde4ec8127136d1e8e348869317511e466e4909a8bbb177485184451ee11776225843d1edd116e00d83cc81b7382432886550a2100d606d8034886310f422d85dd0f461e4421847c780ae0eda22dc43d08b51e96240861a8f2712041e947158b9e3332247c7a5091d1be612d8f1e8de327240928ac08c4b18943788e4f04c2392a378c26304d63f0a312cfe9122e395a309d49f2ba517de85392731d7d177e10d823c8b5b1c0c0b943c7a4a60f1c738825f20f50f1e1e382611cc105ce71d85ad04e605ca2eccb9b06662faa2d6ce3b04ce09a412e8edc8af717c460b45498cc6184a29fc5f11625146660a84b38be21fc2245c32b0265111e1f183d71e6d0b6e1f6930285af10142c642978c9218fc2d642158136049c0cb4143824e4f6209dd32b27964c9a005c215004a005409d81890262050c16b813b0242002c00a8025031204c410a81430916239405d808b05b607bc3128f5f052e111c25985f70de220349b58e5c8967005401385770af6090481e42db82420b6c005448b8016141c16bc86710ae10a443a41438122022c046851905ae44f40c88f9482770854005808b011a12cc29f81b30276122c08e83271162050c9ec453f908213d4449451d81160234293890a89670854005808b011a12cc28e81b31132228444586910bda35ecad3822b00de227228ec2150016009400a811d026204ec28e44b3842a022c04684b3036604ec08e800b0a3b050c31244b38016173c44d42db85ae23942ec862485af0244045808d0a3240e213ec1210c49085606280bb040e08042a48215018a02ec1038e030285085606280bb040e380c01380150476085445895cc842b002c2e785cb118e01bc464414390c223142d1401d92763602005c00b131a002c43d80c50176022c04686910966229400e8143121a081c0fa81b31f0e047409d82d68287380c00584b3114a0cac00e80c9018a0234245814324de0da41a289b50a8e22ea0a1c00b11ea007446789a90bde0b6a00ec00b0966007447a88a50d2221ec045808d028606cc245813b023a0cac467890d03ea381c14d86f88287031405d82071c06002c25980c50176081c19d801d914a1a4406480c5003a02440458029002a023c0468305064e59b4b2f848b06620d141b489b50a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366e9358d9a919b05b4466468b8d16049c51b4e479c26221a51fca3f024242a251fca3f024e2732721c6930666340a720c11b05d938ee0f896889c7304849ec4dd1a66e3742712d0531cba09ac8214e1da0a658c48674e0d83e23752647c5eb191d38265f2860117cd268e4d18d5495033824540812513713826093812113dd2a2e4de81f5151538060c5968890cf0bec309486190c2219a220c6410c72191c3268224806b4c4c98c900f1eaa110401a46b7867a1ada6fec33d0ff937d6214963c889f14b4246844e9bbf59f46734dd7acce4efa07ec0f901f92dd60fa8b748327149c0c94dd38cc65652223c3e1088d373e1959632853f17bc14f4dc98b9e409a139c2731c71371634b8e1c9b530cac9704d7b8d2e36a2684c0d11af51f3612f8dd28817102c68446378c6e1f3205cd451017101ce0a9807280d313540344afb80522bea689c5fb1a2522a604188a883bb0774a184dc181e626ba6dcc5fb2d2936c610c8fd89b5b0c9c7354dab8be256226d4c6a12d5536462f7933c9aff17cca1f4d7b868e48da3efc7df2cc5358e0a98eba84171a5c1054afb802a2bea689c329056908b6191822c9a170e041c584d09a1311cc5b64cff986614d46234cfb864659b2669c23d048208646d14c9b81e226ba62cc05327d930260ef8db897ef1244305862097834d7496347cd8c7a192c32187cc977304bc09682ec976b0b4412a4293a0960a4c3ad4ba9975207bc0fa8a96975353c45064b9b8b8a31425bad68926d24d523c6c78d07fd2dbe29a8d90966717ec7c840238b9a008a584c3311c410136a02804c95d719a49e94ae191b216f255cc5f92141074e29a81d294cf04fc5334aad9ac6506a546c5311b212a162fd88f1056929be33794a5242a12149cb45d783b6175a533c33d0e49008e33583bd004527a60b68520936b158459b49b18ca64d2207ec47701f926ae2e385610be24e1c4b249a3a6d25a224cfc32906d9266eb248257063115ce04d933f054514262b9828a89e3266c27885089337266c27a85011849266e50a84e9142d208e04394d28127024c4118f7e826f341409b4605a43e18124cbc13f05ed226e09f889a92c3218c4a4c25505a20c62224c351256d10fe24e843f0892147c9e793a692774f94179492b844658a2394c65f11d909b6394826c924f08cc543492386463e2a401c6931005245e276941a922713941614905866a1ada47acc5909da30f2478c23d048217ecaa246bf8d7e120cb4848eb8242049454648e58ac2199c31848cda7f220cc3af830a8127024c41190d3053243c2464c093052222fa463c60527150a4e16882928de31bc409381211475231607880b0849f093c36248bb86660cf45e648ad88ca371244ec053009e06ea3f3c5e31c020c2238cc1e32d220c6237ec5f10bda33c22bfc10b0301137e7d784452355064e0c9857f19aa1bf42bf8c730bda137cb0d84e30a1629343f38c3c8aff137c271857f18fa12742968a3303de4edc3db87d12b6d15fe37e819309be15fc38c8429115a227453348ad8a16288c44ec52d03de2fda38ccb0919cd15fe37e85ed09be586c271857f0fce1c6244dc12102c62f0417447e783de12346de47cd8c0a0f3a38cc4e314ae40bc530849d1536582c9f8457f8dfa137c26186a30afe12347148a57205e29741cc844e8aff138c714848d03de1c6466d8563073201c42e884030f1a15fa38cc4290a5a1f3499246fd8326137c2718c8f19ca33e42858c5714ca334c24681ef0a5a12742ad87d10f6e4eda0c9c4df0326339453281ef0dfa1f44409963a8dfb138cadb8cd28327137c37e87e7285e138c33e87e7146607bc63e84e31022206438c87d327fa146c09081928fcf10a444d8a568dfb137c44e87e7205e295c37e8a4c913b1f9c44dc5ed09c609f244cc5cf189d1f9e63e8c73146607bc6ef44dfac362bac26f8ae10ac62ae456c84290d46138c569849d0a5a58f49eb813489bf22645768ab915b210a435187e7155a543c5698ae7093a14b42b284df02691f9e44c8aed157217b427187e691332ae456c842909c6142c556967515a5210e4218203234121f663d85f516a9137e276865d093a4c9429687bf10261edc33c859d09bd2106420887d1d5e096c8c0487d84ca09647554841a2ee3aa412f9172877f17ec1df483f8a82079c3ad47f98be217ac63c47d5868a26623e5c39d0afd1d1619282ac8e8750a418c473f8bf6188a371c02d003604c2345c12502422af22d7c5070b5d019e048806705a655a2303c4f9215916de2968bf681cf039c7f48fc1051e3f722d8c6a506d916be27784fb1935167e29a8cba88f311e451f84e51495152e9a9854b203e057c73f454b82b2054c732447989f249a2235ca2509f228c2227c5ed0852113c54d4461922620fa22dc3a7099e192494444318bfa164a216c63d0c7e35921e1c5ff2be10e363a4956d05cd0e2619e813f09ea37d21bec27116090de627482c285bf149c266841115290b2ea5581b2858712641ce84ae857f1df44089334856f503431140ab81e602aa0e2c3270d2e195434541178d2243da07ec2d51b9d03b64208337067a27a2075c32b06e1039e073926d052a478a073c2990522475a031c1df232d00c6685801b2a91007e7b3801f118a390200fcf6701ce007c7bc8f770016018c44d80eb1ee211dc01840eb81ce) (ReplayFast.packedGroup 6 0x30427c9c1272afd30be1a7851912470bfc4914c15868a49bc0758dcf03f6351c2ac86c708ea439a39bc345182a591a375c6c30c823a522d7c73703020b8ca9445198a32138c84185af0dd514662d78bc3185e19b4614851902562852617c5af185230bc99588110a3312dc28c4f8b8b9255422d7c5af096e19dc49345af986a306c24c8c4b2caa30fa009c0130b5d3bde0098ef69c83004c7204c5980263162724c0131c9133ee0098cfa9b37004c6cd4bb980262ee207ec01301f930260098c0885db004c176478f80261e3a204c013081135460098d5092e3004c4b845ab802616aa26dc01309b53e26009909e859f004c1674f87802659ea7c2c01327b53de600994769a8f004c6a342c980260b226d6c0131b59001600980049eef004cad2499d802626727b9c0132cb53a86009966c9d3f004c84749938026264a6ffc0131f2d341e0098d068de7004c37940d78026035a6eec013265134ee0099330984f17ec3bc4c15ad2e1b0a5cdc5ed18951f963f28b36962b17cc58a4aad8a5a2ab258ac2351d3d1e7e2e4950c8dd730a460a85f1185e12dca6f8c248c3f4b7430f46778be217ac60f465784e21f9a2cdc5ff1bb9160e11985612b16525229fc49b024a404cadc42cd8516268416686c286f317cc29f434f869e306c60f85eb096e249a1a7c34f0b36309c6148c2d06f2160c21486eb2ae9166e1a7859b0cae19dc621879f18821de43ad85fb0662378458c479f8cee310c1ce85c9216919de1ce85f11ef1195e5c18f7d1711166e61f849b0b36412c29593511895166e61f849b1892312c2b2859b0b0655d22cdc4290bda12dc863434f869e305460d8c21183e17ac7bb85cf1a75147ea2682b086f31274612434f896e0d3c61f8c27188a17c440087ab06f230ca1a7cf731d4217c41a78c2d185e10a42b18d6f04e22c547c285fb0ef230aa1a7c34f209614ac24d839d0be212dc2cd84290cee147c3e087790fd617ec70c8b208b3731548ba9344869f126c25b834f0cae31546298563085217c4a81859b26951bae2ff95028caf17c425b867717350d3e24d839d0be212dc6ff85630dd63fac1a7852b0fba17fc36086570f3d37fe25b8dff18a10d3e214834e9f0b12dc3ae4ea1896e30a4626849b189617b49a8852b2096312432d8ea09ee72e145c58b8316fe0e742f88f7326893df6214839d0936420c27183b50f5a1e9c3f593cd1bba4f1428f4f778cba305a33bc56309360e746bc90b50cee4d2a69dc4b71eee34ea7bcd59326893dde2748c169d034c0497b851b22d92f566178bd518991f2e3e594bd058539be7408e6e9eeb0d143ad44b78d1e12da7b9cb8109d22dfa7b8d1cb03793dbe348934e9edb049471b4339a2f247cc2a891ee8497092c19c82f29ed741b4731825b20b13da61ac85b08d6704fc3594f678b924e327b2d62d2109210673c82591ced0586420890f02c2055c02082591cf13d8e12d90e29ec317dc0c886249ebf17f47c84f5d865a0ab275dcebb22293d1e2f78f469e9309947754f439d76444a4f4c52d13d133ae7a18ceb0ba2314a7a1c5cd0b923132223c4471ea659bc983457d8c961904323864d0b7e560c2be4ef99896378458d4441859a1102223cef9088e3d0279cc353299a49fa795c1190dd93c9e2ff93dc9e474f2431e85909e43149c2694d658c7a18fc2858d64973b2e7417b4d8f8ade085c2c7434f9fd6363c6ee40c7818e0d3a77dcefb031e06348264efb803e062c7d5443d887a2a7277bc08d28c5031e063819103163e2277acff103224692778c0bb00f13b9e0d9801128093b761478fb49d931b041ac42db87b60b6a762d2ff26160f5c98d49e9893a27a2761c08301123e52760c3250631137e26f91b08b5f4ca426844798b5e11e275dcebb09ba135c9714ebba5ca13649744eb7893a2f82756d2db0561010e88e91271f0a42ec814912d00864492720c6491c813a96260937491bf013c12041cf8d1a1a4c5df41cb8be234fa0e4c1cb0392070c0e791368397237c0e081cb2189237e46f90ae9d3f049c7f647438e860c8274dd1d11f760a448ef44018ac208cc2004e978a6214b461e4e95868a3a4619183189d1b4cac99c94c09d131a345434e87962e275444d8a6a885f10bc00f4e83ab0a06ca740d66109de288273dd54105d139ce04380831fa539262fe8e4924d6264a737d6611496141461d4e6b89aa135c887447b83c211eca03802d2b6138be320864b0b752b968188b5b0bde33ba4b2c5c91c5d0e361968ad1071a2b1492889cc8fa309941b147898b8e15844b245838a564d42200c5c90b050e36196832515121a4c55b838d1c9a2b7a1c6c32d156e0c94544869315a20e3457286671cde1ddc3a884010abe2ba42f6934b093a2b5a200c32d071a2b94735832915322b44b208aab0b9a13ac1de848d05ce0d8c2ae82650fa21e242004e6f865a2adc1928a890d261a6c2f68ae89cd70ca419695dd15310e361968ad10d4a543c55584eb156e0e343e795e70a5614d48258aec927724ec1b04e678e9204aa72cc1e128891dbe199876f03e505a628281689caf26fc2f889c69cab0cdc5c644318abe10c2095c7cf0ee207d49f4812b0aad10c61c984309ca3055c72c42d585aa0d52727c36126d25442724ce490b192036a47880d02422b1a726c5f1124d392e2e785d3179139266a882390b29)) (q (ReplayFast.packedGroup 6 0x1a0e32c85312761195e62c84d08af7079c06b45738bea15ca289c12d002513de25b9565179110f6346868f19e10e2624c8127202612c21a7c53509da4a9a15ccca92ac22b6a14fc6a3099503a617f92d880ef0ae403b80e909ee0a7c1a78657185e0cf425b88cd0a7615ec21e434f95e227aa15cc07709ee3724552429f9aaa20443af829f07120cf4185816d05720d3a1c4cb852b462e2214fca7d137a0e2455040e980ee07b414f84f701d2144c99186830d7207c42e78e4e8d731ae42a785cf105d1a0e55281f10d0503a66aa8d9d01d2204440d875f0eee0c2c434816d1c762f1a35cc01d1bda135c5504683869e1dba27bc1ed189e197c25b8c230be2173c47644f58d461872074cb6b14fa53844f5407781d207b427a807711ea13b45c08c352bfe17ac19e85070cb2581c50c407789ee3554407933700ee0cf4341931f05730cf46aa88110ebe2d44abe830904560ae458c407789ee2e1403b8b8889ef149c0f684b7171a313c62b865f0bd6158c33e88111006125c42244f589ea13dc6e490b089ef13d427b8dc90d07355440793370d6e30d227bc0e909ea197c5c284f70d060cc428946838582304227bcb7f03d2541c29a8b8089eb07b462784f708db08ccabd42b984de1aba074c1ed053e11b427a82b91cde0624074465794360e2461a44f583da0a7c27a846c8a27144c5c044f596d627ac57889eb2656203c3a98b81027e35c2236c1ed179a2e34511846d09ea30f2236c65f1be6350c0a78e368573144c5e240e996ea4cac6d08e8d134637cc408881b08da1d7c3bb8b052782548c15c80e88a0314047b64631827e1c92074c0e90d9d10f60b68821297620121a7d4fb187d0a7e14f88bb16d50a7e1998e5483db07b432b829f0cda1f54187c3452c8e1cdc9b881e1058208b214fc1ed1c7e07b4841829f061e07b4b39834f0cae19b43ae823d0caa3ce43f7822f12de1d343a387dd0ea6505455685631bc610f49e8875b0bfe310461b8953183910f634a8349068e09141b49445087a3c1c12a904b0d720a5a21ec1730b5a43d480d8fb91d36031c21e430f83da0d3c32b86950caa20f4336830f0d5e342411284b921050c3e0f6829f0bf61de43ae830f2ce608ac9cf93b32a961a0c173874f0e3a18c450e85c91ee118c644d81ef02424fec619429f869e1a5459980110d2a0d3c59981ed0cae08f45e585e90fb6420cb3986951666138c79c87ef046a57243a687470e9e1d443ee827b0fd61d4c3859415155a543414f8b811866386460b429f8ac612dc3358631093a47245c18a19023a0a7c09f826b02c91fbe4ea8b19162e2c7c5898233027e10a486d47db963630fc6258c3518365724296947d15351d7650d8aa5113630d2341c75d154519de44780128caf08440f645e78e9257222cdc3330cad14962a1824e861f12dc5c08b83170e09f624e858283db07b413e8c4d061e0d143ad8c5519d6543228cc2e70e9a1fac2cd95f0861f09f433b8aab0a4a2c845c58c4d1842146462a82710bce0c3c0b68c448cef09f42928b21171631341a78c2118aa146413885e706120cc43ad8c530a4e12dc3348c4504e2158c2f98e1908521fbc34194728bcf158c2f987610ec61f6c13d87eb0b0a35fc22285e68a4b09f45c58c4d069e1a5425b8b33188a2aac61085f113d230ea13ec1ed0a4a2c0c1a2875b0cee09f425b88011026551c58e427d869e149434a8b9b160609f23aeca9d154e2aa455089bd085204fc12690e88cef07b429283450eb62c0c25b8677187e1d746204677869e07b4292834505821a54599875b160612dc33b8a8b0cbe4b9c47685c514392a2e0f48a8b154119de1a282c103d22a2c61a45258a4a19dc6244b1d896e57f458e4c49a29a1492556ca1f187231444bd8e208a4b2ab42924bcb8caa5912292cb850a4a07b213ecaa514363e5c13e45258a4a2c6c6258c1b04e23be4198875b1892522c2148c3e8a4b0d3c34a84b70bf60ca45998c3f154a05b44108d3f297609bc18586af05620cc468c80f106e107b60f6852514412e6e5998010960719dc556cb9b18352a2e2768aac8a4b07b450d914d0be2284a0f6ca8b0312080c5818bcb03da1492581ca8b160607bc2838f9c96072c0c5454f9d978a2ab45e34b0383da062410185259cde2c0a0cac1950a492bc627a8b8095172bc47ce820315162c0e17e851523412bc61a7869516663e942f481c515e23e5c2f9850716412bc67d985f316062c847d58af09f672f246268b851f5707d46a14fa59cde1a541a78b33096e3e9434d87f10ea22044995896f16413e9625b8dc718990de61bc8b1b0bea306a44dc1ef09de226a049c09302b2028a7cfc7d70fc6539a7cecaab0a0e26f27cbd4f918993e564d082b09d530424886404180823aa48be815921793aa60208ea89ee3286ca868a1e9d0f43e486b82651cfd1b3644082e50d991c1e3838f8483773dc40dd4d078d8a59943614c2f988a286427a8c32985b22041d9490f921e466a359c66b0d6530a619981f522323882608d57d15e1109e6d38426933b487c4634519846a2c821a7c34f0a320d143ad899d185230ac3cf8c2c933b14641a78323068a30bc9e8927f0faa19b44ce82310ca2304411e822d03c23e941b881e91a0e49d42878fbd1d0d30461a2926f24fe19b411882c10de61cfa4cec34524de0c8c4ce81fb0582) (q (ReplayFast.packedGroup 6 0x116c810856f2d4a138c180820314ea197c31184c5082e3414aa58b0718a631349ab94c68b770a4c09b8a9d2c5619d41808203189a367c53e429380ee04dc14984af0b8a286c2dd47158e2a27aa2e2c00b0bf259041d38ab9023e18f42b796a51f0a25c455293650d4e0dc22ddc137052619d44918b131c2115c6348868f23aa171466e44af826e12bc58d86070cbe00442e585ba895f01dc2b88ab9163604dc0588607026e197c33e881100ee0a4c2b885f9023e19d41c882fb0b96226469684af0d1e381469c8445190d16ee58f85bb1a59257604c85a101bf257454780df22612c6e5a8801116352d462b885f90ca62c6c2949072963704dc30385cb0cbe2c7c44c8d2c96271a4c3479501163d27a62fc800b0a4e59041d386570c92308c6a848999636168c2f78c868b3f14c42cf4571826e27a2149c57100ee0a4c22d84e311310a4e149813713790a4e2b8813700ee0a4c271845b16252a762e78a9c88b759041d3845b0ade1ffcb524b138d1a2c2eb158a7c954b17e453ac657047515c62b88899826e0a4cb218dc70b96312a149c1370cbe47042e582928b772c6c5894571826e181a16fc64309125034944429396362a94643413780ee04dc2b8889900222ec4304867100160a4c2dd82df0c41226603b85712a76226409b801100ee15c4a9d962b15fe371a409c5f90ca64ed2399d5c91615176617f836c8ae3204c09b801100ee1764a5686710c120a4c2dd85bd0ae2188441792bb0e6619d417d96768bb3204c09b801115fe2d445e4933b1c560b642ec9358902701dc5d88a751da217e41d5806f026e004411d8d8f15c217fc57f8bb7102613e4b4648139792208499b84f910252ede03b8bb116a329d403781370022197c1158aff16a2306a5d8c00b0c121d6c1a4834709d12d6606080bf03fa29ee1ac80ea94eb58ac09b801115fe20bc6e348278bf215ac2de82d70c41176641384f90bb121862e788608943128469d43c98792150a274c8690c4107ae69b8b390bde32aa09bc07714ea54eca568ed100de0e4c47c822b026e2d642d181eb2d42566459e41eb89d229ec0f58a7089d3520c09384f709d255042f68b4896b35724abd8751277a2edc2748bb116b22b3a5dbd6a1196a1a6a5d8c12709d2007c73d809b0bde31ba5acc68f0bde200253ad62b176e168c53a85cf16b22c2c8b287550ee22044a848331066e1d6c5ae4a75976e173c53a8bb127b204844ef4bb78cea2edc17d823d2b9208bc3a88db30d352ede2e795cd17631a4c3478b911eea2ec25c8c5cf08792e16a8b8f78963f1a4c3478bb6963717d42f68b5e96272c4c64344af8f521fc4257868f195d01de2e98077183a2c7c2f68b1a963f01dc2e58c50963712dca6f85cb186d2c4e5968bd71a7e2e42552c67d185e204235ccb85055913de093959686f33e14b48434fa87a01d203bc077069e13dc29383790caa580203bc5d30cea0d3c27b852706f2002c03b856b0bfa49ac32b8ebd123e08ac7bb84e32af513de1bc84f70ba615ac75e8675045639bcabd453381e20ac227ec629247513de2e984fd160613da27ec5d306f212dc27e8b030a650de61bc85d30e4a01bc11586b88e4b1c9458985ed163d1c962f785f5183d1ae625b8a8689ef07b43928e4b066e173c27b8aa486f3174c1bc84b7270a173cae48b1a8b5f07842d7462981e60ac204bc0971b963cb41f68f3a89fb57c4305873f1a2603cc24a44af895e18a21a7c34f295a01bc11586b909fa174c5e18c3105ce368436c44fd869e1ae4037822b295a17e46cd84fd09d21874ace8f271879368613087470ea64eaa6cdc34f00de35fe115957a895f18b425746b99a861ae26aac2ff16392b86570861a934b0d641b846b9a8860d3e1a785d303d90d3e35c89a50b9e174c6278c352be217fc1a74d43aa5a2c724d2c5cf0ba6269458d4d3f84e204ea691c0f91ded33de068964a970f194c2c48b8699d724840de405f8f26017c3604ca99a0a504411d84a7270531fe02780530379315e2b592150702588a629c5cb141531362e58b888dc31b846e94c4b8d1a1a3c67b429f8b221654324829e989317f46cd4b7f86ca1aa2573c5cb15cd195e00b83ad0cae2dfa60ec5cb1839195e48f86530016163432486430c7a195a617c68f0fe245942f785a2984704b454a4c1bac8634b2608cb8d1f4d300eb14861c979b0304a2b4bc989f25a825c6c7930c352e260f8886c970f12ec32742d583be0b525c2cd1905612dfe00585950b1e0eb46a8421b8c96086a5bad475287216525b5c1332126172c378421b8436163a58ed1c3001603f6af8873f01fa267a582d3bb299d2bc600d8792955b17b4214956e95570e847bb4aa38bd2322a50dc5cf0a0e286a54ec5cb180508fe017801b047d2a2e3468a7c937b173c4de4a7d8b9e537c4f54a1b8b9629624f4c5cf0b9627a24f5c5cb198527a66618a59057e32a24dec5cb19d9268e2e58c7e8e2b19d42e287148c0f172c30348f5899a104426848df801640dc06b48cd86522a1245dc6750a29226628384ed0b9e291216fc64917720b7a32ec65d090e20bc9d848698922124c06b4845ab0e20ca2bcc6fd0af23212417c4f90b9e5312409d49126f51fbe352861c8cbb196432e85cf19911dbe2de85bb08fe535a3aec2ad11be0ac2392c5d311311b3e69184cc8d7319d42e985cf2161) (ReplayFast.packedGroup 6 0x1d24407875310ba1b6c749833719e108e6009865f0cf220443a4816704725724587423982ce2424009865f0cf220443a4867508da301411c94c917cd21863a48e928db7197c17386db04b25a2a3ecc07d21ea406c85c47d1a2ca275a399c9bb11d6280a289c51322f10d8e1b1851384b20ab4431918286df4594500416780261be433a830102ce0dba24fc12f025a35420b3c1670c0e19d403785f90602144c8f8849f245e09543c296b08a27059c30388ba86df004c33a836e884f01bc213926b04a508e61968527069e181c72483a724d608e428946f98456442224fc2592505109e96c96a523ea48cc8a886f8857f097c8c841678cea0c04009842702ce080c2e591a482cf004c0b384270d1e46dc24f8c5e82cf0afc21380130e66004c32f867910221d24173881b0eee2064385875f0022218446f813f03ea1f440b347338cbe19e4407933710ba1a3c8db85ed18d657e464242bf8026197c33c88110e920afc21388991411109e009865f0cf220443ec95ae857f004c32f867910221f643a482bf2b5e1cca15fc32d002619d418089a314122fbc15f8527084e26024d1c0132a190afe15f8bee930304fc88649779552272cb018ab4893f17b424f8a2a91bf277ca1589f4913b0f7478f48999c5a2a4a437ccab2992296a165d4cb1b4e2e8405f81d705950afe15f8be290c32d14a158b9e90bb1a545994177aa96532c089817690af17b4536484396c22bf20becadd1c5a296a012c02502f91c1e1a28706870b0e14752482f8d3e35ea413c1ed189d1da60428ec288830c442204715a91a011600b8e350d421a7c34b8045008e06ea33ec68f13010b2693782c88cbb0ca46dc4657acce3e1a213cba1084d173e1998afc8b97172c0f893f28b972a4c0fa89c68ae317ac39444c1a6024c341ee8f588763193c68084c107610e2e0a8912a86df144496c42df9d6e2f7a16bc6a30d3a193ca678f2a857300bc1c58d3a826f532ca6681d706dd033623a84771d9101de88381591e21004e06681370bf6004c03b86951f2101de16f8077019a004c4f485ca802704dc2fd8623026e19d46aa807709260b7c09b85fb0cea002c17d902100260ae4724801726d6184a15cc2d7162629f2009c13700ee124c248801310de0b7c00588991c921c5416b857129bd004e009867505f6197416f939f0571004e09b832500ee124c32e82df0456197c24880cd0bf6002c35c81e3050613d42e78e49074e195c25280130996047427193768cbb01dc06685cf0c0f0e9cb5245cfac360b7c16b8a7c8b970b5c54589bc8afb0d743b445798d2e2e6a16fc1370bf60b7c31144498c9a19048888e2e85bf04dc61380cd0cea0b7c224832d0a4e15e4ac782ff001a2c741a845798bf64ffa224c2df00ee124c06681370bf6543c22483292be215e400c94571199112616f8137184e0d4406685fb00ee543c430867505f6124c93e85cb0afa1a9c3f785ff0892138c2e78241042e098491345cf8752014c269457d9a3217ec35c88f110c615f22e5c2df026e309c1a880cd0bf601dca8788610cea0bec93e826723cd0b7e06681370d2e350c5cd813700ee033433a82fb064a124c2fd950f0d72218c14182df048215f6024861285bf17ec24988270d710b5e2e789a30bda172c67442b986a2172c42b922704c249f211bc0530365033609b873f026e19d46aa8137019a49ac03b800b1c9219d417d823704a6005c249860726d6144478d8263245d08de16f926b0ca617ec2b58ed105ae50342be8d3b2be208dc30940cd826e19d46aa80cd0c0e19d417d82b91afe1e144bb42b9abe204da066c0770926124400581370572033430680d70bfe309c33e865d105e11222bcc9a10eb911261a88861172219d417d80770892529c20892b30cbe15e232ecc270cea0bec19685fb02f24e8c32e875d04820a9402480530366075c288854b205d19f633a82fb026e0ae419685fb1085033641785fb065a19d417d88430cfa309c066886106a249f41358f10819b19f427a8491092617ec0668241042e4aec941826b1e3503361968019113a31fc3ae80cd1ded210e156882790c625da33ec40d10ba16f215cc13700ee0ae4249873e857304dc03b82b909221cfa2bcc5791a590ae609b867d0572209c4214899869a05f2421c1370bf61de433a860705f614445b548278652226215cc67d026e17ec3bc82b88cfb04dc03b8675001627ac72488df002e0c049b581330cfa05f419894cd0cea144423c88430a9640bc6ce467d826e27ac03b88df0016392400b867d28ae209a4f5c9eb0cea0c0441785110b9e04cc852909293d7350c09b417d864a00b400b8f871d420a040be80d68cfb181c32f867d10361ddc5028ae7143607c44f58360943755845f54a058cbe01dc09b867d101e4cdc33a82fb06a2002c724802d07a649ac12989eb27be28142cf49eb8b96215a413c5fb13d6183441387ef1d5927ae33a82fb1da249ac2fd822728be0ac421d940d0c25237e0058e49005a005c93585fb065257c4a2b82b103c6268446f800502fa33ea44cc529287921be2fd800b1a8e187215cc5cb0571215e42b886e8c7318e42be42b98b9e0ae2224c861089117165918542895f1244149c60f0c4104de257813700ee0a4c00889e916262c2a2ddc34908b707ec075429380ee04dc2578675052616ec2fc9641074e)))) (q (q (ReplayFast.packedGroup 6 0x1b222bc331058101b61cb806c87ff049c5b3948284970934117809b1f61071eae48a728047181c01181030cea344c35790f510c6027617f924680db19fc40c87d3102e1e2c408879904961234af3840308ae071c0368071013a197c33d88190fa620443a482e915c206442ae41458cbe4fd4ae440238026008c577801300460514a3791b6828b2054011c0230a061c92011c725002619fc40887492b92205c3f4806f028a2cb432d824d164e008c1de85a90baa2cba0a2c0130cfe20643e988170f16040c40887492b9215740f485ed101e1d4c037865f278e04745af824d2d160cc41b88b49028a0e4c1ff4aef8a0612dc3944ae78d4e0ad2570c4b7236d27a60f080d68c3f02c4af4861e908727a4b5083b5165217b45a9417190862d840b84aa989de584a552d1c704d209747764a9d84c6488254cc097083607b2549cbdd2cd50f2630483c8951f11dc23a86c69517253c77282591e0529f67cf939c94eb2f6c607842917fd220e1388de1110619f21e4c67120821b0c2dc81e707910506aa981408c2b0d1c30a4a1baaae3192507c64b1c811f962e485632c1e1f920ebd4cd2996075c1604a098cd219ac6664a059696026c6384a0399a213946594a01a2fe43840aa8ed693d7351c27a49e9ad4217d42f783b518f127362968f6e87bf06ec1ef918c92c7364c65f439b87362f524aac96312aa007a163d0232539091616382450d8526f61a986c4937751140ef89b983c21b1202dc05b20863abc0a890c09347054400f4981885e415a442c88513010f7e02883de930717c434d493183ea24c2067d553019d260664285f516b925deaf582850afd24c650781ef15310a1606882850fa1242662a8c21085231123e8c31903be4e521f2c9091399056e0ad87d11ce10f7e0dd94ab017e50121ecc0d529e50e56346839485b70b6c1f283d925fa0f7c97942db9d8a0b6c97c83e125dd0f661f583d9260d0e6e4988cad072e0e6c641493187320e6c632407780ee4ada445c5f3111524260f88a0e91ff2e2450548eb8d221a4c5d548df8a5a336a45dc54111324b5a2cfc59f19c214b46674899acfa377c2968cd48e6344741eb912089db02fc1ac41c18e6213b2057c1c1038602bca169518871742ac1c58f5691270f9c04c47bd93720cf44e7462f8f7a396a1fec25f252d0fe628d8f4a82b738740ad88fe87ef1fec68883f187f218bc1fe83f107ee3cc2212d2c51b2a506421248719ec20f1a437c24d1391063604c8e5b07ba258c00f886f031a40d23c8c5dd0f224262437d04707ba4122411ce5f04b239821fcc62f07f20fcc1f58f5287f33cdc1fc92fc8c5f18bc41183ed07de3d5a411cf4f07ea4c6a40dc527075d1f46b188e8e8f7b031c12d80de81fb03f48e147a1a71e2db2180c3011cdd0dce21883728603598418047359dca0f6477147318e623ba41f992408e630fe41f58ee28e5f492c92183d724b11b768da8f5702aa44aa36dd62115c118be97f92f907f63cca2e7d46106e115c62b893331da6097c8f04571a4423d248e2453b8a76097c7b2453ba0ee054487540fd9c0603f2289c3dd249d13b6775924307de496225ac4b51dd20f7c77244b587ce0fe49244447888e3baa250ceeb24960f8c92c446d8e6a097c223d24307ba492a218c0c101a20802213ce9719fd025e04b8446884b36549ea436f8c9218fc25042b385660dbc1fd83ed1e250dbe78f83ef25850d8e6638cd90a7633ca16fcbc105be44ec78c43018a0a13ac52542fd807a3734aba42df92620f5c78942dd81aa52da159d2d51e320fd495f4279a7823804174424b8a0615749d7932c847308e440142498c5e12d211cc55f0b2507ce2b28601166d05f62fd82b282e317b457941458d4e1a9483c413b99ae0b7a081c1450276040c2768a4882cf197c33d85e7102105160a2813b00261a3c0b385ef0e51059e32f80130cf61f444084145827619d417e81670cbe040c00982030cf620443a48145112605c400981f1234905c6a418a02828b197c33d8811040619d417e868f06de051435186a70e5217b44df910903e24bb4115851282cf004c081813b02ce1a3c33a846b0bda1ca20b3c0130a4e051632f867b10221d2434784e305d2047426996610ae20e9c4c1413b8a0e040e0b380130cbe19e440887490472040cae489e28207059c11c8a0d0026197c33c880f0ea620443a4810313f20ccc36d4103864a004c32f867910221d2433a830102ce08e450681031d2605f42fe82e70456206c3bb8ba904060d8a081c28d10e2004c32f867910361ddc407875310221ef43af8189084e27e419981f32c2204ec12582f506be45a4124827902060b743978731104651b4a2e8a2f028a05c42129324884f004c32f8679101e1d4c4088749084e28f4009865f0cf220443a482e71d2621bc1158a530d22126c36e84310f41109e19688750026149c17382e90db63a4c115811d0662296caac8aef075a36b414186568473109c11c81670026197c33c88190fa620443a48e2d05ce0ba411582331a5205f43038976884f08e4009865f0cf220443a481671c5a2a5a11cc4270472004c32f8679101e1d4c408874902ce11b400986db2b92173a236c011084f004c32f867910221d2433a82e7045611b4180842688db004c32f867910221d2411c94c902ce11b47498caa88db004c32f86791022) (ReplayFast.packedGroup 6 0x8cc2e485810fae1db40f9427b854630d413d8c390bfe305ca81842918650a8e13d860d1da201bc11582a324d6517c62b866f1876004c88442a384f6182461e8665187217fc58b82a317020df419e921c85472c5c61c85ef00de3b4402b8d410d2e01bc768805704f6182461e85f90c1615ac3298915123e3dcc9c5836f0c9e19bc61d801328b509eeb5185a918761c3c61a81ed187a08cc61c85eb2be22c5c11e896f1b221d343a3827b29760df45c0801115422dbc151809b182d2dbe135862125ba16b43818863014509d6117827496d7005477842798eee1d443b3827896cf0c04b20847896c33dcc19046f79386273c37b89c096bf2d7c5b08f4104c23b925b0c26b04be493a5afd29f1e06098c90d4b539e522d4c135826324312d4e77f82611dc12d4616083290a652cf69cd92890ada552420d4b398d461c0c3114b37837a06e4085884c965f030406180f7165921b60f7886c965b4f24336928c96534a2c91c825f1e492c8e1178b3880a3015c02882b487bf149c0cf8f21094a0f7a143c011050d2c7e5dc8a94963b3c5c58dcf1d0a363a62394c7292b6e2d5246fc8df29de3322589cb8d083514be1f8852f08492c3e008955e95532aa41ed83f51d692c2e1178fec95fb0d440064af384562e4a4cec99d27150c4e1898db4951715a49c148dfa9de237a4dad54b2996005c05f936a929f26d44a78af304b22a2c26c8e7895e73b3426c8e76929f253c132825f21a12bbe0ec81db24fd0a760af829d02b24062412d04f104a2bbc6b1815d1ce92bbe4128e511cb92aae55590fd22023e041cf90fa95c3482c956825924b92aae0ab8aaa936b26d426c90d51ec639f2556ce6b1d752aae8cc8fa323260e7c8ca416182c215c2554d1a907d23aca552c86302e529fe9c9963493cb17ec4f24a77954a483c7ac825b24c129ce1e3838b14e6054c0af8e7d04c239e2539c53b1dd60984784438b8716054c0af8e8e94db218c1554a6ba86e133a4f2cd5f05690a1614281812bd50cfe060833e936b2a2c8ed499f976a1e149e8405b80b6056c1e385f704d609840a78e7892b3413475c8151219125561e883cf0186256248ec03d1b9a1b0240fc81f1bcd222e1d3834f0b19221e4aa809907ae221677d913f1df637ac81d487bac9258a49e845d98a621762439c64922823772299c5330d71215e29893e3110d0e261178388908b159433e4843852a499a31bc6372826163238dc429240d065e38d8196905b2ba40938cb2903313941c44817967e049c53c4815846a58e2407cd9327c22aa23ccc5350cc61a34a9a8d25105910be00f842f053241f23c6c68d2a691e2e3718d0a8e8329e409089e4871f0e3c21c472993ca07bc53c41b58a4e07740a481b5094a463454a47258d261a3c4fc46ff87321e343c446fd8766133a37cc5610dfd0d0634683408def21146e9468b809e02aa341c0d101a6185a33ccaab09b519d60bd93948cbb11ac62c46598c7651e2235c02f28f506de33a846a8223550c08881b68c3f0bfc4cf45d98a6a2b222eacd971ba21f5a2d4c0130df203c607881028abb08d404d8fc08a0f17244da40cf8aee033a05cc6951795012e6b29400808f1a549b1800d017253d401b4045a6d61c546af804900325484023869f0c8a012c2688d4d0fee1a5c1448daf1b6e006c21c8dbb1a6211140228d7d031e2ad41388a7e8a071a3c556446f8d2211ba0e9c66303a514063318b6e89f306243454167837a042cac240f182ce004c07886750a0217ec7018da909f20d246a395f08a03008c00980f100221e8cb15872881e303c428080230a051406011962b0cbe475447641678026008c0b38501229a1bf46474501990a10f437e872882cf37240b3446b8a0e11aa0b3c1670baa16a40b385fb2a22203c99b802310e6157432c8a4f0a02327a2eac16701e319d43578d1305fe470c4cf938f01e237fa2d4c6af1a262ccc2bc92db1abe041e083853c89db030427683708abb37c49eb86828a0758ac8a641678026008c0b38503110a3b3a281c023204e059e0b3962b28b5059e0b38b5c89f30cac2ec44f1ab62487c1c744aba5ba474c058449f911a222c43d43ab8bda305a1a7c649093e2a52125c6010aca17920e3d06b210e0994738414599360dd204ec3ab074636b2011c1c70046040c0a285fd0ca602749c88d13123a06bc32e41c7804605140818c15013b01bc04e86ae828b008c08181c70656051211ccd09050d051633a8144838f17e401180110f46197c009867b0e524f1c40896a102e22f243d48843072612ac11c41458a4e181c1a7409dabe21cfc036c47703c5008e03781030046344c37b891d0139008e01185f900de2474129806d2d42004ca2d824b09e205142fc81030046004c70b8ab9038e047c31e87070d861d040738e2a89e3051401184f08497187c6338ac71682092c6584145923a040c0a28d130dee01bc04ec2530cea02720a2c02300da197c00981450cf220443a495c922ca2cf20a2c1451649071e55c89af2d4901b6037891d04a6040c03680130cbe19ec4088749278e049cae481c71a261bdc0b941c790ae29da036c0230cbe01bc48e82530206004c27c867910221d243d49483038e0d6c009867500da344c87a850d0ae101b60a2865f0cf220443a4948314d601b453641c795725a941c989af076a344c0e3406d828a)) (q (ReplayFast.packedGroup 6 0x28c24dec5f91115263e8d1898e87bf0cac00883de931f263c2719083074e0c024c7c4e309a6132c08786490bf243ca4c0c863283a0ab24a7c109299a0dc2495c8ed195109e613c869a800b00140814921999632ec2148c6c922b3ad40a78e84920b286450f8429142523fe5748ad708522ada476d6ad0b1d23965c58c55164222de2b2827a865f0cbc9c0456d8ada164a1a1c343116d22b610c93a090eb08cc1178b5c8f5308cc3d4486d800a3a4241bc54923e920d6a6689bc82ef2e8408a817686e70cac1b9480392422cda3fec24d0dcd10fe21f85008fdb015c1d9850b0f8d1f9ea068d888fc319242c484d08f9b4d0c50147ad90d236223d4c22f13bd1d5e64a84fb14891d163c9921f2b5511760b9892b0897112c22e8f5b04ca484222ec26b04ce3b62225d2b11e1e09a48f24073862a2bda034c073271201a2070c45d08960f5c07043bf877e117a398d659148519765188a6308522952100d5170401043e0998131021e132a247cdfb0cb90386070848f013d1b9e3738731009225fa398d36b27261cc491692310aa2460c07a86e78dce485a398d21701ee1b9e3e68ede88cf363c23346d990da23fa057c0af02951ad60818c0f06662eea314c697295e501a25accdf0d22322467a85ed085220849e694dc86131a4c34d8767172608ac184826f0969182e19486b88b4f0d1439f95f108ee5a422c2c2810561065e0908e2d03de065a124c2eb0fc21d3c2c287af0491155e7c98a9f02422852221c94f0ae10ffe5568f42844f08bc59840df8a6a2dc46e940018a16138c5248a3d01be121c2088491000228bc221855714ca28343058501073a296c19e8ed10bf24a244fc861d0c960c8c38c40df89c629241138a650d1a1cfc4f195c90ea21d24551869a8003142c51e8a490932138c06f85a714ca00045778a0d069203ac1ff89ca81bf28bc20880d3017e03442858a3d10ea0e7452d8ed12d4a4a2452f863d08665a8c341800115de28344b8834903c203ac1268009139604cc06f4557800229943058a4909c6155c24383370a01182e2858a3d1492138c2d34557800229942858a3d1492138c2ab95d10c15155e1c985350cc617fc6e98833106a20dc3d487b70fa6364ca7e936f0aae04741dd89cb03d2106c31186a30d4a17ec675460b94b60e7451740018002110c113c2271b12296a113c2270c12297c2858a3d1492138c51785e58ac217243e542278a1628f452484e32d4617941138a2e8887142c51e88751492138c2498a2f1a8e5a8c2f282278586296a000c66d0a1628f4524849909c6034405f8aef0d6a079c0ef834d2aea412c4fc872514be19ac305841708221864517953914b65a9459e9289044e35ac2af800110b6110c9a5460b8cd60cc424c860b0c520e4c3b88777100623942af928914b51ad605f8a4909c61b1429581e114a61a4435a86230d221264243855518c62de451787cf0886561a35ac5e9077e38344e5462986b60d845d483bf0c45182e3048a5f09c64e9c3d387530f5a1f74305834d131e27e2305c60914be21d46a38623157217a47b38a5a8bcb138caba852b0f521f3cab885548b4f4e9c3d484990d1a322c2f48d7886f70dec22288ad0dce027a2bdc4750af5046e324864b0235166e2cd85a70e62449a2d3c3db07c2446a2cdd121223e0fb488b44b58bf63d72217c42f13010f2e00c83ca894312d4250458198fe08ea2a4c233058912ae28a96410a210b161178b5a80f3006c03c802f0b020b14255801b00f215222c0c69d2a5e517a2a4c2610a7912ae00d807b00f31a5434b80790186507c85b44278cca0bcc3ab87fc87570cdc703437d85b208bc36c436f849a2e74ae442a38ad619bcb118d6b01aa0b4c9c594a48257049427d925b025504f609e890484f717bc2f24275854630d42fc836f162e0eac5c0837d04f630dcb5185ff0c221e141138c39049a1594138827516ea169c1358eda86df0dbc2cd8c3a86df0dbc5e2832907560df41518c35122a109c1a483472d46351c2fe8623044e18a222bc12103de511a213c37d06de2f14194837115de12a21d5c37d06de2f141a2891507560b04af8873f203a03e46a343ab854630d42fc837d06de2f1419183450c4618741b8822d151e1844691437d87560df41518c350bf209ec61b9021049a2c5c550827b182e12ac213854101363f2a1d5c36f178a0df4550827b187a152461b95f10e7e093423b8a171c5a1d1c3a98b6d08ae0bca1bec2a3186a17e413d8c3706fa1cfc810824d16ea0b147c88a7f055e143c213925c86fb30f413d8c37162e30e400885650c0217bc5c08271067a1f9a1b7c2a3186a12dc1b78c3d0d2a30e41be8b170b0230947af8aa103e2166c61d83ab041d166e61c827b186e12dc32d8013075623b22c0c27b186e30e42b284b71866305c24d85ed2b1620821becc390bde0a341518c3504f630dc2b2836f187a0d6c25b810318765a8c2ff837d1702004455081f1041d0df62f7859a86df09ec61b836f27ba09ec2a4837d066e1ad441987ed04f630dc61c85650756178a1bec37d170209ec2a482a3186a160419b92948b0309bc115828f162e17f43a2437d84f615241518c35066a0df45ec86b5045620cc41c875f0eee09e4ac89523154209bc1478b170bfa3d721bec27b186e0dbe3008c38854709ec2bb81ed187a30dc2b08c390bd6) (q (ReplayFast.packedGroup 6 0x124c6828b0f1b861ce45399691149a134c19e8b52812700a49e4863b0cda165c195881302ee19646c2823d00222d640ff8fa70c3206ec20e817308961c8412b83871f7a039c04985c914890e1e5a68601169106ee6af936b16fa005c0dd41ffa79218ec4098d85047a19b45ac81ff005e006c129936b02e507fe1e9879309221882014c59703fe0e1c0ff801b282e165c017802904ea504c4c484db07ed0e1e00d9417005e094c3988275070e204c2358172870f006ca0b8527084a0ebc1c3867b2822385a0ffc1ff0b2e09d439883cf13f2149c1579439141a01f407b8bb5049a1cba0ffc59704ea1cc41e789f90a4e1a8c4fe8d8303fe14ba4fec59704ea1cc41e789f9103610924fcc32b10261f646c28425075e577c1ef473186561a2434f8079140a27e421c87d902ee0da437494eb0e6127ee34483690ae24ecc6e194e3104927e634f87d90df507064c481c086e70db45da837304a927de9d98dc293eb015c68e4735865246ea223c4470e6a0fcc1f3923c93e70cf457a436d976a0db24f8c127024a270a4bbcd5f00922332236d39f079e11b47458f5509ba3cf23c5c78b2715210603c9692904708bc5a2412d8a5a2b62086c02b025a04344bb429d90460a744f881531081208e7b5882304ca097c82a49f1853a4c3a4f7cf0b225927b657794b893ab2aac8cd9103029e42124e9c9d513a509764f6825d2302099c8c5425d84ba09648ce49eda2ee45cc130917e93a726dc0f889d293ab07d40f78a68920b17ec3f2c6110c391f2eafb833725320964213476b824a39ea1a0c4eb06811c965de82e88dc34daca0f908305fd0bc63b589ed0dc20bc2269c4d313e21c3c4fb8725049a1f2c4fa85f92042497c27584e50a06012c4f747cb89a627c438789f70dc227f43468583093a27ca3b5c9f50dc227f43468e4d13d91bfe025867a8dc327e437086ff13ed1b864f886e1295a27d2370c5630d1e134c33687250e1e1b8427189ed09661f2c3e789ef2bce500428146ff89a619b44f989f10ed627d44f686ff1efa140ca0089ee8ed727cc2b289f12d4617fc4a989ec8e4b134c392876b13ea012c28187e50b9a27da3f2c76b13ea27b4a5682f193fa0bc44fc476b8ed61744281476b89a61c943b585c913ed1c964f8872513ea27e44f687e513ee1594b5185ff12a627ca3f2c9ed295a0bc44fe472593de17244fb89f109a61c3c27184990e4a54e44f646e18a5614d482589fc89a716a44fd444f8ac23a4c11985c91c610bc64f985a913f617b42988429286a27dc3878ed109c60e4c17889ef0096140c22789f0821f043c269465b8aee08cc11e92048a07140c50f45e197261a6c1158767161a0ab2281c5030bfe57c42f045038a0607b4511865b13fe1f242f584b70fe220cca60465b8a0607b451185e1065217ec3e4865b0fca2874387873f09c6121c06f82748bc324144ea450384ea140c4ea85e1144617bc25b86e0920b17bc3f1c4b72b99140e32d8503104e19ea281c65b0efe17845118a1d1432140c50945e1a95a28742b284b7142617b441087e3120a178233dd26b0bf20d622c8c56b0b21196e5108013151e288c0f694ad143a196c537867a951f004ca888a6f902245945094a6d8932512a32ecaa90cb929960fa813c90db1d44a4147398e7221b252fd39f14d91bfe2e386fe819b034c0664a098a0a580a089c1132a95197e07c96348627197c50441df83be0c4a16bc6a505ad16be2d78e5887ef0f541fb4a1b8bda361a0dbc1b71435033606a80cc81c300fc0704a178242581250acf0502dd28366e7807c940b01e496f48278bf20a8a3edc74919151f263ed88270cca30fc581853107860e52301d3b30301169e744825927550a8e768806f14de0e04151406d8c3a01b43114383940a57c439f847724d6380c19485fd06b22ae472485a70c060e0c01289b08c0717f49358a0506b22ae4701873f2be211dc1bc45a7abe21cfc23b926b01fa380c2fe928905fe190ca748379004b005c23b8329058200943018f9486b357c439f8477067e545c5b684fd05821f242d38358940b1cfc07e85fd1da20bfc46c8a6e93cb51d44f24a0386d22ed47558eeb02ba055c73095431cf116463378c570b21222e2fc888b00e91616192858492eb194c8824587873217c42e882330b0e3a4a203c70f0bf23b44537840707020a8c9cb47b5824a404c9ad44fd865213f439f4729940a2b4232ed1af23560f7475f45bb8466336211cc235172506d628582390af223ac42e87f110021ed49de85bb036a1c4432e45bb92ea2d2a0dac50b0af2197465f81b5175630a45ff42398a16197411c8cbf11362b5a11cc50b0cba08e439484e30b751ca60f4969d126116ee3488801277a1fc43e78e2d2b6e2b4211cc50b0cba16ec498823915ae2d545ff81211a42528cb2b829a8473142c32e85bb1262138c34887f1100237543e793bd0a5a25d411c45bb8a1619742718729045a595c0b587f1104220043e793cd277a08e42dd879712e91ca628584e311d61fc440087b50f9e08e49de850b0cba16ec38889748b7738b456b42398e522d2a0dac50b197e263432e89bd0af221741958cd917562d542dd8235036a338c11c8271027e08f486949cd9ace1c424bac65d0a1625d4716896f15a226f4663465d8a1616a45018a4b14aa197424e89cc940716a42858a630bda) (ReplayFast.packedGroup 6 0x46244428553006903be02b846b076603bc66942cb8402589c0b093c90c760a7c26686a30cde4e7c84183970012012c31b82cb1a0a552c539902f0a0613ac8ee42cba79219bc9358358853f0f2c40e84c90ffe162ca74420182c24f24535863f0c7a4eb440e4161872e0024841837f02c240bc53586e305960f0c14f8233205e080424e8a4e8787482c8fe8ed507e6140c3878d0c840308041198a4f26a2296a0b0c37f14d60584165cb7d0182030c07b870f165905861e18ba102c21c3c16543c387961b8c0048ba108624e3ca2f870f07a6110a13ec9c7139e27144e4868d04f904b629a812c86ff0f0c9e496270cde2ed412a825308620f2c1bf8370817b1c3c05e43c382e6420ca1c80e50e1e0e1a1cfc7a903de1dea1cbd37d27910bae09986f105d60e5c9288c2a872f01c42798e6c85d71bc42818a2d14760e5c2739596859703ac1e58252856f345479140bd84aa035405e41f38b921bc20afd43722bd042eaa581d7002e0b2a02ac13f204900a643190fe80131c3c15b802903e6042c12683532766552c9cf881d05d600240af852e80130bac0f9810b047a00a440e800900aa270c09388cd146a0ea453542eb856e00a40f9810b045609341a993b32a9608f49cf881d05d6398483b90190e9a05643f48a450786141a1a9c97704790ade0f9810b047a25dc01481f3021620745238acd02424e7c1e3410b82160adc5978b7c856f00a408583cb02af094c0b9410b8d1200a400481f3056e0d4c085836902ae0dac1cf8acb18d60484126801f01362d1452f82b51a9e1a8c39a439f846617241cf8aaf049a17c41c5844b24190e7e2e48233024241aa0abcacd18da330c0908233003e405c82e809b05de2d1c52f9054821700a400481f306a60adc0ab8acd19860484119810a871717249f34157805200240f98353056e2094035815702420934565940b1a2629c20abc10b085a297c126903f20ee055c80c43539386291c5138a450b92344c2ae89da856f53346d38ba12a9604241a989b50056005c016927f04a633ec3178a83159a2b2c569824d04660cf48de41f3a79218f470b81f31a0a552c9cf8055279218f4014804b001217e494482b702660f1c3128a730fee270c04d8a2683e701549e4863b0052012c194852913610026014800904a607cc12a400980520e2c68c80090182030c596438b9abe05ca1b7c233045e2caa100c233145507ce00c8bcc83ab007c11e81d520aa419c83280c720be41841cf886e83ab1dec12689448383095c6c68bb51d21063e12b8d8d176a3b020afc15f0a750576466823c82a719a41b7410ba07a419c0ab901680ab09d426981530cd209340ae8725021601544aa9413038101560a984d30cd209340ae8725021609d402a8447203622c41f5410b8662267c12b8d8d149a3a4419e82f080ab054c014815d05d21d343f487dd09a619a4126872504ea17341c98401148a01544cf8a4d03e6292202ad43904ea497c02a8e6107ce41c202ac3310dc604cc2648055131e04c4526810b067a33ec178415d89a6054c1268029138609d408e8127146a05741c58597040217546e084db1f9206440c791872296075425044db84ae4e7c52f8fbd13b50e2e1e7941322910806014827502a6270c08e8127146a0574269824d0716165c10084da8b2f0fdc13a44db84ea270c08e8127146a05742cb84db1b821756223833f04a9165e4e1811d024e28d4a0784a089b704744498e4489430604396802b002e00b426686fd0d4619ec3ca438b8182095422384a11b8203e4438415da87243d403e89551162133c05f80f50e5a221a0a9c27509a6173403884db049a0e2ca1c807d12aa26d445880c101ea0954397815d02a642fa1c5c11d0a5e094c015954b071514be775815d02a63aac0848e7889b709d403884d30b9a00a426d852f0796094c1268eee8a5f01c42e68e7089b709d4a1c90f500fa406ca3a8955136a22c406080f504aa27541f582590a0a419a1f5d07520ee0fac83744d384ea00a45668a4702d338b4090874f0e1607bc0b440298d121c3c0148a470a5e09d4038873109b60da416d89891162134c0dd842516662f2c2b8c58b047914be26d833100521c3c52393c90a5e19b464b8ccf142a32ea26dc70f0052291c63684db279218f43368387199e14bc64b81250492330c2fc9289074613ec65d8c11090e215a124c2330be20e74124452fa79218ec31f870f005225a45998527137a132c661842d0726378c66544db80521c3c6368a4704ea2834398807109a6149c40985871985134e13a8c6d148e325c09284ff072e39b49d28f32889705640af9016853b0a742b8442d8466208a16dc3f72872255416d43f78ff6504c1f841bb82e603ae5da80ea836308f4682842d1b85024eb33884a80d311ac3e38d0c8053165c1958029279218f433680930d4640841c380691c06075caf885ff037605cc11583f7034a06c40d78d6d14e603ac6248a27148a293419885f10b9217521fbc5970d4601b46d141bb9abe345415a40698b2e00a49e4866d070e024c9be86a32042149c31e81bb136a01a21c3c0c10186124c94640698b2e3454072936b16fa385c00d8c1126be01a457087570b9208cc907406991be1724119865b241a41ac870806923fd06ee04985270d4600a42cb9021279219b4320832b129e1874311817308ee))))) (q (q (q (ReplayFast.packedGroup 6 0x21c7ef8fdb0d623f420cec081010602dc1968089010e3f543b4831502f23fcc254819d224606f47d48527053a06e42a090068373022404186b1201611dc2a89002833b020404180890ed2021c7ea83151fe605e434b832d0a8e401c59991bb053a06747f28fa906ba14c448140b78d2e02040dc80b70ed1071639382511f8d06e634b8081065a02d421c80b70372149ca6c40b78342361205ad1232969029e4808979066a2372040c081053e07142e180850112021c05380b51f220a9cb399152816b021404380b7016a24b40e588e2816b02140448691016a347a05bc085010e24940e588d6816b1f143b387c31ad2582446a40a7810207142e180850112029c473897d1ad2114c3b28f910f86347c4a640a781020a7c0e2926b0cda021404480872ce60b348a94081838a0a7c182866d0d56170c053828d0ca202d405b8081010a02242fd89052ce606b489e915908120d342be9166853f07142e1808501122ccc14e82b7053e24bc4968d610f821fac6ba8934853f0a7c2f685f113290a7e157829e856f170c59985fb0152021404480872b8a454c1528d830b6653dc91f42af8112020c1578947073a11543cd83b8855f021404480831ac21f043cd87eb08aa35d41ce8950853f02144be894d0a62045a14ed455010a02244c8893d12b6347c9e688210bda26b20e2c1a5038909f654a84a3087107160e28d8484533f2c80885a51ffd0806a57873d280907160448083010e1a5c2e182011a6a071469e42018b864c8434b94f5040201cc145958d001908062e18089010e37a4a13847b1bdd07fe33295ac83af234c25688f6838b1cf4314416f82de21e40b7898b010a022422981c512ae075c0f788a3017226cc6b087c50ece35a42bc88f283af05bc4c580890b6e25ca0e2c12509f635720b7c00909c602140ff845302de071442c850b10be140c24e852d0f2e1efc3e287b70ece4fc46b48933109255dc26188551c52161c43541c582de114c00481c50402142c0eb4201811202140e293251ac20024041850f12f202e40cb8890838b02143e2871f0ece285c6b48201128223740e28890840302244e6416f8112021468f87bf0f560024271948707261f0c24d869102de2154ade886b2512217c2af87f483ff257c4328009010a49444a3850b123207fc4718d690ec21d8c3b293bd0f361c741748a17023a225c2938089010624b4246845108a60e4c5e5864509a107fe4329251128e1a5c44d889708a62f2a0ebc0850112347c992894083ab35a4ae58760837712bc38341b194121b943c441ab8d2e2bf20cfcab703e22f6a0b0c2c712b1057eaa282b482af17ec5a840ef947e4112075c93107c9039634a8529065d01a647284b480ab15ac1e440358c1213a200dc6650cd63352004c70f00d2420c004807d1162474a004c0ef02ae420c0348d5f06a6344c004803501d613bc4da838716fa4dac02a801900361724378801105123ef459d967916c5006e00d86a50d4617a403480ef21060e1c004803501d613bc6af83531a2626d45be805501ca429421e81bd002207a40ff8419090e36f200dc06901de055c841838726d60064129801b001203ac2778c11081a057c2e4854111be575a0afc06926d60064129800901d613bc0778353210615042cf8ae081df01a42fc908301dd055e00480eb09de01a44da813f225503be6c18b75070e3452075c0691abe01ac0759083070e34540778d13093e1ea40878157049a0e2a0abca6102122782087ca5d13be042634695cc81df039415b40eb80d222c416d8502817b4c2c92582631e7901a601a80690bf24f246c1863d11da4a2405e96990cf608ea05ec069279218f494483930bf2360c1159083006a00241d18ab9182202f407582e70e9e1d243d793a719162902075c689001200d403490830bf2360c9e4863d25120e8c55c8c11017a03ac31d902114e6122c09981b1270206ac16086dd121e09841358a02817b02f4075d54b03ae341205ed2890a8a17e481085f916be187426a84d913de1a0c9b04069806a02f41d7806901d600bc0ab40eb806a02f41d78069076e00640ab40bd806a03ac07780bd055e0cfc4c482550212043c9d98dc302be27ec29d8b291d160bbc775415f806a0024a8b82af0a061bbc236410f801203ac07780bd13120cfc12a8442821300d4a6c846b084a0a7428140bd806a01a420e80bd02e503beaa594cb005a3434a8b40eb806a002421080eb1b4e2e84aa581090216075c1f8802b002e00b417580b30aae094c1e781d481d7108401a800907e21cfc11e82af0a061f24119813f21b900d601a815f01de00d4293832b0d124f24b1386410c7a19bc32c819f0d9e043c6af943901ca546c1d080bb1b9e382c0758f770dc20c54114410f821e002401a80ef279218f43378e172c4e067c08e8527065619642f4908302ee05842a281730376218c0e08bb503f620c4155936115fe0ffc7f6822f10ea0cf457c4161806a149c9e4866f083e15e40ff410f81de4f2431e866f1c2e343c0ab40ef806a149c19580ef286e132c2c58659279103be01a823d279218ec599403582c200d46af94750092012c669881d021e589c266403582c2080402b839700124f2484196270c7619bc9cf829f099a0b2c9d9823d08d60eccaa5828d07aa29cc817827d01de23649cd82a90186034c9c789af0302) (ReplayFast.packedGroup 6 0x1563369401037a1a3c9e484e303961a3c33694012792138c5f68bd317c204ec5fc87790586158c02a8bfa8397083c40081f50f56290c5278a29058628da02ad58b0f4d00960128055096e31145e38c43143207d410785ed183107162f78882837b2ff4651812b14a5015602a85f9204206e610884b505f61ff2058d26b0bf2268430e4025837200940de88c30bf2047c55c870701621a54409845b13d502c655c85f9023e1c1c05881c51a0e072c0258b5515ae31ecb1b80890fbe026c0da81ef1f59072e0e281bd00aa1a5429493810396157c2b781d5279221ec099843b082e068c1e341d5896a2b5c65f8bab194a570433381272c2e1e9c4b141cb8bf2194c34a892b1c2d071631e866d1c2e590456b8cbf0456206465241bd8bf2047c3299073002214a4187863d2c8106e63298c45295a19b4b518c410bfe19ec6218b19116e2e0c1a28323002208b42d79646835b17e408f8ab9004a1c1c353852906e2590431e8d06804b17e408f8ab912ea380caf8873f24d63e140128e48834713e40d08ac924a227120d0ca37157a226c649418f98d228a49288c5c8047068467381a50046311c0d1804b19b61c3c670818f16ae25bc3a687dd2829063e0d08ce70046311c0d1804b19b631f42f881a50e1e33842b093c90c7600246008b3315b207c47218bad031e08cc2e4824d1bb254120d2c1a119ce008c623850b0347330452b9251194d06866608917102231f48b28ce48047068467385d30046336c119862718f9008e0d08ce70ba6068c33f88110e9235cc0d0802319cd06860d085f907aa068415181a48343336c0d081a4835709342e68861046609b20d2c1a519b608cc0d28cdb19c20b9c3a687dd0f1231f20d2ca5700e20f542fc8b7519c217341ea8cc10c6e43b20d1ca5709e633020d0cce50bd6586c0d08ca7198255e452b41a18e1e142c623819d8ba254320cdc291053247320cac8bf11920a548ec416f82de097c135925e82df2a7495740ef8da601f407a80f725aa43d47f892cd203650e484b92c31dea0382075c23319dd02de3fe84b4816b11d44f440a78bf202e444540899462295453186910bda10a440587c3264a292a042c3030266080c07580ee8107226493184b481030da410140318b5200c40408897112214b424e888926a2227a040c0830102065c432408182de02140418081120214b424e87bb03de213a040c0a7010202140448d2b03e21c5c38e93cd0eea1e7429140a7a8aa00c40428089014e229c44b8d610f86202c44f80310bda2222053c16f010a022404180a7132224440f88195093a25e2053d455010a02240538d2b0e2e1c7c9e68d610d3626142f6892c814f05bc0428089120635843e1880b120e05bc2f688fc810f13946454031806202060428089010e269c49c85ed12d6262a018c16f0102004401880b501020214044808303560d44053819d11ee0cdc8b38ff30346069404480872702239cb1588ef0ac635ba053c08511a62444402876710721adc4804031810a00c429580a7016e234c402951f1bf902de04080310a56029c05b80b503ae021404381fe816f021404381ff1155029e04080b51222234447b80a70ee21d7c6b440a785b2040443f4031810e02dc053803101063f6c0cd918f033a234c0fa8848833b020405a80a7010e06740429530833b021404388af115607fc46840a7816a020405381a1033a14d445e419d810202d405381a1033a14d446e419d810202d405381a10a6a0214043830d0ece1a340ce896c8343021404388d111ee1a4c1868767135a06762f7869a814f02d404080a70a6a23440ea88f6816f0804018c08100620a1c14480d5118100c6042808722ae021404388a9010200c48aa85c30ca215448998453035902d632886950cda02d4b3884f0816b020433680850112021c05a824522a502d604080b50d2a19440d181a508a61aa205ac66d0112020c04382451fa902060448083010e020405a80b703723f543b4819d24fe53440de9584833b071404081b90ed2020c04480871faa02d40ce8ff32c9e30220cec0890372020c04081a1201602d405b819d200d06860408083011206e405a876905aa3fcc0ee8f83016e401c05384dd09ae3fec80281cb0ed2020c0448d3d065a37348dd840f034240bc4d18e528397020c04485b51f8e40241308fe4838b02d404081b90ed2022404180871faa035406988e0837b00ac14541b9816a06e406a80d32ce211f41aa81bd038906e605b80b5010219440418087037234d445481c5039619b493f81df0c55072e4548083010e0b547e88087010622a40ee8f7f1fb64e6c73984dd014d071605b80b52aea0d440418081010e3f7c05b95751fb602d40ce8fd0837302dc05a8dbf2aea06e46a981bd840202dcaba80b5010202140418f991f3606747c741b9816a52ba0cec6b1014e14b44c840b7816a02040428083010e02dc0f081e70ed23e346df93d10a8102de05a80810da24df43288089010634f43b494051b6a232c015864f0a86020c04480871faa0354241847f0a12071449940b5833a59cc0ce80b70102020c0438437037202d47ed94b50102020c043847122463f5c2a88fa0816b0c5405a81b2837302040ce84372736020c05b801f0d2e1944b0694b504fa11f4891829d036606e418b838f0cde24cc12b8229205e0494a4841b98106)) (q (ReplayFast.packedGroup 6 0x387c63640558256330c0b7800900aa142c33d81c480ab05bc02a8ccf0d1a31b40df9265168d04ae0eb816f001204ac64b850b03f104ae5238125025507e62e8827483cb250c52341d7999607140eb950d1985075e0b786ff037d07160b78055199e332c346891b168d06fe64b816f00aa333c00484e31976248424d9469090e1cfa0b7c5a9096901560b7827500aa330c2c38c6c80ab01540b7c0090a16325c523812509c6391c65d412b849231b208fcc97023e05bc667866d0256291a0b7c1272b41047eab084b481cb0394074c69119750396403879b197609d4636848d0732286c66540dd864a1a5c29491ba817b02f410880dc817b2fac07480e517ca2f9c5f58e090cc202f41ca40e98a6a2f7a072c77f01bb040c5f440bd8bda2f3a04fc66b027e1d4c3d98e212752138202cc2e90d661d1c295875316121b1202ace3f002619ec17c404f8aca3d1c0e2849b175500ce10882fa802700cc12780130cda4f2415084111b11004e144804f0bf2047c01994ad05520a7414a824f00aa004c25a8479017a16840b78eea80ab11e4074404f849e013c14e8295295a17e431b827524ee143405e8055096e004c25a8b210b4216642ce822f00b10156019829d052a093c02a404fa95a093c1ea82a124ee143417f804f25b101566cc8c0a809f004c2e684b4806752b42fc85952822163431e805f053a093c0eb85f90b2a383c2c68d051aa2013c32986490c7a0a2c13b88ad0436093c019805501ca027c362874303c20c8204fc5f90b1a18f4127803304ee194c2ca86490516383c6828d51009e015407282310abe08ac14e8295295a0d346c48869054d0156008805500c6149202ac6c51a0e1712019c5f90b2a383c2c68d051aa2013c32986490c7a0a2c456821b1d2a00cc14f80551dce06cc74189b880ab00cc2fc85951c1e163431e94ad1a0a354402786530c920a2c13b855f04560a7414a82a71b1100ce13885f9043616544568e9506b61aac02a858d0c7a09dc1c88e0f1a0a354402780330ca61924145855f282208ac14e8295295a2c4c249886912e21c1c05a81bf03b6079436181b30bfe21c404f8a83155e29c470d8ace813f1a4431285f700b603740fc87232942027c4a982a315c50a9e5b682750c3a21c42ff84b7154e0a8e12680598cce0b9c3a687470fd21d4c02c429d8bf21f9c2c6863d0d2a194c2ca858d0c9224a214ac5f91b1e52b46014289849e1442136c3a50ad9093e12786071c1e09b412786072c82192414e80690d2a194c4de82031a0a0a2c49483030206552c112424f8bf2188c91d80f70c3a18242ff826d0d2a194c1278e170c921172127c5f90c4648ec07b826d04ee2db414e86950ca6177c12783ad0b122e1c1d882950511093e2fc85df1a0a01a4136862314fe48ec05f80bb0b1a19242b7834f1aa257540c086a72bd6093a13bc60f04ed0a76034821084db01a4081863d0bf2163c0d6c6710cda046e17d939f016d01a60d683a7023618f4034822d8bf209b2034c5f9023618f42c7867104e210cc05c81ad0c8222b474a83a70cda0eb4059823b1a0a16a4116861b0bfe01a425583f6845b02e40c2951702920f2c05c851505fe0c04373854b1bca21ba08dc2a3068a194c2fc81ad075a0a7411694ad04e20a8c1a482a7055e02e44dd82891c2e354441a811a855f188c07b869509922dfc12a8289248d0a9e06b8d47019a186a151c1ad074e17e43629393247508b6046822d11850a7e30e86230c222e1214ec3a72c4e12fc1c284bb287a1f9c14a83671a0d0a5608a830105fe4b6400982248517014c1444287a48a144c77741ad850e183c1c885f904e251c414580b9052a26ec76886950ca6230c0d686bf0e0e1d1406c8ab91b124b745c280f70b2a163431986490ade1ffc682828929c600cc151818d053e0a74260924524ae453c1bd8fcc8547016c281429f9da2063402d85cd13910a7602d886e835b0a5436285f90172362453f81ad0b2a16343f0856f0ffd0a562fc863d0b190a2e74a8641061d0a1e2fc827128e20a1c1a286ea85131a54b0e4287a51218f436086c3067609c42fc93930af6188a138c0d101aa0d1c308855884db51d4a1c8592806300c4a19425180625222122c0310dad08a66468b3104e22e52112cb070111083e961889d2599072e2f88c70837708440e586ab004a15dc004823d046606ec2e8820f15de0d241b8883b0d4a1c0c8108df723c506ee35581bb0eb5083e35581bb095108065778349058107fe0f781f1140d072e0e5821083cf08942b4828a83af0f54287842483971aac01283d503761cfc93f865f058106ee0118349004a08cc99781bb20961824377862083771fe42b381bb073231da0ddcd8b0ace337209dc0710ba2100c4308786804b008c2d4802503da01542f485fb03ce19b4a00813b1972293c9288c9e827719b4a008cbd04661a3c33694012792138c0e581d703761d6c09d41d78d1e4e4c825813a83971a3c0e58bed17c2075c5e941e799b2595c2fd95fd16a9077641f904a83af261c4894055804616a401281ed00aa33643bc84b50c3a17fc67185eb1f161f5c3b68506837b40744a5417582ea2ffa02ac11f0cda500402a830f0f461de465e813b827606f464f879f194106f624c925114a2160c527413b99721e7c65d40558cda50040de80550bd62fe4527812b193d) (q (ReplayFast.packedGroup 6 0x1aac3ad8025096a26ac63d417585b205d2078c0f10456048c5c98ce30bda31ea091c09d020503c607881a1033a2e4c0918cd8834303c42dd819d95ae0c1403784b5033a008c671856503aa01b4127419d83e204f465f4197896631a2091c5f118f5013e0278ce2813b16a4091809d031f33646718e93277a1a3c2f5880082cb25ec25a41238b52036c04e838316aa17e443e81230a5241cc47595cc82470e0c5aa887d049e0834ae6409d813a048c00481a5037605940b4c001149d059600481a50376226c0008ad4813b02740e28ac902d2290a091c68d02460594090818e826f04dc885418f80022b547268ab082cb02740e28001149e06745294123813a071409185350012138c174874f0fa6579c5144123813a071400484e3027e0ba43a7870b00e2059204ec00907aa142c012813303461aac2a081a1013a048c00484e30d1a14d46ab8d5b0bd214a4a7441238012142c0d083d5004a1a342718ac91486065c71c84f7089a063a04ec0090a160f5401284e3013a048c0d195810341048e5648c9314861df4a76409d8d561a34a48809d205e048c5a18b15043b000465c40db843a036c328865508f1087632882fe8247048c40741f98be620520f6c56308523dea0f2c1bf0d35075e137833102ad07160e280010f9212dc5818926838b16a40e241cb8ed602220e2c1cb038a1f241198c55121214620e5c1c50f922c842f987e2838b12dc0368b212b9a17d4610417b8b5205ea0dcc5610aca33ba0d6ccd1105a56020bdc17b0cda059a0bdc66d02f632b43368c830cda331c24c8cd90a5a33640cad35119dd05ee3368671096a05c40bd8499089e17c4632417b8cda19c425a81cb089d05c62c18699089d059e0368012829b248c01ec03d0cda2bbc39b40f5847a05ca01ec00102ce053407a803d0cbe07b489a80970cda002432886951a1e0ebc44784bb0d9903be077899f226a05ca07ac00902ce053433686510d2a267c4618e3f06d24f444cc874501ea259c23587ed0836184437940f595de05cc07a8d4682cf49fc1b48e3e829b1d6c1b48e3c825b22fc0ca8edd1fc1046e11e883682030cac0b3890a81df053423591452b662a6206ec3450592252c0de82ce816f1a5427840b18a1e002204ec12d0bb22b4a000c00101070024af040018106004c2fc86230c3a11dc32987030436027455c84110b2a3b442c68e0f282234146a281e30c92190c31e821d2d221a0c62c81490d0a300c17c873900020cac1b5887101622d4a000c0830bf2086c311861d08ee004c04e84111da2078c55c85950b1a0874601863d2d22341434282f90e72192470786532822190c62c855f04561c0c24385ff06e207a428584e316a60f1c00080b7024a274419e89e6816f2bfcb508dbc8003142c27180b705ce09ec3a38cbd00021ecc29f8711193102de57f81711b7902c602d87bc813b101c04180131fcd020e041863d07063202041c0830bfa0e0c311861d08ee209c108833f0c2d020e2fe862310ee0e0caf1406d8706001417d8103010601b41a8882911324ae2036c3830106412c036838305f6040c935806f04a602da041c541295a0014058809d0bfa020c156409d800a17f419680b1013a165421d8dc1055502762fe85410c3a1cac3ad808387060844036c1030235001600281870a8100161c185fd035a163c43b8005010601b462b866f05f61b9c04e861304c20534a069280813b03bc309406d835a001404185fd030e0c941c186370206027406e891f020201b4662831882030bec28692770b8212d206ec3250bfa23b40368656813b0e0c002818707b25a4471383d9092a5742041d26b04a617f44768877064a49aca3088630632195c1c08638800b17f40d688ed10ee163c19283a3000a50744318656800b00140d69641020100160d68877010600145fb866f0e1e038c2df40058bfa0c9443b83a311da0e0c0c38afb1ee639240bd9395050249ac04e8bf701ba02fc00282fb16ce12ac45d40dd87060d5a041c1ad10ee0e8c2fe88ed030e0c941c1808315f639247b9817b00da4e52041c1ad10ee0e8cb2085fd11da061c192926b070606e41ec8e2707a626bc2c28357018a3dcc06e8082837321dc1d196410bfa23b419286970ca6599c7508e491ee6037408c86730c9d06b60c385fd0c9615ac0d6806d1d8106b60c3838307b206b2041c719239e02fc002899b010506b62b58187064a192c38c85fd0c39061e192926b0706040c0c3864b0ad6266c0dc41878706040c0e2834d0bfa23b443b858f0ca61f94192869724d606b40eb818708121eb407982b10882193c439853883af17f431141c58bfa163c3f28383038a06b436241c5864a599c2fe88ed10ee4e4c0e28ea1074648ea0e2c0b50c4504ae15f8eb0823f13ac28041018ca614a4b0040e98d72268400c945702bd039617f881e80ab2174127404b80aa012c08184b48097332c63685ed0d1e039466180e9192e012c13a805502022fc2074cc6d01d2332c2f68687148d0406a4e8a4681cb04ac6678695020203945668b331976079464b40e598da17c40958ccf0b5212d4336805517e2047ca0080e4837f0cdc3bb87510dbe35da095c05517e20cdc3468c6d130617c49ac86df0b4d04065a3805517e20b64523812b0ee20402095c12b10c2330a095ca4700aa2fc45a382d90026333c080868d0eee) (ReplayFast.packedGroup 6 0xc2c0b6801c842b16a40b28c0f068a1d6c22784b4838716a40a041658b5206cc57481c31966520c3a7871d03e205945b28215191905962d48164838716a40e1816599a219ac2d48cd103662ba400e9657093a01b409181412aca39a40b241c38b522d9412785a90246595cafe41b38b52070c60781b30d6a09140368238848b16a40d98bbb11d6048cafe8b6502820c2211cc77316c9070e2d481c3047203bc65941c38b52070c65982398b5202249288cd0838716a4b1b8b6503662eec4d480550472048a0d9c5a9191a00740089657030e15e4091814119660e7424d87cd1af100864318253176a0082088c49b0039041e682856f0fc21a9c1424101963e04ea077c00f1665036617f86e681430e942fc86da812f0f6c1f48ee304c23c02030d6212aea237a01fc1011e1a3bbc15d8b5f038a025c79b84752c6a2db4079800101b217dc312803f00c205cc11e846b051a55247a58463088a20ac05080ef0386369c747410196be07140b983e907ba00044fa83fd050d03be8a7915b04be3a9a063c3d50cda24742718001133e084441a80ef015e49fcb2394d10d820d241b283691186035c080873f0c4608f4351825d02e61f646af915120360e7ca2280c7052a13442cd801d136e29c424b852d029e1aca080c6190b5a03cc28f823c81df0844057899f000203bc2d6823d0402150a077c0010c421afc077883a815f19b43ea8999019a0a4a039c2b100e606ca007c00f0d3a0cac15a8d5f001e1a7419582ad2a66041a007c00f0d3e1a5c195896706e2357c080400f89120d6c00780ad001a108c3898061051a14f415e9467296a10dc22c86cb0489003e34f869d0d2e0a34195835b06d20404a0e8111015e0a9429e800f2986508ca59872b0e02566c12284650dd10656144884c824733bc00e8123198e0d8c15741238112048c1508bb30282004400e8691031202240ca868719590a861508089003a250c42e8cac85370a6cb0a42b3868a3bca157c49d26a2320a0cacadf10ba320c663849d06c60652154c02b0ced0a8657282c517250a6696092bd0a36457214ac2a9052a0fb41eb9001240a0a6494f4295852a0a841f08ff9053247fa154c2a9055e0f6c94991fb05323fda157d2ab24120a6480642a99ffa4a6c14c9200854f120412542a3878e09ac133941d1cbd0a868fc82991fe90a7e000823c853b3a7428d8f2e852b4a5c1f0928e85171a8c573410397e6040c5f78bd10d1e3932081c00101b7040c5fa405580aa222a05bc0db016d079e06d81e68513036c582427b81b630b213bc0db0c0909d606d8a8a8497036c4ce422381b6123a10ec0db0891083e06d82d683ff036c5bf41f781b6231a01cc0db0071075606d878e8377036c44041ab81b63c1a0d2c0db03ed032e06d80ca8347036c6a441a181b63a7a0cec0db0445065e06d9110831f036c680417581b64e0a0b4c0db0d5104ee06d864e826f19ac4cb4123998e226c56f411f89de1e32053c233164502760e282b3041e0166239878a809f363c431945f047603043054025aa460a3cac8402381b6575468b401d809e0004011801d17f200740118a07004a0714038804f05f206ac71e8bfa8047029c01180db009e06ec04e832b004a0024287852702ee0714000883d043a1f640388b4f047a04fc1178e768047048c09b8059009e00240118025038a123408f83310a1e02745028bcb0bd20d0209bc21d009d048e02c8025038a1234053804f0012138c1cc813a814f0164027800909c600940e280a7149e06ec119902f126e1f3caf3410585be071202cc059009e0024012850e80b302742bc804f171e28a46348a67004606ec0008c74804b029c02781050012142c02c83d5004a048c5218c93024a092463441238a6a1aac2a0804f0012138c091967909321a34a9c8a288247036c0278009013a0cac51b8a67027e18c45cb813706621a5c340810b0466437c11e8a8b0bf60b04af8873f0eba116c167410587aa00943558541003a013c04e8bed0a6a281c2778a67027e46145b980bd064e149c2858177225101661ea8025003a013c5fc8cb90012142c5279679193d00c634681e4803b029c02c868d0062041401881f500b214d400e410599720cdc9f481970ee1016605380590062013c01181bb013a32e46148579174d01660278023037600c43368025193e049427f8cb92a3a0162018c04f020a00c41be89dc80630a3451480db13ba048c04e8a53006217b4293960105e20cd41844123820a013a018c04f0062041601181bb02d103fe19a85e080630cdc0918a3702ea1d543b888331ae24eac1af83611b0257e415d85370a9e00c408280ff1c2505d634687f1145217b45294123866e013c1d593e9024a1dc43a480011d26327a053c001009f16a40c7806d013a004443e8bab009e12d4579806e809f2d545d5887d009e008c1258ce2809f02744c6812317fe029c6528b5502f6013a091cbab16aa0ccc3b940f181b6580204ec12301e2000404e86ab037619b40128ad5149e14147338e2c813b048c011809d138a0cdc3188ac8813b02740ff802302461d2c817801c82470274503809d01e200045fc81bb00461a345fe85eb152204841198fec81e30274078812317fd03c60ce812315ae03c45d5809d2cae338c0028b550bde05d20cec1232cae33646718ad7013a17acab283312bea)))) (q (q (ReplayFast.packedGroup 6 0x634144955481171314261818c809b05344a540278422009a021cab515ba2b8c54b81b11395009e00a8869038a00cc0b780690026048c2e3835f2a150056046808f011602ec00582b3004e004400a8205008601a415082ef06061a3c2f793d903e224fc7d740438cda4f2420b8b6a804f061c192817c802b005401381730456090c000806905421a3c428403d85ca15d409d4035806a19b434282f9006a19b40198009007a50040e280c70d0900f601a80b1006a010c1008349000208f4004803d0066267c2d6883a808700d43368e3f015e02dc0048f390d2a09c40f3803d1186007400080330a8612a443480d70d820d9439f8623047a1a8c0268d5f22a2065420788031376029407380431d021fdc47485dd164d029611e80a503e64292052c42f0f22168a026c0fb009a23e40598af10835013635180a5009a4eec13f820e812f025c5af4035806605bc01a824502ce1ff417d801b05ae57243a687470fba1d4ca0a8aeb02460cc412780eb02f638cc45b4167806602463c28255176a33dc363403582ce048c11981230be200cc0b789651d26048a019c6090eb600cc89c81dd0c2a00d41a2867120961a5431084750ede092c14b81aa80671824b5195f10c1218840198027002a090c00580c901760244045808f011a182434a849509ea1fbc07388b305421c3c4f683bf0822274c26f40e5a39a3edc14891da80671d6c0ee8609047a00cc07284e905a225fa072c033038a38f41af8123047a17448fa40db88520072054c331003617ec1928169015201a43478005024617ac06d834d10ba067c156869710ba048c2f5822b01ca193432082e31bc60e4c1cc81c5036a088c26740e5864a06da06dc331003600140e181ad068e0a54a8a80da81530c942fd8169055a05a40728331003608ac054834d02f601a400281c30d1e07941928697003607a40a4827504820bec02980490449075e24681c4815302a40ef81d68153006c198822b00d2001410681c303ca05a4072831f03c602a411b41e985c619d20f2c123033e36ac0d741e3800a0b8412041d7803a00140e1820d02d20c949ca816b068e082429041b78c064e520d7c0bd2aca05920cfc19f1a060b2a0b4c069000a048c2b185eb04de006c0b480690d1e0cc46b7801d06ae10a40cf8d0282d30014141832501ca17ec039801b0bf62604074c2fb12fd01ce152824100a601ca072c5fb0c460764a5c801b81ba006c0e283290112145c93b89e501ca0cec09980711cd9039619485fb01ba006c93b851713ca1bec0b48089038a0e0c40d835500e23cca06ec5fb0c46037407c969c81bb006c30f80dd01d203940d240e985ba507c24a40dd803617ec1a284fd247636c40798d128037006c034406380c6116a00dd5f1003617ec31183291c0617ec248849306f20b0409a853301d20a0406e81e2826b0ca4007816908b606bc1678da280370e0c09185631c0617ec613873f2be2428424384910bfe183406b81d701de116c198801d068e006c1a98135036e2a3414941d78bf64284af8860d1c061cfc24880d70bfe121c61383830246158c2f583292aba03a413783430bc607a43f980890fa60d1c2ad81d709de05b20ebc3830246158c00e8383060a1a3c1a381d72c5e0c520ebc18907060c1400d81d7050a127423741d7ac0e075c6b741ad86b601a403681230bd6158c034868f0fe220cc1a381ad050a360406d41ad803a01a40a0c68f2c5d04f6077806900da048c2f58579027a0a5416f81d3020504f6077831700620c24143406983ca03ac0a082c300d206b415d82c503e20adc09e800504b90aee0f282bf057601520f2c1c303c90afe15f801c83cb01a40a082c3035a08340f242bf857e01a40d6814105860cdc3329606857f070c1858069035a0c3415f81410586001412e8335059a0adc3e6843e853707c414d41238b52048a0dcc5a90371046e2d4811a810b16a404242298b5208a2112c5a9044902262d48088803716a400d419f8b52067a1b3c5a90e5106d62d481b486c716a440b43618b5223fa1afc5a90a91089e2d4822686b316a43a043578b5229d21aac5a907350d4e2d495c0819f16a406743478b5222620e7c5a9039d0d062d48ae4867716a451f432f8b520e3218bc5a910510c562d48d26861f16a4b28430d8b525202104c5a9041108362d4820c861716a4b1b43058b52554a181c5a911490bbe2d4890c85d716a45d142df8b522dea16dc5a918c90b5e2d48b3085ab16a463842cd8b523232165c5a917b50b262d48ab6858f16a453c42c58b522ba2161c5a9181d0afe2d48cb2857716a44d442b78b52334215ac5a9167d0ac62d48b10855f16a45b442a18b52233a14ac5a918250a4e2d48c90850f16a45df42858b52335212fc5a9196d09762d48bba848b16a45ca42398b522e6210ac5a91511072e2d48aec836716a45a541ad8b5233e20b6c5a915a105962d48ac4828316a4075838302460594574800f166632cc6468141073a072a0b2c5a9003a05940b68bba82cb16a40448c8d01d605942bc80051966048c092824882cb03ac0b285a915d201a4106869b0ea238b404441658b520e0c0a040eb8b5222e2034c5a901d6059460781ad070601a20d6c5a9036606b4659416d8b52115c04440eb8b5203ac09181b315d2070c10a8bbb05ce1d343a387dd29763e2c25a875b0662) (q (ReplayFast.packedGroup 6 0x4c00281cf0bf6059c0908127066a0cbc2f04167861600540e141198232129a0a0c1270535036606c8b9280ef066403b801c821b0a6406b8b1c818b043406280e91e3104360868f1e81ef03dc8454005803a001409180690ac617ac0a081ad02050486090825e82bf4acc07392b482b31a4400e4155a2e24c7428d9310829b00ac17093a304321f440c040db9e8a146c7a840a380d2028c06d95c68293004c8e9413d842a049c11c412da6a201a208bc4290451033e8bd8ecb02aa4362018c031002102a658082d48063004c00e8117025a0014091832700d2033c00d80a9027a10a401882ca827b158caf2411782d604b40028123029214c4067813d022e0b6a0a4c12d00d2001409185f10d1a4d342148d60825b00740348293027a097c24d80f926a101de03b92ce80ff01fc84b40f79cca039c846407f825a422ca09908d018a03a4732909101ee01fa096c0b5016642444c4908c8243049c0e540fba14a02dc03d40d9845e0ad2051c121059102867ac83f91d4d026e04d91ad2366031475c409b813603940748ebe81373ad406391ae8133031c074891480ef4b4c28d916080cb1ab407486f480af19bc90a94a50ad618e4233869d2c4e04ea020c0410002010404c80650cde236402b80d508ee525c2de8643032d015e03b80570132149c032800b01360bb45dc88f50551026e020809900ca19bca0685b90b7e0b4c04d945e80e7028c0628072813700bc0ce821f042e56c46e24099ac4e010203bc04100ca19bca0080770117004c2a0407791b2503403b801d011610d401b408b8082015c032866f076618e40c740778082015c032866f001638d403b8009097618e444781a080ef007403b9517111e060203bd5170082019433780130a82503421a803700ae09ec02080650cde004c2a093c9281a10d401b88d90406131c27196271b82015c243800b2996283c09d85bf05c6091c03b40578082019433783a927920cfc02b801928be16b203bc181010601dc4e589c31bea26fa03bc077155e040c569814d1595020e72d80c5013101de09b87590f721c42020c08301420ea4a068013008237040458077068208f4543868d1a5e0a4c0e5809b055d01de06e8076811708cc091407780260bec03b8241248e218c155812d038608341ac93d880ef0bec101808a8083019404180a108220ea4202849309225034009800b0cf200ac31c804105f60224aa5854b08c2081c3648ef70352076418d831700ed0106208940d003608f41af843507be2e8404482ff008247b407d801c8143020c05b812281070194a9d833f00de50340418d6b10cd020e032953b00ea3704a8b806f075a5034009801b0476341410b80d904c2098c050936102923c2c312922306cd0196041816f0176020c0b783a700c905362f880308107020c08dc0bb016e012c000801319da2964533889b175e15e456d40838822020a086c0e525a903ee0cc953f26e603ec58d815925ae146c8b140fba166146c88540f98a6214b414240f587aa0f02078c3d5078903ae1eb81c481d30f840e240e787ba0712072c3e30389035e1f781c4818f0fec0e240c587d20712038c071038902ee2e681c4816f17440e240b587da0712059c3db038902be1fa81c4814b0ef40e240438002010a04bc1fb068502560098b588127060c049405580020152047c01325190236323821c80eb004c03a408b80560f2caa5822480e703940398fd3051e3f8a039c19b1085017e16381f1056101363f78960806b00d43818008806b22c420b95e08067048c2b0835f2a09004e0098034804f19740e24015800201b2009c013002a1cfa009c01302f619b41278341004e06d428a402780be0054009817b0c7e1a8c26686210d4a004c0bd866d0c82004435e83190636043439d80270301004e0198013009a0be4342811b02de01962e4812280bf00543114043805e006404a8d0e804708f49234015802a00cc011823104a9008e00a803304ae190401186a51291008e00a8033204100560198015069a008c19280050086301c2bc8179182a190418e86c304de17fc1088069003a1a440b7812303720c4c1a9946529cd010e01180150086545c19285fb069a001405f80330c3a1ae42ff826f00ca49fc02f40658bfe00cc35d940100bf05bc03481b9038619f2021c0230a5203c2011c015004619b434281bd05f1008e0098033002a01941a6804300e61a9c008808b0d760c4c05f80c501a202d40ed852b003a05bc03485650d2a048c1af81731a661a2c11f832100be2d84326805300460d4ca85846f12ba0d82045c6c502f6093c07a407381a201cc699817280cb0d3405f80d1018a1b1c3f780b51bad010e00a834d008619b49e4806524fd01ce1a680d11bae0784a204043802a0d3406880430d4e375c0f080272881010ea8b8417082600440de834d017e0344062802700861b1405a83210c9a132c04240438c7e132c0bd4027837a034469980e8802b005406a86110696156200ac033002a21a40e2804d004e17ec0c380f12476187407985ff0f060a2c137822b008612a40b780690246171c53e404381e217ec91d80f3051608ac3c1826f064a057c30e85ff01ee03e40c381c500661a5435e80a91b4a0c449e482fd0116023c039804315660232047c88f03a90236046884515b5023604b8a7c811707140c4808b075e) (ReplayFast.packedGroup 6 0x1403180290a3a002428585270656001c3ec86810072023404a80c701d2022479640a3833a173a04acf3104d64a4a046c0050012142c01c85270656001c3ec80630052147434080af016602d479d80898af21c3403382a704ee092c00183cf01aa007403a808d19fa0402033c07b0c6a02d437a40638af2001400980290012142c19f8a7a8053004c002800706d2024c0fe80090a16149c19587d90d0200e400e854100c600a431c808900ca040432485bf292e218c0338e9119fa01d2032c06500f5022631c8089140a0402044c0050c923e24a4b4029800a018c00e85410012142c293832b0fb200e43868029081601d2014c0050012001c34080390a4e142c0cc84d11a1619243268cfd0052588a03ac07500ee022404a80af01b63a8a04ad2f50a3645aa044c0c7016a0a7203bc077018e02d479a40779ea202bc97d407581423a0406b815480c700742a0806300ea0014293803909a20024285832b0fb200042bc80ef00de08f413e8cfd0dda0cfc050801928be09ca03ac005000e0024285852706561f64340812f097a069c000815d00de01ec065817280df046c002406981ae03949794063800a001c1b480090a16281400280090a16149c19587d9000246ec310823d0f0a05ca003c32b06ea0014034852700721a1431f84d11c7e0024285800700c501b697d931d015e3d42031c01d0a82018a034c0050a4e0cac34286591c7e00242858579067e545c7b44063800a142c082870d0332043403b405580aa3cd47a880eb1e7d015602a80d701ca4bc202ad2fb01ce4c1201cc0050a4e0cac01c80b908be55dc004850b0fb201ec02080650e1a038c16e800c8073001400484c70976149c195850b0d3a0154340806900c617f42b58c5700ae4634008813b033a00e41724063800a1a74293832b0012131c28591bb0af20254390918d111e018ca024069800a000400280090a16343c44780550d021a7425d857900bf06ec01e401b818a006c78a4055800a00242858e3d282638fc293832b098e1f6407e8055003615e48c6833f29ca16c200dc0c500364b3202acf1f1e2a01040624053800a19ac09f800909c604943be87090eaa058c69282f4809f38f400240338a62558a018cf1123ce099493e401b818e4b1a00ad20501ce47fa005c001000b002c03680048017002c00d82cb0016006c15881030bea004c14a80150039006e00e830b003500563488821279a4cdc400801301f250ec00a95fa8037004c348869b003606fc142401b802603e424e869110424f3499b880100263dbc00a943b025a0a4a00ac69100d22a6c2ed80a8800b005401980130246002c00d85f106820b54002804e803700c4009800b000a022400a868d0066004c0fa8053023e006a018c0150d1a00cc04480311526017c2a64031811200cc00a868d0d361ddc0fa9525006500560098293024617c401881cb001600541578005039e0a1c1428821279a084c00e4015851a0054018c0130062073c0918e4d0525014e7118032809f091453280888067002c00982950596048c3468e4c80370a1419a82ea802b004c0e582af05260054005829502b20b642b9401580260abc11a81228017004c00a80dd0036002c1af823d00d208341a380ff2b8a150438d801c8017002c2fc801501ba01bca9d88ad00ea15ac116891f11da013c11d80d9003a03e42a08f0b0145006e00a80dd0615002e00d8033002a002c0528e0f1a0a014c02a8130814b00cc00a86070bf209b41e7800b023a004c0ac816f014a06cc05d82d4814b02941808107044e1454901410781760abc02f81d70aaa496c3e740bb8bea2c2a005c033002600542fc8159001602ec1d388fa81b30c8c0a640bb802a17e410d891f2d4a4a2400e8e0f115a0d3c08380a380d210e407c8541262e045c93d400b82de0054005805501b202ecb529289003a08ac32487e1099e064c185808901463fb205dc015074e02ea06cc015001601541e587ff0c0e02ea019c0150026083406e834102de048c01985c902dd021606893ee80bf14d40d94015802a059c00d805f0062021406c8238810b0214092808881ff573416b40858026017c01881cf0109017e099805e810b059c9ec405f82ce0cec28884791ab24f62012c68d0932198c36a401580be021407f801502ce1a4c41094bb1bf21dc40098b930242097c01282b48243059c5c9869310161ebc41094bb1bf21dc40098a6d050a00940d9408580be004c0b380850062073c14387f1106604f207fc167002a03fc3b5808881ff004c00281cf00be059c12f8239061e04840d7405f80260a5434680bd002a059c45a8102802b017c07f82b1017a005416540ff8026017c14a868d02ce573202fc01300be00c407f823904be0cd4090877305690486009825f066a059c18440ff8026017c0188167024217ec19680ff002b0e7400a812281ff073c14980ff0489048602f8167002600c40e7839302422a1a09ed5f905d5048611596a506bd017e0098167027a059402f812116161a340b481cb09ca0e22090c01302ce048434687f11066050202fc013055e0d8c02f8ddb036505060a0816d2bf2072a0b4c68d0509059609e82b502ca059c009825f0d1a1fc43b881f12a4904f60098167000a073c09e825f047209e40b2413d802600140e7816710021eac0b4813d1b260baa0b4c167297e))) (q (ReplayFast.packedGroup 6 0x319a015c005000638f4000868d00562894516849f144e28ac24c90cb104100ae002868d1c7a0004001802b18d62c9c0fc8c5a8057000c029813f18c2054c592402993e62d02011c06b038e0a8c1349058801f1a94353800e803710c46b583c6802f003c2f48003002617ec40681090fed003e0028007000600240ff957729d2117c1b5850f000604cc00b800f00360bc40f78e248037003c049800302660f1c00d8023038e09ac1338e5e80474e7c11e8d05042e264c714401b878e218c8438e63210241f4134830720b240cc682955b02fd003e001800e802f000c006800f95021fdc009880d0cca0cf45a9824705e6179c3aa400d800604cc17487470ea6003455d89c1026e091c1e3400d800a0ba43a787af0e8e1d4c001813300121a0400384e31f9e12c424b849915060f1c123819701960bcc30a833d15a5001e0018695003a15040068133000e1c040a385311019001e002800d1c6a18ec342869d000604cc00480070c8610546af858d001e352ca89942128a21dec022400f8f024e3c85b400d8d3e1a84001800d1abe1c549b68b36801b001434f80070d4218ec3428177003a1a542a0800300f61c04a8c8033001e052c0a7814729b210e400694db006d003e34a85410e02074402e8369015a003429e82bd0846519c389846909ba0944a4280f501e20ddc2ce969308fa1c12003c01d0d421a5434b801b00f6005c007800700ca1ab405986352b5210d4023882e802f001400181330002005a00dc07d226a13b200bc00301f6051a003c0050c861a7434f863b0d0a001c2c683bb0d42003c3ec823d0e26108c1054007800a0eec00e86a10d3e0024a1c94590e261c04211851b006e003446d932106d2003c2c0820a8007005c39f80170006001c0114017800a00242858017067e001400d80090a16000c014801711b2015c11e9439008201ec34084bb0079005e00280290012006c34080030a1600e46d3954b299653340158017005a341406880d31082517c67d859104f500e600280030012142c00d94390d0212ec003803b01024e3c2188093108200e401ec19702e500ee00280130052000c004801b0d02001c002850b2872131c25d803b01c60e04a2c801d0192035401e803302b602dc0008060807b1c0401c819714ed00ee002943900ae026c11e839f007600f405b92051dae0394904403d911a043a01dc07102b6058404c8e5e8053000c00380290076008e6e0802280771cfc014c029000a002400184c32aee15c40e080050012142c001943902e500e668281750b5500a600280290002001400180090a16006ca1c94130d0201940dd84bb111e343c01e4029800a000c004850b003650e434084bb0082002c03d8043111e017a00dc003000e006c47c801b0006001c19481448037006c011c00500060ca400085fb00a22a1200dc04f000a000c00d940d0082000400280090a1608f400184c7000e01fc78f91f50f520e7c0a88ea92349006e00280030012142ca1c8e3d2826006a001c0050012142c001901b282e1c0c03e86d300320304061802309a234ec0474023800a002459c8003800a00242858007000618f4337868101fa005435186a70b1a0db4011401580de0272001c0050012142c342800306d6001c3538323012a005402c802706ca0ca4014835b002600043f7823d073e00e42d6886305a6065ca2f84a5003a12f400c81850a8200cc05581c920d23efc9078073007500e60338a00802b023404480d30e1a11fc00e944500e9000e00280090a16001c00186a3002a1e843114015800a002400184b90a16001c01480a3002a002c01c8d1b08d616b201cc0050012000c28584b9000e00a405180152a2e002c01f803903024ecc2d6403f800a002428586a3018648ea01cc0050006007400484b90a16001c01480a3002a563ca8b86ef2996002c24a80f30072028474080e716bd00e60028009098a001c2858083016e016c4e34015800a002428580890116001401c80090a16001c01481f70226092c262801d2c8e00540c9853100ee3d6406b93008073001400486a30a161e94044401582c200cc0364003800a001c004850b012a0054044870d0f1611fc00e80d3000601d42bf84d0802b0014004850b000e00a422f8039002a0014004850b000e1e2c005833f034a186411e807902e5005600280090a16001c01480d5271e11cc23b802700f216f400581a500de08f41cf80151dad00e60038039271e00fc0668370807f001400480070072034c04a850b0006134409c80890e1a11fc03a801c800700140048007271e034c06a850b0052128c00e84bd0e5a0154001848300c601e4034803e80ab001403a870d2ce2018c02a8161006500e600280090a1600e40464095974204542684079800a09540cb8649292d00e6009803880cf033c05780b31d9900e600280090a160cfca8b8b6d134900a634a801d1c6a01e403385412a9200da003c0050012142c19585270072001c34087d90052034c04b9517011b019c125808980c601a405492fc80d3025405780b31e75018e03180c7016a03a4796406380d23cdc0758f4080530014004850b0a4e0cac00387d90d0200e4014851d00c602340528089015203ac06b8f4081534c1c0738f5281130014004850b0072001c340852706561f64014851d00c60222052cf3725fa039404492f2811b) (q (ReplayFast.packedGroup 6 0x552c9d9804f10a625fa000c04f0002001c00b802300220034004801f230a003c00287fd049a1aac010802b084d003600887cb0019004600c800d800e005c01180130012007c002c00709c60014008800f01221ff2002c66b093204fc8b7877d0f4e1d5400282f7049a0032009c0150002004c0fa803d000e005c011801b00964944658401b802a0004334824d0ffa24ec9cf802106662e947434013802629843fe8bb5273e00840158030803314c400e4017800200540058489002e08f4599802c802f0054005924704aa094c06a833f005e343c01b40158002005400380170032094c4bf40178e0605249b540158016357c024823d065a23c2000c0070002008c00b804f002a01f4a3a8703018202fc061854304aa1b9c9408259067100560038001009e005406082550dce005c009800b085600940138b07007621bc115823d003617ec0d1812b2bda00a40c94027800e008c06183d1002e131c40e80270072010c12d8040802b013c0038001004600cc26384c5002900ce0058013009e00040038023002e2c1c01a86e710de00ec115846b047a0f3c2fd801b034600742618d190066150407b802703223fba00dc2f10056006c40490890316467a01dd247006b005c5838013009e2ed43c2939f04a600c4110804d00550006005804f002e04cc01d9045000200d42e490968077005c378824d0dce02445da8255101a00ec8cf8029007d00ee40683370075010e0af8f10808339fc78e8efd1e2a0d7426e8008807f021416892b8800b027c002400180021b6201ece3f000900ee0008732806b00042e5402d82520012015c00101d900a60008846804b000471340238a16001200fc0010179006e0008350802f0004101401180022842007c001141500360008c0c8013000408140078d120012001c2f900030014004800309c600440038001001e005c9f582e7001a1d443a4868d0d3617a46458c95007e576c64c40178006004400b8ac3000a000c008801700022afc00780071bc5005e002800f0002004c003800300220024015868109c61ed44e189c7139e1bdc24c866b0d1a14d42ff885b02e22ddc2af94251391003e002822b000e00040208024800f003c0098005005a0024003840f136a1c0c6af8003002204cc406801f00021cfc43a823d202e4194830889501c1003e00280010d1a001400480070e06003c00180110e7e188c2f495cd028643ba007c0050006004400980010e7e07ac65a869b27b21d4474990a4801b004c001801114822b1c44d8c9c800f00140018011005600242718035001a004c0008007002e00fc40690a51d261a8c3ed4007800a00ac00680010026001c4318011001e000c099802306e2055c00d803d118a41742178028801b0034003c02b0022003c003864d10c6000c0e0939505720462006c005001a000c008803b024a049c54080130002395c0e989ce80775604006c02b0022003c003864d092e218c01d802306320032011c003002204cca0e8023038e0a8c731403b802227c2006c005002200ac00484e3001a12c443687b0800f001400880090056001c34080a30862065a01ac005000600ac00881330012138c1e380170026000435184f5101a429431185ff090e037c01f839d024a049c4df402d805a0012012c00500220024271803d09ee1dea008c0050002009401a8011024a00ecb1593d8802300140018025006a00040f5803d0026004457f8b932b9a2bd201ac005000200ac001873f2be200d402089f727661214021836929c6016a021c5fb2be21cfc09a82c0804b00140008013004a000c0218a39148217c434686652b9a2764af8801d147a17fc29881ec808700140008013004a002427180430e9a1d3c3a487dd0f5e01142fd801d076a0e7452e808714890116002800909c61ea424f810f04920e747a64043800a000402187a905cd010e6b98041800a1cfc01a8aa50d5d00960208025000a000c0008041002628cc332868d144a28ac00484e32b92275c00e81110e7e28bc29884870ac647da012c005002628cc346800100062894515800909c61d1c3a48a27191600942f485fb0ac657344f1404180820074002800106de002427186910a7e0014000800303d60732020c00500260024271873f2be2121c2ff801d008204947234041800a000c00484e318ce199429892a0807b000c053403b800a18b4020402b809e00ac001803b0de21ff402783728077001401e803b0932010670a80088077000c009803b148200ac01e81330a6a4254042804f000628ec12a87fc807700f401580030266004c01d90950a6a226c563403b8006013c0158133002602142eb8255208a07bc01d403d81fa001401e8003008200ac0998b35045e0a7c82d4041807a00ac01fc003219a28d201ec02b13e2001401580030266000407e823d085a416a01dc04f0056000c3fe8ac0807347a41c98ec70072035c45091ee807347ac8f480e71d8d00de1e68104805b000c058402b800a38f4000801306560024271810b01fa00ac016849f006e00ec01e80390f32298201ec005000600242718799148100ee002800100260024271879914b900e6002800909c6179201bc00313b628d4526804b148a1a3411a839d0df100b60028e3d06da00b43fe804a805b001407e8001047a000c029813f014e435a015c013000600ac6398a3300a6) (ReplayFast.packedGroup 0 0x1800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35953 : (runProg 6 (evenMask 217) (s35953,get4 s35953 0) p35953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h46 h48 h64 h76 h84 h88 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R Z7020 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4827 u76 76) u102 102),Z7547,(R (R Z806 u76 76) u112 112)⟩,⟨Z1843,(R Z5631 u109 109),Z1843,Z1843⟩,⟨Z2836,(R Z6532 u88 88),Z2836,Z2836⟩⟩,⟨⟨Z194,(R Z4048 u76 76),(R Z7119 u88 88),Z194⟩,⟨Z1051,Z4969,(R (R Z7692 u28 28) u88 88),Z1051⟩,⟨(R u71 Z2022 71),(R (R Z5739 u102 102) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z6755,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),(R Z7243 u88 88),(R u1 Z392 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5234,(R Z7815 u116 116),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2258,Z5964,Z2258,Z2258⟩,⟨Z3417,(R Z6831 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z647 u109 109),(R Z4631 u109 109),(R Z7412 u88 88),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),(R Z5523 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u58 58),Z6248,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3645,(R Z6906 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,Z7046,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4847 u76 76),(R Z7584 u88 88),(R u65 Z851 65)⟩,⟨(R Z1870 u116 116),(R Z5661 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z6632,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z270,(R Z4108 u117 117),(R Z7156 u116 116),Z270⟩,⟨(R Z1101 u30 30),(R Z4993 u107 107),(R Z7718 u88 88),(R Z1101 u30 30)⟩,⟨(R u57 Z2102 57),(R Z5763 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3199 126),Z6773,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u26 Z452 26),Z4506,(R Z7276 u116 116),(R u26 Z452 26)⟩,⟨Z1499,Z5256,(R Z7852 u116 116),Z1499⟩,⟨(R Z2318 u46 46),Z6016,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,Z6849,Z3469,Z3469⟩⟩,⟨⟨Z685,Z4706,(R Z7449 u28 28),Z685⟩,⟨Z1740,(R (R Z5555 u107 107) u117 117),Z1740,Z1740⟩,⟨Z2623,Z6316,Z2623,Z2623⟩,⟨Z3689,Z6934,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u76 76),Z7070,(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4867 u76 76),Z7607,(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R Z5682 u109 109),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4223 u109 109),(R Z7191 u88 88),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5016,(R Z7745 u28 28),(R u7 Z1141 7)⟩,⟨Z2171,(R (R Z5795 u107 107) u109 109),Z2171,Z2171⟩,⟨(R Z3258 u128 128),Z6793,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4555 u107 107),(R Z7305 u116 116),(R u27 Z509 27)⟩,⟨Z1581,Z5276,Z1581,Z1581⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z6096 u116 116),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3546,(R Z6867 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4741 u76 76),Z7495,(R u7 Z707 7)⟩,⟨Z1787,(R Z5587 u102 102),Z1787,Z1787⟩,⟨(R Z2664 u116 116),(R Z6396 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3738,(R Z6957 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4016 u76 76) u107 107),Z7088,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z977 20),(R Z4897 u76 76),(R Z7630 u116 116),(R u20 Z977 20)⟩,⟨(R u7 Z1987 7),(R Z5712 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6735,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4390 u109 109),(R Z7213 u116 116),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5046,Z7776,(R u121 Z1279 121)⟩,⟨Z2212,(R Z5831 u109 109),Z2212,Z2212⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨Z564,(R (R Z4592 u107 107) u109 109),(R Z7357 u28 28),Z564⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5305,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6176,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6887,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),(R Z4779 u76 76),(R Z7518 u88 88),(R u71 Z746 71)⟩,⟨Z1824,(R Z5609 u109 109),Z1824,Z1824⟩,⟨Z2740,(R Z6456 u28 28),Z2740,Z2740⟩,⟨Z3783,(R (R Z6982 u28 28) u88 88),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R Z7025 u116 116),(R u1 Z10 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4832 u76 76),(R Z7559 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1848,Z5642,Z1848,Z1848⟩,⟨(R u120 Z2856 120),(R Z6554 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4079 u102 102),(R Z7128 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),Z4977,(R Z7699 u88 88),(R Z1074 u117 117)⟩,⟨Z2031,(R Z5745 u102 102),Z2031,Z2031⟩,⟨(R (R Z3123 u116 116) u128 128),Z6759,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4456 u117 117),(R Z7253 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5239 u109 109),Z7827,(R (R Z1469 u25 25) u30 30)⟩,⟨Z2262,Z5979,Z2262,Z2262⟩,⟨Z3433,(R Z6835 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z652,(R Z4642 u109 109),Z7420,Z652⟩,⟨(R u65 Z1698 65),(R Z5528 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6264,Z2596,Z2596⟩,⟨Z3654,Z6918,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7051 u116 116),(R u65 Z30 65)⟩,⟨Z859,(R (R (R Z4851 u76 76) u102 102) u109 109),(R Z7590 u28 28),Z859⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z6652,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,Z4197,Z7167,Z290⟩,⟨Z1121,(R Z4998 u117 117),(R Z7722 u88 88),Z1121⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R (R u126 Z3210 126) u128 128),Z6779,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4518 u102 102) u107 107),Z7287,(R u26 Z460 26)⟩,⟨(R u126 Z1541 126),(R (R Z5260 u102 102) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),Z6032,(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3509,(R Z6854 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z690,(R Z4716 u117 117),Z7461,Z690⟩,⟨Z1753,(R (R Z5562 u109 109) u117 117),Z1753,Z1753⟩,⟨Z2637,Z6340,Z2637,Z2637⟩,⟨Z3708,Z6940,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3995 u76 76),Z7075,(R u65 Z64 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R (R (R Z4872 u76 76) u107 107) u117 117),Z7613,(R u27 (R u20 Z919 20) 27)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4236,Z7197,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5021 u107 107) u109 109),(R Z7750 u28 28),(R u7 Z1149 7)⟩,⟨Z2180,(R Z5806 u107 107),Z2180,Z2180⟩,⟨Z3317,Z6797,Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4560 u109 109),Z7326,(R (R Z541 u76 76) u107 107)⟩,⟨Z1589,(R (R Z5281 u107 107) u117 117),Z1589,Z1589⟩,⟨(R (R Z2452 u107 107) u112 112),Z6108,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3564,Z6871,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4746 u76 76),(R Z7499 u116 116),(R u7 Z716 7)⟩,⟨Z1797,Z5592,Z1797,Z1797⟩,⟨(R u20 Z2670 20),(R Z6412 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3754,Z6967,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4026 u76 76),Z7092,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z986 20),Z4924,(R Z7637 u88 88),(R u20 Z986 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6742,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4402,Z7221,(R u7 Z342 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5052 u117 117),Z7791,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R Z5853 u117 117),Z2245,Z2245⟩,⟨Z3373,Z6813,Z3373,Z3373⟩⟩,⟨⟨(R Z572 u28 28),(R Z4604 u107 107),Z7367,(R Z572 u28 28)⟩,⟨Z1638,Z5312,Z1638,Z1638⟩,⟨(R u57 Z2525 57),(R Z6192 u88 88),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3606,Z6892,Z3606,Z3606⟩⟩,⟨⟨Z758,(R Z4813 u76 76),(R Z7523 u28 28),Z758⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨Z2772,Z6472,Z2772,Z2772⟩,⟨Z3789,(R (R Z6990 u88 88) u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7035,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4837 u76 76),(R Z7566 u116 116),(R u1 Z823 1)⟩,⟨Z1855,(R Z5649 u117 117),Z1855,Z1855⟩,⟨(R u120 Z2860 120),Z6576,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4087 u107 107),(R Z7132 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4983 u109 109),(R Z7706 u88 88),Z1079⟩,⟨(R u120 Z2062 120),(R Z5752 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6763,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4467,Z7259,(R u65 Z424 65)⟩,⟨Z1484,Z5245,(R Z7835 u116 116),Z1484⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5992 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3445,(R Z6839 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z4647 u109 109),(R (R Z7434 u28 28) u88 88),Z663⟩,⟨(R u65 Z1704 65),(R Z5537 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),Z6284,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3663,Z6924,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7056,(R u65 Z34 65)⟩,⟨(R u20 Z877 20),(R (R Z4857 u76 76) u102 102),(R Z7594 u28 28),(R u20 Z877 20)⟩,⟨Z1894,Z5671,Z1894,Z1894⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6668 u116 116),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4211 u102 102),Z7175,(R Z297 u102 102)⟩,⟨(R Z1126 u88 88),(R (R Z5004 u102 102) u109 109),(R (R Z7732 u88 88) u116 116),(R Z1126 u88 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5782,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,(R Z6783 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4534 u102 102),Z7294,(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,(R Z5266 u102 102),Z1553,Z1553⟩,⟨(R u48 Z2404 48),Z6048,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3522,Z6858,Z3522,Z3522⟩⟩,⟨⟨Z696,Z4730,(R Z7477 u116 116),Z696⟩,⟨(R Z1760 u102 102),(R Z5573 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2655,(R Z6360 u88 88),Z2655,Z2655⟩,⟨Z3715,Z6946,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u76 76),Z7079,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z4878 u76 76) u109 109),Z7618,(R Z966 u84 84)⟩,⟨(R Z1946 u46 46),(R Z5698 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6722,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4251,Z7202,(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5027 u107 107),(R Z7756 u28 28),(R u71 Z1172 71)⟩,⟨Z2187,(R (R Z5812 u107 107) u117 117),Z2187,Z2187⟩,⟨Z3321,Z6801,Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z4575 u117 117),(R Z7333 u28 28),Z548⟩,⟨(R Z1601 u91 91),(R Z5287 u109 109),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u48 Z2463 48),Z6124,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3570,Z6875,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R Z4770 u76 76),Z7507,(R u7 Z723 7)⟩,⟨(R Z1816 u107 107),(R (R Z5599 u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2682 20),Z6427,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3760,Z6973,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4033 u76 76) u117 117),Z7100,(R u20 Z161 20)⟩,⟨Z1032,(R Z4928 u107 107),(R Z7649 u28 28),Z1032⟩,⟨(R u71 Z2007 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),(R Z6746 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4408 u117 117),(R Z7227 u88 88),(R u71 Z362 71)⟩,⟨(R u27 Z1360 27),Z5223,Z7800,(R u27 Z1360 27)⟩,⟨Z2250,(R Z5859 u117 117),Z2250,Z2250⟩,⟨Z3380,Z6817,Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z4614 u107 107),(R Z7390 u116 116),Z621⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5512 u107 107),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2547 121),Z6212,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z6896,Z3615,Z3615⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z4817 u76 76) u107 107),(R Z7527 u28 28),(R u48 Z774 48)⟩,⟨Z1832,(R Z5620 u107 107),Z1832,Z1832⟩,⟨(R u62 Z2789 62),(R Z6488 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,(R (R Z6999 u28 28) u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7040,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4841 u76 76) u109 109),(R Z7579 u88 88),(R u65 Z843 65)⟩,⟨(R Z1865 u116 116),(R (R Z5655 u102 102) u109 109),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2907 120),Z6592,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z265,(R Z4092 u109 109),Z7146,Z265⟩,⟨Z1088,Z4989,(R Z7712 u88 88),Z1088⟩,⟨(R u57 Z2086 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3181 62),(R Z6769 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4483 u109 109),Z7266,(R u65 Z431 65)⟩,⟨Z1495,(R Z5250 u109 109),Z7843,Z1495⟩,⟨Z2308,Z6004,Z2308,Z2308⟩,⟨Z3452,(R Z6843 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z679,(R Z4695 u117 117),(R Z7439 u88 88),Z679⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨Z2616,Z6300,Z2616,Z2616⟩,⟨Z3672,Z6929,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,Z7062,(R u1 Z39 1)⟩,⟨Z909,(R Z4862 u76 76),Z7601,Z909⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5676 u107 107) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6688,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,Z7185,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5011 u102 102),(R Z7738 u28 28),(R u7 Z1132 7)⟩,⟨Z2163,(R (R Z5790 u107 107) u109 109),Z2163,Z2163⟩,⟨(R Z3235 u64 64),Z6788,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4547 u102 102),Z7299,(R (R Z492 u76 76) u90 90)⟩,⟨(R u27 Z1564 27),Z5271,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2412,(R Z6063 u28 28),Z2412,Z2412⟩,⟨Z3530,Z6863,Z3530,Z3530⟩⟩,⟨⟨Z702,(R Z4737 u76 76),(R Z7490 u88 88),Z702⟩,⟨(R Z1764 u102 102),Z5580,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2660 u116 116),Z6376,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3722,Z6953,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4011 u76 76),(R Z7084 u88 88),Z88⟩,⟨(R u20 Z971 20),(R Z4889 u76 76),Z7623,(R u20 Z971 20)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6731,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,Z4384,Z7207,Z334⟩,⟨(R u20 Z1193 20),(R Z5035 u109 109),(R (R Z7764 u28 28) u116 116),(R u20 Z1193 20)⟩,⟨Z2198,(R Z5826 u109 109),Z2198,Z2198⟩,⟨Z3328,Z6805,Z3328,Z3328⟩⟩,⟨⟨Z555,Z4586,(R Z7347 u88 88),Z555⟩,⟨(R Z1605 u91 91),(R Z5299 u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6155,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3578,(R Z6881 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u71 Z739 71),(R Z4774 u76 76),(R (R Z7512 u28 28) u88 88),(R u71 Z739 71)⟩,⟨Z1820,(R (R Z5604 u102 102) u117 117),Z1820,Z1820⟩,⟨Z2729,(R Z6443 u116 116),Z2729,Z2729⟩,⟨Z3776,Z6978,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4043 u76 76),Z7104,(R Z190 u84 84)⟩,⟨Z1046,Z4935,(R Z7676 u116 116),Z1046⟩,⟨(R u71 Z2016 71),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6751,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4420,(R (R Z7238 u28 28) u88 88),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5229,Z7808,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2254 48),(R Z5871 u117 117),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3386,Z6823,Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z4619 u107 107),(R Z7401 u28 28),Z628⟩,⟨(R u1 Z1663 1),(R Z5517 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,Z6232,Z2572,Z2572⟩,⟨Z3620,Z6900,Z3620,Z3620⟩⟩,⟨⟨Z779,(R (R Z4822 u76 76) u117 117),Z7539,Z779⟩,⟨Z1836,(R Z5626 u109 109),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6512 u88 88),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3823,(R Z7014 u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z7022,(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z4828 u76 76),Z7548,(R (R Z807 u76 76) u112 112)⟩,⟨Z1844,Z5638,Z1844,Z1844⟩,⟨Z2839,(R Z6536 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4056,(R Z7122 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z4970 u107 107),(R (R Z7693 u28 28) u88 88),Z1054⟩,⟨(R u71 Z2023 71),(R Z5741 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6756,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4439 u109 109),(R Z7244 u88 88),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5235,Z7823,(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2259 48),Z5968,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3422,(R Z6832 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4634 u109 109) u117 117),(R Z7413 u28 28),(R Z649 u109 109)⟩,⟨(R u65 Z1692 65),(R Z5524 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),(R Z6252 u88 88),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3647,Z6911,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,Z7048,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4848 u76 76),(R Z7585 u88 88),(R u65 Z853 65)⟩,⟨Z1871,(R Z5662 u102 102),Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z6636,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z271,Z4115,Z7158,Z271⟩,⟨(R Z1102 u30 30),(R Z4994 u109 109),(R Z7719 u88 88),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5764 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6774,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,Z4510,Z7278,Z453⟩,⟨(R u126 Z1530 126),Z5257,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2319 u46 46),Z6020,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3470,Z6850,Z3470,Z3470⟩⟩,⟨⟨Z686,Z4708,(R Z7450 u28 28),Z686⟩,⟨Z1741,(R Z5557 u107 107),Z1741,Z1741⟩,⟨Z2629,Z6324,Z2629,Z2629⟩,⟨Z3690,(R Z6935 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3982 u76 76),(R Z7071 u88 88),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4868 u76 76) u107 107) u109 109),Z7608,(R Z915 u90 90)⟩,⟨Z1930,(R (R Z5683 u109 109) u117 117),Z1930,Z1930⟩,⟨(R u121 Z2958 121),Z6714,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4224 u109 109),(R Z7192 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5017 u117 117),(R (R Z7746 u28 28) u116 116),(R u7 Z1143 7)⟩,⟨Z2173,(R Z5802 u107 107),Z2173,Z2173⟩,⟨(R Z3259 u128 128),Z6794,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4556 u107 107),Z7308,(R u27 Z512 27)⟩,⟨Z1582,(R (R Z5277 u107 107) u109 109),Z1582,Z1582⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6100,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3547,Z6868,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4742 u76 76) u107 107),Z7496,(R u7 Z710 7)⟩,⟨Z1788,Z5588,Z1788,Z1788⟩,⟨Z2665,Z6400,Z2665,Z2665⟩,⟨Z3739,(R Z6960 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4018 u76 76) u109 109),Z7089,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z980 20),(R (R Z4899 u76 76) u117 117),Z7631,(R u20 Z980 20)⟩,⟨(R u7 Z1990 7),(R (R Z5713 u102 102) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6737 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4391 u109 109),(R Z7216 u88 88),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5047 u117 117),Z7778,(R u121 Z1280 121)⟩,⟨Z2242,(R (R Z5833 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨(R Z569 u28 28),(R Z4598 u107 107),(R Z7358 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z6888,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4780 u76 76) u117 117),(R (R Z7520 u88 88) u116 116),(R u71 Z748 71)⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨Z2741,Z6460,Z2741,Z2741⟩,⟨Z3784,(R Z6985 u88 88),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,Z7026,(R u1 Z15 1)⟩,⟨Z811,(R Z4833 u76 76),Z7561,Z811⟩,⟨Z1849,Z5645,Z1849,Z1849⟩,⟨(R u120 Z2857 120),(R Z6559 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4080 u102 102),(R Z7129 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),Z4979,(R Z7701 u88 88),(R Z1075 u117 117)⟩,⟨(R u48 Z2032 48),(R Z5746 u102 102),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3124,Z6760,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R Z7254 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5241,(R Z7828 u116 116),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2282,Z5980,Z2282,Z2282⟩,⟨Z3437,(R Z6836 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z653,(R Z4643 u109 109),(R Z7421 u116 116),Z653⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6268,Z2605,Z2605⟩,⟨Z3656,Z6919,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z7053,(R u65 Z31 65)⟩,⟨Z864,(R (R Z4853 u76 76) u102 102),(R Z7591 u28 28),Z864⟩,⟨Z1885,Z5667,Z1885,Z1885⟩,⟨(R u57 Z2942 57),Z6656,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z294,Z4199,(R Z7168 u116 116),Z294⟩,⟨(R Z1123 u88 88),Z5000,(R (R Z7725 u88 88) u116 116),(R Z1123 u88 88)⟩,⟨Z2145,(R Z5775 u117 117),Z2145,Z2145⟩,⟨Z3211,Z6780,Z3211,Z3211⟩⟩,⟨⟨Z462,(R (R Z4520 u102 102) u107 107),(R Z7288 u116 116),Z462⟩,⟨(R u126 Z1542 126),(R Z5262 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3517,Z6855,Z3517,Z3517⟩⟩,⟨⟨Z691,(R Z4718 u117 117),(R Z7466 u116 116),Z691⟩,⟨Z1754,(R Z5564 u109 109),Z1754,Z1754⟩,⟨Z2638,Z6348,Z2638,Z2638⟩,⟨Z3710,Z6941,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u76 76),Z7076,(R u65 Z65 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R Z4874 u76 76) u107 107),Z7614,(R u27 (R u20 Z922 20) 27)⟩,⟨Z1937,(R Z5694 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z6718,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4239 u117 117),Z7198,(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5023 u107 107),(R Z7751 u28 28),(R u71 Z1167 71)⟩,⟨Z2183,(R (R Z5807 u107 107) u117 117),Z2183,Z2183⟩,⟨Z3318,Z6798,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4566,Z7328,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1594,(R Z5283 u107 107),Z1594,Z1594⟩,⟨(R (R Z2453 u107 107) u109 109),Z6112,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3566,(R Z6872 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4747 u76 76) u117 117),(R Z7502 u28 28),(R u7 Z719 7)⟩,⟨(R Z1813 u107 107),Z5596,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2675 20),Z6416,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3756,Z6968,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4027 u76 76),(R Z7093 u116 116),Z141⟩,⟨(R u20 Z989 20),Z4925,(R Z7639 u88 88),(R u20 Z989 20)⟩,⟨(R u7 Z1996 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6743,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4404,Z7223,(R u7 Z343 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5053 u117 117),(R Z7792 u116 116),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u48 Z2247 48),Z5855,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3375,Z6814,Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R Z4606 u107 107) u117 117),Z7372,Z599⟩,⟨Z1644,Z5509,Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R Z6196 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,Z6893,Z3608,Z3608⟩⟩,⟨⟨(R u48 Z765 48),(R Z4814 u76 76),(R Z7524 u28 28),(R u48 Z765 48)⟩,⟨Z1829,Z5616,Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z6476,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,(R Z6995 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7037,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z4838 u76 76) u102 102),(R Z7568 u28 28),(R u1 Z827 1)⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨Z2868,Z6580,Z2868,Z2868⟩⟩,⟨⟨Z247,(R Z4088 u107 107),(R Z7133 u28 28),Z247⟩,⟨Z1080,Z4985,(R Z7707 u88 88),Z1080⟩,⟨(R u120 Z2075 120),(R (R Z5753 u107 107) u109 109),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6764,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4478 u107 107),Z7261,(R u65 Z427 65)⟩,⟨Z1485,(R Z5247 u102 102),Z7837,Z1485⟩,⟨(R (R Z2292 u76 76) u107 107),Z5995,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3446,(R Z6840 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4648 u109 109),(R Z7436 u88 88),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,(R (R Z5538 u102 102) u117 117),Z1712,Z1712⟩,⟨Z2611,(R Z6288 u116 116),Z2611,Z2611⟩,⟨Z3666,Z6925,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7057 u88 88),Z35⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z4858 u76 76) u102 102),(R (R Z7595 u28 28) u116 116),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1897,(R (R Z5672 u107 107) u109 109),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6672,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4212 u102 102),(R Z7178 u28 28),(R Z298 u102 102)⟩,⟨Z1127,(R Z5006 u102 102),(R Z7733 u28 28),Z1127⟩,⟨(R Z2160 u58 58),(R Z5784 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3232 u64 64),Z6785,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4535 u102 102),Z7295,(R (R Z489 u76 76) u90 90)⟩,⟨(R u27 Z1554 27),(R Z5267 u102 102),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u48 Z2405 48),Z6052,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3524,Z6859,Z3524,Z3524⟩⟩,⟨⟨Z699,Z4731,(R Z7481 u116 116),Z699⟩,⟨(R Z1761 u102 102),Z5575,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2657,(R Z6363 u28 28),Z2657,Z2657⟩,⟨Z3716,Z6947,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4006 u76 76) u102 102),(R Z7080 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4879 u76 76) u109 109) u117 117),Z7619,(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1948 u46 46),Z5700,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6725,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4371,Z7203,(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5028 u107 107),(R Z7760 u28 28),(R u71 Z1174 71)⟩,⟨Z2188,(R (R Z5813 u107 107) u117 117),Z2188,Z2188⟩,⟨Z3322,Z6802,Z3322,Z3322⟩⟩,⟨⟨Z550,(R Z4576 u117 117),Z7337,Z550⟩,⟨(R Z1602 u91 91),(R (R Z5288 u109 109) u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u48 Z2472 48),(R Z6128 u88 88),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3572,(R Z6876 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R Z4771 u76 76),Z7508,(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R (R Z5600 u102 102) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2686 20),Z6428,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3762,Z6975,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4034 u76 76) u117 117),Z7101,Z163⟩,⟨Z1038,(R Z4929 u109 109),Z7654,Z1038⟩,⟨(R u71 Z2010 71),(R (R Z5724 u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6748,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z364 71),Z4415,(R Z7228 u28 28),(R u71 Z364 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5224 u102 102),(R Z7801 u116 116),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2251,Z5862,Z2251,Z2251⟩,⟨Z3382,(R Z6818 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z4615 u107 107),Z7398,Z623⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5513 u109 109),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z6897,Z3616,Z3616⟩⟩,⟨⟨(R u48 Z776 48),(R (R Z4818 u76 76) u109 109),(R Z7528 u28 28),(R u48 Z776 48)⟩,⟨Z1833,(R (R Z5621 u107 107) u117 117),Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z6492,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3808,Z7003,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,Z7041,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4843 u76 76),(R Z7581 u88 88),(R u65 Z845 65)⟩,⟨(R Z1867 u116 116),(R Z5657 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6596 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z267,Z4100,Z7147,Z267⟩,⟨Z1092,Z4990,(R Z7713 u88 88),Z1092⟩,⟨(R u57 Z2089 57),(R Z5759 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6770,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z436,Z4490,Z7267,Z436⟩,⟨Z1496,Z5252,(R Z7844 u116 116),Z1496⟩,⟨Z2310,Z6006,Z2310,Z2310⟩,⟨Z3454,(R Z6844 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z4696 u117 117),(R Z7440 u88 88),Z680⟩,⟨Z1726,Z5550,Z1726,Z1726⟩,⟨Z2618,Z6304,Z2618,Z2618⟩,⟨Z3675,Z6931,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3895 u76 76),Z7063,(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4863 u76 76),(R Z7603 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5678 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6704 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4216,(R Z7186 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5012 u107 107),(R Z7741 u28 28),(R u7 Z1135 7)⟩,⟨Z2164,(R (R Z5791 u107 107) u109 109),Z2164,Z2164⟩,⟨Z3254,Z6789,Z3254,Z3254⟩⟩,⟨⟨(R u27 Z496 27),(R Z4548 u102 102),Z7300,(R u27 Z496 27)⟩,⟨(R u27 Z1565 27),Z5272,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2413,Z6068,Z2413,Z2413⟩,⟨Z3531,Z6864,Z3531,Z3531⟩⟩,⟨⟨Z703,(R Z4738 u76 76),(R Z7491 u28 28),Z703⟩,⟨Z1765,(R Z5582 u117 117),Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z6380,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,Z6954,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u76 76),(R Z7085 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z973 20),(R (R Z4890 u76 76) u117 117),(R Z7625 u116 116),(R u20 Z973 20)⟩,⟨(R u7 Z1981 7),(R (R Z5708 u102 102) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6732,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4386 u107 107),Z7209,(R u7 Z335 7)⟩,⟨(R u20 Z1194 20),Z5042,(R (R Z7766 u28 28) u116 116),(R u20 Z1194 20)⟩,⟨Z2204,(R Z5827 u109 109),Z2204,Z2204⟩,⟨Z3333,Z6806,Z3333,Z3333⟩⟩,⟨⟨Z557,Z4587,(R (R Z7351 u88 88) u116 116),Z557⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨(R (R u48 Z2479 48) u64 64),Z6160,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3579,(R Z6883 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4775 u76 76) u107 107),(R Z7515 u88 88),(R u71 Z740 71)⟩,⟨Z1821,(R Z5606 u102 102),Z1821,Z1821⟩,⟨Z2731,(R Z6444 u116 116),Z2731,Z2731⟩,⟨Z3778,Z6979,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4044 u76 76),(R Z7105 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1047,Z4936,(R Z7685 u116 116),Z1047⟩,⟨(R u71 Z2018 71),(R (R Z5730 u102 102) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6752,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u88 88),Z4422,(R Z7240 u88 88),(R Z386 u88 88)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5230,Z7809,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2255 48),Z5956,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3388,Z6826,Z3388,Z3388⟩⟩,⟨⟨Z631,(R Z4620 u107 107),Z7403,Z631⟩,⟨(R u1 Z1666 1),Z5519,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,Z6236,Z2573,Z2573⟩,⟨Z3633,Z6901,Z3633,Z3633⟩⟩,⟨⟨Z787,(R Z4824 u76 76),Z7541,Z787⟩,⟨Z1837,(R Z5627 u109 109),Z1837,Z1837⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6516 u88 88),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3824,Z7016,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,Z7023,(R u1 Z6 1)⟩,⟨(R Z808 u112 112),(R (R Z4829 u76 76) u107 107),(R Z7550 u116 116),(R Z808 u112 112)⟩,⟨Z1845,(R Z5639 u117 117),Z1845,Z1845⟩,⟨(R Z2847 u56 56),(R Z6547 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4068,(R Z7124 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4971 u109 109),(R (R Z7694 u28 28) u88 88),(R Z1072 u117 117)⟩,⟨Z2024,(R Z5742 u102 102),Z2024,Z2024⟩,⟨(R (R Z3119 u116 116) u128 128),Z6757,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4452,(R (R Z7246 u88 88) u116 116),(R u1 Z402 1)⟩,⟨Z1447,(R Z5236 u102 102),Z7824,Z1447⟩,⟨(R u48 Z2260 48),Z5972,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3425,(R Z6833 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4635 u109 109) u117 117),Z7417,(R Z650 u109 109)⟩,⟨(R u65 Z1694 65),Z5526,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u58 58),(R Z6256 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,(R Z6915 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7049,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4849 u76 76) u102 102),(R (R Z7586 u88 88) u116 116),(R u65 Z854 65)⟩,⟨Z1873,(R Z5663 u107 107),Z1873,Z1873⟩,⟨(R u57 Z2938 57),Z6644,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z284,Z4116,(R Z7161 u116 116),Z284⟩,⟨Z1108,Z4996,(R Z7720 u88 88),Z1108⟩,⟨(R u121 Z2119 121),(R Z5766 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z6776,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4515 u102 102),(R Z7281 u116 116),(R u26 Z456 26)⟩,⟨(R u126 Z1535 126),(R Z5258 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2320 u46 46),(R Z6024 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,Z6852,Z3471,Z3471⟩⟩,⟨⟨Z687,(R Z4714 u117 117),(R (R Z7451 u28 28) u116 116),Z687⟩,⟨Z1746,(R Z5558 u107 107),Z1746,Z1746⟩,⟨Z2632,Z6328,Z2632,Z2632⟩,⟨Z3696,Z6938,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u76 76),(R Z7072 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4870 u76 76) u107 107),(R Z7610 u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5685 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6715,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,Z7193,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5019,(R Z7748 u28 28),(R u7 Z1146 7)⟩,⟨Z2175,(R (R Z5803 u107 107) u117 117),Z2175,Z2175⟩,⟨(R Z3260 u128 128),(R Z6795 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z515,(R Z4558 u109 109),Z7314,Z515⟩,⟨Z1583,(R Z5279 u107 107),Z1583,Z1583⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6103,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3550,Z6869,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4743 u76 76) u109 109),Z7497,(R u7 Z713 7)⟩,⟨Z1790,(R Z5589 u107 107),Z1790,Z1790⟩,⟨Z2668,Z6404,Z2668,Z2668⟩,⟨Z3741,(R Z6961 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4019 u76 76) u109 109),Z7090,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z4900 u76 76) u117 117),(R (R Z7633 u28 28) u88 88),(R u20 Z982 20)⟩,⟨(R u7 Z1992 7),(R Z5715 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6738 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u109 109),(R Z7217 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5049,Z7779,(R (R Z1282 u90 90) u91 91)⟩,⟨(R u48 Z2243 48),(R (R Z5834 u109 109) u117 117),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,Z6811,Z3353,Z3353⟩⟩,⟨⟨(R Z570 u28 28),(R Z4602 u107 107),(R Z7359 u28 28),(R Z570 u28 28)⟩,⟨Z1633,(R Z5308 u117 117),Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z6889,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u76 76),(R Z7521 u88 88),(R u71 Z749 71)⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨Z2743,Z6464,Z2743,Z2743⟩,⟨Z3786,(R Z6986 u88 88),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7029 u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z4834 u76 76) u117 117),(R Z7562 u116 116),(R u1 Z817 1)⟩,⟨Z1851,Z5646,Z1851,Z1851⟩,⟨(R u120 Z2858 120),(R Z6568 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,(R Z7130 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z4981,(R (R Z7703 u88 88) u116 116),Z1076⟩,⟨(R u48 Z2041 48),(R (R Z5748 u102 102) u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6761,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4464,(R (R Z7255 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),Z5242,(R Z7830 u116 116),(R Z1471 u30 30)⟩,⟨(R (R Z2289 u107 107) u112 112),Z5984,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3441,(R (R Z6837 u88 88) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z654,(R Z4644 u109 109),Z7428,Z654⟩,⟨(R u65 Z1701 65),Z5531,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u116 116),Z6272,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3658,Z6920,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7054,(R u65 Z32 65)⟩,⟨(R u26 Z869 26),(R (R Z4854 u76 76) u102 102),(R Z7592 u28 28),(R u26 Z869 26)⟩,⟨Z1888,(R Z5668 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6660,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4200,(R Z7170 u116 116),(R Z295 u102 102)⟩,⟨(R Z1124 u88 88),Z5001,(R Z7727 u88 88),(R Z1124 u88 88)⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨Z3229,Z6781,Z3229,Z3229⟩⟩,⟨⟨Z473,(R (R Z4523 u102 102) u109 109),(R Z7290 u116 116),Z473⟩,⟨(R u126 Z1546 126),(R Z5263 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2402 48),Z6044,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3519,Z6856,Z3519,Z3519⟩⟩,⟨⟨Z692,(R Z4719 u117 117),Z7469,Z692⟩,⟨Z1758,(R Z5565 u109 109),Z1758,Z1758⟩,⟨Z2639,Z6352,Z2639,Z2639⟩,⟨Z3712,Z6942,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3998 u76 76),Z7077,(R u65 Z66 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z4875 u76 76) u107 107),Z7615,(R u27 (R u20 Z926 20) 27)⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨(R u121 Z2963 121),Z6719,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4240 u117 117),Z7199,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5024 u107 107),(R (R Z7752 u28 28) u116 116),(R u71 Z1169 71)⟩,⟨Z2185,(R Z5809 u107 107),Z2185,Z2185⟩,⟨Z3319,Z6799,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4567,Z7329,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1595,(R Z5284 u107 107),Z1595,Z1595⟩,⟨(R u48 Z2459 48),Z6116,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3568,Z6873,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R Z4749 u76 76),Z7505,(R u7 Z720 7)⟩,⟨Z1814,Z5597,Z1814,Z1814⟩,⟨(R u20 Z2676 20),Z6424,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3758,(R Z6969 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4030 u76 76),(R Z7096 u88 88),(R u20 Z157 20)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4926 u102 102),(R (R Z7641 u88 88) u116 116),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5720 u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6744,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4406 u117 117),Z7224,(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5056,Z7798,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2248 48),Z5856,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3376,Z6815,Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z4607 u107 107) u117 117),(R Z7375 u116 116),Z609⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5510 u102 102),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2541 121),Z6200,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩,⟨⟨Z770,(R (R Z4815 u76 76) u102 102),(R Z7525 u28 28),Z770⟩,⟨Z1830,(R (R Z5617 u107 107) u109 109),Z1830,Z1830⟩,⟨(R u62 Z2780 62),Z6480,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,(R Z6997 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7038,(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R Z4839 u76 76),Z7572,(R u1 Z830 1)⟩,⟨Z1859,(R Z5653 u102 102),Z1859,Z1859⟩,⟨Z2869,Z6584,Z2869,Z2869⟩⟩,⟨⟨Z261,(R Z4090 u109 109),(R Z7134 u28 28),Z261⟩,⟨Z1082,Z4986,(R Z7708 u88 88),Z1082⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5755 u107 107),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6766,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4480 u107 107),Z7262,(R u65 Z428 65)⟩,⟨Z1487,Z5248,(R Z7838 u116 116),Z1487⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5996,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3447,(R Z6841 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4679 u117 117),(R Z7437 u88 88),(R (R Z676 u30 30) u46 46)⟩,⟨Z1717,(R Z5540 u102 102),Z1717,Z1717⟩,⟨(R Z2612 u116 116),Z6292,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3668,Z6926,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,Z7060,(R u1 Z36 1)⟩,⟨(R u26 Z882 26),(R (R Z4859 u76 76) u107 107),(R Z7596 u28 28),(R u26 Z882 26)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5674 u107 107),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2950 121),Z6680,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4213,Z7179,(R u7 Z302 7)⟩,⟨(R Z1128 u88 88),(R (R Z5008 u102 102) u117 117),(R Z7734 u28 28),(R Z1128 u88 88)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5785 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),Z6786,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4539 u102 102) u117 117),(R Z7297 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1557,(R Z5268 u107 107),Z1557,Z1557⟩,⟨(R u48 Z2407 48),Z6056,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3525,Z6860,Z3525,Z3525⟩⟩,⟨⟨Z700,Z4732,(R Z7484 u116 116),Z700⟩,⟨Z1762,Z5576,Z1762,Z1762⟩,⟨Z2658,Z6368,Z2658,Z2658⟩,⟨Z3718,(R Z6949 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4007 u76 76) u102 102),Z7082,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4881 u76 76) u109 109),Z7620,(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1949 u46 46),(R Z5703 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6728,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4379 u102 102),(R Z7204 u88 88),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5030 u109 109),(R (R Z7761 u28 28) u116 116),(R u71 Z1175 71)⟩,⟨Z2194,(R Z5816 u107 107),Z2194,Z2194⟩,⟨Z3323,Z6803,Z3323,Z3323⟩⟩,⟨⟨Z551,Z4582,Z7338,Z551⟩,⟨Z1603,(R Z5290 u109 109),Z1603,Z1603⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6136,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3574,Z6878,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R Z4772 u76 76),Z7509,(R u71 Z733 71)⟩,⟨Z1818,(R Z5602 u102 102),Z1818,Z1818⟩,⟨Z2720,Z6432,Z2720,Z2720⟩,⟨Z3763,Z6976,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4036 u76 76) u117 117),Z7102,(R (R Z188 u76 76) u84 84)⟩,⟨Z1041,Z4931,Z7673,Z1041⟩,⟨(R u71 Z2012 71),(R (R Z5726 u102 102) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z6749,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),Z4416,Z7232,(R u71 Z365 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5225,Z7803,(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2252,(R Z5864 u117 117),Z2252,Z2252⟩,⟨Z3384,Z6820,Z3384,Z3384⟩⟩,⟨⟨Z625,(R Z4616 u107 107),Z7399,Z625⟩,⟨(R (R Z1658 u88 88) u128 128),Z5515,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2556 u117 117),Z6224,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3618,Z6898,Z3618,Z3618⟩⟩,⟨⟨(R u48 Z777 48),(R Z4820 u76 76),(R (R Z7529 u28 28) u116 116),(R u48 Z777 48)⟩,⟨Z1834,(R Z5623 u107 107),Z1834,Z1834⟩,⟨(R u62 Z2792 62),(R Z6500 u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3817,Z7009,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7042 u88 88),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4844 u76 76),(R Z7582 u88 88),(R u65 Z847 65)⟩,⟨(R Z1868 u116 116),(R Z5658 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),Z6600,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z268,Z4104,Z7153,Z268⟩,⟨Z1095,(R Z4991 u102 102),(R Z7714 u88 88),Z1095⟩,⟨(R u57 Z2095 57),(R Z5760 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z6771,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,Z4494,(R Z7270 u116 116),Z440⟩,⟨Z1497,Z5253,(R Z7846 u116 116),Z1497⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨Z3456,(R Z6845 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z682,Z4701,(R (R Z7442 u88 88) u116 116),Z682⟩,⟨Z1729,(R (R Z5551 u107 107) u109 109),Z1729,Z1729⟩,⟨Z2619,(R Z6308 u88 88),Z2619,Z2619⟩,⟨Z3677,Z6932,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3939 u107 107),Z7068,(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4864 u76 76) u117 117),Z7605,(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R Z5679 u107 107),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4219 u107 107),Z7188,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5013 u109 109),(R Z7742 u28 28),(R u7 Z1137 7)⟩,⟨Z2166,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2166,Z2166⟩,⟨Z3255,Z6790,Z3255,Z3255⟩⟩,⟨⟨(R u27 Z499 27),(R Z4551 u102 102),Z7301,(R u27 Z499 27)⟩,⟨(R u27 Z1566 27),(R Z5273 u117 117),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2415,Z6080,Z2415,Z2415⟩,⟨Z3534,Z6865,Z3534,Z3534⟩⟩,⟨⟨Z704,(R Z4739 u76 76),Z7492,Z704⟩,⟨Z1773,(R Z5583 u117 117),Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6384,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3735,Z6955,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4014 u76 76) u107 107),Z7086,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z974 20),(R Z4893 u76 76),Z7627,(R u20 Z974 20)⟩,⟨(R u7 Z1984 7),(R (R Z5709 u102 102) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6733,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4387 u107 107),Z7211,(R u7 Z336 7)⟩,⟨(R u20 Z1199 20),(R Z5043 u117 117),(R Z7767 u28 28),(R u20 Z1199 20)⟩,⟨Z2207,(R (R Z5828 u109 109) u117 117),Z2207,Z2207⟩,⟨Z3337,(R Z6807 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z559,(R (R Z4590 u107 107) u109 109),(R Z7354 u28 28),Z559⟩,⟨Z1614,Z5302,Z1614,Z1614⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6168,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3589,Z6884,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4776 u76 76) u109 109),(R Z7516 u88 88),(R u71 Z742 71)⟩,⟨Z1822,(R Z5607 u102 102),Z1822,Z1822⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,⟨Z3780,(R Z6980 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4046 u76 76),(R Z7107 u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨Z1048,Z4967,(R (R Z7688 u28 28) u88 88),Z1048⟩,⟨(R u71 Z2019 71),(R (R Z5731 u102 102) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6753 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4427 u102 102),(R Z7241 u88 88),Z387⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5231 u117 117),(R Z7810 u116 116),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2256,Z5960,Z2256,Z2256⟩,⟨Z3390,(R (R Z6829 u28 28) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z637,(R Z4627 u109 109),Z7407,Z637⟩,⟨(R u1 Z1672 1),Z5520,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6240,Z2576,Z2576⟩,⟨Z3642,Z6903,Z3642,Z3642⟩⟩,⟨⟨Z798,(R Z4825 u76 76),Z7543,Z798⟩,⟨Z1838,(R (R Z5628 u109 109) u117 117),Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z6524 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3825,Z7017,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,Z7024,(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z4830 u76 76) u109 109),Z7554,(R (R Z809 u76 76) u112 112)⟩,⟨Z1846,Z5641,Z1846,Z1846⟩,⟨(R Z2850 u56 56),(R Z6548 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4076,(R (R Z7126 u88 88) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R Z4975 u117 117),(R (R (R Z7695 u28 28) u88 88) u116 116),(R Z1073 u117 117)⟩,⟨Z2030,(R (R Z5743 u102 102) u117 117),Z2030,Z2030⟩,⟨(R Z3120 u128 128),Z6758,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4455 u117 117),(R Z7248 u28 28),(R u1 Z405 1)⟩,⟨Z1461,(R Z5238 u107 107),(R Z7825 u116 116),Z1461⟩,⟨(R u48 Z2261 48),Z5976,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3427,(R Z6834 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4636 u109 109) u117 117),Z7419,(R Z651 u109 109)⟩,⟨(R u65 Z1695 65),Z5527,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u58 58),Z6260,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3653,Z6917,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,Z7050,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z7588 u28 28),(R u65 Z856 65)⟩,⟨Z1874,(R Z5664 u109 109),Z1874,Z1874⟩,⟨(R u57 Z2939 57),(R Z6648 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,Z4119,(R Z7165 u116 116),Z287⟩,⟨Z1112,Z4997,(R (R Z7721 u88 88) u116 116),Z1112⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5767 u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3209 126),(R Z6777 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4516 u102 102),(R Z7285 u116 116),(R u26 Z459 26)⟩,⟨(R u126 Z1536 126),(R (R Z5259 u102 102) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6028,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z6853,Z3472,Z3472⟩⟩,⟨⟨Z689,(R Z4715 u117 117),Z7455,Z689⟩,⟨Z1752,(R Z5560 u109 109),Z1752,Z1752⟩,⟨Z2635,Z6332,Z2635,Z2635⟩,⟨Z3707,Z6939,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u76 76),Z7074,(R u65 Z63 65)⟩,⟨Z917,(R (R Z4871 u76 76) u107 107),Z7612,Z917⟩,⟨Z1934,(R Z5686 u109 109),Z1934,Z1934⟩,⟨(R u121 Z2960 121),Z6716,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4232,Z7196,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5020,(R Z7749 u28 28),(R u7 Z1148 7)⟩,⟨Z2177,(R Z5805 u107 107),Z2177,Z2177⟩,⟨(R Z3261 u128 128),(R Z6796 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4559 u109 109),(R Z7322 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1588,(R Z5280 u107 107),Z1588,Z1588⟩,⟨(R (R Z2451 u109 109) u112 112),Z6104,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3563,Z6870,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R Z4745 u76 76),Z7498,(R u7 Z714 7)⟩,⟨Z1791,(R Z5590 u109 109),Z1791,Z1791⟩,⟨Z2669,(R Z6408 u88 88),Z2669,Z2669⟩,⟨Z3753,Z6965,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4020 u76 76) u109 109),Z7091,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z983 20),(R Z4903 u76 76),(R Z7636 u88 88),(R u20 Z983 20)⟩,⟨(R u7 Z1993 7),(R Z5716 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6741,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4399,Z7220,(R u7 Z341 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5050,Z7782,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5837 u109 109),Z2244,Z2244⟩,⟨Z3372,Z6812,Z3372,Z3372⟩⟩,⟨⟨(R Z571 u28 28),(R Z4603 u107 107),Z7364,(R Z571 u28 28)⟩,⟨Z1635,(R Z5309 u117 117),Z1635,Z1635⟩,⟨(R u57 Z2524 57),Z6188,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3596,(R Z6890 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),(R Z4783 u76 76),(R Z7522 u28 28),(R u71 Z751 71)⟩,⟨Z1827,(R Z5613 u117 117),Z1827,Z1827⟩,⟨Z2744,Z6468,Z2744,Z2744⟩,⟨Z3787,(R Z6988 u88 88),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z7031,(R u1 Z17 1)⟩,⟨(R u1 Z821 1),(R Z4836 u76 76),(R Z7564 u116 116),(R u1 Z821 1)⟩,⟨Z1853,(R Z5648 u117 117),Z1853,Z1853⟩,⟨(R u120 Z2859 120),Z6572,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4086 u107 107),(R Z7131 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4982 u107 107),(R Z7705 u88 88),Z1077⟩,⟨(R Z2053 u56 56),(R (R Z5749 u102 102) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4466,Z7258,(R u65 Z422 65)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5243 u117 117),Z7831,(R (R Z1472 u25 25) u30 30)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5988 u88 88),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3443,(R Z6838 u88 88),Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z4646 u109 109),Z7431,Z657⟩,⟨(R u65 Z1703 65),(R (R Z5534 u102 102) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),Z6276,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3661,Z6923,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z7055,(R u65 Z33 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z4855 u76 76) u102 102) u117 117),(R Z7593 u28 28),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4203,Z7173,(R Z296 u102 102)⟩,⟨(R Z1125 u88 88),(R (R Z5003 u102 102) u107 107),(R (R Z7728 u88 88) u116 116),(R Z1125 u88 88)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5779 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3230,(R Z6782 u88 88),Z3230,Z3230⟩⟩,⟨⟨Z484,(R Z4531 u102 102),Z7293,Z484⟩,⟨(R Z1547 u90 90),(R (R Z5264 u102 102) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u48 Z2403 48),Z6047,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3521,Z6857,Z3521,Z3521⟩⟩,⟨⟨Z693,(R Z4720 u117 117),(R Z7472 u116 116),Z693⟩,⟨(R Z1759 u102 102),Z5572,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2652,Z6356,Z2652,Z2652⟩,⟨Z3713,(R Z6944 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3999 u76 76),Z7078,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4877 u76 76) u109 109),(R Z7616 u116 116),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1945 u46 46),Z5697,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2964 121),(R Z6720 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,(R Z7200 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z5025 u107 107) u117 117),(R Z7754 u28 28),(R u71 Z1171 71)⟩,⟨Z2186,(R Z5810 u107 107),Z2186,Z2186⟩,⟨Z3320,Z6800,Z3320,Z3320⟩⟩,⟨⟨Z547,Z4570,(R Z7330 u116 116),Z547⟩,⟨(R Z1600 u91 91),(R Z5286 u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 Z2461 48),Z6120,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3569,Z6874,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R Z4750 u76 76),Z7506,(R u7 Z722 7)⟩,⟨(R Z1815 u107 107),(R Z5598 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2681 20),Z6426,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3759,(R Z6972 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4032 u76 76),Z7099,(R u20 Z158 20)⟩,⟨Z1023,Z4927,(R Z7646 u28 28),Z1023⟩,⟨Z1998,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1998,Z1998⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4407 u117 117),(R Z7225 u116 116),(R u71 Z361 71)⟩,⟨(R u27 Z1358 27),Z5222,Z7799,(R u27 Z1358 27)⟩,⟨(R u48 Z2249 48),(R Z5858 u117 117),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3378,(R Z6816 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z620,(R (R Z4608 u107 107) u117 117),(R Z7386 u116 116),Z620⟩,⟨(R Z1655 u128 128),Z5511,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2542 121),Z6208,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩,⟨⟨(R u48 Z771 48),(R Z4816 u76 76),(R Z7526 u28 28),(R u48 Z771 48)⟩,⟨Z1831,(R Z5619 u107 107),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6484,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,(R Z6998 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7039,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z4840 u76 76) u107 107),(R (R Z7578 u28 28) u88 88),(R u65 Z840 65)⟩,⟨Z1862,(R (R Z5654 u102 102) u107 107),Z1862,Z1862⟩,⟨(R Z2877 u117 117),Z6588,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z262,(R Z4091 u109 109),(R (R Z7135 u28 28) u116 116),Z262⟩,⟨Z1086,(R Z4987 u117 117),(R (R Z7710 u88 88) u116 116),Z1086⟩,⟨Z2083,(R Z5756 u107 107),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6768 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4482 u109 109),Z7265,(R u65 Z430 65)⟩,⟨Z1490,(R Z5249 u107 107),(R Z7840 u116 116),Z1490⟩,⟨(R (R Z2294 u76 76) u112 112),Z6000,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3451,(R Z6842 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4688,(R Z7438 u88 88),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,(R Z5543 u109 109),Z1723,Z1723⟩,⟨Z2613,Z6296,Z2613,Z2613⟩,⟨Z3670,Z6927,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7061,(R u1 Z37 1)⟩,⟨Z897,(R (R Z4860 u76 76) u109 109),Z7599,Z897⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5675 u107 107),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2951 121),(R Z6684 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4214,Z7182,(R u7 Z308 7)⟩,⟨Z1129,(R Z5010 u102 102),(R Z7737 u28 28),Z1129⟩,⟨(R (R Z2162 u46 46) u58 58),Z5788,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),Z6787,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4540 u102 102) u117 117),Z7298,(R Z491 u90 90)⟩,⟨(R u27 Z1560 27),(R Z5269 u109 109),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u48 Z2409 48),(R Z6060 u88 88),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3527,(R Z6861 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z701,(R Z4734 u76 76),(R Z7486 u116 116),Z701⟩,⟨(R Z1763 u102 102),(R Z5577 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,Z6372,Z2659,Z2659⟩,⟨Z3719,Z6952,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4008 u76 76) u102 102),Z7083,(R u65 Z71 65)⟩,⟨(R Z969 u91 91),(R (R Z4882 u76 76) u109 109),(R Z7621 u116 116),(R Z969 u91 91)⟩,⟨(R Z1950 u46 46),(R Z5704 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3018,(R Z6729 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4383,(R Z7205 u28 28),(R u71 Z333 71)⟩,⟨(R Z1177 u88 88),(R Z5034 u109 109),(R Z7763 u28 28),(R Z1177 u88 88)⟩,⟨Z2196,(R (R Z5824 u109 109) u117 117),Z2196,Z2196⟩,⟨Z3326,(R Z6804 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z553,Z4583,Z7340,Z553⟩,⟨(R Z1604 u91 91),(R Z5291 u109 109),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6148,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3575,(R Z6879 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4773 u76 76) u102 102),(R Z7510 u116 116),(R u71 Z736 71)⟩,⟨Z1819,(R Z5603 u102 102),Z1819,Z1819⟩,⟨Z2722,Z6440,Z2722,Z2722⟩,⟨Z3775,Z6977,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4042 u76 76),Z7103,(R Z189 u76 76)⟩,⟨Z1044,(R Z4933 u117 117),Z7675,Z1044⟩,⟨(R u71 Z2013 71),(R (R Z5727 u102 102) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3079,Z6750,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z367 71),Z4419,Z7235,(R u71 Z367 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5227 u109 109),(R Z7806 u116 116),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u48 Z2253 48),(R Z5865 u117 117),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,Z6822,Z3385,Z3385⟩⟩,⟨⟨Z626,(R Z4618 u107 107),(R Z7400 u88 88),Z626⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨Z2560,(R Z6228 u116 116),Z2560,Z2560⟩,⟨Z3619,(R Z6899 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u48 Z778 48),(R Z4821 u76 76),Z7533,(R u48 Z778 48)⟩,⟨Z1835,(R Z5624 u107 107),Z1835,Z1835⟩,⟨(R Z2795 u56 56),(R Z6508 u88 88),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3818,Z7011,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7043 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4845 u76 76) u117 117),(R Z7583 u88 88),(R u65 Z849 65)⟩,⟨(R Z1869 u116 116),(R (R Z5659 u102 102) u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z6608,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩⟩,⟨⟨Z269,(R Z4107 u117 117),Z7155,Z269⟩,⟨(R Z1098 u30 30),Z4992,(R (R Z7716 u88 88) u116 116),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5762 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),Z6772,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4498 u117 117),Z7273,(R u26 Z450 26)⟩,⟨Z1498,(R Z5254 u117 117),(R Z7849 u116 116),Z1498⟩,⟨(R Z2316 u46 46),Z6012,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,(R (R Z6846 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z683,Z4704,(R Z7444 u28 28),Z683⟩,⟨Z1734,(R Z5553 u107 107),Z1734,Z1734⟩,⟨Z2620,(R Z6311 u28 28),Z2620,Z2620⟩,⟨Z3684,Z6933,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3966,Z7069,(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z4866 u76 76),Z7606,(R Z913 u84 84)⟩,⟨Z1927,(R Z5681 u109 109),Z1927,Z1927⟩,⟨(R u121 Z2956 121),(R Z6712 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4220 u107 107),Z7189,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5015,(R Z7743 u28 28),(R u7 Z1139 7)⟩,⟨Z2167,(R (R Z5794 u107 107) u109 109),Z2167,Z2167⟩,⟨Z3257,(R Z6791 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u27 Z503 27),(R Z4554 u107 107),Z7302,(R u27 Z503 27)⟩,⟨Z1577,Z5275,Z1577,Z1577⟩,⟨Z2427,Z6092,Z2427,Z2427⟩,⟨Z3545,Z6866,Z3545,Z3545⟩⟩,⟨⟨Z705,(R (R Z4740 u76 76) u102 102),Z7494,Z705⟩,⟨Z1776,Z5586,Z1776,Z1776⟩,⟨(R Z2663 u116 116),Z6392,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3737,Z6956,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4015 u76 76) u107 107),Z7087,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z4894 u76 76) u117 117),(R Z7628 u116 116),(R u20 Z976 20)⟩,⟨(R u7 Z1986 7),(R Z5711 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6734,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4388 u107 107),Z7212,(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),Z5045,Z7770,(R Z1206 u56 56)⟩,⟨Z2210,(R Z5830 u109 109),Z2210,Z2210⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z561,(R (R Z4591 u107 107) u109 109),(R Z7356 u28 28),Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5303 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3591,Z6886,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u76 76),(R Z7517 u88 88),(R u71 Z745 71)⟩,⟨Z1823,(R Z5608 u107 107),Z1823,Z1823⟩,⟨Z2738,(R Z6452 u88 88),Z2738,Z2738⟩,⟨Z3782,Z6981,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4047 u76 76),Z7113,(R (R Z193 u76 76) u84 84)⟩,⟨Z1049,(R Z4968 u102 102),(R (R Z7691 u28 28) u88 88),Z1049⟩,⟨(R u71 Z2021 71),(R Z5738 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6754 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R Z7242 u88 88),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5233,(R Z7813 u116 116),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2257,Z5963,Z2257,Z2257⟩,⟨Z3415,(R Z6830 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z646,(R Z4630 u109 109),(R Z7409 u116 116),Z646⟩,⟨(R u1 Z1678 1),Z5522,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2581 u58 58),Z6244,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3644,Z6905,Z3644,Z3644⟩⟩,⟨⟨(R Z805 u76 76),(R Z4826 u76 76),(R Z7544 u116 116),(R Z805 u76 76)⟩,⟨Z1839,(R Z5630 u109 109),Z1839,Z1839⟩,⟨Z2825,(R (R Z6528 u88 88) u116 116),Z2825,Z2825⟩,⟨Z3830,Z7019,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35953 ok35953)
