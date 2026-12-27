import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060401176) (lf 57349) (lf 57349)) (node (lf 105563922088092) (lf 126458065109076) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729796874249) (lf 1103463281961631756) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973843152) (lf 7969885227341442498568) (lf 15973843152) (lf 15973843152))) (node (node (lf 9740205143286557491204) (lf 116557561380948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068532859376786292772) (lf 1144008871808548908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912791167120) (lf 1130496975293464602) (lf 114912791167120) (lf 114912791167120)) (node (lf 208915397443676) (lf 7305604288900155785236) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10805715085) (lf 116554004594712) (lf 10805715085) (lf 10805715085)) (node (lf 2031801) (lf 7114162234) (lf 2031801) (lf 2031801)) (node (lf 136354006204616) (lf 1130517866820010022) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326235) (lf 936831192845123606) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 105564659515436) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 7114244172) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 1130534362313244752) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211601) (lf 972878685991010346) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335429) (lf 1105978) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 15301689444) (lf 15235080355) (lf 15235080355)) (node (lf 972891882211819656) (lf 138001058463756) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 126452897759334) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 105559156588598) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544182333624451366932) (lf 1103475377931894816) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529086) (lf 6494019607249497178132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 136347495776280) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 1144040757645852730) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 1130534359763107882) (lf 761941) (lf 761941)) (node (lf 3244331) (lf 7674737332057157451802) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069837) (lf 704566) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111478853827) (lf 116555346788436) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 7674512142180183867400) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539301) (lf 972881985465417790) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 94567328563244) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 864785690750566444) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1103469879568367636) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007253) (lf 7674539165976971395084) (lf 2007253) (lf 2007253))) (node (node (lf 774698310208405636) (lf 14227767320) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 116554004594742) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1130534359092019232) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 936830093333495828) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 774704903586414620) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886466718) (lf 1144019866924957760) (lf 12886466718) (lf 12886466718)) (node (lf 8523571279) (lf 134704671424600) (lf 8523571279) (lf 8523571279)) (node (lf 3359031) (lf 7674737335355692335136) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939732) (lf 16643981370) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98530627489893313900199942) (lf 139646433312854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801067) (lf 7231844327605877866504) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424627) (lf 114361558171728) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 116557561364538) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 900814490588217388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647239) (lf 1130494776001740822) (lf 647239) (lf 647239)) (node (lf 206716307161192) (lf 882782499758440460) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302663) (lf 125351036928024) (lf 1302663) (lf 1302663)) (node (lf 20669939748) (lf 1144040757645852726) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882121) (lf 1103500666968145956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 828755799991205910) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 954848888547278876) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115557171377) (lf 1144024264971305032) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 134703328591940) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (node (lf 57729259987013) (lf 1130494775062216712) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 7969759126551875895304) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 936857581124190278) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 737366) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1103466580496564236) (lf 119310502125765) (lf 119310502125765)) (node (lf 15839396016) (lf 7969930263337716285448) (lf 15839396016) (lf 15839396016))) (node (node (lf 900799099506311300) (lf 9060434006) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511147) (lf 1144008871808679980) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1130507970409906202) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 6272613642368306118676) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 6040502296) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 1144030862041055290) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869851) (lf 137999850209318) (lf 6241869851) (lf 6241869851)) (node (lf 3244321) (lf 7305631313796454940698) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 11543429164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 126450683035724) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 972878686393663536) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 14228217940) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1103490769752735756) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 7969660049559096819724) (lf 2056439) (lf 2056439))) (node (node (lf 42333143932933) (lf 136348770959466) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 1144019866924613686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 101165808181280) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204511707326) (lf 882806691967041556) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 7822320312737077985344) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 1130517867491098672) (lf 6241820701) (lf 6241820701)) (node (lf 3522861) (lf 738678306798600224) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397517) (lf 868406) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853765) (lf 9150611997831264501844) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 909834889216999492) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 94567328825388) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1116987273641410604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 59928551710733) (lf 1130500273425743892) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 15435874328) (lf 385041) (lf 385041)) (node (lf 1369121227842879504) (lf 1144030862041055286) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839151175) (lf 1130496975964553252) (lf 5839151175) (lf 5839151175)) (node (lf 3260681) (lf 828750302432985110) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 900805692213346332) (lf 116558232961156) (lf 116558232961156)) (node (lf 17047216286) (lf 1026930672914759752) (lf 17047216286) (lf 17047216286)) (node (lf 761889) (lf 138004682702958) (lf 761889) (lf 761889)) (node (lf 3473723) (lf 792723701350400036) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1144040757645852762) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609002) (lf 720650714149552136) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 7453367415764194721854) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 126453166161978) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 1026915279751970860) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 138001058545686) (lf 14027448519) (lf 14027448519)) (node (lf 136905708437720) (lf 5682272796012252938260) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187857) (lf 1116998268757737496) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 105558217064506) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 1103475378334548006) (lf 8120901717) (lf 8120901717)) (node (lf 3227925) (lf 882806692101259286) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 85767947468828) (lf 13745439023113) (lf 13745439023113)) (node (lf 869299194305118384) (lf 8486529204579442917448) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1103496271203270726) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 139651399532616) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 138001058430984) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 891813890416492552) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 85771235835932) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 16643981398) (lf 3422904355) (lf 3422904355)) (node (lf 119310502125705) (lf 1103472078054785036) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 1138699) (lf 136348770959446) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 6040272950) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1130517866014703642) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 7453205263087864905748) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 136347495612440) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 139646433148986) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6107521051) (lf 138001058709546) (lf 6107521051) (lf 6107521051)) (node (lf 3162407) (lf 828755800259641370) (lf 3162407) (lf 3162407))) (node (node (lf 86871888846986) (lf 11543593004) (lf 86871888846986) (lf 86871888846986)) (node (lf 46734412161093) (lf 125351439925324) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 6272523563778688778248) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 882802290967740464) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 1106010) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 139654620758136) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1103496267310956556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 6272568601973985820684) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 1026930672914726966) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1103490771094913056) (lf 121510599237829) (lf 121510599237829)) (node (lf 3219847) (lf 101165002719252) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 10469687324) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 8412670166292385923136) (lf 69823216705583) (lf 69823216705583)) (node (lf 745559) (lf 138001461477438) (lf 745559) (lf 745559)) (node (lf 3260721) (lf 882806692772347936) (lf 3260721) (lf 3260721))) (node (node (lf 103914654638229) (lf 13422362682) (lf 103914654638229) (lf 103914654638229)) (node (lf 954873085387358340) (lf 125351037190230) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757368004680) (lf 675614717875765256) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162479) (lf 936857586492899398) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000343173) (lf 9328607286) (lf 10000343173) (lf 10000343173)) (node (lf 15436406918) (lf 864785692227010604) (lf 15436406918) (lf 15436406918)) (node (lf 1695823) (lf 1130512368053829652) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 828755799320117260) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 94561892663320) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 139646433148982) (lf 12953460909) (lf 12953460909)) (node (lf 7986667543) (lf 1130507971080994852) (lf 7986667543) (lf 7986667543)) (node (lf 3195149) (lf 6272631657866327261206) (lf 3195149) (lf 3195149))) (node (node (lf 30238247673875) (lf 85767947239452) (lf 30238247673875) (lf 30238247673875)) (node (lf 175926223028272) (lf 954873077937373256) (lf 175926223028272) (lf 175926223028272)) (node (lf 5973352481) (lf 1130517868430622782) (lf 5973352481) (lf 5973352481)) (node (lf 3350935) (lf 101166076461092) (lf 3350935) (lf 3350935))) (node (node (lf 270367) (lf 126456722931776) (lf 270367) (lf 270367)) (node (lf 927851487757353094) (lf 1117018059967381604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742797) (lf 7231862342004387381256) (lf 7315742797) (lf 7315742797)) (node (lf 3506553) (lf 7969885260326791331908) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1368199) (lf 139647305891898) (lf 1368199) (lf 1368199)) (node (lf 11476942986) (lf 954857684774584364) (lf 11476942986) (lf 11476942986)) (node (lf 16040714439) (lf 1130514567211335702) (lf 16040714439) (lf 16040714439)) (node (lf 2056315) (lf 7010438369321756573716) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 1117002666804314136) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 1116998268757737530) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901705) (lf 101166210834470) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 1116978477548650524) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 9371981927318366765128) (lf 1597507) (lf 1597507)) (node (lf 13134568226422340206660) (lf 1130517869235929162) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3162443) (lf 101166210678822) (lf 3162443) (lf 3162443))) (node (node (lf 2214830105) (lf 15301640268) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852101) (lf 1130512367248523272) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 101164197412872) (lf 16040911055) (lf 16040911055)) (lf 1105944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 868442) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 1103475376589717516) (lf 119311039013001) (lf 119311039013001)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 7114276871) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 136347495383094) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1103472079396962336) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800687) (lf 6272631656766815633428) (lf 8523800687) (lf 8523800687))) (node (node (lf 1812111379) (lf 139646433181720) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 136347495645242) (lf 12684992669) (lf 12684992669)) (node (lf 761947) (lf 1130514568553513002) (lf 761947) (lf 761947)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 12885426230) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 139646433312844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 5682263782215928414216) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 882809992917844030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 15435874315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 94563771793452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624688778) (lf 1103512759985618956) (lf 13624688778) (lf 13624688778)) (node (lf 1728691) (lf 828747003226963980) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 475160) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 116553870311478) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1130517866417356832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 10469851164) (lf 5704458261) (lf 5704458261)) (node (lf 96114251527134608856825886) (lf 1026926274868330560) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 712735) (lf 134703731900490) (lf 712735) (lf 712735)) (node (lf 3424565) (lf 101165808025632) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 737338) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276696404100) (lf 1117018059967332438) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030211084363) (lf 7305604282303086018568) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 936859785516154954) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 9328869430) (lf 11074117765) (lf 11074117765)) (node (lf 58826892337187) (lf 7822320301741961707564) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 1130534358286712852) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 972878683977744396) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302673) (lf 5771804696) (lf 1302673) (lf 1302673)) (node (lf 450611) (lf 1035953265466703926) (lf 450611) (lf 450611)) (node (lf 66526426882133) (lf 1130512369127571492) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 7969732112650693017622) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 9150449837458353291292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691421857) (lf 109957203279944) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 7674737337554715590692) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 13422395464) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1130485978969063432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 8781388844198808289288) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 7969930296323065118788) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40133852274697) (lf 9328869452) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 94565114232876) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448841) (lf 1130534358420930582) (lf 5436448841) (lf 5436448841)) (node (lf 1007675) (lf 6125012668180596998164) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 125351037075480) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1117002666804314170) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 1103490771497566246) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 7969885235038023893014) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 1116978477548781596) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570650179) (lf 116555346772044) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 1103512764146368586) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375437) (lf 891803992664358950) (lf 3375437) (lf 3375437))) (node (node (lf 106113677910173) (lf 17046683724) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960209) (lf 7969876220142187741192) (lf 16040960209) (lf 16040960209)) (lf 9328607256))))) (node (node (node (node (node (lf 90117) (lf 9328869400) (lf 90117) (lf 90117)) (node (lf 864779649745649808) (lf 14227947604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745161) (lf 666609718919331852) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973843120) (lf 891787499989942280) (lf 15973843120) (lf 15973843120))) (node (node (lf 9740205143287027277830) (lf 116557561413716) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11068532857727317475340) (lf 1026915280154820652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1130500273828397082) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 7453178241490100633620) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 1035944469373550616) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 136347495530554) (lf 16644571321) (lf 16644571321)) (node (lf 16644776136) (lf 1103500667102363686) (lf 16644776136) (lf 16644776136)) (node (lf 3440925) (lf 6272613645666841002010) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 136347495612492) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 118755511042136) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 891806191687614506) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597573) (lf 1138746) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 136354743648356) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 1103486371706159116) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1035933474257109046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200348022960848916) (lf 1130496975696117792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204511772910) (lf 7969759133148945661972) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10403094675) (lf 139646433312792) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211759) (lf 136347495776314) (lf 35738356211759) (lf 35738356211759)) (node (lf 761933) (lf 1130507971886301232) (lf 761933) (lf 761933)) (node (lf 3309867) (lf 936833391868379162) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 737334) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 1117009263874195540) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 7969660047360073564168) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3228009) (lf 104465953521726) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630585349) (lf 94567328596012) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 94563100737580) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1130491477332590612) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 6272613637970259607564) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 704536) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622125) (lf 116554273030198) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401671) (lf 1103473179177041956) (lf 5973401671) (lf 5973401671)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 774704903854850076) (lf 85771907383428) (lf 85771907383428)) (node (lf 17047224511) (lf 9372062987713613070400) (lf 17047224511) (lf 17047224511)) (node (lf 8523538511) (lf 138003206307928) (lf 8523538511) (lf 8523538511)) (node (lf 3522871) (lf 891800694129475616) (lf 3522871) (lf 3522871))) (node (node (lf 8117414157133615939724) (lf 17046683706) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217785703672605851654) (lf 1144050653250650198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 7305631303900850290696) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506547) (lf 118759604682840) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7231862348606289805445) (lf 9328836666) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 9150485875051465343020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1130496975025029142) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 7674737324360576057356) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 139646432919576) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 139646433312822) (lf 20669939732) (lf 20669939732)) (node (lf 48934106505241) (lf 134701181108260) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 7969759134248457289750) (lf 3326223) (lf 3326223))) (node (node (lf 10134634630) (lf 1026906483658948636) (lf 10134634630) (lf 10134634630)) (node (lf 106115557171361) (lf 1026930672914874440) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7969786164642314584102) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 1130496974085505032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 972886378143219782) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286727) (lf 85771235541020) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 15301640278) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 1130488178260787212) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 936823496263729160) (lf 1007735) (lf 1007735))) (node (node (lf 109960357789828) (lf 9328869462) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292621) (lf 109955995090998) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130511268944838682) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 828750302298767380) (lf 2007261) (lf 2007261))) (node (node (lf 14026940553) (lf 125351037157400) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 6040502330) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1103512761730449446) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277089) (lf 7453205266386399789082) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 11543461932) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 7114276940) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 5682227753418909384712) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 7969849220534656024624) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 1106006) (lf 1597575) (lf 1597575)) (node (lf 3020202019) (lf 139653412798566) (lf 3020202019) (lf 3020202019)) (node (lf 58829979607107) (lf 1130512367516958732) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 666609717644263436) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 10469212184) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 109956263641142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 138001058627616) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 9150485886046581620800) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241755165) (lf 138000521297968) (lf 6241755165) (lf 6241755165)) (node (lf 3178801) (lf 828753601639006240) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682651) (lf 16643981366) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571875973) (lf 9371972926716181774420) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 7305586267904576503816) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 936856486981271620) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 94567328858156) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1144008871808286764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 134702523645972) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 7453205258689818394636) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 868376) (lf 647185) (lf 647185)) (node (lf 1369129474381430800) (lf 6040502326) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839151127) (lf 1130500274499485732) (lf 5839151127) (lf 5839151127)) (node (lf 3293449) (lf 7674566193072293806102) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 85767007682588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1035937872303718472) (lf 1581121) (lf 1581121)) (node (lf 729169) (lf 1130511271360757822) (lf 729169) (lf 729169)) (node (lf 3522875) (lf 855785095276511268) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 12885606464) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 136347495776346) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288167125515646877738) (lf 6272631650169745866760) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424633) (lf 7674737351848366751806) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 9329000506) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 94565114150956) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 1130507970141470742) (lf 16040730831) (lf 16040730831)) (node (lf 136905708437688) (lf 5903633724897170210836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 109956263641112) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680279) (lf 105558888153146) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385241) (lf 1130496976098770982) (lf 5973385241) (lf 5973385241)) (node (lf 3162391) (lf 936849887629803542) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 1144000075715493916) (lf 48929945346069) (lf 48929945346069)) (node (lf 869299194305118368) (lf 1026930673317609544) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930430971973) (lf 1130517868967493702) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511))) (node (node (lf 855771900802187414) (lf 14227767372) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 57730333745223) (lf 1130507969201946632) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538449985582) (lf 909828288926007304) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 85771235967004) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 17046683734) (lf 6644129827) (lf 6644129827)) (node (lf 119311039013061) (lf 1130493675819008012) (lf 119311039013061) (lf 119311039013061)) (node (lf 1007699) (lf 5903624713299868942348) (lf 1007699) (lf 1007699))) (node (node (lf 106507) (lf 139647305891926) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 125351036928054) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 1130522264061280282) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 7674566191972782178324) (lf 1810621) (lf 1810621))) (node (node (lf 7674638256168252833928) (lf 139646433148952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104749883086422042) (lf 125351037190202) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 1130507971483648042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 7969786158045244817434) (lf 3211559) (lf 3211559))) (node (node (lf 85772310036618) (lf 136350985551916) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505183301) (lf 1144039658134208588) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 7674737344151785357360) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 737291) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 900814488306368556) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1130517865075179532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 6493929530858903093260) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017453136398098442) (lf 1116978477548142616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 1035937872303685686) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 1130512368859136032) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 10469720092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 9150539929242110165056) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040475) (lf 134703329247300) (lf 1040475) (lf 1040475)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873))) (node (node (lf 121506840682645) (lf 622650) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026930679425286276) (lf 7114276950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621353597059760200) (lf 5903651732698609958920) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3244399) (lf 972886383511928902) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 9328754742) (lf 11074084997) (lf 11074084997)) (node (lf 126455045701766) (lf 864785692495446060) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 1130514567077117972) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 828759097855049740) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 126450683035702) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1103489671851704356) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301))) (node (node (lf 30238650343447) (lf 7822284264148849655836) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028256) (lf 954873079279550536) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585317652275527712) (lf 1130522266477199422) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425))) (node (node (lf 2080595991) (lf 12885770304) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 1144039658134257764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 7305649318299359805448) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 891820485338775620) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 1144019866924613643) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 954857686116761644) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656582) (lf 1130517865746268182) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1040507) (lf 7674521155976508391444) (lf 1040507) (lf 1040507))) (node (node (lf 2214731785) (lf 1144024264971190296) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161687) (lf 1144019866924613690) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973286937) (lf 138001058676774) (lf 5973286937) (lf 5973286937)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 1144000075715526684) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 9372062992111659581512) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206628) (lf 1130522267282505802) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211))) (node (node (lf 4362346525) (lf 15435874380) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874309) (lf 1130514566271811592) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 7305793433487435923464) (lf 17114718415) (lf 17114718415)) (lf 1138712)))) (node (node (node (node (lf 1106053) (lf 1105974) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 16643981402) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211819716) (lf 1130496974353940492) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 9329000538) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 139646432919606) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995510293) (lf 1130493677161185312) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975227967) (lf 6493992585651732906004) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812127763) (lf 1035953265466703896) (lf 1812127763) (lf 1812127763)) (node (lf 105565801250972) (lf 139646433181754) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241869909) (lf 1130517867088445482) (lf 6241869909) (lf 6241869909)) (node (lf 3326247) (lf 972878684917268506) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 13422362678) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 1144050653250650188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 5903624711100845686792) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 891817192172601406) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 94564040228908) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 1130534357749841932) (lf 113263322349706) (lf 113263322349706)) (node (lf 9224480056518695862450) (lf 7231817308207136849932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 12885426200) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 6040420406) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1103500666699710496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 136349911810076) (lf 5704491029) (lf 5704491029)) (node (lf 96114251527134608588390430) (lf 1144019866924793920) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1040463) (lf 138002266783818) (lf 1040463) (lf 1040463)) (node (lf 3473717) (lf 7305793446681575456800) (lf 3473717) (lf 3473717))) (node (node (lf 121506572181645) (lf 15301640250) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1144039658134208598) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 7674539163777948139528) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 972888582535184458) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 9329000502) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 900814489246040108) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 101164465848332) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 125351036895256) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 1144039658134208566) (lf 483379) (lf 483379)) (node (lf 5973401673) (lf 1103492970386636836) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 738672809240461334) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 9371810766343270563868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691389105) (lf 1026930672914841672) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130512371275055172) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 891802893152731172) (lf 3547567) (lf 3547567))) (node (node (lf 253975) (lf 116561655005256) (lf 253975) (lf 253975)) (node (lf 1646665) (lf 1130488177992351752) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 828753600028393480) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391869) (lf 936856481612562500) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9739988966106397196292) (lf 126453166161996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 1035922479141044268) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 1130491477735243802) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 6272586620770541846548) (lf 2089211) (lf 2089211))) (node (node (lf 5436088337) (lf 126450682920984) (lf 5436088337) (lf 5436088337)) (node (lf 1573049) (lf 1144024264971190330) (lf 1573049) (lf 1573049)) (node (lf 136354006204616) (lf 1130512369261789222) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 891795196571336726) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421454868) (lf 1144000075715657756) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 6644392003) (lf 1144030862041055308) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260004) (lf 1130534361910591562) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457357) (lf 7969786166841337839658) (lf 3457357) (lf 3457357))) (node (node (lf 106113677893777) (lf 14227783764) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 134699302060040) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 882780300735184904) (lf 16040960177) (lf 16040960177)) (lf 9060319256))))) (node (node (node (node (node (lf 155653) (lf 9329000472) (lf 155653) (lf 155653)) (node (lf 105563922088080) (lf 136353669906516) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135754527527676485877828) (lf 1130484879725854732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857723101360) (lf 7674755336560062316552) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 79174032212100) (lf 1035944471588290644) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786243596) (lf 9150611975841031946284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 134702523695130) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 7674539170375017906196) (lf 2056413) (lf 2056413))) (node (node (lf 14026940557) (lf 1117009263874179096) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 139646433067066) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 1130522264866586662) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178785) (lf 828750302701420570) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 11543347244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 139646433149004) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 134706147213416) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 855785096081817648) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138823) (lf 13422878792) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 139653278580836) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 24740957921293) (lf 1144040758250029158) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 105560230330422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200349672429617172) (lf 1130500274231050272) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1148555360443678910) (lf 7969786154746709934100) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 139646433312826) (lf 69823350956087) (lf 69823350956087)) (node (lf 761885) (lf 1130512369932877872) (lf 761885) (lf 761885)) (node (lf 3326251) (lf 828752502127362080) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875768844) (lf 15301640246) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125908377182403) (lf 1026937269984641108) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 666607518621007880) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309929) (lf 1071961177267748926) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 94567328743468) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 94564040261676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1130494775867523092) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 828750301761896460) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907278172292) (lf 737304) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605713) (lf 1035944469373550646) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973401623) (lf 1130494776941264932) (lf 5973401623) (lf 5973401623)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 9371720694350722990108) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139650863194270) (lf 954873077803089992) (lf 139650863194270) (lf 139650863194270)) (node (lf 12913288354633530064926) (lf 16443179112) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3359035) (lf 936836690403262496) (lf 3359035) (lf 3359035))) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 125351439925338) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 58830516477995) (lf 7674566185375712411656) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 1071975470918910040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 9060433978) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 954857684640301100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 909391) (lf 1130500273559961622) (lf 909391) (lf 909391)) (node (lf 206716307046488) (lf 891789699013197836) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695903) (lf 954868679756480536) (lf 1695903) (lf 1695903)) (node (lf 169328146415636) (lf 1144050653250650166) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426882073) (lf 1103512761596231716) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 7969786155846221561878) (lf 3178773) (lf 3178773))) (node (node (lf 10604437638) (lf 1116978477548535836) (lf 10604437638) (lf 10604437638)) (node (lf 106115557105825) (lf 1117002666804461640) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 13422641224) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1130500272620437512) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 855785093397463048) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 936859780147445834) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155659) (lf 85771235573788) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 15435874390) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013063) (lf 1103469879031496716) (lf 119311039013063) (lf 119311039013063)) (node (lf 974947) (lf 972852293282758664) (lf 974947) (lf 974947))) (node (node (lf 109960827576454) (lf 126450683002891) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577771) (lf 5100748854) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 1130512368456482842) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 7231844334202947633172) (lf 2007229) (lf 2007229))) (node (node (lf 11879587985) (lf 126450683002904) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 125351037157434) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107586635) (lf 1130534359494672422) (lf 6107586635) (lf 6107586635)) (node (lf 3178789) (lf 7674566195271317061658) (lf 3178789) (lf 3178789))) (node (node (lf 711654513434574986) (lf 125355869110316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 136347495645260) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7305793455477668479024) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 704523) (lf 1204363) (lf 1204363)) (node (lf 6778363941) (lf 16643981418) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 1103492968776024076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 85765531074584) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 109956934729782) (lf 3288719403) (lf 3288719403)) (node (lf 121510330785989) (lf 1130507970812559392) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 936849887495585812) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 10469605404) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 9371846814931498893376) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832803997) (lf 1130534360165761072) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 828759099197227040) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 17046683702) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 1144030862041235540) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 7674521149379438624776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 972885284000301124) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 4630814725) (lf 4630814725)) (node (lf 11208507526) (lf 7379562415175108132908) (lf 11208507526) (lf 11208507526)) (node (lf 100344827939109294114947140) (lf 1130507970007253012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800631) (lf 7674566187574735667212) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 16643981336) (lf 385035) (lf 385035)) (node (lf 1369129474381414416) (lf 125351037157430) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7986667591) (lf 134702523777060) (lf 7986667591) (lf 7986667591)) (node (lf 3326217) (lf 7969714098252183502870) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747780) (lf 954848888547098652) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356162593) (lf 109958276939848) (lf 35738356162593) (lf 35738356162593)) (node (lf 729121) (lf 1130512370872401982) (lf 729121) (lf 729121)) (node (lf 3244351) (lf 936849888569327652) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 12885639232) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 139646433312858) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 6493992579054663139336) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 891817186803892286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122439) (lf 136348770959418) (lf 1122439) (lf 1122439)) (node (lf 11544125578) (lf 1116987273641558060) (lf 11544125578) (lf 11544125578)) (node (lf 13893198023) (lf 1130511268676403222) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 6272568606372032331796) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731789) (lf 954873077803057176) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 105559156588602) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 1130500274633703462) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 972878684648833046) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 1035913683048022044) (lf 18143619768329) (lf 18143619768329)) (node (lf 869299194305052832) (lf 9150611991234194735176) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 59930430971941) (lf 1103512763877933126) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 704588) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1103489669972656136) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 936849886690279432) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85763786211335)))) (node (node (node (node (lf 548883) (lf 11543085063) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 15301640282) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 1103473177566429196) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007667) (lf 6051198665889813790732) (lf 1007667) (lf 1007667))) (node (node (lf 221195) (lf 126452897726554) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 126450682773558) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076869) (lf 137999044902938) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126034063100707004) (lf 7969714097152671875092) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1204243) (lf 125351037190168) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 126450683035706) (lf 12953559213) (lf 12953559213)) (node (lf 104576584816600607743361050) (lf 1130511270018580522) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 855785094605422618) (lf 3227943) (lf 3227943))) (node (node (lf 86871821664394) (lf 139649520484396) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042054213) (lf 1144040757645852748) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 7969624018563054534664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 891809490222497840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 1138778) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 94563100704812) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 134699570495500) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 7969669056758351577100) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136196747268) (lf 11543085080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3154468903) (lf 109958276907062) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1103492970118201376) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 9371900858127027437632) (lf 69823216672815) (lf 69823216672815)) (node (lf 712783) (lf 134703463465030) (lf 712783) (lf 712783)) (node (lf 3375413) (lf 936849888300892192) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638221) (lf 14227767354) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670170696942895236) (lf 136347495645270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 828747002958528520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3285391) (lf 108864000032838) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 116557561364534) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1103496267847827476) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 855785093665898508) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 1035922479140667416) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 7114276918) (lf 12953460881) (lf 12953460881)) (node (lf 5973401685) (lf 1130511269615927332) (lf 5973401685) (lf 5973401685)) (node (lf 3260685) (lf 828752501456273430) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 864776896402423836) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926222913568) (lf 9150539933640156676168) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 138001460822078) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7674728330355460833316) (lf 3408193) (lf 3408193))) (node (node (lf 4228112411) (lf 136352327729216) (lf 4228112411) (lf 4228112411)) (node (lf 1035937878814244998) (lf 1130480481410842632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 7453223270889304653832) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 7674755369545411149892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 1117002668079775816) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 94564040491052) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1130522263792844822) (lf 1712209) (lf 1712209)) (node (lf 1007723) (lf 7969669061156398088212) (lf 1007723) (lf 1007723))) (node (node (lf 3288473609) (lf 116553870311448) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 109956263641146) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 1130507971215212582) (lf 8120901657) (lf 8120901657)) (node (lf 3326231) (lf 7969876227838769135638) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233365) (lf 1035913683316555804) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 116554273030220) (lf 5033730115) (lf 5033730115)) (node (lf 13134568224772871192612) (lf 134703731245130) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293515) (lf 7969849215037097885734) (lf 3293515) (lf 3293515))) (node (node (lf 4362346521) (lf 868428) (lf 4362346521) (lf 4362346521)) (node (lf 44535120437257) (lf 1103496267042521096) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452495) (lf 7453367386077380771848) (lf 140203773452495) (lf 140203773452495)) (lf 94567328481304)))) (node (node (node (node (lf 1138821) (lf 442379) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 17046683738) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 1130500272888872972) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13651140118577370775602) (lf 828743704692031500) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1269899) (lf 139647037456474) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 900825483422728246) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544200349672429731908) (lf 1103473178908606496) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800639) (lf 828752501322055700) (lf 8523800639) (lf 8523800639))) (node (node (lf 3422773267) (lf 125351439925272) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 125351439925306) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1130522265135022122) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 7674728324857902694426) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521691) (lf 622646) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926681115941660810297348) (lf 116554273046612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 828743704423596040) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424613) (lf 909831590682116158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 94565113970732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1130485979774369812) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 7305604284502109274124) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 13422362648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 7114162230) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 137999447556128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 891794097059708948) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96114251522628260181950494) (lf 105560230543424) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1040415) (lf 134704134553680) (lf 1040415) (lf 1040415)) (node (lf 3506485) (lf 7674728328156437577760) (lf 3506485) (lf 3506485))) (node (node (lf 6936696433977169445004) (lf 15435874362) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687899719) (lf 1117019159478976598) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930564976683) (lf 693629116385280008) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 111063023288394) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 105557411708939) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 8412616112101741101100) (lf 58827831894059) (lf 58827831894059)) (node (lf 647243) (lf 1130491477466808342) (lf 647243) (lf 647243)) (node (lf 66528440295513) (lf 7305793435686459179020) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302667) (lf 126450682740760) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 126450951569462) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 1130514568150859812) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 900805692481929244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 109958277021768) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1103496271069052996) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 936838889426518052) (lf 3178821) (lf 3178821))) (node (node (lf 516127) (lf 13422477384) (lf 516127) (lf 516127)) (node (lf 44535120453701) (lf 1130491476527284232) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 7674593206973476683784) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 972885278631592004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 9329000524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 94565114265644) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 1130493676758532122) (lf 14027448521) (lf 14027448521)) (node (lf 1007725) (lf 828747003763834900) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 136347495530520) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 6040420410) (lf 16644571321) (lf 16644571321)) (node (lf 14564360392) (lf 1103492970520854566) (lf 14564360392) (lf 14564360392)) (node (lf 3244315) (lf 7969903249436533407766) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 11543167020) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 6040502348) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 134704133898320) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490125) (lf 855785095679164458) (lf 3490125) (lf 3490125))) (node (node (lf 864779649745649808) (lf 14227816532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333810761) (lf 137997836943368) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040730801) (lf 7453376393276635529224) (lf 16040730801) (lf 16040730801)) (lf 9328754712))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 105563922071696) (lf 139652204838996) (lf 105563922071696) (lf 105563922071696)) (node (lf 114912455614661) (lf 1130485979237498892) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973613744) (lf 909801898499457032) (lf 15973613744) (lf 15973613744))) (node (node (lf 900799099506311300) (lf 116557561544788) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1116987273641803820) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 138001058578458) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 6051252713483388846100) (lf 2056381) (lf 2056381))) (node (node (lf 10805715081) (lf 1144030862041055256) (lf 10805715081) (lf 10805715081)) (node (lf 34638576115755) (lf 116554273030202) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869899) (lf 134701315325990) (lf 6241869899) (lf 6241869899)) (node (lf 3211553) (lf 7231844337501482516506) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 116559775957036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 125351037190220) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 138004682096744) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 936849889374634032) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 1105996) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15435907174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1103489670241091596) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 7674512144379207122956) (lf 2007219) (lf 2007219))) (node (node (lf 42333143965709) (lf 1144040757645852683) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 1116998268757737526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510599237843) (lf 134702523744288) (lf 121510599237843) (lf 121510599237843)) (node (lf 140204511772862) (lf 855785094202769428) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 14161191059) (lf 10469425180) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956079) (lf 1144050653250650170) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 1130514568956166192) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 7231862355198526914592) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397525) (lf 15435874358) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377215173) (lf 1144030862041104468) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 5903633718300100444168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342697) (lf 891820490707484740) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 954857688331354156) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 94565114003500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688525) (lf 1130496974890811412) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147495) (lf 7231844329804901122060) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 15301640216) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 116555346772022) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 1103475378200330276) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 7969687076654419230742) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747794) (lf 864776894657511452) (lf 116558702747794) (lf 116558702747794)) (node (lf 139650863194270) (lf 109956934762568) (lf 139650863194270) (lf 139650863194270)) (node (lf 761945) (lf 134706147819630) (lf 761945) (lf 761945)) (node (lf 3391803) (lf 828753601907441700) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615890572) (lf 12885524544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768226848774) (lf 126450951569498) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609034) (lf 7969714090555602108424) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 130854232637544) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 9328869434) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 94564040409132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 134702523662358) (lf 14027448523) (lf 14027448523)) (node (lf 136905775325369) (lf 936825695286984716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927828394321723526) (lf 1026926274868150296) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 20669825044) (lf 900825483422728250) (lf 20669825044) (lf 20669825044)) (node (lf 5973385289) (lf 1130534359360454692) (lf 5973385289) (lf 5973385289)) (node (lf 3195157) (lf 855785094336987158) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 1144000075715411996) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288670369) (lf 1144024264971337800) (lf 106115288670369) (lf 106115288670369)) (node (lf 1035953273856082082) (lf 1130514570432561222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 134702523547656) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833839) (lf 882806691161735176) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359103) (lf 972891875701358672) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 85771235803164) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 868438) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 1130491476795719692) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 109960827576452) (lf 9329000534) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915460059301) (lf 5771837494) (lf 103915460059301) (lf 103915460059301)) (node (lf 116562394103954) (lf 1130514567479771162) (lf 116562394103954) (lf 116562394103954)) (node (lf 1941725) (lf 7305631310497920057364) (lf 1941725) (lf 1941725))) (node (node (lf 14027071633) (lf 7114244120) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 136347495612474) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107586587) (lf 1130500274902138922) (lf 6107586587) (lf 6107586587)) (node (lf 3309861) (lf 828753601236353050) (lf 3309861) (lf 3309861))) (node (node (lf 711654513434574986) (lf 126455380754476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 139646433181772) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 7674728336952530599984) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 1138774) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 17046683754) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 1130514566540247052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 6051207673089068548108) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 954848888546885656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 109957203165238) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1103489671583268896) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 972878684514615316) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 116558702215196) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 105559156686912) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832795804) (lf 134702926594110) (lf 14832795804) (lf 14832795804)) (node (lf 3244337) (lf 855785095008075808) (lf 3244337) (lf 3244337))) (node (node (lf 88521223348365) (lf 12885426234) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276696404162) (lf 9372062998708729348180) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500738633) (lf 7969669054559328321544) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342701) (lf 107764488405060) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 864785691555921964) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114897932) (lf 1103489670777962516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798679) (lf 828753600296828940) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 17046683672) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 136347495612470) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839052823) (lf 138001058660388) (lf 5839052823) (lf 5839052823)) (node (lf 3178765) (lf 720658410730946582) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1035913683047727132) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 1117002666804346952) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 663585) (lf 1130514569895690302) (lf 663585) (lf 663585)) (node (lf 3277119) (lf 972878685588357156) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (node (lf 127007486173379) (lf 1144050653250650202) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315742821) (lf 828752500516749320) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 7674737355146901635140) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1237127) (lf 139647037456442) (lf 1237127) (lf 1237127)) (node (lf 94569476931722) (lf 1144008871808434220) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 1130512368188047382) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 828744804740546580) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288473613) (lf 109956934729752) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 105560230330426) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 134702523793446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 85769021243420) (lf 48930482233367) (lf 48930482233367)) (node (lf 869298094524989600) (lf 1035937872572366920) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731139018789) (lf 1130534361642156102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 972878685722574886) (lf 3457353) (lf 3457353))) (node (node (lf 35736342732825) (lf 737356) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 972878683709308936) (lf 17114718439) (lf 17114718439)) (lf 85771235328024)))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 15435874394) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 1130494775330652172) (lf 119310502109321) (lf 119310502109321)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 352267) (lf 126453166162010) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 7114014774) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076821) (lf 1130534358689366042) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 720657311219318804) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 136347495645208) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 7114276922) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 1130512369530224682) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 882806692369694746) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 475190) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 136347495776332) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 5534689829625983565832) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 936845486496284720) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 954857684640120876) (lf 125355869642914) (lf 125355869642914)) (node (lf 13826089098) (lf 137998105378828) (lf 13826089098) (lf 13826089098)) (node (lf 1859763) (lf 6272586616372495335436) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 442392) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243499) (lf 1144024264971190326) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1130514567882424352) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))) (node (node (lf 1946361877) (lf 126454307012636) (lf 1946361877) (lf 1946361877)) (node (lf 96111964126363120197550110) (lf 105559156768832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1040471) (lf 138001998348358) (lf 1040471) (lf 1040471)) (node (lf 3391797) (lf 972878685319921696) (lf 3391797) (lf 3391797))) (node (node (lf 121506840682637) (lf 704570) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 139646433181782) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843598311496) (lf 7231817306008113594376) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 9328836662) (lf 10000375941) (lf 10000375941)) (node (lf 25841543503907) (lf 900814488574951468) (lf 25841543503907) (lf 25841543503907)) (node (lf 663631) (lf 1130517865612050452) (lf 663631) (lf 663631)) (node (lf 16712130791) (lf 936849886958714892) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 116553870131224) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 139646433181750) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106603593) (lf 1103490771363348516) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 7231862349700968775702) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 8412580074508629049372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691421881) (lf 9371900862525073948744) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 882795693897973796) (lf 3440961) (lf 3440961))) (node (node (lf 253979) (lf 139650862661696) (lf 253979) (lf 253979)) (node (lf 1035941177416278150) (lf 1130484879457419272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 738665112659066888) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 909834883848290372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852209157) (lf 116557561364556) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131661) (lf 1026915279752052780) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 137998776467478) (lf 5436465225) (lf 5436465225)) (node (lf 1007707) (lf 675621314945531924) (lf 1007707) (lf 1007707))) (node (node (lf 5435957257) (lf 5771984920) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 954873077803057210) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1130511269750145062) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408153) (lf 7674737329858134196246) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 9371981903129110954012) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 1026937269984591948) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 138002266128458) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 7674737338654227218470) (lf 3342667) (lf 3342667))) (node (node (lf 87045020344130017658339344) (lf 16643981388) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017630414) (lf 7674728314962298044424) (lf 139654017630414) (lf 139654017630414)) (lf 9328574488)))) (node (node (node (node (lf 1204357) (lf 1138742) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 134702523580428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 139647305891930) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 105558217064502) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 1130494776672829472) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523735103) (lf 828753600833699860) (lf 8523735103) (lf 8523735103))) (node (node (lf 5570256915) (lf 1144039658134208536) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244535) (lf 126450951569466) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869853) (lf 138000118644778) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 882790196339834906) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 14227767350) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943860034904068) (lf 1026937269984608340) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 7305577260705321746440) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 936853188446388286) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 17046790270) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 1144008871808253996) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140427) (lf 1130488178797658132) (lf 51132727140427) (lf 51132727140427)) (node (lf 2007269) (lf 7453178237092054122508) (lf 2007269) (lf 2007269))) (node (node (lf 702640716170477700) (lf 622616) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 139646433067062) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 1103512761327796256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7674755343157132083220) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 774704902915325980) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200686117023) (lf 1144019866924826688) (lf 140200686117023) (lf 140200686117023)) (node (lf 8523571287) (lf 138002669437008) (lf 8523571287) (lf 8523571287)) (node (lf 3522869) (lf 882793494874718240) (lf 3522869) (lf 3522869))) (node (node (lf 8117288054694580748428) (lf 868410) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883331) (lf 1144040757645852758) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 828750301493461000) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 972891881070067792) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 9328754746) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861283) (lf 8486403088396713525292) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 7674728317161321299980) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695883) (lf 6040272920) (lf 1695883) (lf 1695883)) (node (lf 12013813906) (lf 1117019159478976566) (lf 12013813906) (lf 12013813906)) (node (lf 5973401625) (lf 1130517866685792292) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 9150485866255372320796) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 1117002666804428872) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 1103500669115629636) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 13422510152) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964805) (lf 1130493675550572552) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941677) (lf 6494019600652427411464) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 7969930297422576746566) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205138888510980100) (lf 139647305891916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1116987273641672748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 1130494776270176282) (lf 14027399313) (lf 14027399313)) (node (lf 1007709) (lf 7231817312605183361044) (lf 1007709) (lf 1007709))) (node (node (lf 9731940489) (lf 139646433067032) (lf 9731940489) (lf 9731940489)) (node (lf 16644571321) (lf 125351037075514) (lf 16644571321) (lf 16644571321)) (node (lf 16644776148) (lf 1130514568285077542) (lf 16644776148) (lf 16644776148)) (node (lf 3293467) (lf 7969930271034297679894) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 11543199788) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 125351037157452) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 138002668781648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 909828291207708714) (lf 3178833) (lf 3178833))) (node (node (lf 88521290514576) (lf 125358553464916) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906513073) (lf 7674737322161552801800) (lf 15906513073) (lf 15906513073)) (lf 116557561364504))))))
set_option maxRecDepth 524288 in
private def p34946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c404250ff8dde43f63e286dca1f71b7c8168156a1f31ae439950f783ae076c62d471d80120f0a005c2b3058e426c395800b00ce01ac3568c6318de1c7481f82630b8631c287ac095012e3202879c0fd01ea2fda878c09b035e424a877c7d50dd543b602780c0a18f019c86350eb80ce0104079816d21d301ec0699097a12e1b0a66accd5214142c621b8cb6a14301c412646b18572025c22f85c314fa098c38f86b10db6034c07c851118f5317e01990bd006e03940f4843b18ca317c62d8c7104ea170c2888a7c99ab1a1c341809b21ce0a8c010809b0d06181408280c0903333545ef83e319b11be615c80971a4e337465b827501f2119484d423f8d0e1a0c40c86f90136428411f90b10546439e10e8270a1cb160c1e450e38cf60d6c1a1423f8cf608fc0e48348847f08fc69690b18cf642c41a1423fa142343437c809b103209cc343868305820a8c1388033217a325c04a909121c603e411f50e3855e01a433d909b06960d0a850c6f92142065c02c908921c3026c05f50b5a16a1c4286fd091213543760e98156a1a306a486050a1a14208fa864c7d50e21428637c8819053234b41488d2100b24224864901b17fd1be637c80dd21b91be661d881921b2432c66080ed01261a1c34186f91a420aa486890dd01c207a40f38c79192e066c850816d02ce437a850c0672122428486280d3056a093468650dd9032436433d90dca1bf31645ff805d2085434640c90d90cf6434486ed0b10689434661d881921b2432c6608033217a325c0cd86f91a421a1c34182a9042a343415a8069006e03b4850809301ca07a421d8c791af6424408d851121a1436e3eb86fa8df330ec40c90d92196330407690a1012609cc33d828704e2339c0198037008e42f464b819b015a1b3c35686f921b60d1407281e9087631e46bd811b0a22061286dc819216243663438683054e0aac86ac09f21a9435e15590d5842e09c2869c7d50ec543460c280d3219f1bec866c7d70db5432e0f1867b06be0d1240cc8191a91431608d80672189430604e8190a12b42540cd809b187520668578d210cf62064012802700da035c070907517fe0d148528c9706b6330484a90c91a59206633d90a5103234b41ad834501b20b5a40cd0af1a42206413a8ce704ee30ec02c809b198243045ff90c9032e422405e50c980ca03e485082ad012e430c0f481e718f2325c848816d218f046c06990c58db61b7435886b30df61bbc0c2853102b1430e33d8348a183016485fc0ff010942f60f39074a17704840af47178de21ed438b50b982ae01ec85bc6eb216b1f5436150b38fae1b9a858c35b1a9142be04f826ca15b1ae438c50ab8a2242aa40cc67b10320d0a853c04f010920666a4834b132225fc40c826d1a42097440a88171316429c1ae835b198234b407c909b08a210a4855c4371af542a638c80d30d721b82853d0a1047f33048528d48846f08dc010823ea14b19ec1ae8342a147105c04550a18392072c0e68c9718f2427604e909ca13f083c122509d8252065284dc2c72133034c39590978faa1b6284ac1970332066c62c8c3b2127015c05e509188c21174847cd6f207e35ea846c67b01c20d22845d08319cd422633d908781b20d22842c07121070854126408b80da022a840c6830c62188402980550afd41fe039837d07a941f6011907b806e08d283cc05520151f663ec8680a0ef041c0425075813a06527fcc6451ff11d0e2f786a48d831b043a15063a0c61d1210fc21f044218ea334c63d09f219a2839c78d0cc61afe35f87d0a0e3190434a505ba0b61d12837c2e320db1f2439bc7dd0e6d41ae3e486628d7b1f2c35e875706a141a6356877f08f5419e10c8038a0cb07d41a947538ea61d063f487408fcf1f9c831c7e90e691ce6171821b8d02086c39c506182aa0bda3e0c7c10c391e263e68788a0bf19ec32a86a4a0bb0d6c30347918fd21e4282dc7e90f8d416608682d6a0af18f433447038e0641563e68738a0a70b540735051806600d42b3426b844a09aa827c3170d29413631f85790d1e12e2825c4850939412600f80350761411e02f83b8a08b027c10b826a84d3085c1478268a08701b4820c109010940fe050846d070a10ea81ed03d1c120f9c700503da06a382c1f58dfe8003001c00082af048e40ee16490398e221f54395503781b603940ff503587fa0f94701503380e60f42818c06d020e021a817c769205b1ed4378502b81be038c01c50298d021e7410dc7cd0fbd086610c821b0c75409e039846d07a14096036810f204710640435021824e123a80fc10703c207fa80ec107203701b40425019820e01b420b8086840f04840a24201840e0364100466f8c7a19ba80bc63d0caa19b280ac67b1649404e0368109011140462888bf2886b02841bf8434a01f11a4039840706fa0f4a806c06d08d2103c1e9500b80da042c20a8086886b119c21a500988d2103c1e850078d020d443ed87dd0ea94016325900389ea198a800c3190d293ffe3f487d89ffb19842b987c90f371f743cd428185021c9e34087270f761f8228ac6770a3a109c28a4ffb8b323fa27fcc6610d423fde3e387e90fcd3fd632484e50cc5063e098818e9fe718d4316824d0b453fc632586629fdf122c24680389fdb198c30882e09fd719e416e831f061d3fa610e8252880b136c23c83bd0809) (ReplayFast.packedGroup 6 0x9cc6128033015a065c0c9522983ce077c656816d01e607240329229189a045c0ac84cf1a9a40fc6a7809924571174069522983ce077c65680f30392039406e80652342309404980d308ba10dc6a752279a460bbc63252258cf6465a911c11b03a6025c18582ef030647cc88186fca19b006406990cd0d5d1c8e3ca8722a443332c86a8d0ea43b487464b51fb842e47ea90fc06f02c548761858d20a43710ec693521980de048490847618f8a1d8290bc217054d48560909190a42701bc908c1e102c1483e37183c7241b1d443b6520b81360a2c136506da0da46b289ad13501a5482610b8234a40f1b6c06950cf8616034c8678182a40b0d9c18251a581e603ac64f91a5182d480e08c811718fe427463052019a1e0c2c69151ff8cf60d0a8fec09f21cd30860cb819b23aa30828fdc09f050e09ba8f2c16923c947e632d8300a3ef019407580ad00fa47d68bd86d2a3e7046c0ab51f1861609828f7c09704c147ae2f886310c521a0c8f54191813a1a1c34282d701b2040c0c891eda0ea048c0e351eb8b3a11a430051e98d0e1a0c13882a88e8f1f743a351e780ca03cc0e681f702ae440c38451e582e631728f1c06d00a241da8f0c2db20dd477e3c291dd8ea21b5a8edc07308d20df41e851d9807a01046058c7d23af040c14c82d6a3ab026c0818299227d474e3e58756a3a30f8c64551cf8f2a1ada8e6c69f18f1472e33091c98d021f243ee87daa12f034c84b807ca38f007c02781c7032547168e28c5d02f22f628e2c17102de2f728e1c0d901c2250a8e0c06f0242058a35fc6bf0f1946fe3228660a37b45c46764721a2061c828ddc5e30c051f2e3e687caa3731b8406951b79912427463550038c8a400a8daca190cf628bc29f8a0e8f0f1f743c351b385b60b8a8d8c2711a252a961a58aa52362405258ec5a916392d06034909f048a44846404aa58cf62a9418f832f16812a9633d8ae306422a928d8c325152d46be84f8325059546b616d82e0a357353c22f8d56a353027413651a787f6010c03f51a583be434284ec1e52139468604e91a0a347027401e803f184a31348d0c123035a064a878c10121e11b9e37387d70d89467e64085c3191d464e0299192a33b40445ed47458cf60d243a282c103c644128cdc46b01cd466615682af19d545be0338be31a3e345c0b683ef0105205e230845d22dd1d1633d88b50e8a205c8cbc1e70691205e4c5897f214a1a1c34281c1124a05fc6218817232b03fc8994745916a262c4bf90a50d0e1a1440a874500a2015c40b81c302fe249240bd0a50cf62f6c63d816d069207a462d4815824642f23a2c2c1214a464c8af8135102a205c4c5897f0cf6265418e867105b60b8c39a87e90e8a0c3c18882ad030215048a2509381b203748494c43988646546028199181546560d1819b187d310e6218c7b033e303a8c9c06d0d0602140858608a32301bc0f4815ea21319ec88485f6a31f10ec8c6c4670c09462e1609154a2ff098c06990cd0e3d453e8bf914f18354626036903f1ae2042c207808ca2eb346481f8d168d5b01a415980d30db21ab4395867b22e9461e3e28714a30b318c6238be3230705a40ab518181ea03bc5ea517f84fe09dc664517d83d245e28bdc7c50d8d45e60378164a2ef2fcc81f8bf0a29701a48a551718cf645c40f48348a2e31ac46308067047e45c4159917719d6027c1368271221e09cc0198c9f217a03e40e68c7f012a45128bbc6b118c2019c11f9171056619ec04b90a5193e03e40e680d30db21ab4395917586860d2c165517382da07da8b8c45f08c645be67f903f19f545b603380d321fe05728b2c115023645928b5c7e90e8945a60878204a2cf03d407790f3223a2f528b2d0bd18fd458e0728348a2c3028421b515f81f203d45ee515da0da19828adc09b0181455e8ab86d0a2b31c7c8abc72d059145563418602a2a713145d95151832e06128a7c275182545360289030a29700fc03d514999fe16346b351478fae1b428a2d0990591450e63f8c8f0b1a40fc6464fff8c3a1a047ff87bca283041489fc059017944f60f490c2a277103c04350fda1fa1c5289cc069223d44de0e5819b01a602bc89ac6d90faa1b3a899c09b009e02f2898c06f010e44be3438685009e01440e2511d88ce4472896c45f08c6359a35dc76d01a61aec37146b98e221c6435686b90d861dac38e512b8dba034a359c0d30db21b7435686b30d861d9c38ec71d00fd44a606983c30dba449e3e28766a24b1c643ca876aa24701a40358cfaa2430824138511f841e091a88ec09b086d4416343867b2209446e1bb84cf079144660198270a22f4344652511588be118c889cd27207e3492883c09704ee03bc0054cd5822a046c85e8c808d6308fc66a86b1220d4446646903f191d443e33d910d83c60d22885c07b000a055a884c4512135317e05682c70da21cb63eb872c9287014404246f98142119c07346b1a1b242bc03886870d0a19ec8528343069209341a580dd01ca07240f38037041208540e1843b18be1ac46528c83183a332c6878d270336144413d89428d63019c88486f90d6209d413b8c128df3019c37c51098d0e1a140e18c1b199232046518d1904fe066c288894298bf07a406e90af18be318a66ac07121063352883c6870cf6430c0f1910586de0d0a87dd0fb01a5440e3e286eea203)) (q (ReplayFast.packedGroup 6 0x33de33d8a9b0a7e2a3a383c6c7019a039406e867b18fe327c8878cf50e0e1cc42888cff207e10ec67d8037099e09c4675830b151e0c9458847318cf648cc18f832516351c1e3638c9f102e443c67a80cd18fe02540e480e501ba01943988ceb04e209b401b8273087633fc2888aa105a233b407a8706954319ec5508b3f065e2bb2398c6c7193e443c67a80cd18fe19ec185873115e630fe5768aeb8a7e2baa398c6c7193e443c67a82b7102e07e43988ced18430d9c6794731819a31fc04a81c901b2037403280f5213609cc13b8275182e44fc66246c7a48e479c363873121c633ca398d1e7248e1b1c8b2816d01e607b40e480e500ca18c4314867b19da44148b885f71a12168c375808300f648fc1ed8403007600fc67b8d05188a0df425a83b08dd71b0c3ea86eb24ad1b1e0b680f300ca308492d8c3f0e121c2c3e287b50d8e1bbc38a873100f605b40e48065000a05640b680f301ca0384032808307b6431491082b5223e133c2c183d71a4943160799258987f30840b680f3039201940fb8197187e1bac3ea86c30e5601ec01d803d218a496615782caa18b036406e80bf183930fe0e480f302da07dc0cb925b019a019492c8c7d218a056408a8117187e01740a1525b984205b407980cd01ba019492a86c30d8e1f543e286eb0e5e496c64182af058e09cc13a826d1901496e0e492598236495e0ac90c58cf614c46a1c537143930860b680f3019a072407280e100ca438c64380950236308466780410416495436187d50d561bac00c815906e2133c262854f1a6e350c69f840d07a130860668c87012a05b407981c901ca037403291fb1842344486282b501a6117421b8d3aa4ab0194020807aa4a70b441b6433786160cda924d17b0e5d491e33d834b0686479a901c0d901ba00ec01e80bf184946c606e8209041e46c28f3c1ed029e03340f551e581ca036424051a58332066c6268c2500ae02fa8d0c03d033602b23b1cd2123f6339a38ec5f71a590c8e07280dd086d03360e480e501ba079c0ef80cd0e3a0c8c3b191a519ea327c923924919d646a41388273006600dc0c9843b032e33fc04c91a1069a48cc67691e524161ed460b86d5015946860b69247234a07dc8f3870b24061ed462286d5234202b460b5251856e0ab4691524f8bfa49362a78d50a49716642fb43238e3a03340ef81e70392039406e80650ec6469467a8c9f02da205c923924919d646a41388273006600dc0c9843b032e33fc04c83230fae1b440568c17241633b41a687078562426a191c6db0e0e034c19181f6a493033492388170e3a077c64f816d03ce33d48d281c900ca025c15b90e8a48f00f401f8c172342311291fc06500860fec03e476381ca037433d876321cb11742328461212217dc2cc8cd9886e359a3b1c71d03be079c0328cd90ec61f5436190e5008248fc9238caca47f43940208cd90ec61f5436191fd0e3a077c032923f1946491e079816d00f5490615f8d20a47f439466c87670f8a1b748da81df0392019403a8097056e034c079915f01ee329465c923f0b8617f466050e599b21d9c3e286dd03be079c0e48065248649146688c9b012e0adc07980d2a1070d341654cd98e3a038492090e52106206607280dd00ca01d466e903f087633641b8837f099e20641e05245a3fa490c66450e5a48248fa129c0e501c203746a7903f0876353401b8371099e4394129523fa3fa1c740ef81e70392039407080dd049a00dc21d8cb71a9e346404b923ea48347f438e91b503be079c0e480992482170c6898ca3057e490c8758cc8a487038484152418e3a038403292412486160c88d908b0b32420c66c508b81c2422a921c0e501c219ec12985f7042a339a920c09923fa1c740ef81e70392039433d92410bee02648fe80650b06446c2cc8d4d196648fc68b52419aae3304690923f856e43aa636c0e501c20374032903f087631bc01b837106fe094c6368583247b0f8c1e1471da13a48a40f38c6b019a31848fe8c63056e077c62e80f30392019404b80d30dc21e543db86dd0f8a1d9c36c87d50d8646d407280e101ba1c7463c85c318e210ec01b91212477160c127471d81ca019433d85f70b32160c6378c7707de1c7291cc54f18e5448634f85eca217448465150b980ca442c3ca8719048a004c00390b8a217019436586f3221548de2329090819b033433d92370a6626b287ed0fd049148de06689a2a46b14dc56b52338cf62b5c1908a90a46332dc81f8cb2a3cb1bc40e4806502da14c40ad485d81a60cec36f87b50e9d033606681df03ce427403286870cf6317463580f3057647941b69227069a48c442e832f10e548c684e81df18ba079c635834d24520724917c0d30db21f5439582caa3cb427491481e718d60aec0ef8c5d01e646d40e480e501ba019491780d30db21f543679231180e00f491991e5187a048c0c98197015e02b41398437235231c463184430b8631cc2fe8c78a46742749188c07007a48a40f38c6b0576077c62e80f30392019491790e8a463427491481e718d60aec0ef8c5d01e60724032922f01a61b643ea86c3234230f401f817300f548be04b809318c648b69058c06a45311742308c71207e31ba066c1df03ce037403282ef234632b4079816d00f61b0c36287d50fae1b6437586d12452033415782b51a46344c8d4920b04e2) (q (ReplayFast.packedGroup 6 0x1c7c37d80e501b20374185820f04c209cc84a90ab030d058e383832303c207a40e480650d0e19ec232816306da067442e809501a61b743e2876705e2273464f8cf519fe33b434f8aa8939b273434381e903c20db406e867b0412082c8d8827124421a7c6518d1915530d342888b3e939b11940e48065012a1a1c0f481e106da1b1c2c68b3d0d3e2aa44e68cb70a221cc259ec58301ca038406e8d4d1a2609c401b83d895531a7c4e6834d10e61cc24e6c09508ca19ec59f913f10e71444693485d8d0e0c8c0f481e106da119406681c90cf631fc6448c7b19061a7c1a68873227d067619181e903c2058c23280cd0392025c0ce8c7f191231ec641834d227d058e2328707019a072407280dd00ca058c8da8c7f10ba43d4640919f01a6170c81f843b0dba450c646837106fe1f1464587672479217606681c901ca038406e806504e2482c01b82091816024c01e80d30d8e1b642c1858d0faa323417ac6c305e9058e19181e101c203740ce885d194609c4019816290bb119438381c900ca025406986dd0f8a1d9c0ce82f10db21f5436186cf064607a406e885d15521a7c4e685111a3209b49058273234230ba554c09501ba344c136920b04e6468461249cd8e0e0c8c0f080e501c218c4314854d0a9e273468b8d1d1a3610342cf83d6939b033434386850cf6482c8fd81c312e607c40cd92551825217623287070392019404a80d30dba1f143b3819d05e21b7c3da87930db61f5c3b9832303d218c431486710cf60eec2d3885d19ea33fc34f851106ee10cc58d85451792156c2dc8309099a13242a48ffe90bb11940e48065012a034c36e87c50e2a03742c6850904e2082412345098cf6344c68c869f0a222f22178c0e501ba0194212843b006e0dc41bf82711a2a33ac1789174833b119438381c900ca025406986df0f6a1d3c36d87d70ee61c7c37d832303c207a407280dd086e0672178c58d2479067604a8465039219c433d86ff05e233d48d88d4f0a22170c58b8263179a10c4219830d0d320672178c6710cf61a7c1858b1b067a2c94288850f0a1217042dd8cff05e20ba47ff46ff8dfe32b2383c32303c207a406680f301ea03ac07b8c7b195a33046528c0f1972482c88e8ca30dff32dc1a7c30b0b86144458b432385da03340e480dd00ca316c6308095069e48a41918c6304e200dc37f8c79057a1c1c36380f501d648b4632470781ca03842c1858d07b231ba37fc2ed019a316c0728c6124520d3c04a81c900ca19ec2fb85830a861b1c15d82af18d6319488785fd24723172363d0a9048d0c8e176922918c20d3c0668c5b012a072407280650cf60ad41918c790bee160c12387190f2a1b84069854381ea03dc63285fd18e50c8e1768c61056a48a41a780cd18b602540e480650ce219ec1918c710a22170c5e68b170d321a7c1868c6b221e317407980d30db61f5c37d871f0ee6098c2188433033b176400a837906f63ffc0ce8184869f0374104820f04e2318a176c70705da0d3c17789cd10ba150c075831d029e03340f5811b05de0aec07280dd00ca19ec363830b0676092412285830412082c2fb8271244233246908c1b0d3e47540fc8aa88677072438c87150f2a1f14379874d02ba14dc19d454385de273408d809505760c740a780cd039201940f586ff0416091438c87150f2a1f1437086f30e9a034c0ae85430675217638382ed069e019415d82ef01ea2cf44e68095019a072406e86c716821a7c232885c9683437c90e827304d92cf6072867b0bee160c81c8248939b0aec06681c901ba2d0438c87110e2a1e543ea87c50dc21b2c395874d06761a7c64b89cd190603d416549cd819a072403285fd1922325407b84570802034c001807e8dff19ec363830b24421bfc1b38aa10a662aa237fcd1123f6333a363ccf715210d3e066834f19121b1c6568707029e0bb48b88d31220e1bfc6ab80e50cf617dc3188629139a168a37fc0cd191202548d8814f0392019415e8465227e489c8f382470e321e54370876b01a61bfc0758d4f184a14449058b3d2407170c68951e78b1a35344e6d03f1a9e14444e6513f857a019407a922ea20f033464480952362072406c80dd00ca07e41b3922701ea0abc8b28d5708ca426c139826d1a26441c13a8c25227e33428b2c2af01ca19ec2fb8583048e40e681c82ca869f1b1c1768707221e47fc1a782af056a3294651910b85a242ba1a7c0cd18f602540e480e501ba019433d8cab06b6329407a834f198217dc2c182cb0e5e1f1438a8247223e442a35bc27119450d3e65284650d590bb636380cd22ca0bb4644910f18f50bb60a786c722ca0d2c38380e501ba47fc8b882ed055e0ad415e92271a26355c138920b006e30942fe843b1aa2353c221851113dd0bd61e983db00fd0bb68b882f505da46c408d80650d6e091c38c87950ed61bfc6a7845d0a220d3a37fc0e501ba40fc21d8d4d06e2133c23083c88d6f039433d85830bee355c2c38d54869f02540e480650ce21b8435b86ff01a6061407a819724060d3c00c875506f20dec3dfc7dd0f7e18728b8d1b102360724032867b22e2091438c87950de605742678d4d207e353c2889234a2e3039406e82af056a0af46918d131aae09c49058037184a17f421d8d511a9e110c4ce51658e0e0bbc882c67b135a431619089969a0b083c185827304c1) (ReplayFast.packedGroup 6 0x84600580cd042232248718c868423002c072867b0bfa17dc2c181c905e635546bf81e303d20fa465e821118ed0bce00580e50cf617dc2c180cd02c647f487a81c901ba01941f782f318da32b40f08c6b0236133c1e387650fae1bec21b8d311a9e0d9c2889151040131b600590e303c632aa179c3ef0016039433d85fd0bee160c0e4924d03d20bcc108c11b04210bce0f6800b019a07ac8718c68842745ec3c1421180ca05b4109400b82c603340e480e500ca19ec0058c830422348c0f181e90d62329463285f70e3a05b408d85831a5634941f784610427133c0ac902f078d08460b1800b01ca037410891151a5a1c74692845b086e349a108c16323fa002c68782b7019a320c18590f50392039403286710cf6034c36d87d70df61c7c3b982f31a4a40fc69386b30e3a34b42e18b25162e099c132842f0d36142c2898213042231762ec8ffe8e3b19ec92546b3856e0c2c00a8017031210ac13342f3819a058c8fe90f50016343c15b81c900ca034c36e87c50ece039406e8d2b07de0bcc1e1837106ee486a179c0e50cf6160c2c2871c85db00dc1264253899e1a7c588400b819a058c8fe90f50392039406e80650cf6002c2fb85830b32094c15882ed03c20bcc06986dd0f8a1d9c3598aa518ee446c2678d7707920dc421d4aa587de09e2359c0cd02c647f487a82b10392019406986db0fae1bec0728c8d1a2e31bc185811b03121444268d1611acd0bce07280dd08c2117466c42ed84a60ac4072867b0016058c2fb85990b060bb406691fd21ea072406e8cbd19660fbc13c845b216109e603286b284a7002c0b180e50cf617dc2cc858305da03348fe90f5039201941298ca3195a32f465982ad03d20fbc2308c5d01a6133c90742538016058c072867b0bee16642c180cd23fa43d40e4806503c2078c63583231aaa35341f784cf08c21aec1e3400b85da03340b191fd21ea072403286710cf61ac4191825304f2058c8fe86b106460bb406686870cf60bcc232800b18f6328c1b6830b0d3e2bca005c1630d6247f4191827905e61a7c066816323fa43d435883230392019406986df0f6a1d3c0f082790672002c631830b18b5002e066816323fa43d435883230392019406986df0f6a1d3c13c83390db21f5439586c303c20bcc343868300164914921804105460b1c03d914f02d243c4623400b819a058c8fe90f5039246d412d800a85e703340b191fd21ea07240328d212122034c36c87d50e56422c13a82c684f3058c8fe86b106460bb406690f50392039406e806504f20bcc64b8cc1243a078463c811b2122034c36d86dd0fae1f1437d8767031214446bd903f087635bc1b8837f099e0f041f18d6485e70194066816305da1ac48fe832304f243d40e480e501ba2a9426885bb0b86170423280d30dba1f143b3869f05e631ec64781e1207e10ec62d8c8d18270dc41bf84cf23a20f02179c67b06162c6c17680cd02c647f487a81c900ca19c406986db0dba1b7c3eb87c50f6a1bec3b3874f067a304c0f082f30236060c28f82eb09122c42609d1fd0d0e19ec341924319360a8c5a0c27514950bce0b18c6d18e10bae17982eb1ffd134687a81c90ce219ec6518c8108ca07840698c630db61b7436f811b0d3e1f5c3e287b50df61bbc3c984cb22ea133c0ae831f1621132e34f811b0a2216fc2dc8189030a1514184852509a2132c7ff4279a3fa43d40e486710cf6094e6568c891aae344c0f0885d18d6034c08d86db0fae1bec38f877304a6170c288843306f206142188bcd002e06241bd852b0d32098c18682791ffd094e0e4885d01a61b743e2876704a52cf6267916c948344b46b7845b1af5205e36c80d28e0f44746a746eb869a0c2c52042ed82c6039406e867b21ca1a0c30180cd02c647f487a81c900ca0bb4191924305e10c8e92882b11a250bc606991450db21f5439590831a2609d466842ed82c6039433d85f70b3203348fe90f5039201948ff834b05da0ab491742ed82c607a48fe81c900ca01d46318cd502da1bac8b74163819a0724032832303d2078438382ed18fe327c67a8817012a03cc06986d90faa1cac0b1908319d9058e19181e105da327c178816285db1c1c072867b02c617dc2c1832303c203340e480dd00ca0bb463d80f30d6e2aa41388037041210ec3638099191d2aa687a8c81041e1b1a35bc45d08c24442176c70701ca19ec0b185f70b060c8c0f081c900ca025417686b7139a1b1c22e84612461273607a80f7194a17f465c46b781ba082410786b685db0254176870701ca19ec0b185f70b06072406e80650c6218a407985a3077640fc4e682090026001c107827122ea117428880d30db21b6c3ea87d70d861bec03d81f103092736363824708ae11743888d710faa17f439590831a4d0bb638380e50cf6058c2fb8583064607840f482ed039201948db8cad2362025407986c710bb11742308d4f0e1b40fc6a6470782c60c8c0f081e90e0e0aec1578cad249e348a383c163064607840f48c9f19ea0ac467682f18bfa153c6804163864607a40b1819d833a0af415f8cf4833b343415d8d5682c71c1c19181e103d203340e480dd00ca058c6868c971982355c848809501a61b643ea86c30e1a0674690827104da082410b827319ce0104363807f045e16ac6c3419d819a325c04a81c900ca424406986db0fae)))) (q (q (ReplayFast.packedGroup 6 0x45ec03f400b819a002c07a80eb01ee058c6418c0b192244742fe8d2a82c719ec13c816304232c6c29b8b0a82c70f440728163001603d407b82530a8609e48b0821103c607841858c6b1aae353c2e182ed22a6354a176c21103c6039400580f704a60f441858d5105da35321e8c0e502c6002c07a80f704a6150c13c821103c607848fe80e10cf6344c68b8c631a42346c34f8bb7098a34742068b6707a20df468a83fb1a3d150e38e8d250bfa35aa13cc00b01d603dc072825322c208440f181e101ea058c8fe867b222a44442a1830b04f2431c288869f0e9e35cc2628b108e9f094c072800b01ee45842888d711ace0bb606c874e84f31c741768d6a84a708440f181e1001603dc075816323fa19ec13c8253139a31741858b0b16361a7c80ac4cf18f131766358d571aa23094267911d221e2eca4e6c67b1a26318c69084cf0d3e2eda129c279042207840f1800b01ee03ac0b191fd0996150c37f830b04a61444383425390e619ec1294873987644746c047079af61a7c81c46ff9aa2309428887068a874394603911d18e5132e60d8d1b0a22447468c4279842207840f1800b01ee03d40b191fd0a86099413c86ff0bfa480426546ff9aa20c2c265c4cf161509e600580f501d609e4176c5fd183a447443942798016039407b80dd0a2209e2132cd0f0bfa346a108c00b01ea03cc652821121c632aa108c00b01e603ac60780f7197244740b191fd1946084437f8cc08423002c07989cc8017058c06680e50422002c646903f0e3a34aa005c211001603340b191fd21ea0724072806504ca0bb40f081e32126454406986db0dbe1f5c3da86fb0e3e1dcc3c9913f0e3a132c0c29095220d132e89f903f0ce219ec265912d202a046c0c4830b061a353c2e18cd508622f3400b837906f614ac34c8c5d04c544b663c912d1aad132e338867b1a2645d46318d210d3e132c5e6513f98de345c6a6912d82360c2c0c45095830a061c08d830b18d540566358c710d663352176c16323fa0bb489680e50422424c11f82b90016438c68842eda25a058c005821122a2099406691fd21ea072403280d305da438c0f4823f212a4054655903f019a058c8fe90f50392019406986db0fae1dcc36c87d50d860994634816d227e335469d513f81ca0384032837100120f441ed807ca12b084469b501582c633668fe8d1085db1b6c3eb87730e3e1bec87a81c901ca03641768187030a005466c830b1a9a355c81f8cd51a9d336668b8ca30a9e153468d8d1d0e9f103424042ed8392036406e819705da0cf437191a519591b8e33d850f86161a7c58d433d9982355c84a830b04e60624009826085db19ec6898ca31a421a7c0f8891885d71b8c06942658422002c066816323fa43d40e480e501c20374032826503c2078c88a90932222454418580d30db61b7c3eb87b50df61d3c66c82ed207e431c87282eb0236060a175c30b0ce2147c287869f202a0bac19e50e58a2231c2863c511211d0bb62888d6705da10ea66cc16301ca084406e871d0a223362849d093056e0ae46a6871d1aad424e8fe8d131a2e1c7464d508b87b60f4219ccc9b21c90996132816323fa084488880cd067207ac845823f0572002c8a890f503921444863903f196e424c63850c7842203340b191fd21ea07246598c6f212705b4863426582fe065c066816323fa43d4005821122a207240329111067207ac845823f0572034c36e87c50ece1b6c3eb871f0a2244fc81f8cb718e206640cd8c53185e4754849827304c944fe28880e509a1422e0058163019a07ac871821101ca1c7469b433982c6002c108915123fa444406690f5039201940f4911506160adc069913f0db61f5c37d871f225a060c009826104e603340b191fd21ea072403280d30dbe1ed43a7821100160364288908f0d3e422c19c515181ca48dc38e85fd08ae35aa89fc16323fa084488881e9222a0adc06690f50392019406986df0f6a1d3c8969115056e0c2c288908f0d3e0ce489f8cb3207e1bfa89fc67b11c707bc471512d8422002c0b180e50e3a17f4659854f1ad544566a6903f0a22353a888c51122e9443e2e18d4ea20f046c63150e59a260ae46ab433588760cd41bf8d4aa1bf43d433d90df1636062408d91cca1bf48741858c630d3e133c2a2481981b203740614265819a058c8fe90f504c209941068ce70b8620622e0c4b509f90bae2dd85c105d542c60b48158a15701940b68158842308440b183bb01c218c4314859d04a142a603280d30dba1f143b383e306e60f0c848c58304a1422e1a582d6a07319ec58d8b110a22133c6384d2b82c647f40668cf7a36a467c64b4cd58b8610ca667c67b0d3e14444b94c9b856e490219ac6dd0f8a1d9c1b8803700ca0f8c91d83c28423002c07280dd0bfa084422d845504f310dc6b842118016039433d85fd0bee160c0b180cd23fa43d40e480dd00ca084413c8d1f1afe0adc1f480d30dba1f143b3843707860ddc6bb42798422039433d85f70b0603340b191fd01ba01941f78279066a0f1c1e184cf06e20ddc21d8c7103c232da19ad0f50392039406e867b0ece1da43e287b50dba1bc406982b7194632040f08c630236133c21b815d1a320cd41958511163509e607281c902c647f406690f50cf617dc2c1821107de002c2fe854f1a360adc13c4c6d88763462179c54f1921) (ReplayFast.packedGroup 6 0xbbc0af8c788dff0bbc85c46eb8dd6359c68b845305da35aa375c3bb08b6115468c82ed1ae11b8615882bb19d91ab63418d2b0c11058e1dd8d1905da058a265c11b05de45b20c0c58d0d8d0096012800b0302132c35686e10dd603cc07580f70dfe34dc35846eb899600940c086ad0dc2355c15c80a1246e075c04a806501a61b743e2876710e61ac488a86eb237a3542439c025246e02540eb84cb03021ab43708d570572019406986dd0f8a1d9c005920f10e640fc91086eb814201943754871814221c2439cd5121c634fa375c3e90a62479a370c1d7012a0c2c81f86e101d603dc439869f0dd618c4314867b0b3a2c82370c2b70dc2486c8b8487190e244fa370d23700ca034c37087950f6e01c484a869f212217b284ac00b241e48dc038903f1ade360484880651a13034c36e87c50ece44f2588c5851a111ab60c0800b16221ab407980f501d603dc37f91d11a6f483c8658cb88d5b132c0128b11030240fc050923703ae025469b86ad22a642548dec467086d454e91b809503ae355c15c806501a61b743e2876722a6163489e515399ea46f467946ad9aae353467d86ad1a4934de0129237012a075c2658b111aae0ae403280d30dba1f143b38181207e002c90790951a6e02540eb82b900ca034c8a991d49a6f40fc005867b23fe35341a2835b1a6d454e8a992219a9a432c2a78cb2a3ab002c33d8cf523aa0d128a9c6e10f2a1edc15c9152a41f02849075095801619ec1a48d50962300940c084cb03ae02541858b112129486e233916096231a7c33d8b10a12b425407580f710e5425615b903f014248dc03280d30db21f54361909506fe10e2907c4670222431e863843aa3ff01941f480a10a7e479e1e0887186e210e2265c4cb10e206028eac35b19e521c605088709aaf08fc6ab44cb8996430c68951d18e9e44746944b118a622c428b8c6830c0942560328d6f1aca010c1f1807e8997060401284cb212a47f491b809503ae019464d80d30dc21e543db8d210d3e17b4375c58300e20284375824e8997028400580e901ea03ac07b84cb04e200a407384671a52482c6195095804a0604050909510e245c28e6c03d016145c634f8025246e02540eb831d033a019406986e10f2a1edc8888ceb22a716342f6509581423484438c2710dd700dc21c4181a2e200942888d7b001619ec8a991cd0dd60602437c0f301ea425465b46eb9a3219ec185869f10e221bc07381110dd54736012851122a634648b8800b0cf60604383c4691ace038c18581650e0d46966bd86310c5219ec8d25153804a14446bd923703ae02548e6915305e9473607a80eb1a4e482c61751a58b4e452459051a1a20e35c217ac065013e439c1388cff005200dc1048217057a337406980410db21b1c3ea858305ea45228b8c02522df1a0c300515381c6037c01285111af648dc0eb80950016019433d90e704e233fc0198209057a034c36e87c50e2a09140af834921ca0bbc6a7515181ea116c552510f88a601941bb910ea27f0194887c3e90785430e00590c28e9f03d40758c1c8e6703d423085891549033606680d2804b14440eb80950016019433d874f004a11ac2fb85fd0b0634ac8b08d4f1a32349c1a280f5055a0d2c165872f0e661f143ca87150dc2447c0698cff08c21c746b34025804a45843a785111a9e35c481c90cb220f153c65b50398d0618221e8d08d20a50096012874f0a2211c42378d6707a214cc81c5095a196349a3a7c511004a002c33d874f08ea11ac2fb85fd0b0634ac84a91611043002c23585fd1a561bac883882101cd441e69386870d0644fa84ac51103ae02548ba84cb04ca347c23080eb05622a92695c09f04e200a484a474f84a61d3c15b910f0a22075c012809500ca19ec8728d71023603dc22b80d30db61b743eb87c50df61c7c3b38715030634ac2fb8583227a359c38e8cff05de083c1254d2b9ae2115c06f80e301b611c46b383e9220e34ac130510f8a22009400586870d0601bc887846b0bfa42548b08d191a4e1bac073913f813630bc153827710851bae6938d19063a1a1c341810f020a32dc1b68c2f054e09dc37550958d0e1a0c04f826d04e2039c10b9094a21f00943a782b704a614440eb809500ca19ec6b880f708ae034c36e87c50ece1c5488785f70b0644f46b3871d223e33fa89ec45700ca0fa429883c6a21f02542888d7101ee075c032845701a61b743e287670db61f5c38f86fb00de002c06f80db08e2359c1f4910704c234ac0c1811502c1441e0328209002e083c1e1923b19fd34ae0cb8273018619ec61780ab0a662c123a7c51103ae02546958d530e9e45d2695cd711a32115c04f90e704e2058c1048d2aa18f00ac073402584a60092636c2750e8900960128511001619ec0c0c3491a9d0096288830b030200a4012802b01c609c463643d1a27a353a0c0c5110302025400586870d060c2c1e89111013e439c13682710412085c6a98d671a5611a407385fd212b04141554d53813e09c401b846f087534ae032867b1ace35c467f847101ee115c15d8c5d8bee27362c186c687a30c2c288818107760f443a7c4610a220254129816380ca34646b8809f21ce03dc0b143d188d60bb48b08d1885db11ac31886290cf6027c87382798b4617da129c0a108de10da0b1c27107d233fc10b82bb19ba034c02080cd8dba)) (q (ReplayFast.packedGroup 6 0x58c0d0923708a209e481f85fd08ba35c219ec2d104d906860ea8163004a0254005867b16221d8c0d08d011a1a1a7c088889d05eb227c07341a183aa0254032816316221d8c0ce80d3004a19ec0d083bb067a143c81f83bb03aa025435982f522e9333e08883be8d6701cc012800b0cf61a7c44f80e702fa1a1c3428111020604345908cb90386162e0cd8cce867b075404a806501a61b6c3eb87730e3e1bec0128d8102be423c088830b041e1acc2168867030e0984055819704e6030c61d41a1833a058c012800b0c6218a433d85a7245e454c36d87d70e3e1bec0ea8025012a19c433d8d8102be0444185820f162e2c6c0c3818904c22c5434e833d0232047c08e82730ba6162c7ff8c59034243c461d4763801609e403985fd245a340468d82bb041e1d8a588c1d502c6009404a80650cf6037c8f3819d01a61b643ea86cf0d862c4468284691b021a7c58d830b1a362c848fd827104da00f466f8021006609cc92a80ad026e065c0a18c569623009431886290cf60eec2d392351a1a1a7c5888bc8a46b009433d923522a716348a9523583aa025403280d30db61f5c3b9871f0df6009400586710cf636040af84670e0e0c2c919c6b3162e2c6c0c38189085a16f42e2869d246314ac08f811d1ffd479e0ea8163012a0194237846b08e235c46808d6b06ee0aec06986dd0f8a1d9c8ea83c307de35fa8eac5891afd44b63b2908b8fae1dca1dfc09f01cd058e012809500ca058c1df8457225a33d46a681d700e640fc6a791e7033a355c06986d90db61f543eb86c30ee647741b8908b23a9479e005867b0bee48b42c18d551a26100415a9220a25b0efc0b180250016479c0ce912d245d474608680e6a25b02540ea806501a6009433d923123a20c2c58d869f03aa025401286db0fae1bec1858189022a01cc00581612259474601291d102bd48c636d87d70df6075401280950cf648c4919830b1636061c0cb869f001645c46ad8d48a46701cc36d87d70ee6009404a800b0cf6057c34f8b670a9648b48ba8d1d085a102421e8d14a4631b643ea86c323a9356e0868d5aa45f19ec6b7869f16362274185922d1a2d479e012800b0cf609e42fb8073207e160c91691e7245e33ac1858210a45f075401280950016019415d80d30db61f5c3b99221080235dc68f842d08860c2c61b88670206039a910c06501a61b643ea86c300fe001c36351e783aa0254032801523ce33ac91082b701a548b604f826d24530b4c0735221804a025400586db0fae1bec2a78185193e065c8ffc10d03fd479e00b81d5012a019415d86c6877f058c012809500ca19c433d80df08a20efc6a681d7207e11c46a7819d1aae034c36c86db0faa1f5c36786fb0e3e1dcc8ee8009002a005c1bc837b0312479c689830d0b862f3413184310d32176421f8ffea3cf482c1368c2504e6110c05851dd99aa10b46898443241630928eac065001201fa8e8c67b0d3e11e45c743bf82c6019401283bf237b11d48b7513d8d3e15126adc36703f93416012867b1ade1db634f8a1c877f075422880df012a11bc2388d6719f60aec06986d90db61f543eb86cf0df61c7c3b983bf085a00243598d17241609b4615827301610efe15d80db01be025421e84431ab630ac905805b1a2e34140604163804a025403286310c5219ec1dd845507d2058c13c819d0b4e0efc67a8d5703ae16340698bc90dba1f143b385370ed90efe1dd816304f206741f48455012a002c03281d501a61b743e287670eda44f408683bf218f028486343bf8dba1f143b386db0fae1dcc31483bb0c62169c22a8025012a0efc89f91bd229216342168cd5088633ac9058c16a37b1b743e2876708aa009431483bb0c62169c1df913f1b0f34342c48d86877f19ec1bb83bf1af6454e34f8bc8a27b0eec13c86dd0f8a1d9c36d87d70df61b643ea86c303aa45c48b083e908aa454c89f858d227945c62a78cc0a2a7009404a8065001200541bb807d030a07c465b476d87760f041e3837106ee42348a48d7a82c70fa422a83bb004a025403286310c5219ec0b18cf503ae1db46ab819d0b4e16340698bc90dba1f143b38537078d1db622a8025012a01942378d4f06ee1db488785891aa91db63b287670fae1f143b986dd085a034c22182b502cb30949058d1282c711541dd8475012a002c03281d502c6067423980d302ca1db407180df02c2437e01a84388edb02540ea806501a61b7c3da87930db61f5c37d80df004a05f486f901504e2133c104818118c1059636e87c50ece037c1f4845500ca479a0b1c1d501c6037c22a8095001601940b1816501a60adc15d8ceb099e09c4630803302c105960b1846f08aa002c36d86dd0fae1f1437d876721ce44fc63b80e302c9058e23781d501be0fa422a809500ca454c06982b70576058c6758377241609b41e08c1704e61db422191dd2399454e03286db0dba1f5c3e286fb0ece439c1e0513d8a9e327a63bcc770b12133c6304c77899e31da873c1d5004a025400a837703120c2c0b1509581a643fc0ac509186e20ddc6b8908d814210ea69bd08d01cd317603880e6964330cc9058d1a939b34849058c3a84f318c4314867b04f121ce03289cc8997075404a84ca8ec7019433d8c5c830301940c0415f8dba1f1438a8d21013e439c686831d033a002c0328763041609c412280290066) (q (ReplayFast.packedGroup 6 0x1c3208fc763004a004c07a80eb01ee047c358876d184a355c88e84c91a9d208667a8d570c6218a42d38d4d0b1a2f1a3b6c02505ea1d8e012801301ea047c33d87631a461db46964763802603ac0b2801301d6047c4e680250e0f19ec3b646b19a5235446c086e31641047e358846b0bfa004c07a800b004a03dc08f82f51a451ac600980f701d603d40128d291aa20bd45904013a186004a08ec34d15d9004e009885d023a0c2c01289b88a8709dc52244d18e622a8219ac34d15410476009811d0016058c230845d22e9058e22886ac823f34a46958d0e8027430c268816303ae02540328335023a047c8fe832301a61b6c3eb871f0df619ec2a180131aa211ac2fb871d0b0635345528d54802701c408e8025012a002c33d830b10ce0624009826104ee40e423582530bee039c4108583020a30dc38e91511855150e8fe867b1a3611ac2fb871d0b06345c5528d1e823f047c268c11d22a90de6104826f04e6451208fc1d7023a025403284d1023e494406986d90faa1b0c1bc85431a9a33d41078873201e352c8d38d548a87025403280d30db61f5c38f86fb066a009433d830b1636219c0c481870026065c130827304ee09d438383d180ca034c36e87c50e2a1b643ea872b235d0de60b181d7012a019408e811f24a2034c36c87d50e560cd40128d510e620b2a08fc16303ae134408f811d00160de43568d1286f30f440b181d709a2047c19a811d012a002c03282b101a61b643ea872b06f20b2c841834b22d2328a268c4d10a8604749288335004a025403280d30db61f5c37d871f0d6233d418588670312061c009819704c209cc13b82750e0f305c8a08cc48d631b743e287150db21f543958065223e162416587311aa9150e0b1802505ea3542268c3bb07a211ac13c43d1866a058c6808d1b1aa20aec04f826d03aa09cc1e844cd88d234ac68784c98b86286221bc6b119da34b43188629077616342d38a16866b430c08e9155023a348c0ea843723fa0cd221bc163023a34a42358d2303aa009404a800b00ca19c433d86e101a61b6c3eb86fb0e3e1dcc21b91130d5a343c9009232886f047469181d502c634a41dd82ed066b0cd4687443186160bbc54843d1812a0194012873121350de600586ac866b0254032811d24a2034c36d87d70df60954012800b240221940c4811502360cd21a2c4cf18c90cd60b08c6485eb0c2c4dc416388ea40e408ec00b0582058c08e845102fa0bd42a1923685eb05f422883bb08b60bd490785fd14810bd68b08d7082fb114422a845908a6423c38e84d0823b075c005867b069204740be816323fa01c4160802500160d142a18379066a0bd21bccd511aae04449078762866b0c2c371886706690bd633d8d211a26346c34f811105e90d160af82650dc635442348d4c84cb047c6c084691add057e68d84691a2d047e23584711ad50476005867b069205f40b191fd004a02540058065023a099419c80d30db61f5c3b9811f012a01940b191fd02fa0474132833901a601c4012800b0cf6057c1858b1b10ce1a7c19ac0e702223602132c2c100ca19ec2fb85fd04ca160c6a890911afe0adc1f79128823b05f40b191fd004a02540058065066a0ce406986db0fae1dcc08e811f9a2635446ab920f087e353a08ec09500ca034c36d87d70ee61c7c37d817d02c601c4012800b0ce219ec0af830b162e2c6c8548189030e1a7c34e8d65002a004c08f811d1b0210d413087070ba6171444a842c82bf1b7c3da87930db61f5c3b9817d02c647f40128095001619c433d815f1a361a7c89e920f16362f3426684c91a320c242df85b906ee10b42918ffe866b0254338867b08de11ac6b88d511a360ddc15b830b01a62c5c58d86db0b7a171434e87d70df61dcc0c48cdf030d05f60eb817d0862002c33d8345197a009410883d105a2226c12d884a82fb02540328cbd02c60cd484980d30db61f5c3b991fd004a19c433d843702fa344c6ab8d4d207e0de46a74437997a058c8fe8071004a002c38e8d4d1a2e153c1858cb310ce474219accbd02c647f40388025012a019421b833901a61b6c3eb877302fa344c6ab843f1a9e028419a417d997a058c8fe8071004a05f4005867b113a04340738867113e1a7c90e489d82c647f4012867b22e21a7c58d869986160dea21bccbd02c601c4012800b086e153c656810d01ce026c0508c251a9e11062218878886f058c65e867b0bee160c8fe8071004a02540058065086e043407380a110ce227c44e833101a510de012809500ca153c6558ca301a60c2c44e8867086d10fe1bb8cd48863058c8718cd8842319ec108437b8a9e328a1bcc5c323ba2c5c5e6843106f20dec1868699087e11047ff4cbd997a46f266fd231085932f60b180710be20942655ccad056e328a588c3670409227636e87c50ece1b6c3eb86fb221e44fc8738d4e8e1b002c33d834506b6432c65546b3a1fa034a287c2b5213d058e86181628343153c65e4163804a002c0b181a11aa2044428784510bfa46ac359870c8a1f058c0d08d510222009400581d70a1e17f46ab86b31a9a01cc81f87639a9e1d8c07348958a563ffa3b1c09f2406226a359cd5719ea18c431483bb0b1a169c44a889701cd143e0b181a11aa233d404a806508ce11a42358d4f1a9a06746ab83770b1a034c36e87c50ece0f0c1f78d548343) (ReplayFast.packedGroup 6 0x3ac21b911d18150cce0be815f00160ccc1328870866303cc075833090e318a431883bb0b4e004c005867b1922325c63f818102221a7c2c6809f114a039a199c17d03ba06740af800b04ca03dc1dd8a410026325c63f8c8f0b1a0092132c6870d0a0cca0c0c01319ed057e8da800b10e206048fe889d04ca057c2e18a191ace11a46b8489d81c605f48fe889d01be002c0ca8033049e18c431483bb0b39227600991b50016324464b920f233d0606009887103ba037c0be91b5001606740c08265139a42740ca8033022a048c138815f0b86227450cd03f241e35aa44ec89d086e11a46b349cd992211a464641818c5205f431883bb0b4e21c4009800b0cf606049078d81192234042c6909d0d3e31cc2678bbe830307740be819d01be46d40058181213a06540198115024609c444e80f301d6068419885c3196e434461741a18c5218c41dd85a705e606820c0c45101be004c8da8c9718fe323c8cf8099241609c4605820901d6060244ec451236a0194266809701a61b743e286ef112a170c67f8c710ec6314a44ac06518f231643b18d0c899b114406f806500ea13346758c6301320bbc06990ff230921ce1f480f708a2037c0328025099a31c46298097007e05a484b487182fa46f2432c1d918f231c442ec5c318c51d8e177918288e70eec06f800b032a00d423a843908e50cc666090d118750bce690858d19d5068633d8d2119d6318c34f82ef15c106460098c9718fe16341dd86290c62169c15f80f708ea1144032867b03ba11cc34f88a701a61b743e2876710e105f6009800b0d0e1a142fe843702fa32246a8809d2182065401381230342004c8db8c89013a002c0ca8123189a05a48d1806508a211bc2388d4f1a9a0ddc42e417d8bfa004c00586870d0a0cc4439833102fa004c35d82f30ec6004c00580710e3a31748298c8d021a0b4c0c84763866205f4005827900e6414c26842f38bfa0eec17982788d77027404d80a11816110464742f3802601c40058c5d20a60434169819105e631ea198c17d0bfa10dc009800b0cf6037c228846f03ba1aec3b18c911ae242740ca809918e604542678bb716160cc443246bb80260774238845101c6037c2fe84370016019435d8c8d012e0adc84e819501a631bc08a81230dba31443e281690dde055c44a82ef19f51d8e00981dd08de114406f817d0bfa10dc005867b0ec613346478097056e42740ca8c71022a133c5db8b0b10cb0cbc8b647638ec647f40ee845101c6037c2fe843700160194432909d032a00cc08a8123049e160c88780250ed20adc3da8c63188e1bc443fc4cf2161219604c876323fa0fa400981dd08a2036c06f85fd086e019464082b7047e034c21e84430db2322c60587d500b6030436182d123b201fa3b1c01303ba11bc22880df0bfa10dc005886519fe133464782bb012e1d8a432c1dd08a2037c0058865213a0654019827110fe0adc44dc2bb19d521fe1bb809907d217f421b8065004a034c36e87c50ece31dc1e048658026077422885fd086e31fc15d80250857162464a417d8bfa10dc009800b0d0e1a140be8c891aa202748608195004e048c0d08013236e322404e800b032a048c6268169234646d4032845108de11c46a788651a9905f62fe84370026002c3438685085605f4439cc91066702748608195004e048c0d0c87301cd05f62fe84370856004c00586870d0a226c0be871d191a0274860819518ba048c439417d8cf617f421b842b0bee160c0be82b704aa004c8da806504f240fc0d0809d18fe323c229842710be21fc1998aa8834317f421b842b04f240fc039867b0bee160c0be82b7012e002c03280e703ba115c08680d30db21f543bf81a119fe35dc2009220834317f421b91b5084e11ec20081a0913719ec2fe8437085617dc2c1817d056e025c032845503ba342221bc013001603cc07580f7197230cc8688c908857004c0ee847108de114407180df02fa0adc04b85fd0016019406986dd0f8a1bbc2158895086e324484e819518e6045409184cf2162315a44ac01300163234386c1950066093221bc0130016019421b8c8f213a065463881150246133c8588c52885705f404b82b703ba114403280d30db61f5c357847108de037c2fe842b10de34043868d708857025c00991b5001601946468cfb1ace0654107842b022a048c00c803f18a121be00981dd08de114406f800b086e323c67f8763a13a065463881150d630bbc59e417d8bfa004c00586870d0a1d8c35891fd1a3632040be809d21820654091886f18ba21ce081810d038d21be0098c81213a318c04e800b032a048c6238169007e46d4032846f08e2133435d8865885621761f484cf00fa0f043b6d0d30d851326009800b1912344c04e84c88d631d8c005867b0d6209e42fb80730776160c91691751a3633ac68f809908a60aec20081dd24411ac63b180df08de11c435886bb099a077415d870c8ec703ac07b8b208e1b0264228801300ca034c36e87c50ece10dc64891d5213a446c63946bb8026002c64684c91a2d1ac6009800b18fe132467544cd8026002c6478d19099344640ca4437a36a109c11fc09907d2019408fc0d320d21b62012c06501321aec88740138016009400980e901ea03dc08f84c90e9e34a404d911d10de1ac411f8437099a3492358c46b1a6d132608f801301e6))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea21dcb1f02fe25d421bd12f010910ae185867b0856170c34f8b24885718a431885a71ade144418586e31b0e2c521e8c161003e41da1bccd7101f632da1a2c30b0a220842132c00b17ba03ec5fb41a18dbe1ed43c9800b17c63464690845f1902344c33d869f0a2206442a2891909be407c68e84112261064669086310c52345c2d382f30a11023e02a808e82bf013c85f40c181820adc15a8cf48183226c68940139aa2153c656400ba186004c00580c1191202740ca803502be10e46a7415f80260304644809d00160654013803302be093467a418188a2116c38e8d4c82bf004c06091b703b6057c0608d23002646dc644809d001606540918c4d02d209948a586c30faa1b64157809900ca48aa060c15f0182060403891fd0646094c0ee903f0142004c0058683032232340ca8035231d0646050800b0342064486f81948323004c0328c8318b643d464b80f508c6034c36e87c50ece0644609908c8343002c0c8908d006a05820c8c683231906060ee815f0dc2030481f80a1084a004c00581812226323467d80f5213a065409184368303057c06086e103020284005867b032242740ca8035087611cc2338c731a023604177869f099e2b420c8c6e1030210940098065192e320c63f914308c603d40c8908d06fe322c1f192210d72003c12341918026119c0c88c90830340fc009800b00ca11bc6a9908d006a0dfc83a8c8b1906323463f8c8100860f8c07a807f0d861f54388842b223d030606081a123fa060404e800b0663065411fc033214106860ee815f018206840ce823f013a002c0ca812304ca427426480c1033a057c0d0823f066211748d48099013a002c0ca8123022a099484e806501a61b743e286ef06f202641a2437980ca3194624876319d90cc63788330847f004c64b81811906323c6468c7f0132117c0ee80f5013e004c03280d30db21b743ea87c50e561c5411f8c5b05de0de4122423f81ea027c11f803304de09cc164423f801601cc0b041a18182057c8da81a123fa060484e826510ca326c11f4333869a07da11fc181013a002c0ca8123022a42741dd8a41236a019411f809901a61b743e286ef05d20ccc2e1901521623162199c06510fe311a174c85d18f108fe0328d1918e2314c04b8169099e42520d0c1dd018206740af82e9013a4274132800b032a045409183bb148201941e880d30dba1f1437783330182057c0ce82e9213a0f4404e800b032a045413283bb1482068411f91a9068b09cc1a243d18c520eec31885a7013235ec6389149099e22321a2c065228908fe693922718ca0d1404c916c83430ba484e826507762904032823f03420cc404b820f22921b1a174c3bb0c5218c42d38013192e31fc2c6867b02fb1a7c51540c182be004c00580c102fa0ba403890390e3a323404e90c1032a039c09183d0899b26044bf832113290ba60af80c105d2027400590c1032a009c09184cc886f31bc21b8c50899b002c34180e70c120f46343868509990ba63708013191e31fc009800b0d5a320410791b50b7a171404c8c8301ea0194338867b03ba1adc36380d307a21b743e28715228a427c12d865105d22c6c286c50d0a0e3ffa0bec0c102be002c343868502fa02748608195004e048c81c80e7099b043c08281c6899333fc6388c53086f0bbc0b490b884cb002c07980f5222e1d3a11fc37708b60264370809d001606540918115213a019406986d90db61b743ea87d70f8a1b0c35786ef0e2a08fc132833398c221fc6224265813a002c0ca8123022a4274032820f003200fc61e82ef213d08fe04e800b032a048c84e8c4718c608fc675417d8182057c009867b1906323c15880990bee160c64a81dd22a103060af800b00ca037c071845108d611c421b81dd018242740ca8033024609c4191817d1ace31bc628809902d2034c36c87d50d86452c1268cfa82fb057c06f800b0182065401982710646048c84e81dd08d6038c0be824f0b060992191d2510646343a132c8731afe346c6b88d29012e45420bec0df0016057c0608195006609c40918115213a0774235843708a2019437084cd012e034c36c87d50d8609940be8cff18e208fc6294265886e34046398c57047f05a48a5417d86ee11440af86e103ba11ac21b806501be002c0608195006609c484e81150246133404b80d30dba1f143b391b507d221cc43783c10b061cc41a2910904b60842060c01303ba11ac21b847108a2036c06f800b00ca320c6478c91191a0ac404c823f004a10f422185831916302c02d80c104e6153c8848c7b069608120afc013236a002c032817d02be32248db8d57013a06548d18035024631340b48265012e0ae42e18d4f207e10ec6a6845108ce10dc6a883e903b6425a132c4c902bf05f4005815f066647f4132916103010cce0af801300160ccc43880a1207e10ec6468035032921c6199817d02be002c13288708de3027400581950246045484e91b500ca026422f85c319d6311c631816905de055c37887b50dbe034c07980eb1946434460d433183ba027400581950246045484e80651a42225404b92370de21ed436f833101a521c6009800b191a0604039922c866718a40be86310776169c0ce815f0026002c032867b03ba0ccc21280a1087600d41b8837f20ea322c64b914307c6118c34f83c3114e1d9c3e286dd01a6) (ReplayFast.packedGroup 6 0x2bf45768a45015607cc60740bd8dc2075404a800b17c22fdc5f18be500d203f4229830b041e034c36d87d70df61c7c130827304ee09d45ea8bdf013601641bd90f102022f5c05e8119032e060a060c00b0cf60ba406e81c9018232246478bdb18fe026403482bb02ca33dc64b91fb241609b4138845f18fa302c1398021008e067418380f101da324463d869f03c2409462d8c9305de1314568419d80162f6c22284431916402c648416598fe0aec0348c8f0132072407280dd0cf617f42fb8c910b06114c0b2920b04e2302c104834482cb323c2fe8c9108a6039433d85f70b0631fc0058bdb0392059407885131815059615d80691551030617481c901ba002c3188629012a09e41798beb19ea01a48d880c1033a355c8d581eb1a26059413880370b3e35548068587068a35420f5c2f30182355c1748d4f04f2170c2a281eb1a620d9c17d454581b2078428440c185e6353c0058beb04f20ba406c80e101ba188431886830bfa35446aa80c104aa47ec138816519a215ec0108443011227c4205856f1a95110602990428183030417982e901ca19ec2fb85830bfa354467a8d4f00162fac2208c250a27013c821444188a646c4034809503920d1607886c685e70ba406e82f3068a33fc2898c7105de11046bd86310c5219ec1858a9b152e17942cf8a948a270d1413c82e903c2002c5f991a108ea46221bcc06924450d16314834505e609e41dd82e901ba18c40f5837904e200dc8b784c90b3e4032264c00b0cf62f845ec8bff233a0bbc1844379899234846758c6305de0de21a2c2f304f20ba406c80dd03c20d14286840f2262144c010804f04e211ca289c0d901c20222239c51306161444371895108e63302289cd211836162c651450d80161a1c3428bff233a2f743718be32416070c2c58bd4868b0ba40f082f304f20dec07280d901c218c431480850046167c1ec42f385d2072407280dd0cf617f42fb858305e633fc1a28c7105de10ac220cd1904da0b44882899888570bbc08d82bb00d219ec185820f15222a6c125853f08821c621a2cd7103c2441a179c2e901ba0bcc13682d1086d0bce17985fd04f20eec17481eb068a10ac21bc51109a110ae0fc82d110310d162868345061610ec28882ef086d0d1668d8ceb1836444422182ef15750bce17485fd01b2038406e81e1068a47ec90582710042021404a800b17c22f545fb8bdd04ca2f7c03482bb08ba110c179434585d217f40f0834506790dee0058bf70a9e2f7219ec37b1a3509e604a82e901ca448c13c8a41067a353c67a8d571a9a46c41bb858d085631ac08d85130b86344c0b291fb19a2011c00c86af0fae1d9488d451381ca09e42888820885733d407282791aae35342c686290c62169c343868503c232b428888210b86344c0b2920b0336070c4b6433d8c520ba407282790c62169c06e867b085633fc6bd9149067a039413c8d7b229218a431885a70d0e1a1433d81e10d3e46945e4830b02fe34644bb920b03850cf663882ef152a2b8418583211a320cf4551443b952e1514548443798421342215c2e901ca09e406e84370856144c0c842f3808e44da174c2e9001616e45f542e985e60ba404f827100521a0c21d86010b7f044423480e68b730ba404f85138a1609c221dc2e9013e09c401482f3086e042421d450b8212142a21bc6290c62169c005867b17c22ffc5f8919d22a50bce174809f04e2002c21b80db05e6142c5ed42f385d210dc23880db013e09c400582f30a162faa21bc09f04e200a491642f3812a0bcc2fe82e9013e09b41398271241647ec12a912304f21bac06d850b086d143633d90e518e6301c2218afd171e0cbc55d4437801610dc5f9450b805210ee0108084886f002c5f08bf717be2f5415d8047088603c4183d13501610ba617482f383ae077464442e9801645e41838cf705e610ec03982e917d6353c6ab81090b8634c421b850980162fac1dd8073222a004c207808900a2013c8978c4312dd10de0848367086e07f2174c67b06160ba467f8c711af60bbc34f8a9a88831e54379815c85d30c2c2208511162e0ba42e182ef1a19132628884d10dc60d9c6a4444186161444548443b85e60c1c67b8629001618c42d3844117d6353c67a8d4d1aae01b4084858d0b8610ec41044418c520c1c31885a705e633dc8bc830b088233fc6388d7b22920bbc54a444185e60c1c2158cf685e70c1c67b91791a2634646758c631a420bbc17983bb06f319ec88883098d3e2b5a179cd210c6218a4338867b1a2e169c1798a9515a62b8456e83090a26142c34d85bf0b723ffa183d179001617f41bc91b51912323c5ed8c7f1902316c648806d02120bbc183847101ce142435d430798fe316c17791b50b8a16f4338867b191a133c5688a8f15961a74183850c86f345e4264837900e60eec23885fd08620424073809b0d5a353c88a8d5108823092356c30b10a2219c435885f21ca109c1778cfe86f3030487a83791a9e353463584cf0a2228221bcc2790bfa0c2c1bc86ad21ca144467f8d6705de133c54746ad89a22a44585836711be05546344545884e2a321bcc45104224394288811b19fe359c1bc86b08863002c5f08bd917d6467421844c980162f8c6898d1919d6318c036810905de132423880e710b62164284c42710a513266318d17099e144456544738336)) (q (ReplayFast.packedGroup 6 0xdb40c881a102161a1c1b691fd02be05920d0c0bd207106468fe800b17c62f941bd8bdc830f002c5f1826517ee2fc45fe82b708a601ac1bb83e7225102f600991fd21ea01c400581d7017a2fac6a78d13195a042422e8511030e355c19c85c3113214246a6843f0ee61f5c36d80d301da429c6124187a49e32b205ec01300e2002c05e8bf30a16093205ec013017a14348fe86870d0a061c0e18472830f04240afc071214d02f605e8012818311c438e40bd8bfa47f405e8d1b0a220bd205ed1fd0a221a644dc4013817a004c64780990182322463f86e102be320c0058bdb0d0e19ec3418183034231f464082a304ea13320afcc8903ba320c03486b700162f6c036834b030631f413c815f181502f60098c8f018232243708c830d0e0db463d8c8918fe46d405e8429066902f604c80f9039e01a406986d90faa1cac8414013818202f46a780130a22002c5f581830342348c66886870d06344c15182751315004e05e80c11a9e45540098cf4810f01b40298088802732b40e5800b17d601b404a845d0026042c0c3809f05da09c42078021010d061e0058beb0216348c07c8069055e034c36e87c50e2a01b46898d55223e0bc42c480532276353208ec67b04da10ea05ec11d017a0304005818717e635ec34f81a100162fcc0c181908343041c036809f0306068404242f3820208120c3c187086d09860058be3233a1b8a0c3c11d017a030437081d5012a002c1a5818717e633fc693806d030601a491b8cdd04f2057c617419199ba349c343867b0d063464151830b1681061e060811d017a061c0c8826105e6002c8ce870684f309fc077909a832306441a586e103aa02540058bff00da060c91b827902be30ea13ccce701de09fc19d4191813e002c5f28107030606440d0c021009e47a413741918016406c5f241878182047405e842b0862061c0c88ceb0a221b8a0c3c0c10d0e047405e868301b207840fc81870992060c15191328323030405e811d085610c422f81a103220bcc2644191823a117c0d08101013602f4060806f01ce0d3c0058be3032211a419e41a180d2030408e842b017a1b840ea80950016061c13c8c1b17c603bc08381a101a510c600586870d062ffc690921d030614441518ce704ea2912215c00b17ca343c2a2833c86773434034909a84db0c8455f411d8d0e03041b680bd023a349c65b834d00162fcc0368cb71af61a1c342867b0d3e2cfc579817f12b644bc0e180ff0a9e15346b890231ae506761858512823b030405e811d033a1a1c060836d017a09840f5800b0cf62ffc5ee919d069a1a7c59f419d8d0e0db4652819d1a59098604f86870d06435c136419d8cf6144434f8b3f03ea246205ec2610d06030405e809f04e20674104803700521b8431886290cf603942fb8583085607840058be1233a2f640348731048e046c177833a84c31a0c34380c1017a027c1368271042e0aac0ce81010052008437081d5012a058c073846b08e2448c13090bf013e09b413990f32289098600590bf17c906760608683017a027c13882090052008431886290cf6067406c80e50bee10c4130800b17c22f748af8069069a4592218c0370052002c31886290d062f94215c6092012168a0cec6830d0e027c1368271042e0aac014802104e6058c37081d5012a067485f800b17c22f748af8069069a426a0cec00b17ca329407f80e708d6153c69440bd83aa030433d80bd01ca17dc2c1819d19fe346421881e1085631c2218cd19041e01a46938cb7069a03e48b2419d8cf602f407285f701b2038406086310c521a0c08e81e1030e06742a08430833b07842c186e119d6318c034851102360bbc398833b0491061e060818704f210c42a2819c830f1a1c34182a700162f8c6878ceb18c6144417781871475150602782618c1244ec2d140bd81821b840ea8095001602f45f98cff1a3201a4107830b0a860bcc68c8d270d0e19ec34182a7185e09dc0778a4504c2292c38f87d70db6150406945439a320c2c693868706da32dc1a6851395da19ec5758af2817b030405e811d0a26151413c82f305d3002c8ce830b042109e618580c10d0e1a0c153854305d209e22a1c00b233a150c5ea45458616043c00586870d062f94288886703060a8c6658a4504f643b460e451380162f8c08781ff225e40721bdc30b069a2bbc576842715d10d1636f80d2823b1a1c060836d023a07ac0b2c6870d0a1a0c15381c302ca0c2c1a2851115da29141a68277181d0d166528c1d033614444a841659a1e306c651819b069a14444aa411d80162f8c5f28bdd233a0c2c08e40bd818202f40b28ceb06160d141798ced19d634043438683054e305c221827714850d160b28ceb06160304676868706da327c1a6851115d9059606080bd02ca0cf60ce82f3809e40720f5c04f00da42fa0cec6870d060a9c0ce830b04f207ac69482e984ee144452242798d0e1a0c1538c1d0a22061c52241eb8886144457e419d8d0e1a0c1538d0f1836346c288844314ce061e8a7818380a640720b2c0c1017a1b840b280ff00d2075404a833d0616083c0f586db0fae1bec38f826104e644cc0ce8197030e060c08d90e483d707ac6948cb901f248aa0f5c45301a603f407d8ca4833b03fc03686870d0a44cc85d81c082cb1a1c060836d0d0a070c3438683054e0cf4185851112a2) (q (ReplayFast.packedGroup 6 0x1ac1e243c380d60f0a056c093015910be04c842e878301ac1e043c980d60f221e3c06b078d092e034824a848f01a4123424980d209220aec06702b90566033815882b7019c0ad415780ce055a216c099085902be04980ae8167024c0594267812e099a219c09908650c3e33c830e862719e418943118cf20c42350c6730d411bee03789428de31f343e046ef8f9a1e72310c7dd0c411bae3e287a28dd31f1437446e38faa205a2c0c7d50b011b863ea87b08dbf1f543b846dd8eb61d6236dc75b0e951b663ad873e8da31d6c39446bb8f321e5a35bc7990f191ad63cc877c8d631eec3d646af8f761dea356c7bb0edd1aae3dd879e8b731fa42dc46a98fd21ea22d3c7510b4d1a9e3a887b88d4b1d443d346a38ea21e1234ec7950f6d1a6e3ca87a48d331e5438746818f6a1c2a2c5c7d70b1519c63eb875e8cdb1f94340466b8fc61a02310c7db0d0118763f086808bb71f7c34045c58f8618722dcc7bd0c39169e3d785da80331ad400c458b8d5e00622c0c6ab0031143e034850e8aff046c03390dc8afb19ec3a1426b813e09aa134c09f04d115ee0399008818b026c06245798c7e15ea2a2c0711ff510e60508438849f01c4127425180e20942137c09f04dd150e33d86a88a8319ec35245138cf61a8a286c67b0d4d12ee32084ba87a701cc1e9408d80da0232061c09b0185058603781608a1718fc2bc45098c7e1602268c63f0af9133631f857e8983190426044bd8c8212f225cc641097112fe32084be811301b404444c98c7a19aa239c63d0cd9063e04e818e831b02740c64193813a064a1eac07307a90f5e03983d6818310940604271813e09c221fc00b22ed10ee32b9056886f0e14813443180a6404a215c055203110a60388fe887b3002c5fc43d180162fda1bdc00b17e50d3e0058bf0867b002c5f7433b80162f9219cc00b17c50cde0058be0866b002c5ef433180162f72191c00b17b10c260058bd685eb002c5ea42f180162f6a176c00b17d50ba60058bfc84f301bc85d426d862a0a8a0dfc1e122f106f60df869303790986130819b03323892130ce4b033e3a42126c06f03c20f42108c72d0e3d073e0ea806905de47ca05fc09b020202fa0cac07307b1047615d806903aa0cdc84f87150f8a1d32060c013244a004c33d8343221646d400990e3190e004c28890e30cf60d0c68882d10cf6084412d8a81017b14dc53a40858ea21dda009c0c11a76004c0608d308027004c04281df017a027419840bd8026427406091b5017a1a1c1b4811c810b004c060808504c9061e04980ef04fe011c056415f8032473c38c40c1817a004c04e800b0182077c0ca8027003e41dc5f98beb0132077c86081a7032e434484e800b17ca2f648c08bd517ae0ac403381d9008a057c05686d10fae1b6c915415f801609cc13b91a917c5030634380bd06da0bea042c0c104c201b43438685010a42fc06c815e8183048c8e19074817b02f40388013013a03040ef870c818302f400980c100162fac13080712081030600980bd00e209340199075236a030401080d90109030605e91fd0026002c5f98be30182170c5ff4181806a0eda060c00b17ba073c04c91fd00e2027433d80c10bfa061c2c185f7049e03940198194817b004c04e80bd03be065400f8027021a002c0c0808517d5060604e81df032a007c013810d236a42740c0808504cb002c5f44181821a0d9c04284d100162f845f98bd905de060205ec013017a002c1328bea823b047426840bd802602f4132d04304c3014404e86870d0a471a0afc1c7218104762138c6902be04720c0c4270239057e1778cf2823b047454f40d380ce01a463040bda36a427404e800b0cf62f845f98bdd17b201a415d8099039e0bbc05e8bff08be170c5f191a923f6482c1398bdf17aa03b40238307084e0c2205ec09900d2002c2fe8bf704ca114c06986dd0f8a1c5405e824b0412083c1388be2817b002c33d85830bee11c45fe858917e1004e00991fd017a323c67b80c1191a01ac22d815f0302320c644800b17b6041c8fe8c81056e43d40388183010a31f400f803b009e015413a81a11816322c62d80ef088a07641834181991231ec641834d0d0e0db40058bdb2326320c8fe8c810d0e1a0c63e82a304ea26020afc0bd002647f467b800b17b617f4648854f02be31ea05ec181002602f41368d2300162fac08391fd1a26353c03886870d06060c0428cd105460144027912f00aa09d46268c2504c2352a136c00b02be2faa0d0c071242106060c0801300e202f408381a1010906060c0830b1372002c8084181817a004c8fe818100e2002c5f181071a32343c3438683030602141518051009e44bc02a8c471836453c68a8261833e111449f4181817a004c0c0815f23fa002c1308bfe830302f4009800b0302057c5f94181802602f40c082e902bf01c40af81a1804209320cec1e101cd064601b83b6830317f400980bd23fa002c5f18d1b03020144029804f225e420402a8c471992306c68a8443033e347c2b789628303002c8fe8be302bf043488040bd802647f487a80bd02be353c8aa8d23195a03e40e5800b17d647f4191867b018206046a6806b06ee034c36e87c50ece40e423585f70b0635541e183e120f2352a0afc687017a0db400991fd02be349c65b8d19069a06720b2c2150471057e00980bd0d0e) (ReplayFast.packedGroup 6 0x31ea414c5cd10ce19e42ed852310f11fce04d802d003a027c04e8149038a1a3c28b82a7106a0b643f987f910c204e41718c7118fd1fce43b91b3105204e43f948778cee1b644408c83027221dc640884699071b6433b87fd0fea32062ec866c91031fcc39e86b70e6a1d0404f809d05ee220463fc4eb1047121c24f481f90a21fdc16d880d05c61cf436c86b7103e21542758521093e121c42c481f8cf20284009863d0a5a1a5442c85cd18f5203604d809d026a04e40e2852d10a90c461888807026e1fca188c02d003a050c635809f013a0c44405880d0fde0b7417187350e82203c17bc2dd05ed0c46016801d028600bc8508c6b103e208c18887f89047208c40f802d003a050c635809b013e027463f8155105d31fe63f8c8106ba39c217bc65302aa31fc17b4c819cd2383c0cd8e6a98ff39b41858e6898fb194c830431185ba027440182e302fe1cd47348e7922d60bbc1884c7b8a3219b263cc55904b6109c2e54c77893e31ce1718c718db21e3a439c09b005a007404e8873037931be00e802f046931ae06e802d02c131a601e807a98cb27341544c638bbe0a9a3a4c6b10e91318604d809f013a38dc78181a31cf5317e35885c894eb116c53a4c5b8552316600e802f0475315e33c8620844b19e411246c18cc61b043e9485b8ba6216a629c2db0e71314601e807d23ea1c3a626c1a303323902624cb3d0939311e1fd856f13c131164ff89eb0726276a112c5d304b61f648b5830e8447088c112863a9887025c15691b8987b08541274c3b8eee0c648704c3788b60ddc1e4912d086530ce086836705ad30be08d82c69857026422e86e2984b0aec0ee912a9843079c0c64c1d821a306e0f180e6982f11c41eb4c139cb601147584c0f8ab215d2605c443087a3882603d1c91fe125b64b683c097ff38a40b88e0e97fb043c0808e26948311541f48a41078d1dbe2e1876e97f314442164bf787fe0fd477a4bf380ba05225f8c599049d084e109847a97df47d4056466b8d7619aa3d2c04b0f491b9e1fc84990dce01f25f5c11702363842373c6e702792fa62c586c4858f019c84a4211855a0b1c10891ee97cb118c2c283c297c7036c127802101112f562368bd497c3079c1a04bdf853a2f76081915a8eaf41543ab4bdb86d606cc34a4bd98aae15ca5ebc48509aa127a0a6c1230319051e0a6801f028d2f561c283d2979317743044bbf8bba1a521dcc63d0632177c34a43af875e008c1dc4bb786fe0ec25a0c2d90db20b8259ec6b70cd52afe2e78abe8c2f1e1c3cd85710c2e1272592c61d0d62172a590c61b05c51de63548778962b0e3c25c4b0b874e4132579c6450cc52bbe338878095db15842af803895d7474c1a94ae989b22b2a56ec66d0c16198a56bd1c90cbd2b4e1688604957f026404b8abe959747243314abf8ab2172a554c0690ed6449c856912b001e091a552c09908be1b8a551c09b0202039a550c01f04692a6e1be840920652a5602d90e0951f017411d4a8d83ae07740ed8ec49503451c3b24a7586ee0fbc525c3c314831db403f4a3b80ce133c38e902f02b928660d180ac939b18fc11d4977808603d41fd807e92eb03bc2228049016125be02183e3078625b63b6807c92b716142f449558246077c0d3818c92a303c4024844b0161250e02d915a927f106404645fb8bf61a5246fc4c502b9229e0868204914b1a44300489d8a5a1a521c4c389070e18ea44dc097056e433a44cd0b5048d073e17781cf0e2e091244ac1b721c122360f0820490ff11a41e94873829214b40e14871853a456a437c5f30a252196208808890bf01bc0f480e690bb00cc0a1436186c21a52429c03d07ea112c410c07d103347d4057481780ae456a3f4c44b08f50676037819c8fcb103c04447e3821a0d7c0f182048fc317fc34a47df803643823eec05721c11f5e08180590fad1f6e18c85df05511f5e14c915a8fab0dcc1e047cd83d201bc8cd47c582c200d481947c38d5e11323e0d0b302791ef608382048f770b6c18747b9889602ba3dbc46920651ed623484808f630df481947af806e0eca3d6c63d0d291ea634886088f4f0abc2c38713a076091a2dac2470e261c6c338920d0d4a0e741e284d90b691e9624c813c8f470df40ca430d861a3ffa3cfc05921c11e768bd807e8f3311c41be83d28f2f16e439a479588d206523c9c35d05f51e3602790e0854b11c407342a1854a1a441504785a05215d23bec10122b51dee08290e08eef04148ad47738cda1b741a94771836a06dc34a438387060e0431d476f855a09d4106915904c51d9e028901a8ec704848e181608ebf03bc023827f0e7d1d6e08784808d6b1ad43354759890e0e4424e47518bb641548d6474fa2ae02b23a6c16d0afd02fe02b81af017d1d2e89283c28e871194890473f8126317a183c093060d1b1e03486c68e6701a48b246b380d21aca398c09922a11cb61578732804b116c01246b980d61ae2394c1cd21d51c7e04b91f089970aec265471d88ba446a38cc09323ed1c563398ff88b7f01cc2df4711839a42aa387c09323991c36005919c8e17017411a470787fe40d203fc06500fd01ee032807a81030194040407d80ca01f2041c0650105172e33a85ca8b9319d42e445c78cea171a122c069048902c604980b0816b024c05a4263812e098a0c2c0950309062604a8188878b)))) (q (q (ReplayFast.packedGroup 6 0x1a5c1a346e98dd21bf23f8c06d00e60f6c6408dff0fe21fea64ac3db01c6035c2408c9519a201cc0368d6b1ace37ca6b5cd0d1bf60f747054d679bfe0fcc7014d65855e3592686c3e71a19222607180e100de01b401580270646423483a84cf0e1a22226b2c2b51bbd33466b283fb07ea33441ed807319023f82058c27f016135966688c9500e634dc687cfcf08023f4a67fc5dd103d2006267880099a30fbc1f483e3192a0f6c07180d709023f6a64acd2907b6038c06b802b003632541d884b519fe01b41ed802b00360ec425a80e301ae33446874d11857a0c1a64ac07300da34dc64a8eb91a22367a6abc1a921c1325664a8d289aab096c7f54d518c92198a694cd371aa234a4039806d1bfe152c7004d519a4a01cc6894d4fa0de19826a6c0f5055e1b8c16386c3000a01ea6a5c3eb07ee37ca6a4c0e30056423485280129a6f0f6c6404d2980e601b4692903d1a520f947054d2d9a5a3f442018fd29a5b0fe41fd8fe29a570f8c1f783ed1fb934a6039806d207a3832588c0e101ae2c42693c20f0d8d34961f683ef07d23f9a691c2b5227134860ec86fe9a3f380c1ef8dfa9a3b461c1234d1ba2ba21da68bc3db1a2d31b663683389a3303041bd48238a36208a631cc632365325625a8c949a2f00ac00d83b09a2b18441714d139a260ffc2008fe29a273f7c2018fe09a23100475e4cff87d233fa687c4811b4134361f08df69a1315642e785729a0b15742bc4aa5954a1b0a680c2bb0dfd33fe1f784811d81169639b82e68b43169431585a099f7038406b820499ef0f8c7d547df81ae1f7a67ac02b00362efc1d94ced99da3c240cf8e4899db068c0cc8e3c977f18fc5df4ceb86ee10b2673c7c919bf1cdc1704cdd99ba366c6c4819b1b31337666e8d8d033e36ca66ec1a30332362a66cc81b1bd13356039806d1bd20f9c6f84cd180e601b46d283e71b3d292e00b80071495332e039806f00da36c41f38daa999301cc0368dc907ce370a662c5dd0a153306021807d197b0e6c65cc6710d8932de18a82d106dd1fee23c87fa82a3054c0a890cc90370fa41fa8fa68fe31fc4036807300de206c6d547f180e601bc20087f11df532ce2f08694995b495436182430dc525be1b9896e8f2f1e5c1704cab98c20b82652d2490591328e3388398993f37bc0b78da89937059c6d447178e2e05b40b98e6e8e2f3a2c0b48ec882bb092c38b815c992f36b40b38da0992b009c00d81489927038406b8c91840a0c5c0ff4c8f8e6e0b8a646c16d02e639ca645c6950a5a0ec2644c13917ae31c48d947f18fe2206e41581551035321e0398071190715742d14c8181c6035c2404bd782722f5a632c68d18c931fe80d8021214131e6364876907d20f04004807c8d731ae412347538ea60d4a635c12f024a0702629c1e502c130be1b983df07812ede10588dd857a091a46dc52d0971227e3ce87828e4b013c392489980aa428a449c47107a5223e07280db0409222e1bf908c910f0acc077912a9107087c8504775885e17a434e8774831314440c4486b83a6046c0ae486380ce076c8dc485b871a18ea392c0ff0111098e13187250d4e17a242cc38d2119215e46e85a911b5214632a9056909717bc32c8512909317642264795883e1e54211484780a2022a2b8c5590ae1210e307861118ed21060f183be902f1a4434781c3102e070240fc55d0a15204e2bc850b00c22eda408c5d901560eae30e86af089d0e8e1d183ab0071060600f8180901b016c062480b9bb63d9c1f18f688fff2204048432b913201fa048c091065621b44288843101a216c3ff87c90c42202633a886a8fff1464433432b81220c4426486550656218a3fbc6510ab63ffa2e6c31d0afb19642be40918122173441e47f38ba231e22e6c3110b9a132432a888b0a66224a2e6c3110656171632a84c8865b195c264432b8a6214dc44f417f8b8a1adc24e40a58a4e2b2a048c17f103e0244052832b0cf20cb440887ef0a3240143e486210ba6204a196c6790136027418b852d038a04d4196851918a614b418b85cd20e10cb642388028657029419585210a32220a195c679065a13a4195432d8ffe174c443432b8cf23fc43e482f70c41029640583170fed024604888590a62215a048cc6b062205fc32585250cf2028404d8091013e027417b86210f92401433184dd111e0b74292825b044a3c447708e511efe0cb419580a508ba30ba17bc5d90fe505fe635884102fe0bda3face8b1cfa066c70e417f90820c44635884b0fea14b4404817f19011fd6425809d0fea31fc404817f1d8605544244c8190121fd406e80d5013a07fc0f88f0498ff026c04e8317038a04d4423d1e120090bde3fa82dd005a007404f809d108e052409c82e30e6a1d0417b8848909b04e463d4845909a211263dc2e318c71b643e98662909b17444264c618d561cea440c3150136027c1688c6290fb0b6409b82e290ef0b64171485b9fe21374431480d8ba621aa3fbc67910b61fdc40691b30db219b428c885890c30cbc38a48558ab215ca188c311060120a604f8c611052066c0cf8e889053318404d809f1c320664721481f81ba028433d834900251ffe3ff8855239240123f9c5d310f90c466358311062e21cc1ae881f01420c5c439835d00260d9c31e809b013a1fcc2968695038a04d42e682d905c61b6482a88290cee) (ReplayFast.packedGroup 6 0x1d541aa50398aba134271bc479102131ee1bf843895c719143258ae28c1738dc305861518f53ff68df8cdf9ffa1f2430c8cdea06b1844655502f8a4614645c550298ce619142ea8523159540562eb9014a04f14cc50b4bb18a662ec2811c5230a322e1a5c6c5190a462e3280cc531178540561168b40a02308b44c9500b8a32148c5c75009826a1ce2597c5190a462cba5c8c22d13152bae82a86ef05ca2bac2ba47cb8b5a1f2c5c84e379596176c3088e36972b19143238b94a00b14948024c6198c2303a802c52312592bae1c78135097d1526292852312c9151e2a3854915d5258e291852512c5259e291852512cd3ffe2918b92871b17741c64ba78bba18025bdcba70a3a2dea5bbc5d10b9e2dda561c51915852b4e2ef8ad29ff71af43304ff98bae18827f4c5df0c01260611689809fc740a42b84fdf85b21efc8354fd1872e185a7e7c60522c13f362e88d7a9ca304e47284bbb8a622eea639cc7309493f2e34d876a9f4f134c42845b985b219442dc4c6198c20b9a75ecebd1fe1126e33187c90f361cdc607849b05cd3dfe6398bd69ef319542894f778bc60b043034f2185b20b8242dc38b10b53c4630e86b1172133ee84285a094d3173c534438d806e008c1c64b918ab617942e34b41968219b2541c46f01cd29ae54185d70baa29aa541ca830bb22e42534c5d30ba229a21c6c38d06fe33ea784c52112c3149429189609e0707cc3b94f0198c20b9277dc2c1054539464218e509def0dfc815908c8c0b119c302473d88ce4232251c73d0db21adc336861309453b861cb85d518913b16236908c9d83106c02a84209d7b0b646734eb98b5a287a2d2c5a50cc536866d089569d2303941a34bb18a6e2ec2744c3150f592c562698b1495d70c945754c658c92319273ec0350046052273dc13505c539e609c82e2973f13745cf4bb989aa2ee2739c305199939c630d82e08c9b193419286a09cdb418c3dd4e69a0b61eea728c66316431f2439b87871641127e30d849e98ef134c63b4db38ce636ca3e5c6450f961eaa725c7c90cc9345631085db0f92415468a8660967b2cf42514e498cae16726c0cf870a9e3cb25cec5330a6e2e72687c4eb1b0116962d287c88e0f343c3834e4380c208ea720c02304751bc630f86948c0b11bc30242cf859e0aaa2e5c6f10f56172a71ec6d910ed2bae5758ff09c6f41541714ddd83be039a6d9c6210f9246fa6d6c7c90cbd36860f888e69b3331c41734d8d881a16826c5c6550a19361e27384e909aa2d7a6c0c4e709aa23ba6bfc4dd1201080e0ef8202964b19d42e78b2496432c8424f4b258ab22c926bdc6730c8a2b2a6bbd1c90cc935ce17e8d4098cb1374565477588be1dd2408c52b1021226e0ea889a8e7f03bc39f480181f22002344c68918c931e607b8c789ae3041c04648878126221a6b7c0fd059530960348c24948303dc5204a3b83b628ea4adc46312b5073e15d81ce804b03dc0124d178b9e345a689c4751a2502c602380b09a5b14845eb4d0d87de3432695cd2b1a5906260eb818891bf076c46f47b981e21ee250cc0451431214e07888528e3f0adc38f471d80d61c7238cc03d0e3132562298c948ff701143fd4c0f8b9e303a61dc105187521c60828870912b040444a470f81d61c3a6b5c193006a4304072908d03ce004a444c06d00e622241a748098cf220226b3c58d0d71352633c861c850708b414147cb8f96198269bc62d20ad34a6019801f0475349607a86b8878b0dcc1e24d21820a030a35cca4b0d71052e02e814a9a2f0e5c6074d1387d21f7a687cd0f20791c1e6878e0b0e0e3832687cd251a250e561cb839513b12fbe01e8bee99eb10643924ccb84160aec122478d81fe1e3211cc217047133262b28038992b0dd421e842c992708741374bef81d62fbc03d4c87809a0fcc2b7839a990304a48c84b11924a08b449a48dd811a022c06d8827804640ca280c2d91ffd038e2c688dc81c301bc036850101c20f6c07180d7104e2c442408dac96231404665482780de0fa41f78d371e0120060d188268a03325428081691001140628080e107b601b46408d6a910b146c243849c8a0333241ed8d291622038464a80e301ae01b467a880102d2343c280888509023712442c4b107b6324a280c02b00360ed44428c870cce1402687c06d1a920cc2442c07100da343c442858919023772442c1391109343e0368c811c1533d664a8167100320040704cc98a9e03846948b111a2e12c41ed8cc91a92324e6498cf499930fa4664466b8cd6154a67dc23509991bf62f6835b0df933563c3849c99a3099434a4b11962201b469b8cd51bd92c4607083ef07d20f6c07180d709023f023f8c1db0f83133c0ac40e18fe201cc07083db01c6035c7da840109023ec2070c3db192a1fc40708c810f81209e13f80ac8f832c443e08169104e0d7467d48278f8201cc03888271ef23f847ca8fcd055e03dc690482780e601c42008f771f263f2c15780f51a411f06039806f0f811f7e68783f507f63f82070c0e101ae01cc1ed80e3104e120423c8f408f833bdc2008efa81c3153c0708d370fe2325403780731dee045c0b980f3007e0f6c015801b1fc20fec7e7807b07621b1424887c081c334dc64a80e100e6009c0cb81990fbe063479047df992a065c3f88401034601cc3ef8e648ff7068c07680ae8dfb)) (q (ReplayFast.packedGroup 6 0x2fcc5468aa10a2e2a9c0de907501b2079404385051b463f8c5378923120e23cc48c4aa180662a82883c0610a152a3618b8aa70bba18fc8808a8d0d2a18c4266888903f6141404683d905ea0cd452c827b215e0ce2444c8890386071c04e90830246205402f80131d2b0dfc01c4a8d9d2a06ac0d981f903f6145c2ee8aa7062e44046828a8d1656135c52c8ba10ba636cc766c4e9212d2a362ee8ecd011a141468285790a1226bc2b0904906be093c0b08a8d1dda37bc7b78e591d5e3e840b480eb1a013b362ee8367135d2bde2748af69d2b2a9c76685dd1a0a15e4284855f20920ec474a85f69d9b2a9c2ee85790a121804301855f2092044424083b11d2b039402f8a709b473b3474a8da302da39d2882c11702b1440616882aa9d9b371c6d781731d99371e0b381691b8d43fe1808cb6a1fb0b4413882a2a18b14cc5224c6da15e31b258dcd8707b12c1616889ae8eb31cdc3c391ad16122c6c57d87591609420e01b803320ea42f40728bcba11a004a5dac52d21052ebe7f7908294ff14cc29b8bb48fcf29fc58c87e7179529ee53e85e514f52a9e5538baf0bba431402c82350ac2142a879c18b038207840994ae5964e0c7c57250f18bb2271a1a9c32106a522e618588b8954f02e45d785dd154e1422700c3e11c0143165d790a297bb43c44c14aa7853226ba3f3c25b0fcd049e0938aa693870c845454999935a270c18f89d6904b2094862899895ef13c457b412d825a18ea5d7c05b175e2f7487950f1a1e2264a87ac3e7080237a27fdc3211ff543ce5d790eb179143c62d6898ea1db424456550eb80b61dda7fbc0db0bed296652c84d6975f2ebc14c80b90bba26ba7f6c5f70c0d26be7f68608904b0c9419789ae81c303844124fed890211ac3014ec18c8a3fda6a6c521043746b42e8821a9a1f01a46a64c8b83ea2bc62918c8a954f2bc41978aa6991711e42a94baf80b62eba357c5d10d5d2ebe18c85dd0c7e15e4318855f19152dce2098b5785f619ba599c52d1fde00e409f84ba8d6f28c484b86b70f1f221450e46b78f1e1adc36c87d11fd92cae5b984e916ad139e5948b2b09ce2cca594c4e916512dce5b984e7175d23b668788ec9cdb24645aac53112250e0e16f83829533017c0a44127864a0c8454c4125824a049c31d4a71a0ea06f23f3d1ad064239b2326c7e70c99029626c80a494b7006c015806d00e60edc20f44d796aa13ac26b490189da13dc48045758c9615d252cca5909da136452d4a5994e2138452c4ba189d22d4c2708ba096ab2e8c48284e316a9135e47884d7122110862108ec120353ff61168ffca18f03641a345c78ab2171a832c46f218d2eb63398675175940d619283508d7b1af47f8500985f61322059d14701653c0629684ba9993137427a890a973f13a45cf46ef85b21bbc6034b15826a12ea3cbc22d1e02303a39dd05306dd1bbe26990090975122624489888a2b19d428e85148ae740d42b945638ac63322355c5d70ddd15d611685d70f2e120c116864b05b20b8439d86d90d561f4c2ba8b150cc51bbe11685db0dde415417382e1026a186483284bea1cf175c2e78a869fbf121c24b4c6181fa11ea24dc677180d125e3258fde892b126c24a849718c1439633a8b40a1bf13e45b3479785b21e5a86ec4fd10a1435e17d85c49cf30b6473c50d1845a2652575c48315d52dee2908b7a97772ec45dd4b3f8a622e1259dcb3b0a622cfa24fc5db0e721e2424f5065871e15d2561c521158502f629980bc8fcf1f9c7904fe38a6614dc4844b378a662cda655c5590b91317e33a8fe2974b148428c8ba490ab08b4655885497b3041c0e3461d8c3a156462f4757a0ca1d5c17146f78e6e1bda152c073054929ae2d58bd8889b109c2264a6994d229aa867c60908821072861c38903292d460e081c311ff015c0a448f391fe1abc47948eda1862d4426f88ec9fef198c7fb86a08f9704b490f45078a0e1f2a866d0b30ec9430e26d84f3120142fe27e866ea1771df402d81c4a173178c7bc50698a6227b25c0d069170217642988a78970314c45c0507b80c241ec1d84bc1979a14c45e0448f806600dc2474f7f82723dfa162c2c505860d1285ac5f308fa1802858c4ef1ca142ae2ee8d04a13f148484f46af890e109c273839108f2127422686af0f1542a611484d0a14f19d460350a5871e428e2ee8508947b428c2ec85d11479428e55e85d31469299653285d90ba229ca532cb790ba629923bec1c10efa07125b8c39116e1427e291851916e940f6565860f18912d162918b44951319d481e484995121b6442482e0a0d341a42e885d314cd425e50085ad13b5294e2998a52a12b192c3238ac496af13c45ab509389ea241a594c4f11651361e6c39081120a137c5d150918c8a2b86325864715c1423e2378f78a107140c25c508189ea137427888eea0ef035406e820510e52b76487842711ed0bce0e082f303892b5633b867515a92a263e98adc909318543088aca8f23148c28c8aba8a2b1f643c885148d6b1ad44244a6f951217442e98a6e95132a242ec8b98a0df13742788b60a0d7148c6bd4b97972e17442e98a6c972f2a1c2ec8b96a0d329f42ec8b8a9cf7120c30d8e7a966f14dc59b50638c5a12a482b45078b5a141c6d950618b46167c826c471206539ee73d84bea083086411a503d8ce619dc5e6503b8c42) (q (ReplayFast.packedGroup 6 0x32f60218375088a32f483dc0eb00fd3c1e23483d69c8f1f9c2864e3b9c76067c0cc8e469c7738ec0d18f069d033a04711506f8f6e41960118088a09339fc0cd8e8c9d033a3c0cd8e809c7339140cc8e3881c7083c23180e29e0b067c782500180a641027fdc04100f9327e64f817902da3bb278dc03d01593a5618b81c29cef05b473b4e01880e476a6b7c37708b60f0a6a4c03d00f90e9600f8d48847b018401c83a504792a9e1599099154d084610682750421352601a83b2870700dc01a83829a4b059c70e4cdf855a0b2a49fc10b127d33462f0850a911b041c44642f385e607840e04cad80a20522655c46d070a065264dc587176e1c6c35285b2991f2aa41e18c878022005c3634c798ba617a2136c5df04d9183609c8c8e8ae731e4306857298f3337c3304c3f81ea329403f4c2f88a611ea11ec061047912e67f784b897d30c549294b0580c22c1257ac4d915ea2bca5eec5111e1d2f6e2c685871f692ece1578d24819b019406644d7807e04640cc80f3030a135c03e4baf887a321a5d0c1db098a44125cbc461185d2e5622d837707812e3608c81cb030920861fc844510411b9e01f86e696fb074c0ac4b71a1c2008c8464b4581ea01fa597c5230c412cae231820b01c520c609d8876905720ac2988830964704e473a4b1987c63f6a581c52d209d2c061d38cc4894b14a42524afd899e3da257cc16902ce3722360cbe900fd0be616c86c105f12bde2ef82d10c052bd63e4878720952b962ee881f874e207a0afc20b02be332a400c04510012b8622a8c78954f0acc6b7496d82ce25b22e3c5cf0b8d2a1e2e78caa94f719ec5df45718b9e15c2058c0ef016128660768a18805717840154a7180d232b20a8c06702a11fde33a87f68e870afc3a14a6d80ce43ea3a5c31717b5038e2c6874b01c525b60e691048e230fd4021807c800b05b463c83e9205a1c4400a800512d9298e028808894ab043c8cd48138be6039a3f3c33f01cd0b3e7578def02d23bb205cc0b9059d1f0e6958df91c02383207fc0ff22b51d462af83a50a151ade865801289af436c36244058b2e18ea1bcc521168908c62918c6481c3123483a402581c21014553831909ae1d441188379004a41dc119852d175d141621c801289af0de401282fd11e60994296863f0bba4004202402b8ac208c42bc4025880a177426b8d05046208cc2ae8cff06f22a9c409831901160c14282904915320ec41be802b0062160c138891914aa361c169922909023e047dd8e591f7e3ecc6f781c90e0e110c0128b4d04ba2bd226bc379060a101418c8aa70bba18fc26b87e70466022c66844e783be41d226bc379060a101418c8aa70bba145c2828a63045208cc118808b0f8624641608a6d14e2135c35b864509ce3b347fd8af694e33eec72c8def1f863eb422283fb13b129b621c9161006a2fcc52a47c394c608c418c85dd20922a6452a891905a61f0a531c3190fcd2956072888f14e1294e5728b4294a3078c0de4a4f81ca29268b080128fcf177428387598ac2181235bcb2b0eb21f243318665172a191c35b8b71212d1f0e24085f70c01139e2738af30f921cdc8d68c3e8ea3177415484cd0ac209c23a2c49d110a12145be85d11765141e13882a8880b1014283906f1461141e1bc85072102101238bc7171b7e326c6ce42f586761d1417a46b584ea0d42202c6b5080a17746828229146229bc80588488d6b10145188a6f1512402c5708aca8d5b19e43a8440586f217742028cff1a0a0e3c11486730d5a27543f38b8d0d6a2e5c5318a8714da29246a48479084e1f0a356c67315e619143e487370d5a46b44dc87cf159526e62ec85d316011f3e28c852315f91ab657987c90e6e46b45238a430ba241aa202c379080a141e4c989d50f9e2702202c40506f2177457987c90e6e1ab42838509045246b2356c6ad14a510161bc838f080a264c4dc89d48f9f2e343e749b98ce62e3435ac6b50f9f0b6c5d046b596462c0c58c84270d6910161c7837915e61f4c36e87c90e8e1cdc20286ad0a0e0c841a891ad04ea1eea283c9bf137a26c44dc85d30a0d1ab686283211d8214cc53d440595e61f3c3568b2f080a43c46bd440597ba101235acaf9160611e42ec85230d69293612a87ba880b293c5268a55080a2942636c1e3218e08125d0c9c1145a0c841124b1b9fee181a582c0a11d2922262ee8888951b0cec0098c6d06692966029808a8eeb0ddc2e1858d0ee9248e8f681c2920f177467f907b1a0923ce02a808a911326bc7fb860285af3fdc16b46058bba15e21c6c0db05ad0de618b8aa70bba0de41c682d1124644021c6c63f0bba0c5c2968695111207ec0fc808d05ea23cc19d8745002618141c6908c8e8b42bc3a28277067123ce2ee90cb0026419490d86008f7301243dc48898c7e0c5c34a8631111223cc2664379862e2a9c2ee863f151a0de434a890705a24362483c8f30a0a241c0c183d906760bd452c8277208a0ce2483c431163523ce18b81c3038e420c385437991e607ec1bc85dd16090de647981fb0bba26bc4798a8d030606ac0d981f90a2e065c1b3835f15120de452c84d709d2241c57b4379954247ec282908502c237bc78d8f6f1f023abc7d08eed02d20de2479ca8d062e2a9c2ee88f305a2248e118891984e20a9a483c22905822e84532825b050123ce6c38a8d1542) (ReplayFast.packedGroup 6 0x45fa00dc191100a17f4168888f23ae0a1c34489c3115600a400d89cc938721fc41488d79592278a455c5fd100a0644447828705a2475c344806504e611f48468581039222ac6b08d85186a35d46838043088a117c68848ab8c7a235c6b18c391af232f422288ab0b5227da46bc8ab00ca2b242c3840d1a0630546748cfd02f2352415c8aa4915719045008a2713e626f433a8d4c911f18fc3208ce319ca330c6698587143e28041cb89f2832320142fe863f0c46187c32083af080e16740c8824f1c86339466b8cc3057a359a0c8c63f0c8200840c84625857a48822c0c63f0d1a0b4c2ef9229077e026c62d43b58c7a0b441828581076a04846338123190a270c31f8d29199a00cc16982d1040a329c0b683410c4916064e1863f1a52333402083b50242319c013802d0066190413980e50b0205b40a38ca7032e30740d78d2f183e428407580ad19de1b4c177918719951606072863f1a523334019888f1a66160410590a119dd223e31f8641030116064e18027005a00cc1da81210c7e34a46668123190a189460e8ca701e6319c04a804100ca045444786c321de16043f883751a6a40fc69c488f900a3fea312cc671a5e4284677820b039d0ed6013802d00661a2c313868d0c7a189416982d1060a2fb444788ab0266319c1da80e721e6079c69790a111ae0bbc67743b593860b4431e830517da18fc6948ccd166a35046858035003e190467c83b51a66311c6a248ab911e18f4168830517da04a445581e11ab922ae6428ca7219606644554d5d85a20b4c102488f93860b4431e830517da00b4169816902e6319c653888f0339342e168863d060a20146a28d0b02d205cc6338ca71ab307848b44d0b8c7e231c45e856f082634ca67cc9c300ea00d400f863f0c82177c62083b708393106238860097f718f46b94bed8c7a0c146254b359386009c016868b0c4e1a3431e86410c4a0b4c1688b3517da039c8798305189605dc5fac8c1027622aa5f6c63d0c8211f46c34b358d16189c3468625166a0814879820097cf2f9c7f14b3597ce2cd24e1c01f05a60b444e14be78c7a190426a84dd14092cd67f18c550aa23102584c47103292b2656485870b1235b2564cd0b0b0a33e24e1d01b1251203e8ef847a900f44944ed480585a60f6c403880f138620146be8d5d1ad20fbc0478bf4900b203c4e188051ac235641f583ef1abe24fc5f6480587b620124e1c9c3101e201c1ed863f0c820ebc6ae49c387b60b4c3da480f8c7a0b44182880f07f63512407c2d1101e24a631e830517cd20a631e82fd1a891a2601b80230d11203e1ed856c900f0f6c40383f307ea15b45fd480787b618fc32083af07b63584200856d17d9201631f8641075d07f6320814703fa0c1465381731895200e00a83c08ffb1ff40fa81f112511ff645d81f311551fe60858a628fdf0c944e1471d95922c2418f8b348c17175452b45bd87d20f746fd45a78212023a2b6c109011914562e885148a7f101c28540a58c92029213ec13b223509867f8905b1fd500764228d91005a007438e8197028609843f7871d026e14fc00e802d032e050c6c882610ff220a406a809b0b7a07c43058e1304fa11242b685a70dae1c3c80d8d9a8adb007401785690ada08ec74345bd826e16f429f47f98a7e13d43f7c8030ffa109c40242618142026c04e82611b263c2c0d18e3e8e3b364429f809b013a201c3f781bd0e3a04d4404880f0ff20b6c17b8738901f14fc27a88068fdf1fbc272880e9b9b026c04e852d1d29201e6c8809b013a201c0de871d026a14fc17b860a8b7b364c41485bd0c15364e050809b013a09847414879826e182a422c5230a3221e23edc09b013e1f6a17bc2f71089364606e80d5040a220406e80d5012208126c7c657201120fe13d82771d3520f62928f02906b05a4753482f807a1cfa3efc3ef0fbd14fe41e853f0ffe0bea29fc5c5107e20d429f882e99db149433c81f3207530de221811e8e3b0c64439425f99da3a0212ecd9104ba363c13a8d9284bb09dc13d8dcc83130374048834082a338542b78e208153074c08d837708b6133c2888a3b0e3a30dc3b2876921b6422c8168189030a10b40ac825d04be029c05481509b2336446e5827f1bbd44fe01b803505bd44f62ef87aca27714b418b8a7aa27319d42e8852b0c4144de2928620a26b0a2c8ca5133a3ea1c3a46bc64111ae04ec45651318baa15ca897d24905951866325915d1e410b8630c82e08edb1db45ca51178bae445a896d1470ff544a6361807a99631db40404c9d81ee1c42582c2171609317e2e78c5e8eeb32c465f8ca1193a1dd465a490389ea240a7f1cfe30c7a13a409c8910a24b04ec495512388fe18227f1c64113f539b67f18e6c954f03f4553431385b6096c189511f83be47fa77dc31f1fd60d4412a8efaa23714a439c45018cea156428051198cf2401a44ec641063222721c5c38b2119445e11685728c2f185c6d647af80421eba88ac5e10af1444e08381fea22318fc3b885e112852a36343868305462a3266fc0f519bd442e34786910385442610a8a8e9ffb19142eb8ffca18f1a3c34982a6897314b425c40ff809e03fa1bfcbcb06fe004a782c32f05ba0c3a71cd0c71e0a38e287dc52d097d43c604f8a54a1971a3434581c0a18f068c71c50c59f3616247b25099857609226b3c4631acd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2632110c221043a386411480db0212386c15082750fb2102c71584d102a226323ecc03720651d961b38e1c8b63007c818404d86e61e0c22a801d0b62083470d80fd009a0f043b2846f1c4a0a2c5778bae8ecb041c0ce8253899e383a026c56f009a0dcc3b28671175e389490686cd0ed61a6c3c187a71b1216c4106846f1c36094c2d947a781ee01fa129c5891c2e01c490686cd224e007422a806b01fa25dc1298d89020e039c0e481e322560ac470f472b8e560f0a106ce1d0f3a38a42158e210882385402685b106e61e0c22a806b06ce229c0ef81e11c22383c04a811b099e0f043b286710b162ebc1068e251aa638622d8c79d1c5210ac71083730f0638b4004858517ca386c3b584410d3605442d8865b240a38723cec107077611d4269879d083602323cec05520391e0e1f483e507ba36243bace2908563882129c0991c4a00241298e2c859309d4164472b9f9616ca131c2b904c51bfe04b8d268dd72f8470846e181f2074431246a9a07e3892312c5870a72025c0078e190f4e09cc8574539855e01a436391450412083c139826f1c310cae2c3862502cb000c007832a802f026422992208023383c5ff86fe80131b842c283e7056603f422a806b18060b2400483c30ed6449c34d869d0f0616cc4ad85ed18f2318429187d90d522afc29e912a80130acc07e858507ce1154035801100120f1c3b591270d3a44ac29e85ec8013004415980fd08aa01ac0048539225500261b98e21002e002415980fd0dc20b24139858507ce45ec8c386eb00fe091c2d98d891c2e15a402a81651c2a09d46498e188dc316141f382b308aa1cbc39591270dc20f1c390c5370bd91c7e84e8e108e3321bc07343b58cea0ed236bc8af09d222ca346ce390fe91a2e79b8dbf02e23b22093c12714a519de7f88ada8c3f05c40bb81791cd51506079917289f71c7c390886a84f713ec13d82751c6513ee71782771da50ed633b8679162d080e6058eb681bb037475f84451c4d0376225843d1c49018e07b889f0515006e168801b1252037431f863d05a20bf4653820317f610ac0c1893f03d6018c43f861f105234f42b7844b13e1080e168863d05fa0374653824d18ce080c62584c51fc5080e1da854081bb006c1da864105a224a465682d1003624a431e82fd03da1a2c34682731896080c0e38c1f14321b4c89384fb0bfa41e440288291a8e34cc06e840f1a6a1a261b98be489f70b4431e82fd189609cc1018c1f003624a469e8a190dae1a8c076863d05fa19042a88bfb09f6104420b83db1a6a34cc22a87e88b030734263815a8a83190465643cb80460f4a101c01b05a207ac494401b8c7a0b44182801a83fb0084870401b80360ed432082d111fe2fb45f381919a8218f432084fe80370b4443f880500360b4c16882730e32065c31e8641060a051c0c88bec8037080c07b88050036010416982d104e621fc0fe80ad0f3a1b4a0fec63d060a19040cb81fd028e2fb40d18169194e07846334203900a006c020863d0c820b441398203060a21fc69e80eb20f61b148a380ad032e051c5f68d0b02ee3502101c8050c7a190416982d104e60c1443f8719032e080c0a38bec8407307c38c81970323068c0cf8ca70406321200dc80503220b4443f854103220f2c14386890c7e316400d83b505a60b4413988210b02112c30fc63d111d160607b863d0c82314438786d7060a2fcc5f686a302d211ec6338451033915060c883cb050e1a2431f86410eea20140c883cb050e1a2400d88071862150439e8c2c8a8317f461c82870c4630d460c863f18b2187c2e185410b7e30a42ce8585187a228446b847d0b01150661c861f03be078c604854118461a7c2888bcc900f0b441da801b079622ac13980eb100e3142455c63d0c820c145f98bed1a7a05a46ac8c66900f0644168880710ff18f41828c1e900f06441e582870d1218f4168880710fe1114447c3051a6521fe31e83051a71201e31e873d060a34f206ec641100d006e168801b01e603ac64c91d71819006e402801b076a190416882730322018c43f8caf184e037438c81970346052c627487f850e1a24410c63f0c821dd603083b687970b44031401b80360646168829900c718f4739401b85a2006c03181910a9e30c2145c43d185d06461da82d104e6201431e8e730086190406e807d0e321b140cb81a3228e052c4a88c5481bb19040b98bf317d9018e31e8305194d006e03286230c3e0b442fe88050322006c64c8caf197e475c1438043181a1a2465082b900c632ec06e840d0e7a167465a8c3d088a1dd2031c5fd197e0ae46068caf100a134c03180dd8e7a32d422285c31699018e2fe8cbf0c7e1904139847d0e7a296c2c08cb50392117c22283068037064440285fd076a188c30f82d10bbe09cc00d859f0b3a01c4234858110fe0f2c206806319a6357c8eb8215139a05e4613805d0e32068c627406383920194021806305160a646638ce519c20ae481f817919b62a9403e40638c7a018c10a89cd00ba1cf41828bed1a8234e460f81730086068c410406381ba01c403a868d0c8209cc67082a9182205e410e87190072065c0a3806290ff11a481980372141006e40285fd00ca006c0388c3d049e10a46718ce5006e0824663888f10fe335c2c289e2911f17f467282b9012e09cc23e873d0b02336c0e485c308be) (ReplayFast.packedGroup 6 0x362415b8e2b02f2385c06c81e90882387c70a901b0576082c01181cf048d0e2e0438e1b00f2362420c856c856f021c70d80791b121c6c90682b70ad9054690682b71c5601e46c481791c2e036483c808902a2008c0e7415180f236240438e1b241a0adc21886a51c5638840a883f70b650ade71580791b1205e470b83db0832103c20a8e291c4638842c484c30789021e71580791b12013470981791c2e072415780f9010e0f6c2078e230b12118464741cf8b0616248068e22810f38ac03c8d8901b241e404480871c42054401190a313c20f842bd8e2280f338ac0bc8e170eea03cc70981e103be078c7078e111c3e0bbc03c82b7039e1bcc8168007215a1b241c58583213101e63ba80f51c3601e43d9c5fd1c591dd63d981791c2e07243ba8e230b120fbc64782bb1c3e1f042bf87d9a16e020a3bac1791c2e1ecc0e487d91c4a0264450877500f238b43e08e1f11be383c8268035243d237e15d82ef0d66160c60b47c183c607a4709816d1c1d1dd63ec8e25013205e470b87b3039203943ba8e2d104e38a43e0923f11732a6c71047c182f2385c03481c90d861f04615482782f2385c201882691431f64712809902f2385c3d983db081a38a40a7882781061b0c8bd90ef184a387c0f481e71c1e38442628beb16f91f660bc8e170f66072421b83db081a101c7108043065638b400887c1855e1f62008c14f02f2385c03481c921d2025470881e503ce0042195c2bd0655088e11182708f670394230845d1c4638941c2908c8023004470f479d85de387a3a1ccab1c491a7e2068f068bdb03e407a85b59c2601346c4457f839207a40f38e0f17d61f021c5c07b010203dc1fd83ef1c4e38848078e22856f07840ef8e0f0afe38420d0c1e303d2079c70988a11c1d05e60d08179056e38b47078d8900f20e2c2da42b7a1420364010901b1b120adc1c58e0e856f085470a8041043a386404b81c91c26077c0f18e111c3e0c2c15b85ed0bfa38ac713840101ee115c06645ed9c32385470d82a104ea25fa2dad0a11c26078c70f81df1c22087445c8e188b2f209c044417981b231fa0a7ce2917fe05e40f08e1280f338ac0a78e1303c201e45ff414f82f238a403cc597029e385c03c81a11c1d165e231845908be388c7138e250493103421b414f8b0e0af40e4814f1c1e078470980f306560f6c1f783fb0802388c71091db1c4d053e15e816d1c26078c70f82ef04921c6c353874280f305b470981e31c3e1a7c232814f17fe178c033859701ee01e471385430b6a17b43d991270f3a27a42068e228f3b133c1e3459783c6387c15f869f08ca077c708809503920bac35385968bdb078c70f82bf0d3e11942cbc5b50bd90e2e715879d1c5a362407980e5180a30048428e150082094485085830b2e166410f8e2314ea0e2a450c74d1c211e766c4879d08ca421470a8729100f47f404b8e188fb317f470d438b871638923cec2b90aa11dd603282bd0b0e1b1c3718007225114f6039801d01cd005e15e845108d211b42f68e271c4a100407b853d002d1d9607b80cc8e3f11f462e412d857238b41568e1b025a256a2dac58304a115468fe8e188593389c4508e1283434284019921e809b0b24711819d1c560134714879d1c4e41e40c1901d02a2008400f81a11c1e131c1279039141513ee207906520190b260268e29020e152c713820d881e1ed20cece171c56041c0ce8e2d0592386c220808d203638541ed805504190b261648e231c56041c046818307b6102c70a820d82a2326a0cece171c56041c1068e1b0592388c0ce808d0306102c0a890a30fb10b26715804d1c521e7471390791c420dcc1f58589055e041c80d8183007638540a8820b0b6901367158107127e02340c18e27082238540268e22841b38ac08382c9127e02347138411041a388a164ce171c5201b4715801d049a383c262876520b217f41398e27041a388c238819d183a21fc70c8e1f03be083c17784fb1c210136026879d0ee9094e1ed83fb07a60df4710419d88e2041c036809f1082387c073819d0576077c70782ef17d60b2437990ad04a6082c12242c991be38a4208903100464132129c1831c29057617586a722410036006800f02b904b604b85991c4601ac07480db01b203540968d890216041c43f8e271c26386c22a82ad04ea201c8a2412d8b32388c71580e900820fbc03f86c30d9604b487c8e1b055a0b22096c1111c4e04b422a84591c461664716412d821a384c0888e2701d203640208583012e301460085511c46290438f82b91c5a16442cb825302c204ac096471f80ca1ca438f86e28aa3043470981111c4e036c0208e2b08021e9c2c182290d961a6c71584010b6615440a88a9b1c51256e0888e27138604246c481111c4e0434709895b1c2e294c71189cd049d294e0868e13021236240888e2701d2133c00249cd806e036c0ca49c388a611547128cab1c45256e04b82b508ae1ca2494c16d0fd123fe26787e88853434c2a284291c46160c1e383ef1c55235e0bc8082915f421470a48ab882222862a88e28913f2edc0438e14911f0074715487f80da0424073486b832e0632414c2af056a386c6678e189043115c5fe4807839a1c7e0e5871e900b162471547f583b6075c38fc71f1c1d1e0e0838bfd1b121e0c02087a68fd3058470747d99c32385470d82a104ea)) (q (ReplayFast.packedGroup 6 0xd1c1af8e12809b08340268e2d1c560074036801102a215ea106c10b02a2389a043c055203501e61be83851c4238941f9828a809b38ac03c85830b0e385c0268c3d1c29013671580790b0a388c2c38e170b060134110824e809b38ac03c85830b0a388c0438e270b0e385c0268e13115602245f183ca810f042c27d407982a2389c03c8e2308c638ac83c8e2107c20dcc1e1876b215a021c1068e17021601b400882c91a463862106c2510bc601e410685a0859311f41df420d9c560544713808702160074008871e810f05440438e2680f301e40268e1308d2053a03cce2b003a004403c8e17041a386c0848c5c841b3ddc085820c80f31194715801d009a384c00886e100f105460268150833b01ac07d8451042a087470a8e19055a1fd40ce42c79c3617b4238846d1c5a38941278215043a38543b78e18856f17b4006801122f6020c0b08bfe84973084708423f882612020d0cd8902f303cc70985ed1c3603ec71380111c3a055e1b39168825f0fbc5f2402783a230aa007c1112335003601a800f1c4600342288580801b003411f8e16801b1014707800d05de055c70f400d801e388c0978e2d0b1a101470781db099e092c08a8027001a45b20abc1571c3604bc0088e1d06b60d1c7bc8302825f055c70d84051c1e076c0078e23099e092c08a80110afe04bc8b6817905de384c70f835f068104be01a8099025e38920bcc1571c3615fc2028e0f03b6003c71184cf04960454163916d02da34941778d890342387a0abc5ed080a383c0ed800f1c46133c125802d900a00b2097c46f211900b65548c870791009e0078e23080a383c08a8027005a004407480fb01ce389c2338a3b1c49032e09781310995003e2028e0f03b608fc70b84051c1e055c1778e1f002238740078e1b06b60d02007c24b0bda032c0bc8583080a383c0ab82ef1c3e14e4007809506961baa007c5ed0a720b2c0078d1d0e5d032e0658d8908a2009c016801101ce042c16440cb88a210147078027005a0044065816d1c26208407340cb856e032c22880350b250ade15b82c988ae389a15bc03508a2045406784051c1e1b0c8778159206610342628e2882f300d40ca84051c1e092c08a803500661144236846908e2093c7128e271c5a385c0ed809901f60adc16383d51c1e0f6c0bc85971b110ade2348e2701f61014707806708a2076c125846d1c4a026437186c302ae00d40aa84c507aa38a420484111c421c446c44157880a383c033824b022a00d40ab845108da11a47128e2703b6026407d82eb22da1a8c2628e29056e0f541ed84090516388215bc157080a383c22881db08d2389c07d8115049611b4712809922da019c8dc869d08e238b42c1872082af00d4819840507b6055c81686c9059236242d98e17056e386c1c58bff0812166c710438b8bda020a15bc03300220e2c15b45b3859236240ab902d0d921bcc85683db049617a42d98e1b01960ada164c04d081e104416445b387b6092c2d9807e8bd32d142d9c0070489055e3fa85e91c3e0f6c2028e0f0496045401a8027005a055c0bc81951b12160c5ff816d081a384c7138c1d01f6115c2d945e987b61014707824b022a00d40ec8157032a160c0bc8d8917fe1034713845701f60adc2d9c5b31c2e16d62cc86068b6705943594179809a10440bc8e12856f1014707824b022a009c016801101ce16fc43f80e9021a389c6c48e1302da07340ab8a6d205a000c36482b687170e2c5f88e2c8b3725dc7154597865638aa2c9c08307b640ca2c8ce250b0632aa2c0c45b211a38922bfc027005a004407480fb0af7039c2358e268997164c2cd863a880b00448bc424b847e092a1e2c5910809092e70b82b51c3200cc138402f857a38b4008846b1051005e2c382bd048e1c6c3538016805300cc00887e908b203ec2c1803700ce076c0148e17043a386404b82b923721a742f485c31d8a3892014c1db01f60824017802900220af4125809701323864712821708da385443f80e71b120434709824702da4324361925484970af4033845901f60824008912b2372461c34e824b05de387437e8e1e87171164231845f1c4e388c71280a10b7d0ade03e8275880238aa0d0c06d002204241ad888f10260d1a0cec09704ea4512043c10b011901e643f8e1a802301e46c4801107b6021c71180e501b2165a03cc01100f2389c0438e2301ca0ffc1fa88b91c51004603c8e270022021c71184530d5105e60b78e28802300447098079029f153c713401180f2389c07d801102f2385c0e4819d03be078c6c48e111c3e025415d922081f703dc07d85b48023160c0438e2300f2389c0088d89009a384c45580871c4603941eb40118b06021c71180791c4e05e470b8069039203940a7801107a62f541be8e250132302c08f414f82f2385c15d82431c3e1f043ec81a08023160c15b8e29029e38ac413800300210ade0438e23039210247108043019a02643a141cf87ba1f52043c0791c4e021c70781e102a1021e03c8e27010e05462a78e12810f01e4713845502f2385c0ce81df03c636247088e1f01ee133c2654079810e386c03c8d89009a384c0bc8e1701b20adc1c58e2902a21bd41e28e0f039e15ec711840f113e1eca2bdc16f02f2385c2c0857f0f39073e71580791b1205e470b80d90b12073c71180230fc90f160438e1b00f2) (q (ReplayFast.packedGroup 6 0x2942001c0071c2e101470780030012421470a812d0aa1001e0038e130012000c06b802f029d001e0018009021a386c1568e19056638b41578e1701a21014707804d1b12001c711800d0d86133c214400d8012043470d80071c46000c1578e170f0622ba003c003055a38641598e2d055e151470b40038006117471284610339000e00884051c1e01346c4800302da38743c98e1280071fd40018e17100e0024074804d1b1201940a890e8800700442028e0f009a362400680031c2a001c36486811c3a005c1a5835d1c2607342a08729032e02541254017809a36240018e15041600240748011000e1b0c8648245002e091c2028e0f00e62f8453881d31c21005e2028e0f0006385410580070d8643241228e1d00220024074804d1b1201940b681531c261b8c1ae8072800f000c70a804d1b1201042028e0f001203a406d807b17fe05b47098bfd041a03ec0368e2080071014707800901ae01346c4800d000605b47098bfd005a1b0c1068e21000e42b400b8097013238645828e24802f00242028e0f01d2218a003c009080a383c0268d89000605b47098bfd005a1b0c1068e2100c2001c3bf810d1c362ffc0748247048a160c0a98155002e38ac711862500f210244498e2c800f01346c4820d1c42002406b80d5001a0824003803901f60df4711402d802201346c484051c1e000c70e816d1c260d7400480e900ca00346028c01219201cc371815303a609142878e1104123864610826f04d206ac149869480070024074802d1c3601fc1a5912f001203a40268d8900f61fd4001807680ff00442028e0f00e6076c03bc02d1c361014707800901d2036c0268d8900ca1b8c89590e91a1e1b0c8c380070106091c1ed83bd0b060f5c711402d802238741ad802d00e70254375402d880a383c004810d1c2607340888e2701d2036c0268d8900ca1b8c87486c30086020c0168e2107d238a4036ca9b1c4500462028e0f001203a40268d891c3e07640368e1b021a384c0b680111a02385a036c00901d201346c48065080a383c70f81d9019e44ac8c391030dc61c1436180db00da38840088e1705de340435985e900e6160c03b80fb0f46388a008c04d1b1205442028e0f1c3e07640268d8900ca002407480cf0dc61b0c006801121d224a4709807f17f901b60268d8900860024074804d1b120034008820d00f62ff403640cf880a383c70f88071c2e0bbc40e407f809a362400480e904ea01fa039c4051c1e0764004804d1b1200340088e2717fa04447098e1b0e9a0d34708886b0a8100b61ff88d6802f0024074802c80131fd41028e270342033c71180170012385c157804d1b1217b40398e2100860fd4066816501321642039c20f1c32027c0d080cf1c4601cc00b80091c2e0abc0268d890bda0194008837d044244ac04c8e2508da039a110c0cf1c46088481982210342033c71180170012385c2f6846d1c4a02641ea85830a71083e1028e270342033c71180170012385c157804d1b1217b40328011012e083c37f8c432256160c391869d22f60834710837d04422f544498e251c5a170c55382670bd60d2c19083411c3d08860268d89002e0814713917b041a38840678e2307b6102415b420d80860fd43d34205819e388c23480110a7a38aa0d0c0cf1c4601cc008845708ba389c37c8e24819f081406781a082a7003400881530fd108160048e17100a01346c48017055e17b41068e2a8343005c0048e17055e01346c485ed0342160c71584610419068600b80091c2e01346c48e2b0b1220e4396419da07e388a004c0710022002471386f91c4a06840ce8e22834300247138071002211a444780e6833b002471380711c56005c0268d8900220074073846b1c5a161415987f50e610026038801705820044715801d01ce00241638e23033a093a004ce2b002e11d416080090b6a388a004c583009a362400b85ed00220024716846f1c4a443c3b590f90a9e384c102834b19be0b3470c82731925005e70d80171c5505e62e1826280df010c0374157a3fa421415440fb87d21e9a037c3f500c501b64948e128053082c02087a7045e1a643654017802e160c1108017003a00442c385891c5a0a947114017802e20dc70e8017005200441ad884b068d00a60268d8900e2385c0398e2300de05e4707800d0022387c15d81d9041a340422a89291c3a389c0ab8e12802f01b4716801d002200a470b801701cd00a607d806d1c5a00740268d89002231740148e23210a38540bc81a08053007400680110b7e0f3c1e68e2704a600ec014902a84a701346c4801d002216fc71384010f4e1b2c34d85b70cb6152c2818e2881f703ec110c2511c2d06860268d8907de0104228800d002201fc36190d311fe0f1a07dc06d1c5a01346c48011057a005c1df8e190342348c86486c301f6388c231820c81f701346c48253009a3624041807f008610147108bff06fa10241e94017857a01346c4845101f608347118017041e38648fd820b1c2908361f786b881f701340d0406d803a01346c48011001e389c07380fb08e211bc7118e25221e1dac856806d14ea010470a8c3d1c2e348c8fd8e1880db004400e800f1c4e01346c4846f1c4a11c4711910f241a1b34893809908a2100407d85f500da385c3d3804d1b12054602088ae80db01346c4800d002230940418e1f1252) (ReplayFast.packedGroup 6 0x30e08180c2805b00b47d3802d100e0de43c18487090a3b844ec480796b614c45b144af905612ba06bc82b01ad1bfe41586fe89f720ac27d43a390560e8a262c82b09890e1641583848ac720ac2b142b790560ada37cc82b0df1003e415800e900b20ac60d471990561c623fcc82b15d91fde4158e46847b20ac11e44b9905612e23fac82b21e11f9e41587e68fd320ac52a47e59056204a3ecc82b16651cee415873a8f8320ac42047bf905630723d9c82b24511e2e4158aa28d6320ac82940e79056039a32ec82b1fe500b66c383790cba1ac45a385d5072e00b2358c3790f0612143c58b4f0d6231923c5c3791b0e1e0c770465d86f219723c4cd9917ad121e5a38b5d090e2d62016c7830bb631243c4860f159600b2358c5d50b9e2d3232ec78316da2d245b585d118ca2d6a016cb4f005a2d7a1c5c38b1b59182e2eb860a8a2b16a44f14487884e0e5c42884d3110a1e2c35890b90b8d0c362ac8427090e0e5c2938c4918be1454592865d06191e8e1c58e4a8f3b3f5c2888f1e8f2703144068057097d1a76352869c8f0719d44f244e789ce071a3bfc13918c51df6792854f1e991dee8168ae08eeb0d2407d476f8bc222723b5c45b17651d3e16c8f7e8d6b0c7c35a8fea8e9b0c6415147498ba2472a3a1c5d30fed031e063807c894b175425247318baa472a397c4b515311cb64f38a230b5628a22dec5bd1c162c647f047298c8e192c4d347278c6e18bc31986391106168a2decd130b7a380a391d17d1b150b8e25182e30c2a186c59e413182621df2326c5e30c991c8629684c08e3f18ac31684f9161512be3208125095e13ea38dc561042a15e2388c4430e1d1c16382819f03363a4a382c0030332393237fc09d1bb91bf637e8e5701fa394a37ec0ef01e23e1a37bce5b03463ce2379c513069117d632485f481af3fbc25f408381ae020a059c0b30f011bae029823a8dcf12bc81046e380b208ea370c8351bc9000615780f5000230fa35cc0f5194a25da35bc5330a622d82359d06d0cbd1abe49d85a9126d1aa67e38bdb1ee11a9e41f800280f700fc079817300f518961f186248d4b420426f88f08c4b1f540218cb087471784312802b07451a76840891109e62d7a2cfc62f0c6e167a34dd0e7150a174c5e846998baa2612345cc7110451a263f78afa8cd705bc6cb46258a162bb41198508842303d4108462381d631a20eac1d503a63bc2183c44308a60c1a30ec679063e1dca30bceef1daa15bc774460d9d2e2be476745f58c96191456845ed94fe2f3a1c5c5d507150e16087838486a707d41a941d98a5a0762152c1cb054916f61f385bc81730c5c05c45eb88b633aa2a0c40d0a810836311820c839f11540e742f5a1b20bd22f4c0eb1a9109b6168826c8b9300f483d45b782d62e822dac4c3172d16ce0cc8b8c8aa3177c2a8459b88321fe22cbc1051529164e31886290b3a1a0c300840f23d6458430186b7066210342a683d88b23177c87e458d8bbe141a2c0c5d310a915fe07a8a748af705ac6e34551862a440228dc51b0d5d15162d78eb8870f0df41c384be8a8311a43ad453d96b214dc5b3453982022a52287c1011aad13ee02e906689d709dc78d44d781de1d3a26ac3e10d1105760ee815c899733647d8420d8c5618dc318820c898b050409f8562894b148c1cb84e90c2d0d4e1a991d3200511be15482aa8853177c44e4405863e0e521e7d07516a10f2e3009085079338042d043c785aa0f0e2ee9122877f177c16882a922010e7632b8c83210a34121cac2dd18f90e2e2938fd0871318fc659438588d6306a03cc31500f1090e09d84a482b703ac01e807b0d8643bc869809300ca076c23087f1099e43a400a815b04860f22142c0ab0a561c9c142434d84e20a821a0c5d9226d0c4e2708900850712d4823427b850609ec718414b9542052a187d13f071105ee0aa817a86170d0c7d042e59e563b740b68dda859f192c8e542cb8cf20b743df42c9a0da2bca163c4dd1aa100b626a802c856f414c00642a9846e08ec2ef9216800b115400242a582e6135a149c1370272254a133c26704d227c2141c0a304f63b4413f8ede84eb0e248194269988a099c1c889e084cf0e54622426386821432129c31f065e2cb2108c30b0421092e2b7808119720e72123c1190dcd091622e8bf8845f17243a4830e844317542e88bd2841f015c3bd41d983b2083c5e18bc1041e2e142e8893d1512145c26984f912262d840f884790cd5083e1078531171d083e0ec820f0a62437c5e7420f9782174449e8a8909a6083c736417b826e05ec37b8876841f07c423c85170cd508361c483d4840b14c450e41d9978224f473681d90ba2145c269887883b32cfc5c741a189d22b5a0cec5df102d05962ea85cf1715054e2e7861c82a3177c1688608829f177c3044143806a008c0a140d789ea035a038c0a100e22a0a096c4e9120503ee348836881af137c2758ba281a33bac75681691bd9033e0ef91128107020c48284d51221025e16780971cde05dc6d4409782e205ac6ce408389d235fa03fc8f509d223f203cc2d106d101de15a86fe80e7327c345406d85b6173c116831304b60a0c0cf82e4809b0e9c25e8635198900e612d8f04805f456c0de402d890a0e5c293849c802f0b6430687c91fe9004683c84410c11003618b836c80130144432400783ce)))) (q (q (ReplayFast.packedGroup 6 0x86c32d8483004a44ec4cd89e5130627144ad89dd13621394130448384fa16bc29684f70f06086c30589e50b5a16a45a48ab114ba120c28e8b6289070b643a184830ddd16be27b892b13b227942e8852b13361e0c5208c068b5b297c559878316d216bc28b857489ef09f410d865b09ee14b42d686898632271a2d6c27d09ee16b410d865b0d12009489d890d0b5a086c28dca27134e263c4de826113a113de2d6821b144e269c49b89f30cea192c2e8852b12b613dc56542858cc62a0c3e4427d8a360a1410d827d1292425a4e3c4ed0a29252618c821b0cb61a24276851712923b343c1899b13ca277c2ad8fde92931e0c5598b6f169613a42e88c0684fb086c84b851b0f0624ac4cd89e505b209f42e889d8905728ec15148278a5204ec63947e78fce17da28dc21b212e086c2d68a2713e6146c50b4689843614522d7cab310562da2276ca7b0049138611490a4850b086c84b8ecd050a1e0c4cd8521120e301a142c5ad134e263c51385210cea174c603421b89c213b42d7852d050a0074344855d0bc200ac27d91150ea208a43ec84d304363af4413421b9d7a086a2d7c4e110460a142d784e10aba445432d822912921a7475e49498f062ad45558aad0ba2319241fc835135d086e3c18ab51556086c54542858cb616bc425802509c2241c855822919fe0e3c411883f0509241e4838a570ba22982483c5d30bb22d3241fc78316810a163c18ab51466252455585d3050a20441608a0090732764495913913c916be34484e18b5e196c27082fd109600943fe85030402420479b4835820a0a9a270c84d09c11f7e3ef8d0d1be60fcc6ff45cda1ea37b41f78fb08b5f212c2d78bb11071147e295851f1575138627884e1215608a475e84e110962a2467f865b071e00944be89271c6e2672270c5cd09c213dc41a45cd954a192c33187c90e8e173241bc52315fd17362d7898d144220fc554825b107217343dd464d815604ec00144ed906e42ac11484ed14a627fc4ed44ed906e241c855822919fe212c2ee89c709da13641e58b29155a19345b049c7906e42ac1148cff071e196c4258025138e296e75e89ac938f271c3228a5b15e5294e75e899e893b294c309849c938f14a44e34a53a07a412c4c485d3141d186e557861b14a52abe6738af2920f21344834aa7860224a21e4c3c90c0127fe27089fa93c30d241b64907920e20de4258836909b47e44944837909a20dc4f0426184b6098241bc84d0bea20dc463484d8b5e1a2241bc5af106e2a9c4ff82d910992aa634485af107e2a9c510898d065e096c7348af2954f266c552c5af13492a8e091910a953b2c242894a9580b201740e34a858aba320c1be90609393148c4c249c78a4e24b2052c9d3138e272405289ca939b0d5c34a44fb803e0eb427d89cc921b13dc270890c89f71d4431f801d0a1618d4318862b09f52a0e33a86212272174c4c242f585ea004a468c13f21f5154e3fe85528b4b29bc565442194a21082164c5a51af629941648139137223422d2c6450b4929d6584841c94b71f2439b8e7114b529c60608d3a94db2e745034a5ba0e6127252ac4e914c9294e5798d7b0f9233545324a5196121802520c4dd13b928ee3cf82a6940311d45e449cd803a14242bc83ad0ff1270e6f78eaf02e63cda4aeca5911e614224adc8bd0b5a23224a9c2010ffa3cda494ccb7003a244e57b8151070a01e2052c6750149242e8288124920b008c58449038ba2109c788490189062c521d0c3a10fb123fe2ea8b2e861b0ed42d488d7144e28044de89f3061a285a1a9c8ff118e26ec1a989ce8d5f22ac35789bb2232273a357c65b0b521abc4de8ced13a123fe2d489bd11920d4c4e848f1999216a427a88c891df2ec429b854491bf196c2d486af03e6274246bc5a9117317544f9489f913e2892457c4a11416258c63244a18b52151411889f2858f04b42508a0b118e0b1c4ff44a18b52151450084a1119122ae4b188a18b52148c4f9489f8b5228aa2a2c5a9141904b609685a9199112ee25d8413097d14562a285150a8a278241fc83f13610efe18a83be9127196c281488f89ea137446147eb8a66282217acd1905e91a8635087eb0dba0d4459b487f803a1ecc0a7486b88fa11fc073456b844215ac5c9486589d213744fd48638d22180a42ac64914252106775816d1bd91b8e15186e3054d20fe2d789ba907327a42d78a24906f16bc27689fe89f713ec25f483591de16bc48547f38be20f342d044a1890a04e43248d510f921e1c250856f0b49035e09f80d68fdf148485847ab8ce619d45e9477f8d1e180a344c6890a6e2772344c02d13d1172e277877e84a7172c54e85cb04a62b9a2e5c689063e1fbc55b402d805a0b6e495899b117a05ec4ee402d805a278433d84290a5a260c11687831362266c4ef89dd13ca276416d86530b95175e1d280d68b97096c2ac85d70fe6109c3d58aeb0b9520ae3c1901514bd20a63208b02904f146455745758ab215d2305c60b14ba17645a4417b83e2137c0bd48238a4a148c4ae4821837e3bba40ec1c700b62f7a40bc52d09761234273481386ee2caa403c35f0a191d4e85e850c831306243f344e789ce071235fc38f0e41125e1c78e7b092d0ece1c183b2872b0c7c0fa87530729121e84e82f284eb44fc13a402d805a276a163cd2d0d7e0b1a1bcc6492395) (ReplayFast.packedGroup 6 0x3d947a5841700523792163c21b0072007414283a3006a04b400d85df0cb621fc06c84ff08410a16163812d90ca00e40a782c1025a178c425801b02a2125476089ad0d7a275a0a7c0390036053a0c5d1fd21420854151412d80363fa401c40e38072212c2c1815104e647f485080370412423424a83431f3e3e747d28f7d08b205e200dc0390cb62a9c10d84e10072007400d83a3006a11f4846865b05fa04b407188650436196c17e84e500720c645df85fd0056093c00e83a30c7e11f423f85df0b26120c0c58271054e1dc40dd8285198a14fc83c84131f663dbc4e1858911910a1631a86370c5604cc0f4850c81c700e400d802b043600741d1803508fa423432d82fd025a093c1ed849d10ca0a14143819509fe3ecc7dd8fc51ede3e041bb80e2850b0f6c851900f08263ecc7dd8fc51ede204c7a7412d89ca00ac31f85df07b6160c2ae8cff215614fc83c84130e4e197409685fd078a21947d98fbb1bde3e243b58f6e825b177c1e5401b8072196c553803909c20c642ef801b0dde04b484f87cf04c20c342a9828506a627c411486630ba21f243e989a90e8e1b7477d4593843611f42fb449d8072177c301406d91de227a00dc65b05fa086c01c84e10632212c24e801b0bfa164c3f0851710ca16a48428d8d00d916a690d884b0b06196c17e821b07b612541a1806d09f63e747a5840d0826117c7cd8f9906ee15bc395449d843600e4270849d0bc6212c84f886509f5151613886e289f70d0c24a8a890cb60bf410d806d1d82104c4d68f990c9613ea000c0011bc9127643285df0632196c17e849d0a8a212c1398495068601b47c28de51f4a104c15986b91f31127613982a323fa36342d08e01081e219424e4553a13e154c2d488b91091154e2a986d90fa6198c2b5c64b0c8e2b622a9d1ad1e422a4a2a2c40f19f507f632d82fd104a3cbc2a78f9e82af11f42ef85f10fe6229485081fd02ad13ee2b58aca89c3138432d830310ca13fc4a944e1909a00e2250c21b0072196c17e8343003a0e8c01a81950056093c41290c5204d12767e28f891f5a37bc15986b88907177c00e87b30fca180a185c6270e4d01b624a830a80731274036821b00720b241308a69046313ec250823113e100e610d806d00721274320867b090613842ee8b01074e1b4485a86370c56158485184d32186193439490cf0a2e11d433187d10d76154a270c48300da29a432d830304021ff465488ae8907086c0368039093a1384478848289f7151450544e1803a177458083c7216a18ac3fb448380da09844558a69180e120a24ec06d0b5e427c4328729076a198c56584fb0f92299475e878709c2127227dc99f12fa26a44d086750ba62ba2130c6790cea2c74130435395960a16307864b0c8e42544ce8ee115b1089637788df03e624d201cc21b050a00e4164822514de2dec544806d0b5a43b2164c5dd003a14b458083a709f618d446887f8844b219401c806d2122427c1648d7b0cc608a453287c9214639443c3838f110a231201cc06d113e01b401c8352817b036407040398b5e0894269828500da007418b82b7017a1a2409a87eb0e6a00e43a147eb8b521fac27a88d48fd71fac27a852311f51fae3399014844b01b43f58a690f9e0cbc16e822520d627c2112c5a91142263c1128a268fd7424453486730f222b2a3e7c9bb0b5226f22d7c06d058d107e81f8435083d15d65d584ef123d0a162d7821b0f9e1b44269857500da259c14247cf8aea01b444f47438ce613d447c891d1206245239ac4f512351a2627a88568aeb16bc036821b0aea134c36886888ddf273c2d489d08da32c041d3804d0ac21c2c85146898ce629a4457464d89f608d22bac06d200a42442ba448394d2120a2d7c8650b5d186e2748ac48b5f01b42d78f09050b24f48488285145d16be03690911e1215d66bd8501050a2e02280c92d0ba224e2272c63104ca41e4662406d9096223c03640398f9e40bc8d9873522d6272401c8790817b1c844a1881680db01b410d850115ca29a4544852d09ca15d480587910c96198c3e487471e0a40bc12d80bc8aeb1e4432586630f921cdc4bf88370aea16ba305c5dd0c7e413a2d7c22d1d7a46b454b4501a13e14022d2c30106d1140642585010b4a16b627490928b4b13a45ce4501909614048558cff0bea08a41c78a890c36169228fc5370fd50ade06c80db03f60d2415b450194d22a2443284e489b340d41a88355063e238a0aec46502b912564128998829719cc33a897a80db086c0368ae5109633fc855838f101a08a40a58f090929128e2518ab90a562532251c5290a4e252a24ac4950a0226142518a6521ca29ca251c4a3128a2bd44a044a385b220c409d882709b2128c2e88a788a0328fc51b8a3909b2186a24ac4951e421b6482a851f0a0224e433a85d30bb5147e5328a030cea19b2280c13b0006128c05584f78ba627d224ac927133e19344ce406d80da1254492852b13091256244896309ee192c28b867f045a15d424a896089ef27d429589388913147c493406d94d201b44be864b131a26442808489131513966bd8855159501b603683b50bb6405482a893510fa231a036c06d1351120e4938879116d01b633a866d0db61b442ed9055124e2694036899684fb47943f442618cf219d458f421b84fa086c32d85af0a5a1a2413e85af09ee)) (q (ReplayFast.packedGroup 6 0xa47e040178cb60c0c000811f002e08040988f38802f000400b811f0cea2e946bb82b516ed005e00b811f00020a4c000864b0cbe1f243e387410e8e0a14150840513750a4e1308675052635dc2e88b7f0a6e2e4a149c5471ffd0a3e2928d76823f047c32585cf0cea427c56540178002192c32f87c90e6e005c149828f11cd0a4e000864b0cbe1f2439b8017023e21dc0a7c2931175047e000814f0a2e047a0a7c0010b9e029633a8d76802f0004325865f0f921e6c00b89cf1302342200bc3190002196c18180a511ce2ce400b852d029e0af2052c0010c9619d42e791cb0a2e047c0524017802e2ce215ec1551ddd0ad62e887ef11f10a864698d5511c10a6e1f18df0851f21f44ab42898ba6174451a42878a460b3a017d179213a470406c81e1005d005e00b8b30850b29dc6aa8b0c84c319ec214424ba43e45e409590f2848f0ef47c142419372291a092c125128d08ee27487a284631454396422581d613aa002c0f30009086e1c086e6841f06cc259814683fb0194874415f80d2057a0d0c0650d810106020824a832714840d0418b862a16420a9c67502a505e60bb824682af0404888414fa382121a098c13103e63682098c95703ea22c2092c1f51159047e33287c90e6e1e6c33a8559092e15c207ec5cf0ae202a41c78517098103be02f83b6816713fc7e140a99aee472c324864b09ea2362036c68f0d0618ec092813080c745e48be81e106d5011e32589a0807313a426e8ac0803711ac3794001803600e42ef8047000219ec44e40018002086c00d8047059201b2023c001003600e42ef821b008e018c85a80a90ea20e9c03b8195219d02a600080a880c700048488039008e054400d85df0436007403183a3074e01dc00f820101660b04220842309a60d0c33181fd0fa624f44d686dd09b22cea059c3a70ea2181c7fb901b14e9018e5448001016608c2023c0390cb62a9c10d847f0002006c01c827307b6196c00e82fd00c6094405483a316020e9c03b801f0c561e7c80d804701c717f4289404784021ff402340a98166098445740638cb60bf410d847d0002006c320803900c6038c1608297243629c43f080a90882086c00d83a70072177c3a880010f2a12840ec40a9816602a2071c21b08fe196c17e80630f3e000461e801b007209cc1ed80e3074e08cc10087fd2036011e7968e451b7e3cac7988049008d038e54488ab01661bbc24a82250ee502a624a86ae80c7086c00d806300ef0e9c85140639512000405988ae808f0abc61f4001807200040a8801b0bbe086c40f884b0b06190432d82fd008e0c64296814f092a0d0c69885fb00ed011e01c800102a2196c17e801b0bbe086c40f884b0b060f6c00e849506863e7c02380630be201dc8eb8287210a1ecc72a8f7d1eca07248b0809301e201a415a8f9d08a630da03bcf9f0bbe09cc3d480ee80c73e7c0a883db003a181c67d8fa505a6475c1439085079a11640738e551efa3d940e4809301e20ae4034832b023e37942258443081640fc7e44047807200040a8884b0686125432d82fd1e96018c3d4829b1caa011c7cf80f105123df407185f110fe07242c1827301523d9403482b500ee0c1c22a8f9d207e3e6a054c039000205444258343092a196c17e80630f520a6c72a8f9f01260a247be85f501c617c42c182412142166401980371f3642340c98f9d1e2a110c054899d0a960be2031c0e30be2178c01c800102a2212c1a1801b0bbe086c40f84950cb60bf47cf858301fa0b0416991611f3a018c8708e55088627e42fa86a080c73e7c1ed802100760ea42c68f9903d6018c6f240fd84e603be7c2818b0a8a03f47b28209041d038e01c800102a2212c1a1801b0436125432d82fd1e9603bc01c800102a2212c1a1865b05fa086c24a8f9f1f4a116430382d30b0600740ab80e321c21ecc7b28e5503920af4105809301e21b1a077cfa51e96177c40f802101de42847ce903f0b41053e01c85df00021802096c6390c5e220c2cf40018072212c00d865b00020c64296812d24360c040098929068504b62ef90708003086c23f801b0072177c40f8001062a0b442a2802121c20efa000c21b08fa00e42ef884b0b0609cc1ed865b003a0bf424a8343000217f43d98fa50392053c7b285a1025a103c81f8f4b1bca3e748eb828708be39547be80eb00ed053e8fe90a11efa00dc104873d1f3a117c0bc412d9f4a0f247b28f990ade326a077c021075209c47cc8f7d0ade170c51040018072212c1a1801b0bbe086c40f84950cb60bf4802847f0b0609cc1ed8f85025a1e7c72a80ef00021a4c431828f0bc63df427d82ad09a6053c11d8209042a1c4c7b2414f8752017426040018f3e3e142ef827310560aa48fe8053000104b601c884b0686006c2ef821b103e125432d82fd1f0a401423f858304e60f6c096869310c6178c27d84d3029e30ec1a682a11caa082410e80ef1eca083e1578712829f00841d4834d041e1302096cf8504e620ac15591fd0f1a00060008f648167235c4f885d11441006e27081970072177c139821b07b6196c00e801b02a20bf40968285074600ac01a824f08720b1c0728451216a0d1c0a7830d0452475c05988250b5a296a059cf9f1f3a395422180f1016611ea186c0e5068e15a48518865071e424433187c90f0e0c34412878f0e390c361ed8fa11f3e) (q (ReplayFast.packedGroup 6 0x40611082ce81af01e401c811f172501fe1bc8a1280f301e412085df05a201fc2148fcf00260c748dd871480ff0a1432280390cb6035c4f5807f0201035e32286730baa035a080c10109490a1601c849d118e27c451084f51f9904062e5828480f3090432d826d0aa20c0465b8079206e04043e0411f9756149c5d5891f0aea047a120c0010072090453484831ffa19cc4c2828712f9090612084828477281c11d89f880ff196c277807e8907265488b8a24848327c42918240883717fc1b64341862e169215ed08d227e216a147c22d131d04c631a813121f5047e09c849a81fb14e41b740398cb600e408f8017062e03f20c5c62d0579047e00b87590316047c56a90ab1586000451e841a823f005c08f87590315047e01c8017023e0c5c32d80fc84870ed424e91ca823f42ac2ee909f076a192c00086610836346c3e48a65005229543c38483071e124c14740fd8a5a01dc2764039823e00048558039212a03f42518ab9158e19d43a440fd823e3c241218039023e03f2121d0ab023e00e484a80010cc21f2428089eb2272280a07ec00101fa280a01cc243023e0d0401c413b8276126a121c3412156000485282428937210c590865e8487090c3e4865f0c22191c413894e84871e1c121892686830d04000864b05b2353c09d85008683047c784864b000213a432f87c90e6e20c48538938823f01dc00090ab0e5219843e4883909e2047c4d185311341047e80284f3023e126c4f7411f89e6000400b811f0682139a279c4f320d227ba279c017023e17444f28341800242ac39486610fa21aec32d8af103da43fa08fc00121561ca4802811f076a472a08fc00121561ca433087c90a020d0408f8990868319f41a084f689d744cc31144e78f06208c6bb4483890629944428a670ba229f2120c6450ce646fc8e587c909ce3fe434c4029848226e401444e7931a17644f844e58606107401644a5936a12944d9441b9aee106c8e540478c92011a270d17d22f207845f444db97722ea226cca150a62282a265c4cb159e193c56f44cb8ca2194c5de44a19e523b6c0b68dd6893b146429189ee892f0444240448394ca17642e988851715101627384052175117e71d9049000511666468c9688a7097c1f78cdc884743040f3850c88431a9c74c441b8c8e192c30d440580b610121dfc5d50cd909ee0fa88e903e2256212ec27b02d209720f9c1f311650e2e1df838b1b49102e60b8f070c011016273915b01b241d2167c2cf15b5100e427825b10d907ce0f988e887ff1cf481f841a87fb29fc80c85ec87f31e6438343cd8dc23b9a177ceeb1f3e0bbc7b643cb83960734178909d06450f262888e06878b3d141f48f42877f18340b98e76868f0efc1a3840307ee0ff46fb42ff8f8634ac6a582fe850b231c14288cc8407097c66e83e31c76000c1e2819b1cfd037606e82031d690f1674683e31d1d0efe1a383bf07f20fc470543bf9bf60ffc7ed43859dfe2fdc6d74347868e0e141f983f51c190e1670483fb1fcd0da63bf836f070a0da21c5caf91b610cae1958cb6870340dc3ad42f98d3a420417c41719ede05c476e43538eca03340758e56869b0d342c385891f6d0d367b485851ee50d1e7ee8fd9080237e2195c88112250c366ea8dd90b86372a183c6b70a790c0e3ef85bc85ff34ac68f42fd87a20cf41ee834e858f0b1c17e840107e6379a17ecdf107ea3eba169c5cd05a50b2626582c919ee37b217cc4f309b62442169cdf11f820fa47da42cb982e3de2164c81b07ba379a163cfc11bda0fec7d542bd891a1d4a15ac6790bb50a868d68a90851f0a3c16542938cf20b3a147c555099908e63928dda83df21842dd8f04824b174c6bb40d78a46472a014c5d11485005e06b8029002e137448740d781ae00a400b84dd11b103f632586752395035e014865b05fe03f432580170002080433087c90e6e035c36b8125000207cc79c41259062239206bc67501ae145c16785d1117d03f60008017005203f433a865b00fe174414340fd800214b406bc64b0cc21f2439b879b0cea134c43b81350982420407e83a7199100a627a8017802e26a400b80291195029602e8238805300a400b80010c96197c3e4873710fa24e2014c029014a0004325865f0fa61b743e487470e6e005c79089910d6a26fa014c0a50002192c32f87d10d761f2439b80170cb63c8473c8229024a0c0c3ed802901ae2d4c6458b78824b0004325865f0f921cdc73c8017140609845178a21205227d2052c9d3002f005c45b80a5002e0a2433a80010f2235da052c017051e0294000865b0606080479c81ef02490a3e05280170002251c33a828f0ba22a7a052c2930632005c32d907701ae2b0c05285d121622ae2052c65b002e0a4c000831920ee035c56180a48527000400b86650f9219d44d285cf0f221882142c8c1071622fa119c08d0e4a211c5ec4017802e000432d830304021ff479c411f8ba22612059d21f0e2d005e000811f0cb60c0c00b80b28263050409f87f8802f005c29690ab026208cc000864b0cbe1f2439b87c70cea146c2ad85b9120221da119c01700ee224a059c0010cb602ca098c65b002e0c6483b80d70002196c18180b2805342ac13980290056093a06bc3190a5a13b403b83a3074e00ac11980d6823f08a430c40298ad20f6c7e190a31ea23dc444c84131be2) (ReplayFast.packedGroup 6 0x3d8472781cf08961b4c38780b104e609da0e7c3451bb5033e7278385003e014c0288f471d3e3dc42b781f7089601240e780cf1ed21d84208839f09323dba067c10f1e561b4c3dc8197033e033c78741cf889601240878f2b06e60e6c3ae90d3039e133c0f6d2131db9043e03d810f1bb607b476e81670ece3a7a1c2c07b203507b60878ddb03da3a7c0ba82e59ede07dc20c810c842707ac72741f780f602320f6c10f1bb601ec37d410f80ea07b40b98e9f23820b92086c54f1ed903a61528f0e80f701ec7b680db01b2115c2a78f2b020e1e2c6ed8e4f021a043c03d8f6d01d2084c2e4410d821a3da406c80db00f63db42a78f2b0f16393c2a58f6f089607da086c0d901b601ec7b6854f1e561e2c72783c51ed60e1406c80db00f63db42a78f2b0f16393c0868f610586036406d807b1eda153c795878b1c9e041c6ed8457021e03a4407870e878b01ec7b6854f1e5604347b080d901b61e2c72781071bb6115c087837708860b0c38886d30d9e449c36f8b950a6210b21c2c07b1eda036c225888b1ecd0d168bd85c8858709cc13f827784ee0f147a3410f80f63db406d83db021e3dbc1f883e51ece1ec47b4410f80f63db406d810f1ee20fcc0fbca9b1ecd043e03d8f6d1ed20f9c7b8407b820a042c7278ddb068a188c0858ddb00f6066c700810e8337376c7b4811187de3dc2087cf67014b0fec7b8407b8d8a451c0858ddb021e3cac0828e4f02223d8403d83cb1d3d01ee0cd810b00f6107c1a288bc80f71b148a3810b1bb6041472781111ec23dac0fb8f6900f6101c7b3844512ea32f4058827304ee15a47a380a51ebd01ee7b581f700f63da20fbc19b1ede1b0c86984c3172901ee0cd8f6f00f63dcc60b89dd0b2a11cc352419b83ee066c7b541f782223d840828e4f021e3cac0858ddb07ae3a7c12483848337043c79581d101d204447b081051c9e042c6ed834507ae3a7c36486810d86019406c8027058607dc0cb819b029a3c3a161c1111ec20ac41a2810b1bb604147278cf1058613ac5f7844910790f5e36291470797068c4008a19044a3d1c13983c5a08a3d7a1c2cf69068a0364361846104f23b721a2c10b1bb6043c79580d9068901ee0878f2b03a20414727810b1bb611940888f6100f63d9c032888722f625dc7b8434585ca05cc1a241cba07e3daa03dce011ed2118c0888f610566042c6ed8065020a393c01e8093021e3cac07480d90396221c8bd81fd00f60b941a2c2791d3d072e0878f2b03960734787909d1db90cbe38d90a080f301e48d642c5925e04dc460428187960cc212ac6790cda1b6c3568229200e1eec1608255065d0696292813710fa07c40d2425787f20d1a115c6d5088e112422e809901da28641a281f70456095c1628280826718d431b813286730f6c1eb907f07aa3c1c01a921f07090cbe2ef874c84bb097417ec49b08410a9e010885c84a70f1412983ef07ce3712129cf410802370a060ca95046902268088a228063140c58084fe8017008c01a8031006e19ec00580890182428419b806904a6004c1bd8d19068642248b18271217a026419d834b1aca2a3483e8273100a217c87b915f08ba426a129c023006a00dc81f8ef724360bf2060c023011209944d88023011200dc27d90a1066e18c4314867b054e438c1388d1901820bb419c903f087e094c2d1858905a246d412d8a5e854f008c04486870cf61a0c01a80370c1209c419c899b13ca27a44ef825b065e260c17682a7217a447438644fb80460ba4044c67b0112036c8438a48864b0b64192875689ef157432b908520c101e61148078845f0cbc11743c5878a372227ad03f198a157c39e841c89e701ac04c845b225513be347893f0c11071e0e381c3024632b2274c06100b6141a202c52d1e021c84246840489cf131487d44a39bd614446da444f94a21072136c4a307c20fec6e140a38baa0e5c68b822902a22bdc136855108ea178c12a80a3150e1de4227427584ea40ca230d0ef21a6133c23088030fe112e66d1861f097215ec0ba8da68973187c3358d9a894b3a8c6f081691dc5128e79d83ef1b81117e7498dc502d23b2a1ebc3d707aa036c832440388c23da2123c0df0062065400e809f1146224443a8247080622a2098c3a70262142a12fc45f04be0f743828f0d0e0a313474242878a660a1a24ecaa10ff10836106907f0a15069638181a48937000c353827f1d41124e45f83971181121611688b4870f050c1c3417f890a193c0bf44838a462e6a1d0c3a109710de61a4836a8683075c0ed8ec2863b18a437842cf806e39020e0d21519020702149c23700f10a1e29b8968850b00041428241045215cc2e7861915790a160008241045244c2121cdb3059d090603c801684770b64339873882bb04e43c441538cf620a208fc71f0cd1035e15f815c80830fec02040b9902a071a03cc0790002035c32d811f0bbe0b4444080b906820cfc3f28af6823f00e4023c00114d2011c121410186021cea06bc07901ae09b4802810104aa2bdc2f185ef02a60ed4394873113e9040601c84d881af035c01c8a69200a445c4c489910cea0de206bc03912c629a44dd8293134901e6000803900f2047c06b810113f208845448a2f0a4634546bb8c5f026a134c35f410197261eac7ff810081af01e411d80d6823f01e401c807f92ce27e4544822100fd))))) (q (q (q (ReplayFast.packedGroup 6 0x376a05fc1ad1ed2119c0028e9f00f606c436186c921a61a0405f819703462dc472740bf801e01ec0dc8f671ee213547b985fd03a23d8437c80f9017d06e6233807b047d06c607980051d3e00fc7b4800f022201f20d6cf69035a376c07980051d3e00fc7878467001e01ec24083db082601f41528f670d8614c486984030fa906b6233807b0357106424041a1a07e3da207cc0f9066506762da90cd0f4905665e484310c090516208808c824310443e240bf83ce3d92058d0791bb5017e8bd8043a47e3dc2004c5e901d62062002c005008605647b380b10012003c05f859b09ea124c463404382b23d9c05883db001201ec7b5805f02421bec6ed8f710086051402b805d0342393a021c1591ece01ec02f86fb1bb6010c7b580b107b6003c0cb819d1c9e17a40758445103106767b5800f035a3c3c28888c480bf3b747b5819d00be3dba0d0cf470ade32f20cec1591ece0014058800f0b3610346ed8f6908b6189400280b1081a2bf202fc4d30012017a0acc0050162002420980bf9ede017e3378082802b434c87783c1002a0562002c11b1eda01ec02f80bf0356003c0028f67001201ec679819710a6393c0dc81ad0376067427f40059e5600140fb8edc800b02c42048f69082e376c267800480bf3db405883db0012003c0d08f6700be105c2048ddb1ed206c40a28207022a3b74267877b0fe106c66ed8f69001e06bc72785e90d8607dc2308edc834306848f18dda834300240a3800f032e06bc0d041ab8012051a0d0c8531c9d06760ce87ac82fb1ed440540b1816200244768f6e816313f4004c0090162046e7b7810f8a963db205fc7671bb5002625a8f6701623db4248800f00120f6c0878f6906e602fc0be8ddb0086046c64e417d80f61d9a05fc4b51ece112c72780bf02ef153c795410f89f212d47b38f71021e10f40e5410f801e000447e4009896a3d9c0588f6d0922003c03d810f1ed2002421b8ddb1ed60fd40218c9d087a0dd408d410f896a3d9c25980b11eda0f74087411b99461b12087c00f00f633cc47585030896393c02b87dd0772456a058c07b01623d9c08787b5090211ac08d859b10160c1c7bc850282373da47b783df09862772087c0b124363dac08d8f6f1ece003c087901702e205dc727844509ba23f20bbc10f00f6015c3ee82610eed05c656e89088237486c27c8f711ed6003c00088fd1242109c48b410f801e39b2058c4b51ee20004007866f1199026e1f684c701271db42f4400f821e3cac04d8ddb039e024c7b6809b1bb63dc400783fb07de3d9c050ce011ed1003e007810f1e56024c7b680a10a823dc42d0834d13c502860498f6d021e3cac235875a801f003c727809b1bb600f40498f6d021e3cac03d83db081a104c7b8801d08fa02842fe88051ec23d9415882c3187d02867b38f691ee20f6c0078e4f0136376c7b984d5241a1b342e4409b81263db449f810f1e56026c8f18e9e81373dbc0498f6d20f23d9c0878f2b00f604d40b584991dba078480f888d19221c8404d81ab1e1e02c47b580a108ce1ac41b440b1801e393c222851116e9026e09a810f1e563dbc0b58edd203e01ec0f08c91001e42740e2400f821e3cac05881af1d3e06d40db80931eda01ec6778cf30236376c0bb803f1ede15047b4800f0902119c23587e11ed63dcc7b88f610b0a15fa007c10f1e5602c40d78e9f0236376c0b48edd02ee3dbc0498f6d1ab215040f0809b1ee205c4007835f1ee6150c1a68d8d02fa3d920b8c0931eda043c79580b1035e3a7c08d8ddb02ee3dbc2a08f6908263d9c1b98f7107b605a476e840303523c3c0f0803f012a046404d8f6101ea068452587e90699046e0878f2b016206a40d78e9f036a06dc0498f6d0e4a03fc20c8f6f02d63b7419582f28163043c795807b03fe07ac6ed810f1e56078476e81690235024e04981eb0126043c79580b1023702fc74f40b1821e3cac6ed8169015b06fc76e409381623d9c107811b01ca0b346ed81711536393c0878f2b02360b341078edd01623d9c6ed817102d23a7c25a81e31eca02b403380f1012633bc6798f7104ee051c0d881b30bf50b360588f6700f6021a08dc11b0a963dba13bcf73069a035a08dc0ad021e3cac45380ad021e3cac1078edd19de01ec0588f671132376c0b48e9f0fc63d940338e4f01e233cc0ff8197034e1d2c787811b08ae226c7af828d215d08966c584fe841f043c0df8f2a8393110c06740ad80f602c47b380871bb602b40c3c4011ee102b60e481971c9e01ec0588f67010e376c01e8f61015a3d1c0c391f50f4d02b60e481971c9e01ec0588f67010e376c01e8f6101e201842e486c5228e08940568f5f04e648220fbc1210e5d07267b8807b01623d9c0438ddb1ec2393c078810f1e56072420085c912561b2c36690f90d46115c23d80ab04020d2c16641c987b63d840588f671c9e024c23a810f1e5601ec6ed803d03ee102420181ff0392078c1a982b11ec907de6ed810f1e56073e7b7817102ee486474f40cf81e2203c05740b180f602c41ed83f5011a376a058ce4f019e02c422b844b01e2073c139880f12a1073e22b844b01e2073c0cb880f0f71073e22b844b01e211ec3c086a3228e1ee40878f2b20b20d9467787e31eca376c032809319e647fc88f81c903c23c3c1758171033e0afc74f8f73041e17ea058c0cf1bb6) (ReplayFast.packedGroup 6 0x9bc7af406780323cac0ef83db0b620632013cf691dba001474f8117004d017e0028e9f022e003c3b4902d0fe1013e76e8f6900123dac0028e9f001e376c01f805f0336013c5ca405f95fa3b72021cc9d01ee02fa00ac0051d3e3b7408b80091ed63da422d800f00863db402f8f67088a393c00a880b0235013e3b4920d205a1b340639104802b001474f811700123dac22d80191e56003c027878d0a1e40940cb8f0f1ede074c1ef84c70f4a0054372405f9dba010c7b68f6900be393c0ed80191e56019c6ed842b1ede131c0028e9f00123dac00791050dea48340978b9480cf00247b5800f00ce026c7b7406780123dac007841300ce0444049405f9dba010c7b680091ed63da422d80191e56001474f800f19de33cc2cb90eb035206dc0da8f0f03a6017c7b090791bb600fc07a80851ede104c3ad846b077216847b884ed046102161f684c700fa0054361405f8b2e016c4388770808700247b580191e56110c21e8e4f1ece016c29c850f032e3c3c0e980051d3e045c0048f6b00861bb486d85110309010e0028e9f022e3da4013c00f0fe1006608681d100123dac0028e9f001e02847b3804b003203a401383db083210346ed8f6901e601f48bd84f2804f03a400c80a11ece00247b580051d3e017c021809f1c9e03b422287fb0da61b3c8a385312206009c042896d00ca3da476e8ddb08d20794090409f81d2028404e8f69013e33d4405409f8032001474f80a11ece012c0e880091ed6003c07884f3224e45ec04f4043808600640048f6b01423d9c1ba80051d3e012c22e81d1001e02747b480f109e60214893917b211610b41c8809f80fa2e540528dda813b01ec3da4085803200247b5845d03a2026403580f1240d017e02180091ed602847b38375000a3a7c78785110b661c040428245088a0e4472782a50471010e0028e9f01423d9c02580091ed6003c02f8f0f0232066428880430279017e8f2801901423d9c0048f6b08ba074404c800f013a027c72780ad0162376c032805f225502c604f80ea815b03cc11c409f803202847b380091ed611740e88099000a3a7c07681a3088a02b4094409d813a028400280b1013e038487d40b1814201ec6ed817d030d027e0508f6700123dac00787251c9e111447a40438dd216ca00cc07b0032010c6ed809f014a41bc7b440a589860b9204fc40f08323da42618f6e808703240028e9f01423d9c02580091ed611740078043014a0f6c03e86c3013e02c47b4409f87b6001474f807b081a11a47b78f710b6e007476e809f01cd02960508f67014a02847b3807b019e1ed47b440cf801e001474f804b019201f436180091ed611741dd80b192de118476e80b11ec217f41a68f70813f00247b581e517ba033a00cc0c901423d9c00c8ddb013e02944ee409f800a3a7c0508f67009600247b5845d001e0f6c03e86c321a61f547b4840d01d1006600c8edd000a3a7c04f81150232314c787409f80323b740588f61013e3d7c15c85fd1ee5027e00c8edd01623d840508f6700123dac0028e9f001e027c2fe8f73057e3d940f485bf1ed205dc0ce8f6f19ea393c2228f710ff62a0426a4177800a3a7c0cb81a3226a393a058c07b05620ab41598f651ebe3dcc04f87cc803300247b580a11ece001474f896d0086376c00c8e4f0e4a001474f811700123dac22e800f07b6103c08d8f68808740b436480c901423d9c0078042814302c483c8ddb1ee20fbc05040b182ee3c3c04e817903ca02c40c3c0091ed611740028e9f001e01ec032803f01e601f436190d30dbe009c073846b08d23dcc7b48377172a35bc29885e7086505e60028e9f001e3b7483c8ddb007e03cc03e86c308c202820bbc0091ed6001474f8511054a02c2097c3eb1ee104a6896920681f3046478740f181da03cc11c8e4e81d71c9472740bf8d9a1a8c14540ad801e1fb2004c0091e5604340048f2b01e2092405f4009800a3a7c63d8f67009603c403d8cef19e6002472780ad08ce15043ad8f6907b610647b880f91ee603ac26a40f988ce17e43b88b7081d7376c0078cb0815b3db40d080ad01f2003c63d8f6701d6376c64e86c321de1fc207cc0051d3e045408b81ec81d7084c004c00501e231ec74f80f91e1e067c004893f01d503e663d8f67000a3a7c00780f91dba045c094812f1ed2100c3f884cf0dea48343ea83e11ee104be12480f0825303e476e80051d3e045c63d8f67001e01ec7b681291ed211b437f412987ba115408dc7f1099e1bd490687d481f304a490940f1a436046a074c54d1edd033e0028e9f03c207940748f2a8013002408d40af88aa033a004c0091eda03c40028e9f008a03e47b48411086e3dac22180af0d9e1b7c097842b02ed04be20884371ed63db40078f67192a14c447b40f99eda001474f804508aa03e47b380cf88960f7406740f9801201ec20b808e80133db40028e9f008a003c6ed88531ece03e42f480090d86110c7b5812f1ed2003c2a78461015a3caa097c409086d03e67b681871bb503ae0028e9f1e1e067c6ed80eb001e3d9c42981791eda3dbc1248f6910160dcc2f48f710d86434c0978f730bf217f47e7406780f61ed457e4019839a001474f811700ce068c0228099001e33c44b686ed220640b48a390b30e121fec09e844509223d9c02a841507620dc41158018817f119c03d80bf0356)) (q (ReplayFast.packedGroup 6 0xebc25c905701ea021a090c0cd014600bc63a809508760944055831710e6043c214823701363b6409a90570c5e18ac09080f3074242bc113412182ba0a3c50f411d81d2033401780951dea047469b88da823b10ec087814904ce12e482b901b01eb19540bc40e9805e10ec0668317012a21cc019801f006a1f640c08ef504ce415c32a879502f2406a017d21f09c2007c01740cd8146043c0aa80ab8146415c32a8537135902563378317021e028c31e834b06ba0d9c0df81f903f60c4404a80ab02aa03342a881eb036e0f641dc40cd84e6065c31e818307b2033407a80e91b2a05a400181b3077103d60c181311d4a3e2c0d39109151e3c4c7b18217023a3dea074c0e9055e0ac48428f7481d31cfc01d82a8815709cc0cb8c751de23b9415880ab1db2060c6d780cd105e38d2066c29f0ee102ae1588c75032e043c3af8e3503d606bc0d48771052a36bc7638211094902560df8197021e08dc0558ed91de23b94158875f1c6a07ac0db81af0352250c8ad8daf1d8e130477a803b01ea02540ea826707b614d406640ab82aa14dc4d687e520bd028e08780ab13f627b40518a0b141e149c09c86750ba2415c31580e8814727b408780ab13f6268450782d9072e04e43cb89890a4e056405140ab815614b44d082d9087628344f68a0f0cea048407981710772182c4c48a0b0b561602090c52d20ae047c316862914160ee429186ab131102ae4d0810f126204dc0558a0b20ae19544f68a130a56175411d40ab92622684087811f024226244f680ab0349061616c839718e505fe383907f068d05f673e879501de2a64551857882f3036c23f82d51fd905c618b866f0d0a002c0758177087208cc025835d06f647140b841778d0a08cc1ec415d82aa0ef427183391df2470475d41599c7a1e820abc387206505163df850c827b002c5e5413b8a6225ca098cee502d2378a097c38b021d04ae36c82e08253401c356866d058208a436d8a4d0545048601585dd019102fe2ae80be823704e4162407380e6043e08788c2808b046c84f85370cb604842e284c9008a281c315860504520572090c11105f5046e29b81110bba13e406b825121ae28ac24a811a813f09b404f4027804e142a08dc4f905f608341a18008822314dc10286550bba04441e390b50ffe1fda088c5370222177406b820d01e626b451583bd119e257427e817b069e20a449e411189fa044408cc531134504462ee8153022204562988932822305ec087c53111890436345887681ef147407b401b81ca006a07fc12b243d03e639484ca818335ac34386852106030414c892303ce293a036c69100d903de2e8844c815f035415b4049809202ba079c9dd136222f407889db213e3222078c9dd01e203cc4e282db227600b2079c9b113ba22f41ca899a81e314dc4f440ed868603ae005850481af177406b40e98bb60b8c82a838f21520b9a06bccff21560e741be84f6819f156c0bf40c7818e2bdc0a8846b00560b4444083150bc203241e183a301ae03a41bf80cf071103a62f0802b018e032416883c31102054457b846b0fcd035e57b815108d600ac19588810bc2331418086311d121f9c067c01f05a20c545f488951231032613880a4818f054419585e119fe0c04700839c817f195c54284d0816b17740988024816308a412040ad8876177467f839d08120df427b8d04814b0c54168883f02a102866db83e11b71027e7a18f3f07c6372204ec5dd0261026e18b84048133059c6d5409387de3aca042c97912e2109c4b24081a20e15e203ec89710f621a428e86ac80f70c6c5df4079869a1aa2033d0d11449019624288c680bf14a409d404fa2fa1432025d1c10f96092a022c8cd0b8a233a021c0ff038d010683c8158807f18d42bb84be804f18ac8044019a37e1f2439b8078801f156c2f2800e802b2c2489f90c2801f174c12d82dd045d00268628fa2800b0064795804300823d9c00a804b080e3db40048f6b0886393c29c8cf306fa016c00780451bb60f6c0028e9f007e03dc03e86c52166065c2878f0f023204f424880268087003c0228ddb00960f6c0028e9f007e00540208f67080e3db407b807d0d9a1a8c0048c2f1ed5010602583db000a3a7c0228ddb007e003c02086c5010101060028e9f00863dbc24c800f008a376c0048f6b06ea012c01f83db1ee201047a380191e5601ec33890b307321114727879f032e06a407c87a48087012c1ed80451bb600540048f6b001e10342048f6d00863d9a025c04b1eda027400a404b80123dac0258f6706ea01146ed800f01ee0fd464e843d19821b0c2b486df005a1adc64a404b802a0df4819904d20fe006479581bf002a01146ed8e011eda03dc7b98451000a3a7c01f80091ed602640078edd03b6012c7b082b303f9012e7b980451bb603dc2c1806500323cac0048f6b0132012c06b8f6480970d7c4258e90808b012c7b78045021d012e00a807b0289011649f9079002a103c23480191e56011476e81e10f8901160028e9f1ede3d9c24c80091ed60dd40258015081e3dc41fb87251c9e11141cc875d21de16da00ac0191e5606fc00a402782ae0eda00acf691dba133c0278015000a3a7c76e811700123dac7b4837708b601ac00c8f2b0132017c5ca80270dda422c8a385eb085e14447878067032e06a47278045016a162c139820904b2) (q (ReplayFast.packedGroup 6 0xba042c10f012e03ca013c5dd004e02140158011071a0bec3378413092d02166c7802b00222e9c02082d681031cbc059405981360a1c4b5402b805601160178b56805700442ee86090c0611ac020802b082633fc2fb402b815a004402088888023004431580c72011004601585e10af2004414b80c70c12180c23580d721ae17da015c5e10af2004414b860919a2031c5b940118056004429785e1018e00440228a7b01da1eb2022d009010a0c72015c5e1018e00ac18e90088057334425880c716ad00462f085790102334401580c7002241dc0228751023e01643ec876f0a5a17041848487087239b4191801302ce31b41984045818e33441c7909f05f6171433790bf1512134c2098bc90582011424a8099006102a60638017026902760638016808b01144e54099a00e0d443aa87870e89021608f852e80df01bc6f2407d905609c401090e101e901de392855080e70004054405984c20052020c0151096010400b807700b20e3c039407b808a268203bc4d310a2020a039d09f21ae01ca020c0150082195482b90dd10de0f1c0c482248083010402c884b01f20e3c00a909f010601cc00080391b0608a40bb4073945228444d58a05145a0b6433a80ce80b3212c2ee850920fa142c3158a9d00e6005406485dd0a1618ac00a80770c7e142431a80f118de2a843fc805900f61434003826280ef03cc2ee85090a1618ac4378c6f20fa01cc425844f08fe1fda039c5dd00ee142c315807280ef015483c9043179101ce33d863f0a12142c31a90008083005427f4031808a27ea00ac04100ee31bc018804100ee2c0431a8073002a19ec31f809d04022a840789001060a487c07740418bba010400a8031135e03641314041806217743a88041103e0e9c03b8a9d01c6433a020c07d010a1774018886f092e18042f78073200a010428182570212298a020c9dd0f06241c632804080fb1774018886f092e18042f7875100e619ec04c8141027e140c809817f120e01f43fc8605095e142a04cc0d50bba030c04c81bc81871f5c08189430a11026603980d50132021484e818b01de169c5da40858bba00c443780730ea240cc06a80990bba1d44018886f211a125c06180df0846021206fc039000210c41698fb51f823ac472d8c131f7a115437b81c881ab1774018886f092e18042f78073028a0bdc03ec07d048d026600a80730609025e07f838b04a610041f380991b3d01ce00a90d68063005400b8030808304844ee40318caa04d200ac015074e010431580310bba057a018c5dd008218ac2bc8659187a054c00a900504520e9c32a8643075a031411a8aa1012e01cc4f3803102fd01ce0a991e502c20a9c03940978002061a039d07f0a060c0417c8005012e3bb46f78fb302b63962027c25d12fa24940bd8988808318fc2ee8015075a01041d380d50ffe143419f80df00e6054c21181810c0a1fe4027813280e70b54304810b067e19ec25b84b504f2273403940df81ce1f9400d860081ab040406a80df03121432080c8070c0609f43044041874e18d483184ad043629ec020810106b21432080c7cb060203ba078c05d030100560be85f30bba054c0cc842319fe19ec31f87ff0336062400a83c7033a348413e810b0a12142c31a85610e1612f408080f1040604444984101833617740be819d0a1217cc0c483c70a1618d42b0870b097e1a4c080419d82fa17cc3ff819b067e1ac45e4419b8a1a06662ee862b0a15061e44781788203024419f875b0201060633d904082fb3314315851282f30ed40bbc6b3005235da0afca5911e6133208ec11d02bd05c608e914482cb047484d41559f5e0a6c7da402da1ae00b42e241498446123c13840c987b613f417f402d8d2e362c50e8655005a0f6c1ab835b0ffe05242ef811502a2032408280f4829328740168b910292212c0b28a6b02aa0e4c5c441498f421b640a44155981e29ac5e3402d943a05540bb802d14361954334909f02e105de0bb90d7143505de0ac867b0c1644ec28b8171821e05764fe8a090e9e32245484159821e24cc504817b1345055612082290002223c33287c90e6e052679082a0827703d43754137a04e28aa09aca1b0a622842098c35d040104862988b64823b20cc298882c823304e41924115867e1c62042c68d010a257c4b284791f7103fe22c845e81eb485c15540ef8e2e043a074c9d5127628c4339883c819b09ec0f9407b8cf614bc03d407d908a202400e80390452472c323807c815707e400640a3a43e1384550409b8a6e04ea04ac06503e22c4202bc7cb01fe18ea017c02f021e028c0bd8118805f00bc08a80a2805f028c08784df062e00bc02b852d023e05dc305405780ae27f429880a280af028c0878057012a0b6408c40958a4e3dfa02bc0a310a214dc4fc402f862e043c051802f00ae1f2c8e0804b1e02145c4d98c8913d5015e066802f013631d407480570852025204dc9f1046e26141168ed8812b043c0a48b2313d5015e017843b13e603a40668c750156043c0518023012a27ac09c8e7502ba32b4077879501e500be066802f18ea03d402b80958852050404d405781ea03a401780cd012a043c02b8269075e3bd202bc023005e10ec82b862b0caa05e408e805d195a015c0be411d897207ac0438e351dea11141ff8efc81eb03a4017843b012a043c08e81211532) (ReplayFast.packedGroup 6 0xfcc079407f87c203ca03ec3fb01e501de01084e880db0054057406b802a3fb2021c63301c5009600a8024801f26244db8a131342003c5074041813e03ca016c0890f0900ae16f856700f50056016865509920bec01686550022212c01780410cd21c8c16584c900d600ac087804300da0d5c2898077002a14b40a982330bf2139200ac011005e1954334884b0596132408780430a2601dc1ad80f30032108c03e81eb108e24fc52c801504be020c492407d802200bc32a866910960b2c264851300ee03cc33d809309ca12cc2fc80de80ef03cc33d84b1050623cc06f85f9012d01b66c5802c809b08dc08790eb0506013a021c35d0a1901060168099005a1ffc32a85c500d6010406c87f6808300b432a85c500d600ac017867b020202043ff80111096362c358886b01ce144c1ab80410c121a3c02681eb113203e4021823702060bf406e8984809b044c026880d018a241420e404d8d1e02dc1e7905118d601b2020c15121ad00b602380410002175403e808900ee00c4026802d0072187418f8255019901f600085d500fa41540268523056901f68d6804c80ef19ec84f8429024101ce2ef846e802b0c5406385df002a01da018c2d10bbe182401882d10bbe02944d790d5020a154202ec007015500c657b805d05a2177c304831511020b442ef847d08fe1f9c5f4807d062a00c404e80ab036e1fd4863405d909604a200bc0bb002e02a400085cf0cea017459b809a80bb01fc18c85df00e6017408f8523016901ce05d81250a6e01cc095825480ff01fc29b811a800300045114133800204d2066c001019903a600080e8825b0004514408980020222095c001090504a600083fc824f000434d41258002049a090c0010a91047e0008b0e823700045c140d3800224ea058c001146102b6000883a813700045a1407f80022e6a039c001164d01760008bc2809b00044e04047800227da01fc001132500e600089d4805b00044d540298b5603ca00bc0011459005639284310275000600b802d018e00b400080150072026c1d380170ffe00646628029007e013429981d880530e9c662805d093900060168017018e00b4014809b15c600e44478229213e00040bc40298cea427c0008047237e36cc3e48747005207bc1444047813629bc84f8072805b026c0168047000201fa023c24104520a1400091bf0f921cdc29b8f21159900b6120809b008e196c1428017017602c400b80bb213e08a414287ab000200b43e4879b0486000428f80ac8183139c03d40bb806210a2035c6551b16006c2f9905c806300c4341831705a20aac0f580310d060c5c16882a323fa0aac05d827306960cec1328335066e01a4157820b00d60a048af918b02ca1ccc0b1406b86960d74287801305e245848b381d708a20592018c06b08821a1418b818306da07ac018406b84ca0d2c06982ed002601ac342831706ce0a6406081c280d7109421f806b04e60cec158916722c211440ee816481a71a143418273062e0d2c1ae803106b642140e0828105220cec069919922be3f3c0b2845d06f503e607c8cac822b00cc2eb41119f52144478b4083822a020c1f983dd1cca3d6c13f8f948107020c08883e71cc209fc7ab4115822a046c1f08f8f1eaa09fc72f411b9f2e3d7413f8e66822b398c7c9827f1eb1028623880ec81270e2c04f80a107f605cc04940a1822a144405041159bea0f846fe41119ea609fc72e410d802208da084cdb70a2237d2081c11b17e9020e7c883e71f1900ae041802a8203020c0a440f98106242a07ac0830765015e041805681e3020c18740ed810609d2071c083025901b6041806c81bf020c4e640cb8106032a06bc08307050356041821e819f020c44140c981061f82059c08304310276041869480f7020c31d405f81e60b1c0aa802788d2055a00ac0270cb603cc00a809b004a02a4000809b0626427c03d805f175a280c092898680f7000404d814b1aee24e42e98924802b009c32d809d002a009405990ab000208a42fa888f00f605e2059c027013a005432d8039000208a4848802501e62a2480284f102ed027604e8027804e005a016caf30ced009e07984f1048208a401382850a3e3af456d40198192006401680b28193350c50440c3859203ca05ac3210251006600c80171435006650d82851436009c50e80010032286c0138a1d0002030c06386450ce605644338b17148a02d42e98193160d030e5898a1b004e287450d8001178a46fc3e48b872046174462b40b98baa19cc3c2812b077d02ce0088a14815b08845c98d091731020e05681910c7a190404140b1973e136a056c63d0601028e7a4856d1bad026e0138016808302a402040819b160d742e24059809e043a013c027018e016203dcebd09110166020802680630c5c05c8e94804f00c4142856b01620004447865f0f921cdc01340318afa1ffc2f7865904820a4c86a83150bbe0b445698835022900ae33d82bc804f46b475e8a928023009c008811f213e00bc269810f00f600c40ae813902190046079810f00b21774013809b0056257401780b3105202b420582d500221324169862b0902181428590371542020202cc09b004e00bc00885dd005625740598829018602b420580410c7e30cc1b084b30962142418180a323ca0e2c860845300b102ce13290e301d5026e013809989fa)))) (q (q (ReplayFast.packedGroup 6 0x343498045001e009c0208315002208dc04a810f002e1282007c04d0056039421b8019218200e2005c133099200bc27c800d001e1a3c005836707021822005c133005e003c25984f9001a006c05891e522f2002c3db84690f6a00dc01182cf092e0414039826f00b1002e099802f001e13e4253800d0016033c00d80150082004c099802f09f202c4347800d01b611ac4d785a115ee0b040868029012a02e4051401b8266006401784f9001a002c00d801d0056427402b885900710076099801b005e13e4006800b01d9006e099802f0d1e13e40729179188200aa007c133005e13e4006800b0f5a007481b800f0036106a007c133005e003400e903701ca011427c800f097e0534015843700720062007c133005e003481b80e509f20064255818f026600e421b908f001e03fc062401d826600bc02284f9001a0074026804b003212fc245848d211a018401c404b8286255400c908d007101168e087cb097d007600a8012802f011403e807f1ba5004e099802f09f247943ad849713c1002e00c8d6b0016007439e870c801b04cc01784f9062e14b4009804b002e199c119800d01ca07e48f2804d803a03b4015c00f005601c47ed402b80ba01f403f8dfe801f003c0498081013e37ca007c02b1bf60294701400d826600bc27c852d062e005c11986670026003c6e6800d00b601b40268071014a025c70140719fc2026c705404d826600bc27c8013002e199c29683170466003c6e6800d009901b66fd8fdb013201347e9405b826600340078dcd005e13e42968317002e08cc333804b0026016c02e8093013e01346f9405d9bee3bcc79e816d021d016e099802f09f2004c2968317002e08cc006800f1b9a199c03e807f010237fc026c437003a028407883d5003200e402180e101810076174833d01020f42006c133005e13e429683170466004c006800b05d20cf43db807f069d003600a800f0a5a0c5c06483490019003e00a8133002e0d7418881fb005e13e429683170466199c0098019001e0134185805b003a030431a85a31c9201c40708038803b0074174405b8616016c07580c080b704cc31a87e91c9101360998019005e13e429683170466004c21b804d0a8200e2026c0130a5a069c07084be807300e402d805d00fa01346dd405d9faa144478e405b81260204084403980721e7404b805a801f003c00c4029805204ca015c09701323f4a007c133002e0d7401784f901d604cc047852d062e44f4298800e802f04cc2968013099218b425f8141062e0c7400b81f906d60dbc0f38bdf0385005e09983170b8a0de409980170a5a004c264862d097e00bc27c914d0056006200bc1330a5a0c5c264831d002e171401784f9019247943ba402b826613e40618437034e029c0564017826614b418b802f09f208cc1324013826614b418b801702a61eb401784f904660ba4000801d086e2a6c8b18012802f04cc01784b5095214b418b84f90d060334333802b00ba17842ae8a85002e42ec03d80d501960b7a02ec13301761a0c2968317005e12d427c913d00da250c85d83a500ba41d2015c133002200aa05dc133019a00bc25a852d062e0d9c40e402b826600bc27c87af074a033433386830952035c0154083810602ec6f440cd826600bc27c832d20fe171429683170d0612d4119832b019a02ec06490bb232e03ea05dc08301763ed2066cdf11bd2000404140c7865a04ca037d07f1e0e031c7cc40098b06002465584090d3e10447ce8f9900de3e7a063c0971f3d03162998b548177024c7d840b99eb6026c7ab40b78ace09bc2c7828d0c0102c60088132815f0e5c21380f70ef2171a056c1a7004a0062055d03702ad02a66e78ed502d23a72053c111012e128a047c5311419020e0478083013e37b2047c0ab1be102267cc809b1f3501860ef818c80b73c8c2888fe480ab14cc033404d8a223812023c015163501167938dd102da3b5a012c0251f7100fe758803f1d5241fc7558083013e3674756810b011d00fe040807f1d5a3c1c7554039879236f2018ce571f0e09fc7a6402d9dd6059c79a40258a223c6200ec34f013e0f4200bc65719061574185832f0d06418c03d400182660044099802d0002195c700801708d639242d08631019d005e0128017005a14b4000801d0062158c26284bb022900c6099802d0002195c83c859d0b46428401b80d5043a085484685fd151900b68318132804b04cc00086570cd2006401291e5074a0632012c1330002195c83c84350e1a03d400bc1330002195c1d491e5003e415c0b084351c020cb402d805500c2008c01090a105f60bd42d090610aa217f42fc826b10520132000c045000200540584001808a005c0008231004a031c01c4025846200943398475071e011c01f881101a500063398045025a0e3c1d380010aae00c409380470a4600b2018c017008a00c401c4017808a19cc23a838f002e08c4023802501a62044054803e802f011434b8475071e0e9c00080470a4602e405380170111029e2ea8523015a0d2c34b867301a603a4066881106520c9c1d588ff014e1d5429d817106a901160228029815e00a405aca0d002a14dc51540af80221362022c413008902ae04c8fc0814b0f74079409f87ce03ca04ec47701e5026e1f180f281330fa4079409787ea03ca049c40101e5020e1f780f28103) (ReplayFast.packedGroup 5 0x3bac3b18eac801704cc00e800709f200840168ead00a232b473e901b0246036c0058018804304cc000801d09f207ac0038f350ec6427475681bd03ea053a00ec007108e022c0468ead003e03640b0802c800f000408381eb23c609346b881832036021c7568eeb1e9a008401d8fab02d6045c7df841104021ef47d890a1000e0dcc0028f9f05de0472008c001026634fc03a801d1e6a08040cb80231cae00f4008832d04a2001401280010266416445383b903c206cc06840259cae3e1c15784d704e608dc0184023800208040db81af036a121c068401d80ea05cc42091c11d59006e3378132802f284c2988018801b0bec000c0150002147c4fc40018266006c0008011002a00340a88af708ea178c00c80af177500360998001021e04e400b8527002200bc269800c803704cc0008527021e04e4008802f09a626a40c28a208003000400a8a6c802f04cc33f86150c2631dc017401391e624fc046808b1d523ab406d8023014a0f4c755400d94d2127a005d08d0049000600081510002002c0068016800304cc0148013005e13e4005801d0036380404888f300020ba433384b50952033c2d080270fd204ba014c01b004e45e200dc133003a00bc0098667001613e400d921f22f245f4019801f1542039409e90a1017e03d200dc133003a002c01784f9002623cc33384b1096a12a4006802902620d9c81b80ab062204f4185801b00f609ac0878793009d00a60998015003a002c01784f9002623cc33384b50952021454d837d016208dc0428471008610dc00c810f071603fc04991eb0c0e01ec2998565016e019c1868a2e802f165c00b401d826600bc27c800b20fe004c47984b5003a009c014836700220e9490f80848053007401380e500d5009e099802f09f2479200ec133001600bc27c88f3096a00348bc801d00020e04097401d826600bc27c800b002645e483f88f3096a003400e8d5b01090076099802f22f213e4005907f11e612d40068085206e01aa00dcaa1016608f2009c00b001a004c4068133002600bc00584b1001a0c5400d87ad053a03f2009c0170025006e099800b005e13e44798264802f04cc00583150022177c168807700e5004e06381330016004c83c8001002204cc01784f9046e002c25a800d007e37c47a88065012a05a44108f38802704cc005802f09f223cc196907f0105002e099802f09f2002c423808b127e02342b688dd0042036c00984bf0cba01aa009c133005e13e4005856d09dd002e099802f09f20034005862b0caa195c333832b001e1a3c34980190966142c0318237021e0154054400f8052017a005c133005e13e4264800b06c6)) (q (ReplayFast.packedGroup 3 0x3912001ceab00060124754401782ce07d430b80208027043c00d88990026099c77481671e61003e44c802321f602f40464005803600940118017018e003c46e87250ada023444c8a59011624fc00c86fd01b2007c003818d002a02c41288341210e00140148069013a36043be82bb00aa09cc0b8400f818e006c0128023005a12d4259800e805b005c0774025828e005c08180251d1500ae0378de480533e640528f9a804f02246f2400180021252012c0010ff9008e27c8132804300044e7401d80020d0a00bc0010401004600089ca800f001c087400b802a005a003c007002237b2003c0071e6a002c7df816f02ea) (q (ReplayFast.packedGroup 2 0x1400a801d000200ac01340058162005400d83af096a043c00e80010799000e00d800300a2410c49f80472035000e0028009000e000a004c0b103d6014c11b844106320aa2003c015003635c488682510002002409b4003821e02c400d893f000e07ac44c8197037a003c00984110006005c7988f330092) (ReplayFast.packedGroup 1 0x1a031c05a8001243e00cc0639179049e039401a8195002a17dc03c4001818e006c0008023001614dc008810f134204644fd40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34946 : (runProg 6 (evenMask 217) (s34946,get4 s34946 0) p34946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h47 h48 h64 h76 h84 h87 h90 h91 h93 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4014 u76 76) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z5152 u20 20) u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6865,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4556 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1098 u30 30),(R Z5291 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6248,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7061,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4859 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6432,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3449,(R Z7285 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z615,(R (R Z5060 u20 20) u84 84),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),Z6688,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3690,(R Z7648 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u116 116),(R Z6064 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2950 121),Z6893,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4694 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R (R Z5435 u91 91) u109 109),Z1123,Z1123⟩,⟨(R Z2160 u58 58),Z6302,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3233 u64 64),Z7107,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4899 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,(R Z5580 u93 93),Z1557,Z1557⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6492,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3521,Z7378,Z3521,Z3521⟩⟩,⟨⟨Z661,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z661,Z661⟩,⟨Z1740,(R (R Z5757 u107 107) u117 117),Z1740,Z1740⟩,⟨(R Z2662 u116 116),Z6743,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3783,(R Z7737 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4196 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5222 u93 93),Z917,Z917⟩,⟨Z1927,Z6110,Z1927,Z1927⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6927,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R (R Z5464 u91 91) u107 107),Z1182,Z1182⟩,⟨Z2188,Z6348,Z2188,Z2188⟩,⟨Z3339,(R Z7165 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z484,(R Z4928 u107 107),Z484,Z484⟩,⟨(R (R (R Z1600 u87 87) u91 91) u93 93),(R Z5649 u117 117),(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R (R Z1600 u87 87) u91 91) u93 93)⟩,⟨(R u47 Z2415 47),(R Z6554 u28 28),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3572,Z7469,Z3572,Z3572⟩⟩,⟨⟨Z701,(R (R (R Z5113 u20 20) u84 84) u93 93),Z701,Z701⟩,⟨Z1787,(R (R Z5813 u107 107) u117 117),Z1787,Z1787⟩,⟨Z2732,Z6785,Z2732,Z2732⟩,⟨Z3837,(R (R Z7761 u28 28) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4384 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5254 u117 117),Z1044,Z1044⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6184,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7014 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4820 u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5502 u91 91),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6386,Z2250,Z2250⟩,⟨Z3388,(R Z7228 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5002 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1643,(R Z5679 u107 107),Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R Z6622 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5132 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1821,Z5980,Z1821,Z1821⟩,⟨(R u126 Z2816 126),Z6825,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,(R Z7825 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z811,Z811⟩,⟨Z1846,Z6038,Z1846,Z1846⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6874,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4590 u107 107) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1104,(R Z5309 u117 117),Z1104,Z1104⟩,⟨(R u57 Z2095 57),Z6260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z7070,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,(R Z5550 u93 93),Z1459,Z1459⟩,⟨(R u47 Z2299 47),(R Z6444 u116 116),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3471,Z7300,Z3471,Z3471⟩⟩,⟨⟨Z625,(R (R (R Z5064 u20 20) u84 84) u107 107),Z625,Z625⟩,⟨(R u65 Z1701 65),(R (R Z5727 u102 102) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6713,Z2623,Z2623⟩,⟨Z3710,(R Z7693 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4152 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5185 u20 20) u84 84),Z864,Z864⟩,⟨Z1885,Z6074,Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z6897,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z265,(R Z4716 u117 117),Z265,Z265⟩,⟨Z1127,(R Z5442 u91 91),Z1127,Z1127⟩,⟨Z2164,(R Z6311 u28 28),Z2164,Z2164⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7129 u28 28),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4908 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,Z5588,Z1563,Z1563⟩,⟨(R u62 Z2367 62),Z6516,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3534,(R Z7409 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z680,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z680,Z680⟩,⟨Z1753,Z5777,Z1753,Z1753⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,⟨Z3801,(R Z7742 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4220 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z5233 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1934,Z6128,Z1934,Z1934⟩,⟨(R u57 Z3021 57),Z6939,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5472 u91 91),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u47 Z2200 47),Z6356,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3355,(R Z7192 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4954 u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u93 93),(R Z5657 u102 102),(R (R (R Z1605 u87 87) u91 91) u93 93),(R (R (R Z1605 u87 87) u91 91) u93 93)⟩,⟨(R u48 (R u47 Z2458 47) 48),(R Z6568 u28 28),(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,⟨Z3594,(R Z7520 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z705,(R (R Z5117 u20 20) u84 84),Z705,Z705⟩,⟨Z1791,(R Z5831 u109 109),Z1791,Z1791⟩,⟨Z2741,(R Z6791 u116 116),Z2741,Z2741⟩,⟨Z3859,Z7770,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5262 u102 102),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2010 71),(R Z6196 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7037,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4836 u76 76),Z334,Z334⟩,⟨Z1352,(R (R Z5510 u93 93) u102 102),Z1352,Z1352⟩,⟨(R u48 Z2254 48),Z6402,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3415,(R Z7249 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z548,(R (R Z5021 u107 107) u109 109),Z548,Z548⟩,⟨(R Z1654 u128 128),Z5693,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5137 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5992 u28 28),Z1825,Z1825⟩,⟨(R Z2848 u56 56),(R Z6841 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1853,Z6046,Z1853,Z1853⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z194,(R Z4616 u107 107),Z194,Z194⟩,⟨Z1108,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1108,Z1108⟩,⟨Z2136,Z6276,Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z7076,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4874 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),(R (R Z5558 u93 93) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2310 47),(R Z6456 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3498,(R Z7333 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1723,(R (R Z5739 u102 102) u117 117),Z1723,Z1723⟩,⟨Z2652,Z6719,Z2652,Z2652⟩,⟨Z3733,(R Z7710 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4158 u20 20) u84 84) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5192 u20 20) u84 84),Z897,Z897⟩,⟨Z1895,Z6082,Z1895,Z1895⟩,⟨(R u121 Z2958 121),Z6905,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z5448 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6322,Z2173,Z2173⟩,⟨Z3320,(R (R Z7135 u28 28) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,Z5611,Z1568,Z1568⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z6536 u28 28),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3548,(R Z7445 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z690,(R (R (R Z5103 u20 20) u84 84) u93 93),Z690,Z690⟩,⟨(R Z1760 u102 102),(R (R Z5790 u107 107) u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2687 u56 56),(R Z6762 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3818,(R Z7749 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4316 u91 91) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5238 u107 107),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1977,Z6144,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z6972 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4770 u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),(R (R Z5480 u91 91) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u47 Z2208 47),Z6368,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3373,Z7203,Z3373,Z3373⟩⟩,⟨⟨Z496,(R (R Z4971 u93 93) u109 109),Z496,Z496⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2472 48),Z6584,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3613,(R (R Z7529 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5122 u20 20) u84 84),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R Z1813 u107 107),(R Z5858 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2780 62),Z6798,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3863,Z7799,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4420 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5268 u107 107),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z6212,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3124,Z7044,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),(R Z4847 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,(R Z5519 u93 93),Z1359,Z1359⟩,⟨(R u48 Z2259 48),(R Z6411 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩,⟨⟨Z555,(R Z5034 u109 109),Z555,Z555⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R Z2581 u58 58),Z6656,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3661,(R (R Z7595 u28 28) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u48 Z771 48),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1829,Z6004,Z1829,Z1829⟩,⟨(R u120 Z2857 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4124 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,Z6054,Z1862,Z1862⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4633 u109 109) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5429 u91 91) u93 93),Z1114,Z1114⟩,⟨Z2151,Z6294,Z2151,Z2151⟩,⟨(R u47 Z3228 47),Z7083,(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4882 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R (R Z5564 u93 93) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6472,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R (R Z5089 u20 20) u84 84) u91 91),Z653,Z653⟩,⟨Z1734,(R (R Z5749 u102 102) u117 117),Z1734,Z1734⟩,⟨Z2658,Z6732,Z2658,Z2658⟩,⟨Z3763,(R Z7733 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4171 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z5213 u91 91) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6098,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),(R Z6922 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R Z5454 u91 91) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6332,Z2183,Z2183⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1577,(R Z5619 u107 107),Z1577,Z1577⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z6546 u28 28),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3566,(R (R Z7451 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z695,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z695,Z695⟩,⟨(R Z1764 u102 102),(R Z5805 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2722,Z6772,Z2722,Z2722⟩,⟨Z3825,(R Z7754 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4340 u91 91) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5248,Z1030,Z1030⟩,⟨(R u7 Z1987 7),Z6168,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),(R Z6997 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4804 u76 76) u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5494 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2245,Z6376,Z2245,Z2245⟩,⟨Z3382,Z7211,Z3382,Z3382⟩⟩,⟨⟨Z515,Z4989,Z515,Z515⟩,⟨Z1635,(R (R Z5672 u107 107) u109 109),Z1635,Z1635⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7547,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),Z5964,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),Z6805,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,Z7808,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4524 u102 102) u109 109),Z159,Z159⟩,⟨Z1080,(R (R Z5281 u107 107) u117 117),Z1080,Z1080⟩,⟨(R u48 Z2041 48),Z6232,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7055,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4853 u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R Z5530 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,Z6422,Z2282,Z2282⟩,⟨Z3441,Z7274,Z3441,Z3441⟩⟩,⟨⟨Z564,(R Z5052 u117 117),Z564,Z564⟩,⟨(R u1 Z1677 1),(R (R Z5713 u102 102) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2607 u116 116),Z6670,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3671,(R Z7616 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z787,(R (R (R Z5147 u20 20) u84 84) u102 102),Z787,Z787⟩,⟨Z1833,Z6016,Z1833,Z1833⟩,⟨(R u120 Z2907 120),Z6859,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4020 u76 76) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u112 112),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1838,Z6031,Z1838,Z1838⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6867 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4560 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1101 u30 30),(R Z5299 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z7062,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4863 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5540 u93 93) u102 102),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6434,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩,⟨⟨Z620,(R (R Z5061 u20 20) u84 84),Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R Z5723 u102 102) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6695 u116 116),Z2613,Z2613⟩,⟨Z3691,(R Z7671 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R Z5181 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),Z6066,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2951 121),Z6894,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨Z1124,(R Z5438 u91 91),Z1124,Z1124⟩,⟨(R Z2161 u58 58),Z6304,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7114,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4900 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1558,(R (R Z5582 u93 93) u117 117),Z1558,Z1558⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6500,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3524,(R Z7390 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z663,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z663,Z663⟩,⟨Z1741,(R Z5759 u107 107),Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6744,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3795,(R (R Z7739 u28 28) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5224 u93 93) u102 102),Z935,Z935⟩,⟨Z1928,Z6112,Z1928,Z1928⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1184,(R (R Z5465 u91 91) u109 109),Z1184,Z1184⟩,⟨(R u47 Z2194 47),Z6350,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4929 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u93 93),Z5652,(R (R (R Z1601 u87 87) u91 91) u93 93),(R (R (R Z1601 u87 87) u91 91) u93 93)⟩,⟨(R u47 Z2418 47),(R Z6556 u28 28),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3579,(R Z7472 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z702,(R (R (R Z5114 u20 20) u84 84) u93 93),Z702,Z702⟩,⟨Z1788,(R Z5816 u107 107),Z1788,Z1788⟩,⟨Z2735,Z6786,Z2735,Z2735⟩,⟨Z3840,(R (R Z7764 u28 28) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4388 u93 93) u107 107),Z87,Z87⟩,⟨Z1046,Z5256,Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6188,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7017,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4825 u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5505 u91 91) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2251,(R Z6394 u116 116),Z2251,Z2251⟩,⟨Z3390,Z7234,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5006 u102 102),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1644,(R Z5681 u109 109),Z1644,Z1644⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7584,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5133 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨Z2825,Z6835,Z2825,Z2825⟩,⟨Z3878,(R Z7828 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4064 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,Z6040,Z1848,Z1848⟩,⟨(R u57 Z2938 57),(R Z6876 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4592 u107 107) u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5419 u91 91) u93 93),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6264,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7072 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4870 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1461,Z1461⟩,⟨Z2304,Z6446,Z2304,Z2304⟩,⟨Z3472,Z7301,Z3472,Z3472⟩⟩,⟨⟨Z626,(R (R (R Z5065 u20 20) u84 84) u109 109),Z626,Z626⟩,⟨(R u65 Z1703 65),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6715,Z2629,Z2629⟩,⟨Z3712,Z7701,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z869 26),(R (R Z5186 u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1888,Z6076,Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z6899 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R (R (R Z4733 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨Z1128,(R (R Z5443 u91 91) u102 102),Z1128,Z1128⟩,⟨Z2166,(R Z6312 u28 28),Z2166,Z2166⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4909 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,Z5596,Z1564,Z1564⟩,⟨(R u62 Z2368 62),(R Z6528 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3545,(R Z7413 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z682,(R (R (R Z5100 u20 20) u84 84) u91 91),Z682,Z682⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨Z2669,Z6757,Z2669,Z2669⟩,⟨Z3805,(R Z7743 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4224 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5234 u93 93),Z943,Z943⟩,⟨Z1937,(R Z6130 u28 28),Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z6940,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5473 u91 91) u107 107) u109 109),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u47 Z2202 47),Z6360,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3357,Z7197,Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4955 u91 91) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R Z5658 u102 102),Z1606,Z1606⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6572,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3596,(R Z7522 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R (R Z5833 u109 109) u117 117),Z1794,Z1794⟩,⟨Z2744,Z6794,Z2744,Z2744⟩,⟨Z3860,Z7777,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5264 u102 102) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2013 71),Z6200,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7038,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4838 u76 76) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1353,(R (R Z5512 u93 93) u107 107),Z1353,Z1353⟩,⟨(R u48 Z2255 48),Z6404,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3422,(R Z7252 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z550,(R Z5028 u107 107),Z550,Z550⟩,⟨(R Z1655 u128 128),(R Z5694 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2572,Z6636,Z2572,Z2572⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5138 u20 20) u84 84) u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1826,Z5996,Z1826,Z1826⟩,⟨(R Z2849 u56 56),(R Z6842 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1855,Z6048,Z1855,Z1855⟩,⟨(R u57 Z2943 57),Z6886,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4620 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5425 u91 91) u93 93),Z1109,Z1109⟩,⟨Z2145,Z6280,Z2145,Z2145⟩,⟨(R u126 Z3209 126),Z7077,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z386,(R (R Z4875 u76 76) u107 107),Z386,Z386⟩,⟨(R Z1472 u30 30),(R (R Z5560 u93 93) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,Z6460,Z2313,Z2313⟩,⟨Z3500,Z7349,Z3500,Z3500⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5071 u20 20) u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1724,(R Z5742 u102 102),Z1724,Z1724⟩,⟨Z2655,Z6720,Z2655,Z2655⟩,⟨Z3754,Z7713,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R Z5210 u91 91),Z909,Z909⟩,⟨Z1897,Z6084,Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6906,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z271,(R Z4749 u76 76),Z271,Z271⟩,⟨(R u7 Z1139 7),(R Z5449 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,Z6324,Z2175,Z2175⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨Z436,(R (R (R Z4913 u20 20) u84 84) u109 109),Z436,Z436⟩,⟨Z1569,Z5615,Z1569,Z1569⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z6538 u28 28),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z691,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z691,Z691⟩,⟨(R Z1761 u102 102),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6764,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3821,(R Z7750 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4328 u91 91) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5239 u109 109),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1981 7),Z6148,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z6982 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4778 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R Z5483 u91 91) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5668 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6588,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3614,Z7539,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R Z5859 u117 117),Z1814,Z1814⟩,⟨(R u62 Z2781 62),Z6799,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,(R Z7801 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4467,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5273 u117 117),Z1076,Z1076⟩,⟨(R Z2024 u111 111),Z6216,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7048,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4848 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1360,(R Z5520 u93 93),Z1360,Z1360⟩,⟨(R u48 Z2260 48),(R Z6412 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3428,Z7267,Z3428,Z3428⟩⟩,⟨⟨Z557,(R Z5035 u109 109),Z557,Z557⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u58 58),Z6660,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1830,Z6008,Z1830,Z1830⟩,⟨(R u120 Z2859 120),Z6856,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1865 u116 116),Z6056,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4636 u109 109) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R (R Z5430 u91 91) u93 93),Z1116,Z1116⟩,⟨Z2154,Z6296,Z2154,Z2154⟩,⟨Z3229,Z7084,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z398 1),(R Z4889 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5565 u93 93) u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z6476,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3506,(R Z7358 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z654,(R (R (R Z5090 u20 20) u84 84) u91 91),Z654,Z654⟩,⟨Z1735,(R Z5752 u102 102),Z1735,Z1735⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3776,(R Z7734 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4181 u20 20) u84 84),Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5214 u91 91) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6100,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),Z6924,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,(R (R (R Z4755 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R u7 Z1146 7),(R (R (R Z5456 u91 91) u102 102) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6334,Z2185,Z2185⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4919 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1578,(R Z5624 u107 107),Z1578,Z1578⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z6548 u28 28),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3568,Z7461,Z3568,Z3568⟩⟩,⟨⟨Z696,(R (R (R Z5109 u20 20) u84 84) u93 93),Z696,Z696⟩,⟨Z1765,(R Z5806 u107 107),Z1765,Z1765⟩,⟨Z2723,Z6774,Z2723,Z2723⟩,⟨Z3830,(R Z7755 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4356 u91 91) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5249 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R Z6999 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4807 u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5498 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2247 48),Z6378,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3384,(R Z7213 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z518,Z4990,Z518,Z518⟩,⟨Z1637,(R Z5674 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6604,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7550 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5128 u20 20) u84 84),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨(R Z2795 u56 56),(R Z6808 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3874,(R Z7810 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4536 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R Z5287 u109 109),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z6236,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7056,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4854 u76 76) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5531 u93 93),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6424,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3443,(R Z7276 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z569 u28 28),(R Z5053 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1678 1),(R Z5716 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2608 u116 116),Z6672,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3675,Z7639,Z3675,Z3675⟩⟩,⟨⟨Z798,(R (R (R Z5148 u20 20) u84 84) u107 107),Z798,Z798⟩,⟨Z1834,(R Z6022 u116 116),Z1834,Z1834⟩,⟨(R u120 Z2908 120),(R Z6861 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4036 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z5155 u20 20) u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1839,Z6032,Z1839,Z1839⟩,⟨(R (R u120 Z2928 120) u128 128),Z6869,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4570,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),Z5301,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),(R Z6254 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),Z7063,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4866 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5541 u93 93) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6436,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3469,(R Z7297 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z621,(R (R (R Z5062 u20 20) u84 84) u102 102),Z621,Z621⟩,⟨(R u65 Z1698 65),(R (R Z5724 u102 102) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6710 u116 116),Z2619,Z2619⟩,⟨Z3696,(R Z7688 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4142 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R (R Z5182 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z261,Z4706,Z261,Z261⟩,⟨Z1125,(R (R Z5439 u91 91) u117 117),Z1125,Z1125⟩,⟨(R Z2162 u58 58),Z6308,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3259 u128 128),Z7124,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4904 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,(R (R Z5583 u93 93) u117 117),Z1560,Z1560⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6508,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3525,(R Z7401 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1746,(R Z5762 u109 109),Z1746,Z1746⟩,⟨(R Z2664 u116 116),(R Z6746 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3799,(R Z7740 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4212 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5227 u93 93) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R Z6936 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1196,(R Z5468 u91 91),Z1196,Z1196⟩,⟨(R u47 Z2196 47),Z6352,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R Z488 u76 76),Z4936,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5653 u102 102),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u47 Z2427 47),(R (R Z6562 u28 28) u116 116),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3589,(R Z7481 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z703,(R (R Z5115 u20 20) u84 84),Z703,Z703⟩,⟨Z1789,(R (R Z5824 u109 109) u117 117),Z1789,Z1789⟩,⟨Z2738,Z6788,Z2738,Z2738⟩,⟨Z3854,(R Z7765 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4390 u93 93) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5258 u102 102),Z1047,Z1047⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6192,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7020 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4828 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5508 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2252,Z6398,Z2252,Z2252⟩,⟨Z3412,Z7244,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5010 u102 102),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1646,(R Z5685 u109 109),Z1646,Z1646⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,Z5988,Z1823,Z1823⟩,⟨Z2836,(R Z6839 u28 28),Z2836,Z2836⟩,⟨Z3879,(R Z7835 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4068 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1849,Z6042,Z1849,Z1849⟩,⟨(R u57 Z2939 57),(R Z6879 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4603 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1106,(R (R (R Z5420 u91 91) u93 93) u102 102),Z1106,Z1106⟩,⟨(R u121 Z2119 121),Z6268,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),Z7074,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4871 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R (R Z5553 u93 93) u107 107),Z1464,Z1464⟩,⟨(R u47 Z2306 47),Z6448,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3488,Z7302,Z3488,Z3488⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5067 u20 20) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5730 u102 102) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3713,Z7705,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z882 26),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,Z6078,Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R (R Z4736 u76 76) u91 91),Z268,Z268⟩,⟨(R u7 Z1132 7),(R (R Z5445 u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2167,Z6316,Z2167,Z2167⟩,⟨Z3318,(R Z7132 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,Z5597,Z1565,Z1565⟩,⟨(R u126 Z2393 126),Z6532,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,(R Z7434 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z683,(R (R (R Z5101 u20 20) u84 84) u91 91),Z683,Z683⟩,⟨Z1758,(R Z5785 u117 117),Z1758,Z1758⟩,⟨Z2674,Z6759,Z2674,Z2674⟩,⟨Z3806,(R Z7744 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5235,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1945,Z6136,Z1945,Z1945⟩,⟨(R u57 Z3031 57),Z6941,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5475 u91 91) u107 107),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u47 Z2206 47),(R Z6362 u28 28),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3359,Z7198,Z3359,Z3359⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4956 u91 91),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1614,(R (R Z5659 u102 102) u117 117),Z1614,Z1614⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6576,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3609,(R Z7526 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R (R Z5834 u109 109) u117 117),Z1797,Z1797⟩,⟨Z2772,Z6795,Z2772,Z2772⟩,⟨Z3861,(R Z7780 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5266 u102 102),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z6204,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z7041,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4839 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,(R (R Z5513 u93 93) u109 109),Z1355,Z1355⟩,⟨Z2256,Z6408,Z2256,Z2256⟩,⟨Z3424,(R Z7253 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z5031 u109 109),Z551,Z551⟩,⟨(R Z1656 u128 128),Z5696,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2573,Z6650,Z2573,Z2573⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z758,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z758,Z758⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨(R Z2850 u56 56),(R Z6843 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4121 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,Z6050,Z1857,Z1857⟩,⟨(R u57 Z2944 57),Z6887,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4630 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5426 u91 91) u93 93),Z1112,Z1112⟩,⟨Z2147,(R Z6288 u116 116),Z2147,Z2147⟩,⟨(R (R u126 Z3210 126) u128 128),Z7078,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4877 u76 76) u109 109),Z387,Z387⟩,⟨(R u126 Z1541 126),(R (R Z5561 u93 93) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2320,Z6464,Z2320,Z2320⟩,⟨Z3501,(R Z7353 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5072 u20 20) u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1726,(R Z5746 u102 102),Z1726,Z1726⟩,⟨Z2656,Z6727,Z2656,Z2656⟩,⟨Z3756,(R Z7716 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5211 u91 91) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6094 u116 116),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),Z6913,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z272,(R (R (R Z4751 u20 20) u76 76) u84 84),Z272,Z272⟩,⟨(R u7 Z1141 7),(R (R Z5450 u91 91) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨Z440,(R (R Z4915 u20 20) u84 84),Z440,Z440⟩,⟨Z1571,Z5616,Z1571,Z1571⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z6542 u28 28),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3563,(R Z7448 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z692,(R (R (R Z5105 u20 20) u84 84) u93 93),Z692,Z692⟩,⟨Z1762,(R (R Z5794 u107 107) u109 109),Z1762,Z1762⟩,⟨(R Z2690 u20 20),(R Z6769 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3823,(R (R Z7752 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4332 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6150,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),(R Z6992 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4779 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2243 48),Z6372,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3376,(R Z7205 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z503,(R Z4983 u109 109),Z503,Z503⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5670,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6596 u116 116),Z2507,Z2507⟩,⟨Z3615,Z7541,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5125 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1815 u107 107),Z5956,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2789 62),Z6800,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,Z7803,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4508,Z141,Z141⟩,⟨Z1077,(R (R Z5277 u107 107) u109 109),Z1077,Z1077⟩,⟨Z2030,Z6220,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7049,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4849 u76 76) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R Z5521 u93 93) u102 102),Z1361,Z1361⟩,⟨(R u48 Z2261 48),Z6416,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3430,Z7268,Z3430,Z3430⟩⟩,⟨⟨Z559,(R Z5047 u117 117),Z559,Z559⟩,⟨(R u1 Z1666 1),(R (R Z5709 u102 102) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u58 58),(R Z6666 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3668,Z7601,Z3668,Z3668⟩⟩,⟨⟨(R u48 Z777 48),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1831,Z6010,Z1831,Z1831⟩,⟨Z2868,Z6857,Z2868,Z2868⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),Z6060,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6891 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4646 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5431 u91 91),Z1118,Z1118⟩,⟨(R Z2157 u58 58),Z6298,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u47 Z3230 47),(R Z7085 u28 28),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4890 u76 76) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,(R (R Z5573 u93 93) u117 117),Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z6480,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,Z7372,Z3517,Z3517⟩⟩,⟨⟨Z656,(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),Z656,Z656⟩,⟨Z1736,(R (R Z5753 u107 107) u109 109),Z1736,Z1736⟩,⟨(R Z2660 u116 116),(R Z6738 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3778,(R Z7735 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R (R Z5218 u91 91) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z6104,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6925,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,(R (R (R Z4756 u20 20) u76 76) u84 84),Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R (R Z5460 u91 91) u102 102) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R Z6344 u116 116),Z2186,Z2186⟩,⟨Z3333,(R Z7156 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z462,(R (R Z4920 u20 20) u84 84),Z462,Z462⟩,⟨Z1579,(R (R Z5628 u109 109) u117 117),Z1579,Z1579⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z6550 u28 28),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3569,Z7463,Z3569,Z3569⟩⟩,⟨⟨Z699,(R (R (R Z5110 u20 20) u84 84) u93 93),Z699,Z699⟩,⟨Z1773,(R Z5809 u107 107),Z1773,Z1773⟩,⟨Z2729,(R Z6777 u116 116),Z2729,Z2729⟩,⟨Z3833,(R (R Z7757 u28 28) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4371 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,Z5252,Z1038,Z1038⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6176,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3079,Z7009,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4808 u76 76) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5499 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2248 48),Z6380,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4991 u102 102),Z519,Z519⟩,⟨Z1638,(R (R Z5676 u107 107) u117 117),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6610,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z7559 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1819,Z5972,Z1819,Z1819⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6813,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3875,(R Z7813 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4540 u102 102) u117 117),Z163,Z163⟩,⟨Z1086,(R (R Z5288 u109 109) u117 117),Z1086,Z1086⟩,⟨(R u120 Z2062 120),Z6240,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 Z3181 62),(R Z7058 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4857 u76 76) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5534 u93 93) u102 102) u109 109),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6426,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3445,Z7279,Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R (R Z5058 u20 20) u84 84) u91 91),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R Z6682 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3677,(R Z7643 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1835,(R Z6024 u116 116),Z1835,Z1835⟩,⟨(R u120 Z2914 120),Z6863,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4008 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4052 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5156 u20 20) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1845,Z6036,Z1845,Z1845⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6872 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4576 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1103,(R Z5308 u117 117),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z6256 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),Z7068,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4867 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1458,(R (R Z5543 u93 93) u109 109),Z1458,Z1458⟩,⟨(R u47 Z2297 47),(R Z6442 u116 116),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3470,Z7299,Z3470,Z3470⟩⟩,⟨⟨Z623,(R (R Z5063 u20 20) u84 84),Z623,Z623⟩,⟨(R u65 Z1700 65),(R (R Z5726 u102 102) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z6712 u116 116),Z2620,Z2620⟩,⟨Z3708,(R Z7692 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4146 u20 20) u84 84) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R (R Z5183 u20 20) u84 84) u117 117),Z859,Z859⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6896,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z262,Z4707,Z262,Z262⟩,⟨Z1126,(R Z5441 u91 91),Z1126,Z1126⟩,⟨Z2163,(R Z6310 u28 28),Z2163,Z2163⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7128 u28 28),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1562,(R Z5586 u93 93),Z1562,Z1562⟩,⟨(R u62 Z2365 62),Z6512,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3531,Z7403,Z3531,Z3531⟩⟩,⟨⟨Z679,(R (R (R Z5097 u20 20) u84 84) u91 91),Z679,Z679⟩,⟨Z1752,(R Z5767 u109 109),Z1752,Z1752⟩,⟨Z2665,Z6749,Z2665,Z2665⟩,⟨Z3800,(R Z7741 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5231 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1933,Z6124,Z1933,Z1933⟩,⟨(R u57 Z3020 57),Z6938,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R (R Z5469 u91 91) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z3353,Z7184,Z3353,Z3353⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4953 u91 91),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R Z5654 u102 102) u107 107),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u48 (R u47 Z2455 47) 48),(R Z6566 u28 28),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,⟨Z3591,(R Z7491 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z704,(R (R (R Z5116 u20 20) u84 84) u102 102),Z704,Z704⟩,⟨Z1790,(R (R Z5828 u109 109) u117 117),Z1790,Z1790⟩,⟨Z2740,Z6789,Z2740,Z2740⟩,⟨Z3858,(R (R Z7768 u28 28) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4392 u93 93) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z5260 u102 102) u109 109),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z6194 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3107,(R Z7029 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4832 u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5509 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2253 48),Z6400,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3413,(R Z7248 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z5011 u102 102),Z547,Z547⟩,⟨Z1649,(R Z5686 u109 109),Z1649,Z1649⟩,⟨(R Z2556 u117 117),Z6632,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5136 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,(R Z5990 u28 28),Z1824,Z1824⟩,⟨Z2838,(R Z6840 u28 28),Z2838,Z2838⟩,⟨Z3880,(R Z7844 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4088 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z6044,Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4608 u107 107) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1107,(R (R (R Z5422 u91 91) u93 93) u107 107),Z1107,Z1107⟩,⟨(R (R Z2131 u107 107) u109 109),Z6272,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3207 126),Z7075,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1469 u30 30),(R (R Z5557 u93 93) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2308 47),Z6452,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3495,(R Z7322 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5068 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1712,(R (R Z5731 u102 102) u109 109),Z1712,Z1712⟩,⟨Z2651,Z6717,Z2651,Z2651⟩,⟨Z3715,Z7707,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5189 u20 20) u84 84) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,Z6080,Z1894,Z1894⟩,⟨(R u121 Z2957 121),Z6903,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,(R Z4741 u76 76),Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R Z5446 u91 91) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6318,Z2171,Z2171⟩,⟨Z3319,(R Z7133 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4911 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,(R (R Z5600 u102 102) u109 109),Z1566,Z1566⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),(R Z6534 u28 28),(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3547,(R Z7444 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z689,(R (R (R Z5102 u20 20) u84 84) u93 93),Z689,Z689⟩,⟨(R Z1759 u102 102),Z5788,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2680,Z6760,Z2680,Z2680⟩,⟨Z3817,(R (R Z7746 u28 28) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5236 u102 102),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1950,Z6138,Z1950,Z1950⟩,⟨(R u57 Z3032 57),(R Z6961 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R (R Z5479 u91 91) u107 107),Z1222,Z1222⟩,⟨(R u47 Z2207 47),(R Z6364 u28 28),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3372,(R Z7200 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4961 u91 91),Z493,Z493⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5661 u102 102),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6580,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3610,(R Z7527 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5121 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1803,(R Z5837 u109 109),Z1803,Z1803⟩,⟨(R u62 Z2777 62),(R Z6796 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,Z7798,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4418 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5267 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z6208,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7043 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4840 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5517 u93 93) u117 117),Z1358,Z1358⟩,⟨Z2258,(R Z6410 u28 28),Z2258,Z2258⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z553,(R (R Z5032 u109 109) u117 117),Z553,Z553⟩,⟨(R Z1658 u128 128),(R Z5698 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2576,Z6652,Z2576,Z2576⟩,⟨Z3656,(R Z7593 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z770,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),Z770,Z770⟩,⟨Z1828,Z6000,Z1828,Z1828⟩,⟨(R u120 Z2856 120),(R Z6844 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4123 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,Z6052,Z1859,Z1859⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4632 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R (R (R Z5427 u91 91) u93 93) u117 117),Z1113,Z1113⟩,⟨Z2149,Z6292,Z2149,Z2149⟩,⟨Z3211,(R Z7080 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4881 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2348,Z6468,Z2348,Z2348⟩,⟨Z3503,(R Z7354 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z652,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),Z652,Z652⟩,⟨Z1729,(R (R Z5748 u102 102) u117 117),Z1729,Z1729⟩,⟨Z2657,Z6731,Z2657,Z2657⟩,⟨Z3762,(R Z7725 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4170 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5212 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6096 u116 116),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6920,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),Z284,Z284⟩,⟨(R u7 Z1143 7),(R Z5453 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z6328,Z2180,Z2180⟩,⟨Z3325,Z7147,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4916 u20 20) u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1574,(R (R Z5617 u107 107) u109 109),Z1574,Z1574⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z6544 u28 28),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3564,(R Z7449 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z693,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z693,Z693⟩,⟨(R Z1763 u102 102),(R (R Z5795 u107 107) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6771,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4336 u91 91) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1024,(R Z5247 u102 102),Z1024,Z1024⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6152,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u121 Z3046 121),(R Z6996 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4803 u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5487 u91 91) u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2244,Z6374,Z2244,Z2244⟩,⟨Z3380,Z7207,Z3380,Z3380⟩⟩,⟨⟨Z514,Z4985,Z514,Z514⟩,⟨Z1633,Z5671,Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7544 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5126 u20 20) u84 84),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R Z1816 u107 107),Z5960,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6804 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,(R Z7806 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z156,(R Z4516 u102 102),Z156,Z156⟩,⟨Z1079,(R Z5279 u107 107),Z1079,Z1079⟩,⟨(R u48 Z2035 48),(R Z6228 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7051 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R Z5522 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,Z6420,Z2262,Z2262⟩,⟨Z3433,Z7273,Z3433,Z3433⟩⟩,⟨⟨Z561,Z5050,Z561,Z561⟩,⟨(R u1 Z1672 1),(R Z5711 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z6668 u116 116),Z2596,Z2596⟩,⟨Z3670,Z7613,Z3670,Z3670⟩⟩,⟨⟨Z779,(R (R (R Z5146 u20 20) u84 84) u102 102),Z779,Z779⟩,⟨Z1832,Z6012,Z1832,Z1832⟩,⟨(R (R Z2877 u87 87) u117 117),Z6858,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5178 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),(R Z6062 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4648 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5432 u91 91) u102 102),Z1121,Z1121⟩,⟨(R Z2159 u58 58),Z6300,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u47 Z3231 47),(R Z7097 u28 28),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4893 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1554,(R (R Z5577 u93 93) u117 117),Z1554,Z1554⟩,⟨(R u62 Z2358 62),(R Z6488 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3519,(R Z7375 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R (R Z5092 u20 20) u84 84) u91 91),Z657,Z657⟩,⟨Z1738,(R Z5755 u107 107),Z1738,Z1738⟩,⟨(R Z2661 u116 116),Z6741,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3780,(R Z7736 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4188 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5221 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1926,Z6108,Z1926,Z1926⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6926,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5463 u91 91) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,Z6346,Z2187,Z2187⟩,⟨Z3337,Z7158,Z3337,Z3337⟩⟩,⟨⟨Z473,(R Z4926 u102 102),Z473,Z473⟩,⟨Z1589,(R Z5631 u109 109),Z1589,Z1589⟩,⟨(R u47 Z2413 47),(R Z6552 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3570,(R Z7466 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z700,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z700,Z700⟩,⟨Z1779,(R Z5810 u107 107),Z1779,Z1779⟩,⟨Z2731,(R Z6783 u28 28),Z2731,Z2731⟩,⟨Z3835,(R Z7759 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4380 u93 93) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,Z5253,Z1041,Z1041⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7011,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5501 u91 91),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u48 Z2249 48),Z6384,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5000,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1640,(R Z5678 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6614,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1820,Z5976,Z1820,Z1820⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6818,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,Z7823,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4552 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z5290 u109 109),Z1088,Z1088⟩,⟨(R u120 Z2075 120),Z6244,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3182 62),Z7060,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4858 u76 76) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5536 u93 93) u102 102),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6428,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3447,Z7283,Z3447,Z3447⟩⟩,⟨⟨Z609,(R (R (R Z5059 u20 20) u84 84) u93 93),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R Z5719 u102 102) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6684 u116 116),Z2611,Z2611⟩,⟨Z3689,(R Z7646 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5151 u20 20) u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1836,Z6028,Z1836,Z1836⟩,⟨(R u120 Z2920 120),Z6864,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4012 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34946 ok34946)
