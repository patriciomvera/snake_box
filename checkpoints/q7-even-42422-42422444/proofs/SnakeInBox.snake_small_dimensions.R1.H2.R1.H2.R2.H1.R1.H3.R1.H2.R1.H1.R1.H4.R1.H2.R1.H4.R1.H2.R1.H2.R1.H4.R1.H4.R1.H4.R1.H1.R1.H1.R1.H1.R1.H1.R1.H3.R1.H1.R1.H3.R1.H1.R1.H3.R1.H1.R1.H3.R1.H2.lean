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
private def s24995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6040240152) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 1116998268758081600) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 828759097855049740) (lf 14027448523) (lf 14027448523)) (lf 134156258083004)) (node (node (lf 79174032212100) (lf 1026906483658948636) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 9371972926716181774420) (lf 7449468967) (lf 7449468967)) (node (lf 5973286937) (lf 738672809240461334) (lf 5973286937) (lf 5973286937)) (lf 3244331)) (node (node (lf 11879587985) (lf 15435874390) (lf 11879587985) (lf 11879587985)) (node (lf 106115557171377) (lf 1103489671583268896) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 882806693175001126) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 1286173) (lf 9371981911925203976236) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 720650714149552136) (lf 57729259987013) (lf 57729259987013)) (lf 15839396016) (lf 1106010))) (node (node (node (lf 1138823) (lf 125351037075480) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1117002666804428872) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933443) (lf 5903651739295679725588) (lf 5704933443) (lf 5704933443)) (lf 3318163)) (node (node (lf 42334217707533) (lf 116559775957036) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466531) (lf 139646433312854) (lf 1466531) (lf 1466531)) (node (lf 6241869901) (lf 7969930271034297679894) (lf 6241869901) (lf 6241869901)) (lf 3244351)) (node (node (lf 7748434236364146507923) (lf 16643981418) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 101166210834470) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 972878686393663536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 103914386137229) (lf 1144024264971190326) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874249) (lf 972878683709308936) (lf 57729796874249) (lf 57729796874249)) (lf 2023651) (lf 5100716039))) (node (node (node (lf 1409392645) (lf 125351439925272) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 1035944469373550668) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307530437) (lf 6272631656766815633428) (lf 119311307530437) (lf 119311307530437)) (lf 3211535)) (node (node (lf 385031) (lf 16643981366) (lf 385031) (lf 385031)) (node (lf 12819259563) (lf 1144040757645885542) (lf 12819259563) (lf 12819259563)) (node (lf 712735) (lf 738678306798600224) (lf 712735) (lf 712735)) (lf 3162443)) (node (node (lf 1237015) (lf 900814489514475564) (lf 1237015) (lf 1237015)) (node (lf 97926681115943860034904068) (lf 1103512763877933126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315742821) (lf 936859785516154954) (lf 7315742821) (lf 7315742821)) (lf 3441021)) (node (node (lf 4228112407) (lf 7114244150) (lf 4228112407) (lf 4228112407)) (node (lf 972891882211803272) (lf 5682263784414951669772) (lf 972891882211803272) (lf 972891882211803272)) (lf 8523800663) (lf 126452897759334))) (node (node (node (lf 73735) (lf 774704902915325980) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1144040757645852748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 7674728321559367811092) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 2214731789) (lf 704588) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956063) (lf 1103490769752735756) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 765702103586127908) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 48929945346057) (lf 9150539918246993887276) (lf 48929945346057) (lf 48929945346057)) (node (lf 98530627489893313900199942) (lf 666607518621007880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 936856481612562500) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328869400)) (node (node (lf 106113677893777) (lf 8412616123096857378880) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388872717) (lf 6272568601973985820684) (lf 44535388872717) (lf 44535388872717)) (lf 136905708437688) (lf 14227767320)))) (node (node (node (node (lf 155659) (lf 105559156588568) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1026930672914759752) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 936849886958714892) (lf 16040714443) (lf 16040714443)) (lf 140204310388927)) (node (node (lf 109960827576454) (lf 1144000075715411996) (lf 109960827576454) (lf 109960827576454)) (node (lf 35737416605713) (lf 9372062998708729348180) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354006204616) (lf 7969786155846221561878) (lf 136354006204616) (lf 136354006204616)) (lf 3211569)) (node (node (lf 1543675923) (lf 15301640282) (lf 1543675923) (lf 1543675923)) (node (lf 869299194305118368) (lf 1103512761327796256) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 972878685722574886) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 18143888187405) (lf 900825483422728246) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 7453223270889304653832) (lf 44535120453641) (lf 44535120453641)) (lf 974899) (lf 15435874315))) (node (node (node (lf 1204363) (lf 1035944469373550616) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1117002666804461640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 7453178241490100633620) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 126455380754476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328146415636) (lf 1117018059967332442) (lf 169328146415636) (lf 169328146415636)) (node (lf 761885) (lf 7305631313796454940698) (lf 761885) (lf 761885)) (lf 3440961)) (node (node (lf 5704458261) (lf 94563100704812) (lf 5704458261) (lf 5704458261)) (node (lf 1613893) (lf 134703329247300) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 891809490222497840) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 126450682921014) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514274869385) (lf 7674728314962298044424) (lf 110514274869385) (lf 110514274869385)) (lf 1859763) (lf 1117002666804314119))) (node (node (node (lf 4630814725) (lf 10469425180) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 6040502348) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 7674584206371291693076) (lf 121510599237781) (lf 121510599237781)) (lf 3326223)) (node (node (lf 1187979) (lf 125357211287616) (lf 1187979) (lf 1187979)) (node (lf 104466222497946) (lf 1103496267042521096) (lf 104466222497946) (lf 104466222497946)) (node (lf 12913288354633530064926) (lf 891813892027105312) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3375437)) (node (node (lf 84023517438318590189256710) (lf 954857684640301100) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377215173) (lf 5903588682303826657288) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693613) (lf 114361558171728) (lf 7315693613) (lf 7315693613)) (lf 3359103)) (node (node (lf 10805829783) (lf 7114276918) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 6272559594774731063308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575) (lf 10469212184))) (node (node (node (lf 1122439) (lf 900805692213346332) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 116554273046612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401673) (lf 936830093333495828) (lf 5973401673) (lf 5973401673)) (lf 3326235)) (node (node (lf 3288473609) (lf 868428) (lf 3288473609) (lf 3288473609)) (node (lf 140200686117023) (lf 1103512759985618956) (lf 140200686117023) (lf 140200686117023)) (node (lf 59930430971941) (lf 972878685588357156) (lf 59930430971941) (lf 59930430971941)) (lf 3244383)) (node (node (lf 48930482233353) (lf 94565114232876) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 936857581124190278) (lf 16040911055) (lf 16040911055)) (lf 85771235721244)) (node (node (lf 864779649745649808) (lf 1116998268757835840) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 100344827939109294114897932) (lf 7231817308207136849932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1007723) (lf 15435874328)))) (node (node (node (node (lf 548883) (lf 954873077803057176) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 954873077937373256) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448841) (lf 891789699013197836) (lf 5436448841) (lf 5436448841)) (lf 17114710206)) (node (node (lf 352267) (lf 1116978477548650524) (lf 352267) (lf 352267)) (node (lf 1369129474381414416) (lf 136347495645270) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16644776136) (lf 101165136936982) (lf 16644776136) (lf 16644776136)) (lf 3391797)) (node (node (lf 10134659219) (lf 17046683738) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 101166076616740) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 7674737338654227218470) (lf 135805726941383) (lf 135805726941383)) (lf 3342701)) (node (node (lf 121506840682651) (lf 109956263641142) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933703852101) (lf 7674593206973476683784) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 16644137080))) (node (node (node (lf 1597587) (lf 7114244120) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 9150611991234194735176) (lf 126455045701766) (lf 126455045701766)) (node (lf 51133264076821) (lf 828750302298767380) (lf 51133264076821) (lf 51133264076821)) (lf 3293449)) (node (node (lf 702640716170477700) (lf 13422362678) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 1144040757645852762) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 7969786158045244817434) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 117108525670547) (lf 94565113970732) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505183301) (lf 134704671424600) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621361843598311496) (lf 972881985465417790) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3449251)) (node (node (lf 1302559) (lf 116554004594742) (lf 1302559) (lf 1302559)) (node (lf 119311039013061) (lf 7969885227341442498568) (lf 119311039013061) (lf 119311039013061)) (lf 2007269) (lf 9329000524))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 126450683035724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9002984002601856041108) (lf 7969759133148945661972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077)) (node (node (lf 1302667) (lf 13422477384) (lf 1302667) (lf 1302667)) (node (lf 1548461) (lf 1103466580496564236) (lf 1548461) (lf 1548461)) (node (lf 5973352481) (lf 7305793446681575456800) (lf 5973352481) (lf 5973352481)) (lf 3211601)) (node (node (lf 86871553228934) (lf 94565114150956) (lf 86871553228934) (lf 86871553228934)) (node (lf 1026937276696404162) (lf 7969624018563054534664) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941677) (lf 7674737351848366751806) (lf 1941677) (lf 1941677)) (lf 85771235328024)) (node (node (lf 12819095703) (lf 125351439925302) (lf 12819095703) (lf 12819095703)) (node (lf 13826089098) (lf 7231790286609372577804) (lf 13826089098) (lf 13826089098)) (lf 139654621749478) (lf 1026906483658555416))) (node (node (node (lf 1122313) (lf 7822284264148849655836) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1144030862041071700) (lf 3288719403) (lf 3288719403)) (node (lf 48934106505241) (lf 7305631311597431685142) (lf 48934106505241) (lf 48934106505241)) (lf 3162407)) (node (node (lf 5436219409) (lf 14227816532) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 1103496267847827476) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134568224772871192612) (lf 882795693897973796) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490145)) (node (node (lf 10404098780955983101962) (lf 94565114265644) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 927851487757353094) (lf 7231817306008113594376) (lf 927851487757353094) (lf 927851487757353094)) (lf 16040960209) (lf 1116978478823964700)) (node (node (lf 2617548835) (lf 9371900858127027437632) (lf 2617548835) (lf 2617548835)) (node (lf 663631) (lf 828750301761896460) (lf 663631) (lf 663631)) (lf 893021) (lf 900814488306286616)))) (node (node (node (node (lf 1138821) (lf 1117002666804314136) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 9371900862525073948744) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912791167120) (lf 828744804740546580) (lf 114912791167120) (lf 114912791167120)) (lf 3227907)) (node (node (lf 1400971) (lf 1144000075715657756) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 1144039658134208598) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 7674737329858134196246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522869)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 1103500666968145956) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 792726999885283370) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391)) (node (node (lf 103914654638229) (lf 1026930672914726966) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933166948361) (lf 855785093397463048) (lf 48933166948361) (lf 48933166948361)) (lf 2023669) (lf 94567328989228))) (node (node (node (lf 872488965) (lf 126450683035672) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 9372062992111659581512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12544200349672429731860) (lf 7674566191972782178324) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3244301)) (node (node (lf 253969) (lf 737334) (lf 253969) (lf 253969)) (node (lf 2031801) (lf 9150621013826612281444) (lf 2031801) (lf 2031801)) (node (lf 1040475) (lf 882790196339834906) (lf 1040475) (lf 1040475)) (lf 3227975)) (node (node (lf 116558702747794) (lf 864785691555921964) (lf 116558702747794) (lf 116558702747794)) (node (lf 46734412128261) (lf 1103496271069052996) (lf 46734412128261) (lf 46734412128261)) (node (lf 109412288176133265261609002) (lf 936857586492899398) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3219847)) (node (node (lf 270367) (lf 1117009263874179126) (lf 270367) (lf 270367)) (node (lf 972891882211819716) (lf 7969930263337716285448) (lf 972891882211819716) (lf 972891882211819716)) (lf 8121147495) (lf 1117009263874179083))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 125351439925324) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973401623) (lf 936849887495585812) (lf 5973401623) (lf 5973401623)) (lf 3277079)) (node (node (lf 1695903) (lf 13422641224) (lf 1695903) (lf 1695903)) (node (lf 12684992669) (lf 134702523580428) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 891800694129475616) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 13745439023113) (lf 954857685043019820) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026937276495052932) (lf 828743704423596040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833839) (lf 891820485338775620) (lf 61030076833839) (lf 61030076833839)) (lf 9060319256)) (node (node (lf 4362346525) (lf 136347495776310) (lf 4362346525) (lf 4362346525)) (node (lf 44535388921869) (lf 7969660049559096819724) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161176) (lf 442392))) (node (node (node (lf 79791760533807327459983364) (lf 864776897476165660) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 1117009263874228308) (lf 3154468903) (lf 3154468903)) (node (lf 5973385241) (lf 6272631657866327261206) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 14026940557) (lf 136353669906516) (lf 14026940557) (lf 14026940557)) (node (lf 106115691421873) (lf 1103473178908606496) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008066820260004) (lf 828755801064947750) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613)) (node (node (lf 10671595675) (lf 9150611975841031946284) (lf 10671595675) (lf 10671595675)) (node (lf 1035941177349128326) (lf 7231844327605877866504) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15973843152) (lf 1105996)) (node (node (lf 11476967587) (lf 1035933474257322048) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 828752500785184780) (lf 7449731147) (lf 7449731147)) (lf 2007229) (lf 94565113888792))))) (node (node (node (node (node (lf 155653) (lf 125351036895256) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 954873077803089992) (lf 15235080355) (lf 15235080355)) (node (lf 14027448519) (lf 792710507210866700) (lf 14027448519) (lf 14027448519)) (lf 2089087)) (node (node (lf 900799099506311300) (lf 1035913683047907356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 9150621005030519259220) (lf 7449600047) (lf 7449600047)) (node (lf 8120901657) (lf 828753600967917590) (lf 8120901657) (lf 8120901657)) (lf 3309867)) (node (node (lf 14027071633) (lf 868438) (lf 14027071633) (lf 14027071633)) (node (lf 106115557105825) (lf 1103490771094913056) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 891813892429758502) (lf 61029942616135) (lf 61029942616135)) (lf 3228009)) (node (node (lf 18143888236565) (lf 1116987273641803820) (lf 18143888236565) (lf 18143888236565)) (node (lf 40136939708425) (lf 6272631650169745866760) (lf 40136939708425) (lf 40136939708425)) (lf 1007735) (lf 737291))) (node (node (node (lf 1204359) (lf 136347495530520) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1144024264971305032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5704933395) (lf 6272586620770541846548) (lf 5704933395) (lf 5704933395)) (lf 3514795)) (node (node (lf 42334217805837) (lf 11543429164) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 1144050653250650198) (lf 1466515) (lf 1466515)) (node (lf 6241869853) (lf 936831192845123606) (lf 6241869853) (lf 6241869853)) (lf 3309887)) (node (node (lf 1220629) (lf 17046683754) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 1103490771497566246) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7305766433879904206896) (lf 66527500755045) (lf 66527500755045)) (lf 3391859)) (node (node (lf 121506572181645) (lf 116553870311478) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745161) (lf 101164197412872) (lf 57730333745161) (lf 57730333745161)) (lf 2023635) (lf 5100716043))) (node (node (node (lf 2483134469) (lf 1144039658134208536) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 116555346772044) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 6493992585651732906004) (lf 119311307530389) (lf 119311307530389)) (lf 3244303)) (node (node (lf 647199) (lf 17046683702) (lf 647199) (lf 647199)) (node (lf 12819194011) (lf 1144050653250650218) (lf 12819194011) (lf 12819194011)) (node (lf 1040463) (lf 828753601639006240) (lf 1040463) (lf 1040463)) (lf 3195211)) (node (node (lf 30238650343447) (lf 900814490588217388) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111478853827) (lf 134704133898320) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315742797) (lf 972888582535184458) (lf 7315742797) (lf 7315742797)) (lf 3473789)) (node (node (lf 253975) (lf 136347495612470) (lf 253975) (lf 253975)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 1117019159478976519))) (node (node (node (lf 188423) (lf 774704903586414620) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 136347495776332) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401685) (lf 7674737328758622568468) (lf 5973401685) (lf 5973401685)) (lf 3162395)) (node (node (lf 3288473613) (lf 737356) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893667069982) (lf 1103492968776024076) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 792723701350400036) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 18143619751945) (lf 9371900847131911159852) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 5903633718300100444168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 8781587035567761784900) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9329000472)) (node (node (lf 864779649745649808) (lf 9150485886046581620800) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 100344827939109294114947140) (lf 6493929530858903093260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1121531563521802424) (lf 704536)))) (node (node (node (node (lf 286731) (lf 1026926274868150296) (lf 286731) (lf 286731)) (node (lf 3020202019) (lf 1035937872303718472) (lf 3020202019) (lf 3020202019)) (node (lf 16040714439) (lf 972878683977744396) (lf 16040714439) (lf 16040714439)) (lf 17114775790)) (node (node (lf 109960827576452) (lf 9150539909450900865052) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 125351037190230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564360392) (lf 882806692101259286) (lf 14564360392) (lf 14564360392)) (lf 3244337)) (node (node (lf 1812111379) (lf 15435874394) (lf 1812111379) (lf 1812111379)) (node (lf 869299194305052832) (lf 1103473179177041956) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214782563847118798918) (lf 101166210678822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391851)) (node (node (lf 10478164982626875768844) (lf 105558217064502) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57730333745223) (lf 738665112659066888) (lf 57730333745223) (lf 57730333745223)) (lf 1007715) (lf 15436177510))) (node (node (node (lf 1335435) (lf 1117009263874179096) (lf 1335435) (lf 1335435)) (node (lf 11208507526) (lf 1144024264971337800) (lf 11208507526) (lf 11208507526)) (node (lf 116562394103954) (lf 8781343814799604269076) (lf 116562394103954) (lf 116562394103954)) (lf 3211529)) (node (node (lf 81000834017453136196747268) (lf 11543593004) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 20669825044) (lf 1144039658134208602) (lf 20669825044) (lf 20669825044)) (node (lf 6241820749) (lf 7453205266386399789082) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 5704491029) (lf 954857684640120876) (lf 5704491029) (lf 5704491029)) (node (lf 42336097181763) (lf 134703463465030) (lf 42336097181763) (lf 42336097181763)) (node (lf 13282196222757368004680) (lf 882809992917844030) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375481)) (node (node (lf 8117414157133615939724) (lf 7114162230) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119311039013063) (lf 7969876220142187741192) (lf 119311039013063) (lf 119311039013063)) (lf 1728691) (lf 1117002666804314123))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 7114244172) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307415701) (lf 828753600833699860) (lf 119311307415701) (lf 119311307415701)) (lf 3178773)) (node (node (lf 1187975) (lf 136352327729216) (lf 1187975) (lf 1187975)) (node (lf 103366039781530) (lf 134699302060040) (lf 103366039781530) (lf 103366039781530)) (node (lf 729169) (lf 936849888300892192) (lf 729169) (lf 729169)) (lf 3457357)) (node (node (lf 84023517546408279848181766) (lf 94564040409132) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 117111478853765) (lf 6051162634893771505672) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315497005) (lf 118759604682840) (lf 7315497005) (lf 7315497005)) (lf 3383707)) (node (node (lf 12819112095) (lf 136347495645238) (lf 12819112095) (lf 12819112095)) (node (lf 99740291179273090748661770) (lf 6493920523659648335884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114800375) (lf 85765531074584))) (node (node (node (lf 1237127) (lf 85767007682588) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1026937269984608340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120901719) (lf 828747003898052630) (lf 8120901719) (lf 8120901719)) (lf 3440925)) (node (node (lf 5435957257) (lf 16643981388) (lf 5435957257) (lf 5435957257)) (node (lf 17114325151) (lf 1103469879568367636) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 101166076461092) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 10330573015638421454868) (lf 1116987273641639980) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127007083520195) (lf 7969669054559328321544) (lf 127007083520195) (lf 127007083520195)) (node (lf 17114718415) (lf 972886378143219782) (lf 17114718415) (lf 17114718415)) (lf 954848892238331932)) (node (node (lf 105563922088080) (lf 954868679890862144) (lf 105563922088080) (lf 105563922088080)) (node (lf 1695823) (lf 7305604284502109274124) (lf 1695823) (lf 1695823)) (lf 1007707) (lf 868376)))) (node (node (node (node (lf 548899) (lf 109956934729752) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 954873078205808712) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396576851988690042896) (lf 909804097522712588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162371)) (node (node (lf 614411) (lf 8486529180390187106332) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 139646433181782) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354006204616) (lf 7969849206241004863510) (lf 136354006204616) (lf 136354006204616)) (lf 3424565)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 1103489671851704356) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 891803992664358950) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 86322065875085) (lf 954873077803057206) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 6494019600652427411464) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 17046790270))) (node (node (node (lf 1597603) (lf 136347495612440) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1035937872572366920) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 7231844334202947633172) (lf 48933972254741) (lf 48933972254741)) (lf 3326217)) (node (node (lf 774698310208405636) (lf 622646) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1573049) (lf 136347495776346) (lf 1573049) (lf 1573049)) (node (lf 14832795804) (lf 936849887898239002) (lf 14832795804) (lf 14832795804)) (lf 3227973)) (node (node (lf 117108525670533) (lf 1116987273641377836) (lf 117108525670533) (lf 117108525670533)) (node (lf 42336097181701) (lf 16443179112) (lf 42336097181701) (lf 42336097181701)) (node (lf 59930564976683) (lf 936856486981271620) (lf 59930564976683) (lf 59930564976683)) (lf 3506553)) (node (node (lf 2214846491) (lf 116554273030198) (lf 2214846491) (lf 2214846491)) (node (lf 114912455598217) (lf 891787499989942280) (lf 114912455598217) (lf 114912455598217)) (lf 2007253) (lf 136348770959436))) (node (node (node (lf 10000375941) (lf 10469687324) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 7114276940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002017000365523092) (lf 7969786154746709934100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391)) (node (node (lf 1695883) (lf 13422510152) (lf 1695883) (lf 1695883)) (node (lf 1548445) (lf 1103469879031496716) (lf 1548445) (lf 1548445)) (node (lf 1585317652275527712) (lf 7674728328156437577760) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3244369)) (node (node (lf 10134634630) (lf 1116987273641558060) (lf 10134634630) (lf 10134634630)) (node (lf 954873085387358340) (lf 5534689829625983565832) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676909) (lf 891817186803892286) (lf 15906676909) (lf 15906676909)) (lf 1105944)) (node (node (lf 1318945) (lf 1144039658134208566) (lf 1318945) (lf 1318945)) (node (lf 13624688778) (lf 7305577262904345001996) (lf 13624688778) (lf 13624688778)) (lf 2039929) (lf 85769020735512))) (node (node (node (lf 40133852209157) (lf 864776896133988380) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719399) (lf 1026937269984641108) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 7674566193072293806102) (lf 66526426882073) (lf 66526426882073)) (lf 3211559)) (node (node (lf 9731940489) (lf 125358553464916) (lf 9731940489) (lf 9731940489)) (node (lf 175926223028272) (lf 134702523662358) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568226422339960868) (lf 8781532974780047196196) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 1116987273641672748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486430125394151096454) (lf 7674539163777948139528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960177) (lf 11543863340)) (node (node (lf 2885984291) (lf 105559156768832) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 7231844329804901122060) (lf 7449747535) (lf 7449747535)) (lf 208915397443676) (lf 94563100622872)))) (node (node (node (node (lf 1204357) (lf 116553870311448) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 109957203279944) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 7674521155976508391444) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 1663115) (lf 9372062967922403770396) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 126450951569494) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810525) (lf 7969885235038023893014) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 12013723795) (lf 15435907174) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 134701181108260) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 972878685991010346) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935)) (node (node (lf 121506840682645) (lf 1035937872303685686) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 882806691161735176) (lf 57729259970569) (lf 57729259970569)) (lf 2007267) (lf 1116987274916986924))) (node (node (node (lf 1409359877) (lf 7114276888) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 116554004594764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544182333624451366932) (lf 7969714097152671875092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3260685)) (node (node (lf 385041) (lf 15301640246) (lf 385041) (lf 385041)) (node (lf 16644571321) (lf 1117018059967381604) (lf 16644571321) (lf 16644571321)) (node (lf 745503) (lf 7674737332057157451802) (lf 745503) (lf 745503)) (lf 3260743)) (node (node (lf 116558232961156) (lf 864785692495446060) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926090784102505085681668) (lf 1103500669115629636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288167125515646877738) (lf 972886383511928902) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375485)) (node (node (lf 2080595991) (lf 1144030862041055286) (lf 2080595991) (lf 2080595991)) (node (lf 936859236700815496) (lf 936823496263729160) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147479) (lf 136347495645191))) (node (node (node (lf 13221666949) (lf 10469851164) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1117018059967332428) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 972878684514615316) (lf 48934106488855) (lf 48934106488855)) (lf 3293463)) (node (node (lf 927828394321723526) (lf 136352864600136) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1564735) (lf 101164466003980) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 936836690403262496) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 48929945346069) (lf 8412670155297269645356) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026937276696404100) (lf 7305577260705321746440) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438324271) (lf 7674755369545411149892) (lf 69826438324271) (lf 69826438324271)) (lf 9328754712)) (node (node (lf 4362346521) (lf 139646433312822) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 666609717644263436) (lf 42336231399437) (lf 42336231399437)) (lf 206716307046488) (lf 12885426200))) (node (node (node (lf 9740205138888510980100) (lf 9150449837458353291292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1144030862041104468) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 6493992586751244533782) (lf 66526426865737) (lf 66526426865737)) (lf 3326247)) (node (node (lf 10805715081) (lf 139652204838996) (lf 10805715081) (lf 10805715081)) (node (lf 106115691389105) (lf 1103475377931894816) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 828759099599880230) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381)) (node (node (lf 10537361555) (lf 9371972904725949218860) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 7305631303900850290696) (lf 1646665) (lf 1646665)) (lf 15973843120) (lf 1106006)) (node (node (lf 12013838499) (lf 105560230543424) (lf 12013838499) (lf 12013838499)) (node (lf 647239) (lf 738667311682322444) (lf 647239) (lf 647239)) (lf 1941725) (lf 5100716056))))) (node (node (node (node (node (lf 286725) (lf 7113981976) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 109956934762568) (lf 12013887651) (lf 12013887651)) (node (lf 16040730831) (lf 855785093665898508) (lf 16040730831) (lf 16040730831)) (lf 8523735103)) (node (node (lf 900799099506311300) (lf 85769021128732) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 1117009263874359380) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 6494019608349008805910) (lf 66526426767385) (lf 66526426767385)) (lf 3457325)) (node (node (lf 14027202705) (lf 16643981398) (lf 14027202705) (lf 14027202705)) (node (lf 106115288670369) (lf 1103492970118201376) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 909828290939273254) (lf 61029942616103) (lf 61029942616103)) (lf 3309929)) (node (node (lf 18143888236557) (lf 1144008871808679980) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852103) (lf 6493992579054663139336) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 1138778))) (node (node (node (lf 1335431) (lf 116554004594712) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1026930672914874440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 7231817312605183361044) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 11543461932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939748) (lf 1035953265466703962) (lf 20669939748) (lf 20669939748)) (node (lf 761941) (lf 6272613645666841002010) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 5704425491) (lf 139654620758136) (lf 5704425491) (lf 5704425491)) (node (lf 14161633475) (lf 1103512761730449446) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969849220534656024624) (lf 57731273498697) (lf 57731273498697)) (lf 3424627)) (node (node (lf 6936696433977169445004) (lf 6040420406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912455614661) (lf 7305793433487435923464) (lf 114912455614661) (lf 114912455614661)) (lf 2023603) (lf 9328754742))) (node (node (node (lf 4630618117) (lf 136347495776280) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1117009263874179148) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 828752501322055700) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (node (lf 104466222563498) (lf 134702523547656) (lf 104466222563498) (lf 104466222563498)) (node (lf 1040415) (lf 828759099197227040) (lf 1040415) (lf 1040415)) (lf 3293515)) (node (node (lf 47832447000599) (lf 9150485875051465343020) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907571876035) (lf 5460866824533992112136) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742765) (lf 111063023288394) (lf 7315742765) (lf 7315742765)) (lf 3506557)) (node (node (lf 516127) (lf 139646433148982) (lf 516127) (lf 516127)) (node (lf 58829174317131) (lf 6051198665889813790732) (lf 58829174317131) (lf 58829174317131)) (lf 7986798679) (lf 136348770959466))) (node (node (node (lf 319495) (lf 9371720694350722990108) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 139646433312844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603593) (lf 7969885233938512265236) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 5435957261) (lf 15301640268) (lf 5435957261) (lf 5435957261)) (node (lf 12953575583) (lf 1103496267310956556) (lf 12953575583) (lf 12953575583)) (node (lf 1035953273856082082) (lf 909828290805055524) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835)) (node (node (lf 48930482233365) (lf 94564040491052) (lf 48930482233365) (lf 48930482233365)) (node (lf 98531217821732469624815622) (lf 828744803935240200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361574202983892762670) (lf 972885278631592004) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 136348770959384)) (node (node (lf 88521290514576) (lf 105559156686912) (lf 88521290514576) (lf 88521290514576)) (node (lf 100344827939109294114947084) (lf 7969669056758351577100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136905573990584) (lf 737304)))) (node (node (node (node (lf 548875) (lf 1116998268757737496) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 109958276939848) (lf 6778363941) (lf 6778363941)) (node (lf 1712209) (lf 101164465848332) (lf 1712209) (lf 1712209)) (lf 140204243271870)) (node (node (lf 106507) (lf 85767947468828) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 126450683035734) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16644776148) (lf 936849887629803542) (lf 16644776148) (lf 16644776148)) (lf 3309873)) (node (node (lf 5570207763) (lf 868442) (lf 5570207763) (lf 5570207763)) (node (lf 869298094524989600) (lf 1103475378200330276) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526599) (lf 1071957877524906022) (lf 131407143526599) (lf 131407143526599)) (lf 3441003)) (node (node (lf 88521223397525) (lf 105559156588598) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964745) (lf 8781388844198808289288) (lf 48933166964745) (lf 48933166964745)) (lf 1007699) (lf 1138794))) (node (node (node (lf 1597579) (lf 6040502296) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 8486529204579442917448) (lf 126455045701766) (lf 126455045701766)) (node (lf 1744981) (lf 6051252713483388846100) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 95118293082253) (lf 136350985551916) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 126450951569498) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 828752501724708890) (lf 6241820701) (lf 6241820701)) (lf 3547567)) (node (node (lf 5704425477) (lf 94563771793452) (lf 5704425477) (lf 5704425477)) (node (lf 46734412128323) (lf 134703731900490) (lf 46734412128323) (lf 46734412128323)) (node (lf 1621353597059760200) (lf 891817192172601406) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 136347495530550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614601) (lf 882780300735184904) (lf 114912455614601) (lf 114912455614601)) (lf 1108019663920054450) (lf 9328836684))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 139646433149004) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 6494019607249497178132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157)) (node (node (lf 1302673) (lf 13422395464) (lf 1302673) (lf 1302673)) (node (lf 104465551409306) (lf 1103463281961631756) (lf 104465551409306) (lf 104465551409306)) (node (lf 729121) (lf 972878685319921696) (lf 729121) (lf 729121)) (lf 3490125)) (node (node (lf 84023517546408279781031942) (lf 1026915279751970860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907571875973) (lf 6272523563778688778248) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429720636300764741676) (lf 1071975470918910040) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3408255)) (node (node (lf 10671579287) (lf 139646433181750) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 828743704692031500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130791) (lf 954848888546885656))) (node (node (node (lf 1368199) (lf 954848888547098652) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 116555346788436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973401625) (lf 7969687076654419230742) (lf 5973401625) (lf 5973401625)) (lf 3244321)) (node (node (lf 3288604689) (lf 17046683724) (lf 3288604689) (lf 3288604689)) (node (lf 139650863194270) (lf 134702523645972) (lf 139650863194270) (lf 139650863194270)) (node (lf 13134568226422340206660) (lf 7305793448880598712356) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342687)) (node (node (lf 10330573015638421454856) (lf 1144008871808516140) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 127007486189767) (lf 675614717875765256) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203773452495) (lf 936859780147445834) (lf 140203773452495) (lf 140203773452495)) (lf 85771235803164)) (node (node (lf 105563922071696) (lf 954868680159297600) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436465227) (lf 7453178237092054122508) (lf 5436465227) (lf 5436465227)) (lf 1007725) (lf 16643981336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109957203165208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 954873079279550536) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448521) (lf 5682272796012252938260) (lf 14027448521) (lf 14027448521)) (lf 3187075)) (node (node (lf 1155211) (lf 1026906484061798428) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 125351439925334) (lf 12953460909) (lf 12953460909)) (node (lf 6241869907) (lf 7674728322658879438870) (lf 6241869907) (lf 6241869907)) (lf 3473717)) (node (node (lf 12013707411) (lf 15301689444) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 1103490771363348516) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7305703380186586021930) (lf 131407143297191) (lf 131407143297191)) (lf 3211631)) (node (node (lf 121506572230805) (lf 109956934729782) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120437257) (lf 7969759126551875895304) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 94567328743468))) (node (node (node (lf 7158066364012550996100) (lf 139646433148952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503907) (lf 1117002666804592712) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132995510293) (lf 7305631310497920057364) (lf 51132995510293) (lf 51132995510293)) (lf 3178765)) (node (node (lf 774704907479523466) (lf 14227767350) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16644571321) (lf 139646433312858) (lf 16644571321) (lf 16644571321)) (node (lf 745559) (lf 972878684917268506) (lf 745559) (lf 745559)) (lf 3162439)) (node (node (lf 85771907383428) (lf 1144008871808253996) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042054213) (lf 134706147819630) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 972885284000301124) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 2214846487) (lf 1035944469373550646) (lf 2214846487) (lf 2214846487)) (node (lf 119310502109321) (lf 7674755336560062316552) (lf 119310502109321) (lf 119310502109321)) (lf 2023543) (lf 1035944471588290644))) (node (node (node (lf 11074117765) (lf 10469720092) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 136347495645260) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 882806691967041556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211543)) (node (node (lf 1302663) (lf 125357748158536) (lf 1302663) (lf 1302663)) (node (lf 12953559213) (lf 1103472078054785036) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 882793494874718240) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 10604437638) (lf 1144008871808434220) (lf 10604437638) (lf 10604437638)) (node (lf 1026930679425286276) (lf 5682263782215928414216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999)) (lf 1138712)) (node (node (lf 35736342732825) (lf 1117019159478976566) (lf 35736342732825) (lf 35736342732825)) (node (lf 113263322349706) (lf 7453151215494289850380) (lf 113263322349706) (lf 113263322349706)) (lf 1693419988264484952) (lf 1116978477548142616))) (node (node (node (lf 40133852274697) (lf 864776896402423836) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259887) (lf 1035944469373599828) (lf 4228259887) (lf 4228259887)) (node (lf 5973385289) (lf 7969714098252183502870) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (node (lf 175926223028256) (lf 134702523695130) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 7674737337554715590692) (lf 125909316706469) (lf 125909316706469)) (lf 3375461)) (node (node (lf 10404368998033136959498) (lf 1144008871808548908) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1035937878814244998) (lf 693629116385280008) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040730801) (lf 1105974)) (node (node (lf 2886000675) (lf 1026926274868330560) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 7305631306099873546252) (lf 5302214727) (lf 5302214727)) (lf 2007277) (lf 94563771711512)))) (node (node (node (node (lf 1335429) (lf 5771984920) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1026930672914841672) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839167571) (lf 7969669061156398088212) (lf 5839167571) (lf 5839167571)) (lf 3260675)) (node (node (lf 1155085) (lf 11543167020) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1117019159478976598) (lf 1466419) (lf 1466419)) (node (lf 761947) (lf 891795196571336726) (lf 761947) (lf 761947)) (lf 3424567)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 1103512761596231716) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 7674737340853250474026) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342703)) (node (node (lf 103914654638221) (lf 109958276907062) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333810761) (lf 891813890416492552) (lf 57730333810761) (lf 57730333810761)) (lf 2007251) (lf 109955995058183))) (node (node (node (lf 2483101701) (lf 136347495645208) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 116554273030220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544200348022960848916) (lf 720657311219318804) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326221)) (node (node (lf 647185) (lf 15435874358) (lf 647185) (lf 647185)) (node (lf 16644571321) (lf 1144039658134257764) (lf 16644571321) (lf 16644571321)) (node (lf 712783) (lf 936833391868379162) (lf 712783) (lf 712783)) (lf 3293511)) (node (node (lf 954848892909928580) (lf 864785693569187884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681079912863791333380) (lf 134703328591940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176132714901618730) (lf 108864000032838) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391869)) (node (node (lf 4228112411) (lf 6040502326) (lf 4228112411) (lf 4228112411)) (node (lf 972888033719779464) (lf 972852293282758664) (lf 972888033719779464) (lf 972888033719779464)) (lf 8121147447) (lf 136347495645195))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 1144039658134208588) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151127) (lf 101165002719252) (lf 5839151127) (lf 5839151127)) (lf 3326231)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 1103486371706159116) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 828753601907441700) (lf 15504023779) (lf 15504023779)) (lf 3473749)) (node (node (lf 18143619768329) (lf 8486457131592242069548) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630279) (lf 7674512142180183867400) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 909834883848290372) (lf 69826438291535) (lf 69826438291535)) (lf 116557561364504)) (node (node (lf 87045020344130017658339344) (lf 900825483691229248) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 51132458688525) (lf 8781316788803793485836) (lf 51132458688525) (lf 51132458688525)) (lf 136905775325369) (lf 13422362648))) (node (node (node (lf 9740205143286557491204) (lf 900805692481929244) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 1026937270387376212) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 828752501456273430) (lf 66526426865689) (lf 66526426865689)) (lf 3162411)) (node (node (lf 11879456905) (lf 737366) (lf 11879456905) (lf 11879456905)) (node (lf 106115691389089) (lf 134702523744288) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 7969786164642314584102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533)) (node (node (lf 10671579283) (lf 1035922479409578028) (lf 10671579283) (lf 10671579283)) (node (lf 44535120453701) (lf 7674566185375712411656) (lf 44535120453701) (lf 44535120453701)) (lf 130857723101360) (lf 704523)) (node (node (lf 15235063971) (lf 1116998268757950528) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 828753600296828940) (lf 7449731143) (lf 7449731143)) (lf 1941693) (lf 116553870131224))))) (node (node (node (node (node (lf 548869) (lf 954868679756480536) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 109957203198024) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 882806691430170636) (lf 13893198023) (lf 13893198023)) (lf 14093884496544902529086)) (node (node (lf 109960357789828) (lf 1116978477548535836) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622125) (lf 1144030862041235540) (lf 35737416622125) (lf 35737416622125)) (node (lf 136903762026697) (lf 7969759134248457289750) (lf 136903762026697) (lf 136903762026697)) (lf 3178801)) (node (node (lf 1204243) (lf 17046683734) (lf 1204243) (lf 1204243)) (node (lf 869299194305118384) (lf 1103500666699710496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273252903) (lf 936849888703545382) (lf 57731273252903) (lf 57731273252903)) (lf 3342697)) (node (node (lf 15944730714125) (lf 9372062976718496792620) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874311) (lf 828752500516749320) (lf 57729796874311) (lf 57729796874311)) (lf 974931) (lf 15436144742))) (node (node (node (lf 1597575) (lf 116554273030168) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 109958277054536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295916739) (lf 7305604288900155785236) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 81000833945388945089052676) (lf 125355869110316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 20669939732) (lf 125351439925338) (lf 20669939732) (lf 20669939732)) (node (lf 761933) (lf 7231844337501482516506) (lf 761933) (lf 761933)) (lf 3408193)) (node (node (lf 1946361877) (lf 900814488306368556) (lf 1946361877) (lf 1946361877)) (node (lf 15235375299) (lf 134702926594110) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 7674737344151785357360) (lf 66527500755017) (lf 66527500755017)) (lf 3506547)) (node (node (lf 8117288054694580748428) (lf 125351037075510) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502125765) (lf 7453367386077380771848) (lf 119310502125765) (lf 119310502125765)) (lf 1859795) (lf 136348770959414))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1144030862041055308) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 7453223277486374420500) (lf 121510599237829) (lf 121510599237829)) (lf 3293455)) (node (node (lf 81605370723245044590002182) (lf 12885606464) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104466222563482) (lf 1103489669972656136) (lf 104466222563482) (lf 104466222563482)) (node (lf 8523571287) (lf 882806692772347936) (lf 8523571287) (lf 8523571287)) (lf 3342667)) (node (node (lf 84022336846697872777953286) (lf 9371846803936382615596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 5682227753418909384712) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693645) (lf 972891881070067792) (lf 7315693645) (lf 7315693645)) (lf 3539325)) (node (node (lf 10805829787) (lf 125351037190198) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 6124985642184786214924) (lf 58829979623499) (lf 58829979623499)) (lf 7986798647) (lf 1144050654123114616))) (node (node (node (lf 581639) (lf 864776894657511452) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1144050653250650188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882133) (lf 891794097059708948) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 2214731785) (lf 15435874380) (lf 2214731785) (lf 2214731785)) (node (lf 17114341567) (lf 134699570495500) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 936849888569327652) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 48929945329673) (lf 1026915279752052780) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768226848774) (lf 7305586267904576503816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718439) (lf 7969930297422576746566) (lf 17114718439) (lf 17114718439)) (lf 10470121500)) (node (node (lf 105563922088092) (lf 1026926274868248640) (lf 105563922088092) (lf 105563922088092)) (node (lf 100344827939107644646129676) (lf 6272586616372495335436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1040507) (lf 15301640216)))) (node (node (node (node (lf 286739) (lf 109956263641112) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1117002666804346952) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465225) (lf 7674737324360576057356) (lf 5436465225) (lf 5436465225)) (lf 17114775742)) (node (node (lf 221195) (lf 1116978477548617756) (lf 221195) (lf 221195)) (node (lf 1369129474381430800) (lf 7114276950) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 136354006204616) (lf 972878684648833046) (lf 136354006204616) (lf 136354006204616)) (lf 3375413)) (node (node (lf 1812127763) (lf 16643981402) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 134702523777060) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 7969849215037097885734) (lf 131407143526567) (lf 131407143526567)) (lf 3457387)) (node (node (lf 88521223397517) (lf 105560230330422) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259986953) (lf 828753600028393480) (lf 57729259986953) (lf 57729259986953)) (lf 1007667) (lf 16643981319))) (node (node (node (lf 1335443) (lf 125351037157400) (lf 1335443) (lf 1335443)) (node (lf 15436406918) (lf 1026930673317609544) (lf 15436406918) (lf 15436406918)) (node (lf 51133264076869) (lf 6272613642368306118676) (lf 51133264076869) (lf 51133264076869)) (lf 3260681)) (node (node (lf 6346382602072256233604) (lf 139649520484396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1117019159478976602) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241755165) (lf 828753601236353050) (lf 6241755165) (lf 6241755165)) (lf 3178821)) (node (node (lf 83418980732527781374738436) (lf 94564040228908) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 134704134553680) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 936853188446388286) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424633)) (node (node (lf 8117414157133615890572) (lf 139646433067062) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119310502125705) (lf 7674737322161552801800) (lf 119310502125705) (lf 119310502125705)) (lf 2040053) (lf 9328869452))) (node (node (node (lf 11074084997) (lf 10469605404) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 125351037190220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 7674611227969055965204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925)) (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (node (lf 1581245) (lf 666609718919331852) (lf 1581245) (lf 1581245)) (node (lf 663585) (lf 101165808025632) (lf 663585) (lf 663585)) (lf 3178833)) (node (node (lf 86871553228934) (lf 1035922479140929580) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941733) (lf 130854232637544) (lf 1941733) (lf 1941733)) (lf 85763786211335)) (node (node (lf 12819095707) (lf 1035953265466703926) (lf 12819095707) (lf 12819095707)) (node (lf 113263322349706) (lf 7010429357724455305228) (lf 113263322349706) (lf 113263322349706)) (lf 17114783975) (lf 85767678558232))) (node (node (node (lf 1630343) (lf 1035913683047727132) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1117009263874195540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 828750302432985110) (lf 66526426882121) (lf 66526426882121)) (lf 3277089)) (node (node (lf 5436088337) (lf 14227783764) (lf 5436088337) (lf 5436088337)) (node (lf 1581121) (lf 1103489670777962516) (lf 1581121) (lf 1581121)) (node (lf 13134568226422340206628) (lf 7674728330355460833316) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3440993)) (node (node (lf 1269787) (lf 1035922479141044268) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 5903651732698609958920) (lf 127007486173379) (lf 127007486173379)) (node (lf 139654017630414) (lf 972891875701358672) (lf 139654017630414) (lf 139654017630414)) (lf 1026906486276390940)) (node (node (lf 1335331) (lf 9150539929242110165056) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 6272613637970259607564) (lf 5436465223) (lf 5436465223)) (lf 1007709) (lf 17046683672)))) (node (node (node (node (lf 1106053) (lf 1026930672914726936) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 9150539933640156676168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399313) (lf 5903633724897170210836) (lf 14027399313) (lf 14027399313)) (lf 3195139)) (node (node (lf 1269899) (lf 1035913683316555804) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 1117018059967332438) (lf 11879686289) (lf 11879686289)) (node (lf 6107521051) (lf 7969876227838769135638) (lf 6107521051) (lf 6107521051)) (lf 3506485)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 1103492970386636836) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 7969786166841337839658) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244399)) (node (node (lf 88521223348365) (lf 109957203165238) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 7969786148149640167432) (lf 57730333745221) (lf 57730333745221)) (lf 13651140118577370775602) (lf 1026915282369413164))) (node (node (node (lf 1089541) (lf 125351037190168) (lf 1089541) (lf 1089541)) (node (lf 58826892337187) (lf 1144024264971468872) (lf 58826892337187) (lf 58826892337187)) (node (lf 12544200349672429731908) (lf 7453205263087864905748) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3195149)) (node (node (lf 774704907278172292) (lf 704566) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16644571321) (lf 1144050653250650202) (lf 16644571321) (lf 16644571321)) (node (lf 745551) (lf 7674728324857902694426) (lf 745551) (lf 745551)) (lf 3211591)) (node (node (lf 954848892909928580) (lf 7379562415175108132908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 1103490773510832196) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261609034) (lf 107764488405060) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3187075)) (node (node (lf 4228128799) (lf 116555346772022) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013001) (lf 909801898499457032) (lf 119311039013001) (lf 119311039013001)) (lf 8523817079) (lf 1117009263874179079))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 139646433181772) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973401671) (lf 891813891221798932) (lf 5973401671) (lf 5973401671)) (lf 3227927)) (node (node (lf 1695879) (lf 126457259802696) (lf 1695879) (lf 1695879)) (node (lf 12953559197) (lf 1103475376589717516) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 7674737335355692335136) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 18143619768341) (lf 954857684774584364) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670170696942895236) (lf 5903624711100845686792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 7969885260326791331908) (lf 69826438324327) (lf 69826438324327)) (lf 109960223064088)) (node (node (lf 2214830105) (lf 1144040757645852726) (lf 2214830105) (lf 2214830105)) (node (lf 44535388921925) (lf 7674512144379207122956) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192) (lf 11543085080))) (node (node (node (lf 9739988966106397196292) (lf 8412580074508629049372) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 116555346821204) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 720658410730946582) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 11879456909) (lf 14227947604) (lf 11879456909) (lf 11879456909)) (node (lf 175926222913568) (lf 1103472079396962336) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260036) (lf 891802893152731172) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391845)) (node (node (lf 87421711769747) (lf 1026915280154820652) (lf 87421711769747) (lf 87421711769747)) (node (lf 1035941177416278150) (lf 828750301493461000) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15906513073) (lf 442379)) (node (node (lf 11208532131) (lf 1026926274868363328) (lf 11208532131) (lf 11208532131)) (node (lf 647243) (lf 7453205258689818394636) (lf 647243) (lf 647243)) (lf 2007261) (lf 94564040146968)))) (node (node (node (node (lf 1597573) (lf 6040420376) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 109958277021768) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 675621314945531924) (lf 6107603027) (lf 6107603027)) (lf 3293443)) (node (node (lf 42333143965709) (lf 11543347244) (lf 42333143965709) (lf 42333143965709)) (node (lf 450611) (lf 136347495776342) (lf 450611) (lf 450611)) (node (lf 6241869909) (lf 7969903249436533407766) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 134702523793446) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 936849889374634032) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023)) (node (node (lf 121506840682637) (lf 1117002666804314166) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852041) (lf 936849886690279432) (lf 48933703852041) (lf 48933703852041)) (lf 2007219) (lf 109955995058187))) (node (node (node (lf 4630585349) (lf 139646433181720) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 1026937269984591948) (lf 11611234467) (lf 11611234467)) (node (lf 12544200349672429617172) (lf 8781370836397368541204) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3162383)) (node (node (lf 385035) (lf 868406) (lf 385035) (lf 385035)) (node (lf 12819341483) (lf 9372063007504822370404) (lf 12819341483) (lf 12819341483)) (node (lf 1040471) (lf 828752502127362080) (lf 1040471) (lf 1040471)) (lf 3342663)) (node (node (lf 116558702747780) (lf 900814488574951468) (lf 116558702747780) (lf 116558702747780)) (node (lf 97926681115941660810297348) (lf 1103496271203270726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1071965575314260038) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 253979) (lf 125351037157430) (lf 253979) (lf 253979)) (node (lf 972891882211819656) (lf 5534689831825006821388) (lf 972891882211819656) (lf 972891882211819656)) (lf 8523800679) (lf 136348770959450))) (node (node (node (lf 7231862348606289805445) (lf 139648446742556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1117019159478976588) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839052823) (lf 7453367392674450538516) (lf 5839052823) (lf 5839052823)) (lf 3408153)) (node (node (lf 1140957193) (lf 14227767372) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956079) (lf 1103489670241091596) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 7231889378995314442276) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 48930482233367) (lf 954857686116761644) (lf 48930482233367) (lf 48930482233367)) (node (lf 56630687899719) (lf 7969660047360073564168) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 7969930296323065118788) (lf 69826438291503) (lf 69826438291503)) (lf 9060401176)) (node (node (lf 106113677910173) (lf 7822320312737077985344) (lf 106113677910173) (lf 106113677910173)) (node (lf 59928551710733) (lf 6051207673089068548108) (lf 59928551710733) (lf 59928551710733)) (lf 136905708437720) (lf 622616))) (node (node (node (lf 9740205143287027277830) (lf 954848888547278876) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 9150611997831264501844) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 7969732112650693017622) (lf 8120901705) (lf 8120901705)) (lf 3195179)) (node (node (lf 14026940553) (lf 15301640278) (lf 14026940553) (lf 14026940553)) (node (lf 106115691323553) (lf 101165808181280) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 855785095410728998) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539301)) (node (node (lf 711654513434574986) (lf 9150620983040286703660) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933166964805) (lf 7969714090555602108424) (lf 48933166964805) (lf 48933166964805)) (lf 15973613744) (lf 1138774)) (node (node (lf 11476983971) (lf 1026926275271098432) (lf 11476983971) (lf 11476983971)) (node (lf 909391) (lf 765688909446594572) (lf 909391) (lf 909391)) (lf 1810621) (lf 5771804696))))))
set_option maxRecDepth 524288 in
private def p24995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b1e25f89648d8f1a9436346638e6e198a33cc08d01c6093402180a48c3f005430f86789d8b00c41ac4e6f80da39ba761c1c901b53b0601983589d7f07dc10b4ebd80d2013c042464581ea07aa063c645018d385e02580691c2d3aee0278d989d73013c6dd4eb7820a100c06d46718ce202a26fdc151003637ea045c0510115194638c86509d6b00bc1154eb385e20772758c605123d37ae35a86288c7f031c6f5863e9d5f199435b4ead860a07aa714ce29018d3aae13c8e069d53041475346c38e721b0a753c09901b53a7e0808e9e9d4b0184063863f0e6e18a403d800504393a8e14b80da9d4304040f24e9f860a078a715c0c71c5605221eac09b07a93a7603680da9d3706f40478e9a801f0ab40074e9b821e0ab47234e998b92360274bc4011c853a5601c80a88d0318b4340461b81d20fd430d4e9387da018418a838906c53a4607483fb0a0e186a321c643018d0f4604d840907a1190e321862d00f5192632480c69d1f01840ae81489d1b18b4369461b871e018430d4e8b8c7e031a10ec21d04491c8e39f87230b2d3a2625a89c49d0f016409a4e85897e2442741c061007a01da740c295061539fe316868a9cfb036406684189cf705740738273001d39e625f883e9cef018401f839b00f138c6178828e9c2b18142b1400f80c238c437586790446003c0028e149c630184318865b1c6138a671482268d071bac341415380d6054a73ac06b022239ba359c7290d6539ce0fc826a9ce301ac737c1c902a11afe35286be8ce319c40634e6d83f2084a320c641018d386e0638e1b02e139ae18282bc9cd3174c15c4e6780c2037c05280791ccb18b431c4e63821e051a11cc09104713986034804d1bf5397e36a86a50c790dc60378403062e0dc272ec0f704be0a6a71ac09501ee097c71a461f8dd6187a72dc5d71cb317cc396873f0e79395e06680d501013956035811102a537de20f847d093e37da311c6230dbd394e2db85d68dcb1cfc3724e518cae1a02397c7310e5d191e32380c69c9f248c26389028db31cfc36c464d8c9a1ce43154e4d880a036a310c0f30c41053e03581d1029d386611d80c71c3219fa33ec7370cf9392e39486749c9307440aa462d8e5218b20aac06b02a938f60328e3c9c8f018c0638e2b0299391608181ea9c87026c1e84e3f854a37be6f785d68167025405946379c7e18da720c67f1c7f1a241464e3d807601da71dc7390c6d3816702828c9b03165c2f98d810e4138d602a80ae9c5338a433a4e2580ca38d2338c63f0e6e18d2310c095009602ba30ac6710cf2185431086290d7a389235cc643018d186e063863f0c86185430d86290d723896712807a9c731ca435c4e378cf21bac35e4e3583ea0892719c31508be0da2718c0770006051a717c0a5051618dc344c7390d11020602680809c5b026c20080da9c4f389c06346578e52195a715c6571c531ca43214e278c8a36a40a3468d8c421a32712c00706c5194e39b86529c47018c01e80e702ba380e03b80c71c0618a2115c06d0455388604a80b09c2338443384e1f8376051a70ec7370ce1199639c86648d6b1cdc35a4e1b8cca386639c86409c2f03cc04046778222053a32cc6590e3219da70ac14700ee384e3298e118e6e18a2707c7390c99383631086789c171d34385c73f0e15087633c80c70c42191a10ac215003a0872704c3b5010d381e0fa82229c0b031c3438e038e6e18fa700c06d03ee08aa043c069010d37fe037831706e937f600f8d8b8066084a3a4c0511b15189e2df86070e92189c39dc73b0be537ee07d80808d3f159c30646258c4a1a7a6fcc201040616b22efc5af090e177a6fbc4391beb1b7c2ec86238c461cca6f9c5b90a4e17526f8c2a71bdf1cb4348c73f0d2137b639685d89bd7185436784129bd307f401a4de783b60bd26f2c7490e961a3a6d1c2a70d2717cc6d186929bc7051415847258e4a165a36dc7310db537862e5860c8cc3188c3304ddf8dae1b8e3a586e29bbb040414d4ddb8b5e177a6ecc2c705920a84120466b8cd6375e39886929bab0a6406d4dd3805e00c42724dd1840e09026e7c5b109ee17ec2264dcd8b860b741574dcb88ca372620e84369b8f006c01883529b8b016c1ad4dc383f607e41654dc1859636fe04c81f9048136f617382c69b7701a407e80809b7317fc0f381e503960c1a6dbc09b080e0c7c1ea4db59b6a2ee41c38bb09b6b36bc5dd838b175d36ce16882ca9b63033c06c81e49b5f0e741c28bb29b5b01bc1b8408380d203ec0414dab8d7636a638c86589b4f034c06b803489e713cc6d2c5f30df2368e398874083fb07ec0fe85ac9b4301bc20383709b3f01bc2ef85cd06f136760348103076e020a6cdc0fb039207926ccc0fb1b2f01a40404d9581f601a41da808283db044409b41e783da03340f345e58b5e17926c9c5af0b96178a6c8c06901fa02121e7c09b06320f3a6c7c40300de0e9418b83729b1b01a420183ad06e5362e03480ff0766020a1e7c401079d362620183ad06e1361e2f982f30e7a1cfc3534d858b7a120c2ec4d838be61b8c6c0c74b0e7535fe2eb84ef0e5a1bde39f86f6849f093c6bec5f30d0a1c7c3a14d7b8bd612841e384989af31454118472b8e561d2c3a44d77823e05fa6bac5a70b4608ac28e4d738b7a1762213c427085200d26b8c5d90b120a92118c1ff0461) (q (ReplayFast.packedGroup 6 0x4ea7c0c51504593a3674684129eff39940524f7d8de21cf2768c0471da119361cc84330c9a01e27bdc109021e2f02326c64d025d3de630b862a9c57018c71546818d0208e233fc1f504710a2e138828b0cfe08e27bbc3fd0a060d8a7bac0cf045a00740424f73839a04640a84f69880e3da27b8c0f701653dbe6eb86a89edb0c240cd86009ed7135c277413f883a118c21c4139827e006c09c4f69863e0dca7b3c2a90b2613c27b2c54f0b013d8e2a7860086b716bc16c85510c010d461a8801f06b53d8614f8f5f8d320a927aec6df0e793ce62a08f389eb71b6437b84ed0b2210da7acc20905490ac614f82dd05613d5e39087090a750c6e2d384f909ee017418d83529eab165415346c98d4a1b227a9c3290899373e1a48dce9ea31b6c21c4f4f8b6e17627a6c6b10da13d2e27084df00693d2616886009e6f127c79b4f478e5e35ca7a2c4671e753d0e38487209e830b6c17a4f3f8be6160c2ec4f3d852a15f279cc09301223ce279dce590bb13ce626c853a9e6f107c24c4f3580ca1af471c8e0d0d72002c1124f3381260fe43794f31812a03d406d4f2f8036084a796c317074e36b2795c0571c413ca602c82189e4f38ec35b4f25862a0e3c791c3631e4337ac03d4dab80c6117c39f8dab02993c7e0c480a49e3b16c410c46a1807e03a41cd807a85c709d417886470d420b8a78dc0e307b601140544f19807e0e0c1b18f179bd601e278ac5030ac13c4e072804507c202a2788c05701653c3e1db80888ae715cc3004f0d88b20532785c50d0a2216b2784c10103d53c1e2fe85789e0b12c43004f0386460c842d64e1b812209ec70d4e119c220892351c2ad0d4619641114f01839207aa77fc40306e53bf609d84b10355098613080b29df715ac3054ef9875e0212180c3010c013bde01c839507c23bd603c8ef39cca029a778c05301653bbe1f084129d8701ac7614eed875a0212775c10105fe3ba60e581ea8aef15dc3004ee7802e3882772c0531c410b9617280da9dc70c441b04ee183a201ac7264edf82a200c46d64edd9c1e04ba76dc0fb03d53b661f080a69daf100c6d64ed588061062769c3171b5919ce2d786008a5f0894339867b0d621afc383833f06ca119c2974ed1886604ba767cdc30425194632880149d9b0c5c1bc4ecb80aa3882764c62d00f53ade205831706e51a3e30e868e9d37100c1bc4e9585fa0aca748c04b1c4109a620580da84cb09a42fe82649d1f36942784e8b81ea02ca73dc0f91c41399e07c80b29caf17cc35582f49c8306740cf8600863b0c7418d85ac847709c412281f31c8208ea71bc04d1b2d38ce0888e5702a138c60718043049a367a717c103083138a61f186cd0e7918de31b80a49c47057470f40b180a6065c0584db99c6e0d8a6d7c3ff1c29367e0468e2e8ce30234338421d80ca08723a5c0651c51186e049861a8e8f09cc748461580ce18523a2c1b51c451d0e13a8e308e8309fc74d473f87ee38ca39cc08d1ccd1cde2d78d9e8e6312c46dc472980de3ada393c1b51d1d1c960da8e7a8e3f023474a471d80b2084a38dc39f1b5d01ee030807a80ef018403b407d80c201f203cc06100f101fe030807e8a7b17a429e453b8bd214ea29cc5e90a7114de2f4853682e3023c0b8422380ca088a054c08d015102ae04680aa8477024411d4173811e05ca0bac08f02e90d96033836486c7019c1b140a5811a02921e5c09307950d86033836086d3019c1b4436780ce0d9a114c065045108960328224844f0194113414d80c605320a4c0630291052e031814a828f018c0a343c981260f22053c08d014d08f6048823c879b024c1e644998bd61262303c5e70c0d020603580808e271cc439247018e621c0234ec7310d391be639886f88e1f1cfc39346198e521862381c7290e05193e394864e8de71cdc74546138e6e184a360c7370e251ab639b86c08d571ab435546998d5a1a62378c6f30de11b9e37986e68dbf1bcc36f46cd8de61b32384c71f0e1d1b2e38f86ca8df71c7c37d461d8e961872352c74b0e111536352854c8e331a9438e47078d4a1c1a376c6a50dd91b5635286d48dd71bac38d47058dd61c12337c7190cdd185e39c86168d631ce435845f38e8e17ca39ec7450be51c9e39e85f28e431d0c2f947118e8217ca2cbc7270b2d187639085968a9b1c442a640158c3a005230cc6190029185e30b80148c27184c00a4eab80ca3aaa70fc10f00c6387a703c1b31c0d398e2e685de9ba302646e84d8980de362205bc095016d13e62d884f89af301b46bc43d381360f4a116c06d045908be036822e84830264120444f8b66113a1b9c06f06e502260348088815f025405740b5812a02d20a8c06b02a113de2d884f689ff16c427f44fb8b6213ea27ec5b109f911562d9845488a316cc228444d8b661132229c5b308a5021603480848bc316bc2f045e38b5e178a6bbc0971aed05fe04b817e86eb01bc1ba437780de0dda71ec5cd1bb5368618f8da09b23013c6c84d9580a23652118c06d046119de03586769c0f023c085818302e11a1638f86849bf703a471e4c3785aa099a0d3c1c902a906960d385ff03492fde5fb818503062f525fbcbf7030e30da344c06b039237ea33fc6890cfd1a8e0de8065055a398a058c09501ea02c21bcc06f06f11a8637586a28ceb09fc03281bd05c6381c33a87290d41) (ReplayFast.packedGroup 6 0x1a06037806d074234446938d5104e603a482c467f80de01ac33f40af815e032c037837b01ae1de420c841119ad19fe64c83a1193902be26780af1d5a1d4c5ae806b00de3264084816301ce00ec1bd8027002e35a41cd8d5500ee0d4c315842d1db902be756875316ba058c07380cb00de01b40358017030206240c18c111a2232646078cbb036a02bc121867f1c6a095c67a8d1d1d0607c413c86808cff01ac0378c9900da34446938d151bf6003c3148d510cfa0b0c33f8d1c98232d740c08753074206240378ca918213456037827304fe09e469182c31a29409e0c480e1014d318e30182ec8eb301040c3812e8c9f193c333475380d201bc1bd9017175e1d4c3ac4b5d86f6035c065841916ba318c037806918d2409c5d24c6998d22eb41be8bbaa04f2ebc1c98bb298d30e1c8284725855a1c92631cc6907360e54631837b00de405c6b440a9849a02a2634cc6316ba01bc7568d5507423562633c54f1fc51d7e22f875e98c70e3c1c4838316ba0dec06b80cb083235825aecd6b06f6035c0658027002e318c1a9844b18d201a41bd8027002e0d4c22580d7019641045ae4c6380de01a4756902718c6319c5ad5067831e3882813d0271ad541962dd85d89ad73ab48328d6b00de01a45d784cb1761419682d806f1acd37c66f885d6a0c703a413986f31c5618a40018076a0c30e2c1cb8ba49d5b0dec80b4d6b80de01a482d8db51d5a0e145dd4d579ad6355c1d18d589ad70e641cd8d6aa0bf0e0c1c7838d1ac93ab603780691b6a2ef206ac0d501963ab282ec1f50439416e1c6838f071235ba712c2791c4941660e0800ea0af2ecc1bf8baca0ab0dec82a50278896409a82ac027002e0d4a829c589054d359e6b3839f074235aa6b3cd67074635a2633c3a118cd31a61c48c6896bb10645ae505187022ea2827c4d90a8213ba826c4dd09f1412e7998628a09309fc0074c69871e1064634451f8d220aaa28dc51f0b42146a823c0d5019607aa822c38d1a793b9e645815d198d32a60658ee697eb009c00b8f6306a92fae5f58ca9030e2fd25f5c18903062faa7b1c5b11ec53e8e18a83c896df06ec7d14b558e5a2d2634882a4968f2d1c5ab8b45030a2d525a3cb471692061c5b74b478312060c5a3504380de01a45ce838717454106037806916c20e1c5ad4f2380260014791503f80de01ac0348b6d070e2d9a81ec06f00d22e041c38b7aa077153c27b5039807e01e481bc33d206b1ac4315477585aa0a54186475988221d623a9c75300d201bc035877516cd1d4e037806b07421d4c64e50339d0618a411086f29e330c4478c468f8d1e0a92818cfc3054939fe73f828ca05f1ac419d502d9742057c5b2502b82ae2d9232cc65902ba058c60c465998620564637414d845219640a6502996d2055c5ae50278046005c09d502581aa032c811c1eb05ae0792810c691054d306e0ae81631835407e30084b106a5407617382cf06151d4e3a987758ef605143ba501b80de01b480cc4dd0a39405e06b80cb083130560938c14827f04a409f4ca58bf2329280ac62f0d760e241b0800700f1404e139821c8c2b18541125011839a0542807c31106fe0d82806c1f120170a041125009896211327fcc04b1ff138260288e08a00f102c1b9500581b2033c0f5500386320f52800c27701c61ae27ffcdf904551b161e585610dd61b120bac49702e93ff60dd810f02993fee03181c30c8d3fe607980849fef1c8438485369feb172c6ed4ff3859e18027f8c5670b9e182a7f7c5b90ba93fb62a583e29d370ef474d83c09ecf013404346e1866a1b8421d85910b2a13c47e182a68dc31b7437086fb0d323d9a7f5c4d909d93fa62c385891f7d3f9e0e58ea69fcb16dc2ea4ef18bfa17ec0d58ef103513f8e26e84f69fc3149426b854709da0f8c36686fc9fbf152c0518fdd8e421b2c1f44fdb868a0d3401a4ec580363b127ecc057016d3f5e5c78d010706340a7eac7111bae0a92708ce1100f53f4e2e384db1b011a7e2e7869e9fa3172c2f04fcf8b9a17827e6c02b0455165e2cb8fcb8dbe10da3d8c54b0f611e660948fc88f2b1e643ca4fc9854e1a6439a85d88f33150c3cc4fc7812a006404c802b043209b27e2c095013209ac13285531f653f0e37d869498470b5404a8099052a308a7e0c29f024e0a9a617c29f054d2fbe26c84ee97cf02645f38bef030a061c6174bef97ce025404c8bc903062fba3d8c5450f611dae23c841f08711d763b5812702561d723b5c75102521daa60acc15177e061460b4de38b92378a7dfc4391f7b0a9c7ddc6990dc13bf604a80290032025c77e81a49f73006401582129f6f00e403b4ca59e3a09b2611c55104d52f9e04a8099012e2f9c652818918453c961fa8f249f6b09b47d9c019005608627a1cf430a713ec601c80791cca1c7a7a8c477083e3d443884faf9eba10da7d6c5ff06193eae1cd84eb11a93ea647988df0662233a313c5e70a8a155c3134205840a081c2d64fa7812209c43234fa583ee08b27d1c10f1c553e8604983f70de53e7e13f81c50d713e762df86069f3704047ccc1cb01b53e5e20583769f2b30340208c5c9f2713642784f9187b20f5c5e84f8f9cb235ca78bcf1706c13e365ec8161177d3e2e15985e29f13040c07a8bd69e430fbc1c48f2106cd08ee29a823a9f0f125c1e44f85873e0e5464b4f8380b2))) (q (ReplayFast.packedGroup 6 0x42f2886cc3f1c85442e0b7829d059544260bf82ed059143c634286cb0e12094c1f290f10a6d3dae38686f91ed5441e7de843ea20b12ac2f483e6a20711847fa461d853e171c30e453b8d221c2c29d82a69f873f0c155510183b6326287fc5a91b8143ee87d873ca17342e46b950fd841a0a7c5aa85d8886b176439686f70d223b7421a82aa8d27152434950fb8dbe04fa87ccfbd027d3d1e38884771e8d43de2e5860aa1eb40c427850f38aaa43ba878c555081a43be142857ea1db0834875c29f05490f9e19b85430e7a1c4481286cd0df20f9c124875892ff261c86e897ea1d317a44a98a6714be1514873c7210e124372872d04d1c02146a871c20d055543862a0894c982300cc00f8c10a1bf033c86d50dd89b6155c29b50a5820a0a6a7b0cf610be5276e4c289db041a429252cca590a92151c4a84a5992ee152c52c494d8a8a150c4a650db853641da128cd7d04a13046193831918214366252887f8952129c43f50d783b2395a86acfc305513fbe2918feea11f3fa484750d388ee17a479d4a5b8a86150452d50d18a86150444050cf8aae3fda61fc401081215e2615cc2b187e06145ee50918b6e4242866c4dd09f213dc10883191b4e0f5283bc40120ed3e4e2088f929b7b16946de50cb88020f5221ec6970d321b7c2f9858d087942062a19080a19311dc84f50c7866e151c7d750c5880e0f52861c3b900a20efa6dacdb50c1d43064d982dd14f542fe0e381cb059142f62f484d90a8242ee6d284eea1730a7c5aa4ff78bd213642a08ff6a16f149c48950b588d62a3a28fc51f0bb114ee2c9853aa167026c213844d089e0c6409880349d5b026c01a81351d59202e4058876a163036417650af897e2a2a7a9c4611ea542b62dd8fdea15700c400f813aa153048c15350a7883a1c4a852c29f0551428e09482a681af009c06b50a188d629aa849c41f2125427e2318a96a13b409455f509ba04a2aa284cc2bd161d425e2ca82a4a12b170c16e8606a127176439686d90dca10e479b812302de06b206bc0d707a91bf636f86fc9c6b1cec7ab86e31c69360e6c18f36a12311dc79d508f8bb23d5639686910db23d52846c59508713efe2308fbea117082419484fca0b7179c82d5089958612e45594d819b021c32843c72d0bb53d767ae843ca10b08ac28d50838b9a145a662cd1f099e3312534c4b9097e29a281fc479207d420626d8f568a3f147c3964d238b963bea38dcd230e35377e20f8f371bbe10da83cd0791df541fe02e8218a0fb365c1dd507b803e086283cc5990c0141de204857c85270a4c1375075853e3f4a29ec4db0aae14f2839c1f909f90cd619a8dcaa0e311d42318a1ea0df1a64617506d9bae0a9a835c7130e1941a60e380daa0bf1c446eb8c2ea0b71c3c3968e52a0b3118c54f4f578bd23d5a405c1d71015415621f8fbb9f760aaa828c41d0f69411e1d5851aa087172c307504188ea11dc2318a20a07f11d42318812a07b11ac4125027838e07a2812c5e90a8240927aacf550871409626c8f56a02f179c2db8f3a9cb339642ed50158b763cea809c2b51661402e20e8fd29fbf11ac79d46c587f21b1270dc4af1fbd367e0de8e1a994b038c6cf467f81da19fa2fac5f51949400607590149fc303ec0444f9f811a40027c9c3311fc13c860328f9e9e2b03ac7904dab838636aa694c3fd1e291a8e13f86a28eb3150469440a982161d62021c04301513dfe252813e9aaf417c6ab476b893e1daa0bac1bf02e93c360e18f0c9db3039476c4f1f80823c7a77bc0e51ded09ee13d82388e8703b43a1473f80ce1cfa39cc0390e7133d61f68cf49efb01048134edd8a823e4a130c0f904c11c7e06f871e9b7b0b3c6de4ead8632114a748c5090c2938d62c884989bf7090401983d49b6b16941624d818e5e175a6b5c5a31bb5359e017801b043135562d4851c9aa703a430a436586220d926a8c0f9016918567918614827b016409e4d29866e3e4a691cd231b69349e16582551b811c6e6918bbb0e362ef2691d05b1acd347619b83351199327601c8c9c9a2b0edc7fc4d1383e209fc1114d1181e63a4210bc1f9042d33d618983d7079132ee17682cf0595328e0ff8240993b037c7bf807698d301241c984eb06792fd6423820d10ad2e462a8829a96d3022404380cf16bb007c6d644ed8a8e13b23dac29f1b011d7e2a38d7e891f142480540af80d601a424780af06f6035c065875f0f6a10645b447b5891e40fa3afc06b07120e3c7568ca28cff062433f448f96ba123c0ac875e891f123c057837b00d2405c6344753893e107c21b448f993a0dec6b58753015e2d7406b80cb00d232ec3af8159091e1ed420c8b7c8f6b111c1bd8bf4891f009c00b83570f6a406c2ee848e8f6b01b40348cf50f6a141c80b8b908f6b04a43da4cf580d2405c5dd4cbb96ba055c3afc75f015d32762678c9c995307c48094c9d815e35ac82a844706f632745fad02517e932761c4903c99333df42694c63836a03b47154c11842613f2607c56305f6318a3bcc6d9086d1d4e3a980691d5a410c5cf4753815e0e3c1c4837b01ae032c20c8d488d03070c06ac45f029102be3a9806f015e0dec06b80cb1a7a0e8420c8d38815f0dec5ae8753015e405c06a467f849a029206ac0d50cfe056434082fd208d1a0633f806f00da1a046898d691a52354c13980eb20b1) (q (ReplayFast.packedGroup 6 0x36438680d7043e0f0c2f8894d096242cc23084b108a6048c2a085e914fa360c2a88db50b6e16f425389ae9b0712742538a57129616dc608c20d0a3d253626c8541006217a45618a7d0bfe360a2f8c21f129a17c2530c49d094e27924a6c3d306320c942588453024600cc06b801f2166118419380311c8610246db85e91bf629f429f8543129a30442db8a61219a2972608c5430a7e147c10484fd22263d424a6c53f182225326fdc319064a0f0c6fd85511b6a16dc2dc85bd147e43944eb4db58962114c09182d30a76147c11982091b6a09b26fdc49d094e0f9c52745f19c8610242008a370e0114ee2f8844d08a6118409185d90a761cb26dac2d3089a114c230812303261764165872d053a40826c1d10904663d5a552cefb0b4a3c1c1654a7d8e22375c226845308c2048c8298f3a8e1b390c55283d30062060472180d902fe0c9400f803301ae087c12087011df6169416585ff1d591c061e980331c86090401880d9019e44242fe90da8b831c44154cdd70df20aa453e84f08a17170426c855721ba0d7c292870d0e02142a441c5e90e421364051820d21e12186253888310c208342918f6b21b9360679d87110b1241b2530c5b70b7229826b1c4a915852e467e18edc9587129c4274a7d8652048c2294a418952129c4434881894e12a44404889894e12a44444a3f894e2972279c05d00b2114a10fc3d31586087c1f3c54f1821087e1f3821f14862b0c4af854b14ee12842f58a7d041a3d844db449585ba361a10fc21f07ce2e446db8e4307a610241939083006610046798241059e25f44b18d230bd20f0c47d8a3f09e6136c2df90dd145a1c3416d82c5053a125251fc8f50bd2439a279ca750942290224ac713092a13ca516c55721ba382c7ce497d8a9e15e2279c4f314e5258e2a18541147d087e5c884b7043d25766eb90ea92b741cc12044b78a9e390c1e9840108123cf460842af893a26ca10fcb9112fa0f9c6db83c31c860f4c2008409006600c400f832719e6090410f8a79151229fc52284a11fee155c8428a82843f25742de829f0802102467980cf0166036416783c3187e17ec4ad85210b4a0b1416582db02fe087c34882a7024612dc0d7421f8d360abc10f851a92b733cc87085e91ac6256c46f84a10e22375c152820d11e525764dd84b91365256e4ad8963145a25726b1ca7314f628b453a4cf38aa23cf2677d0ef1b0d33b623f8f3a97233a5c72180cf081215e45c8857e945b16dc2a085231b0243724c3c4b514dd253e2128a6e89e728f453d8a75094e433a1f3ca2d07ce261c27946e58b7216ec54d453d8a921c3a279c3e71fe2253c7218efb0b4a16d45618a59094a0f4c00f80cf016600cc120803101b20f0c67685fb0bfa0b2c0b7817f09e61b9454f8ab314c6118c29e46e5894a1b942918aad08ee424a372c5d70e5a1b943878f370b1625c4529820d0ebd13ce2528aa70bd613ca676c3e712fa390c56190de99bf10745484ac39c862a962048e97146f15442bc494f929e28b62a7910c930f348c721497d85ce0f44308496f859e0b9c3088db5081237ea4a7c3e70786390c1e98efb1a4600cc2d285b5221a14fc2fe855104820b2c0b784a50bd213cc86984a50bd2360c7ad453d866e377a279d0c90e7a1c3c373872d1e6e176455444b785fe15fa1f3d10d0aa2390c1e980330482007c2a7821b06320c9c18784090802033c29f8db7078612dc84183e70a7a253c2f384a512de0cdc279897d1f2641f44a144f3841a33cc6768cef19be13cc1c3827d1eee34a437586bc92df12e4529494f89722a9a29ec4a5156a2af45328a370bd6107c19b83b908c23eba1f3d10d07a60c9c72184091b6e12dc84185510066090400f854f0632100406785fd0a7e0f0c1f384a50a7a41f44a79105097225bc7c98940929f12944a784b9140e443c2928a508a7b17a4252911320fa2a9420f853d145a0cbc23a8fae87cf15442a7853f0bd20f4c1938e43081236dc84184a50632007c20080cf07862a641f3841f20fa251c882897b935e41d453044b7a21a153c2a884b7158612e46b144b78786443429f85510a9e25ec25b4521845614824bdc4b9221512de1e1897b0bd212947a383e7096e261a1f3c5e912ea0f9c52b4f479e8e2afa4bdc97b130d2b065538a53155a3e4c5134a37957a29945608f93146d42460948438a0e713848394d638bce12944b88aa7156615248484ac394b2129455a8abd158629942f5841f08ee0cdc7d7498194ae28ac7c98ab0929f252c29e894e928f251c4c08f9312a914f620f85e909b6155c2df90dd0a7a1c343a6871321c6181a552ca251ac62a92889c4b9149d3d462a1854114b91c2e2a2873c8a7b136c20f85e90dca1c2c3918f371ea214f2888c16f04660b2a6b1c557065e10446b14fef883e3eba7add11312e537b614f87231bd91c5619b8f5a896f11dc2a0841f0bd23fdc81287110e7609f439786db0dc63fbc21c8f37024a12dc25d856302e2199438a4f479e8e274a885c4a521c2442c4b991112227441452a510b88ee405a4c3cabf130e44145335077a0ee390a871c2db053a0b12847c543202d2aae094908e95332aac4edc4b515311a4e55a8abd130a276c2f586929ea308cc885497b825617a4256897b0a8a1c446eb8c2f21c6274a4bdc5e912f625d42a08f50a22312e4554510f841a) (ReplayFast.packedGroup 6 0x41b250cc4b9147126be25c8a66934321d423b89a10a7e255453085b70e4624c64d7854b0a8624c2391c41f053e176439686910db21c8c152875309aa422a4d7c9ab0a8a24a24d0c47710ea3e3c4d090171399268623b8f8f0e0226bc19784b9134126be25c89ae937721d48208a43137629ec5098a790b6e33b24ddca43151226ec23f8fc914312a2625c8a88937721d47c784b91375290e521854b0a86257a521ca430a8a25226e0cf591b8214ec27e801d0bf63a2a836c32f0e013a2e0d48e8b0359414e20f8d7a9f3b1b6438785eb0b1a17a47ce8436a083129c24e8a3ca0433cec2c38fae9fdf3d646e084f89f93405c23f84b914252b062538a0290eb17a443a4abf95821a6455f82a494c329842a1854512953f0e47a8527119d3e76529832f144d3e4e25284369ed717ac2f48a769eb716f42dc89b49eb316a4270853a9ea311fc4ef4f47812e00847444ddf893e377a79fc02f0856261279ecdb5058934c68208e0b105611b45374725991e34245d08d21199a1c9469849d78b6e16f42dc89d69e0f172c5524ead881243da744c2c7059202646da4dfb99de37ec6d14e3f812e02641644e0b890611ac23f88129bf70a7c61f4dd9819203440f58efc9b7b0b4c6da803502f614ea6dac2a1054600d26c0cdbd1549160e1538d810d32375c2c187350e221c846b98ab89b070b9c1844d81854e3f246eb872119de1c426bfc831078e2072691cab915861c3c35382f503b61ffc25a88008c8b06a432281ac99df17ac2f48ab2987f272c608c4b513852d262f585e913f52b0e2f585e913912b0639a8f3e957f163c2c48f3a9573129c24e89a495530b146e885ac954b0b9c30749858b620a8427085ac92ab26142a1854512a926164c2854b14c92a6e240910092a72a6c2a1854512a52a6e4c1854b14c52a662588a9785a63d8a53ec1e1061529864b8854b14a5251e20d8595128d29462a78672947f05bc6bd4a2d9eb213ea4e3c4f721fe13fa4c0c51d0a3225fe2058dac92df16f47ef4947a152114a44dc2091c7d220e0fe821290eb179c2f58ab48ebf11fc7c747018bd63fba349c2090a43137427d44998822386a1e9c31907a50f9e6c085830b1e3f221e1ce53064f35fc39685931691087e2c4903081af390c2048401146e0f4c18c8327003e390c2048401019e36dc24c821f07860f9c06b852112de1704844908320fa2b0425a8a4b152a2a6c7c98a1e8a43296472185c10a42348c5598983157627642f5894c8a43390c1e98325064e170418c84091b6e0f0c84490df210617ec229844d0246121c34984b91581035e24c83d307ce00cc72183270062102406c8db7043e1c04167896f01ae05fc2908e4f156a25c45538a53155a16dc10684d70a461d7a06bc5c107a600cc1f38a5906320c9400f80d7096242cc229846102461a4c2f38d808e0312641e983e70066390c12080310812100406c821f10ea05fc552870090eb29641e98319064a007c01980d7096242cc22984610246170453e85eb0b0625c46088aa68b83129c24e8a528a1715447a444b78a92253224cce43093217ec61f4499843e126472183d3064a0c642268487080210244be85b3096e154429f83271b6e420c69183c30e1a170428590cf0972242a2e0c4d90bd221844c085c1053e3a22386c5f11531142e253849d1492281c2858a508b8321844a3820d0b8117c625c90ae8afb129c24e8a4e896f3fcc7a490de89330f4c72185f11df616947f884b70e420c94019821f0b660f0c2be84b105a6180429f85510a9e14ec0b785e90e221cec6eb86e30e1a136443a8499096a165444d896a90eb25cc87689ca8e1b1c34554457d87a6390c3908319064e00c4204840101b20f0c0bf88750aa236cc2be823304aa13f452d888290eb00cc783853a8be30f4c18c801f0066390c20080cf01ae36dc10f85f1096221d48594883a04a3d5c26d8ab88e4312742538a548be3390c20484010e4233cc16883d30062036425b83c31482442411985f1213612e484e45f19c861024200872119e603641e9803105a244242a88319064e17c2390c21f11061c82497c4b51545220e1e98319096200cc06b801f2166390c20080cf1105226e10682a8910736dc43ad07d09211c8625b83d30062390c06c817f14820f9c52d8033064e10246db809b07861c041678dd90a420b6c43a892f0bd21c84874870912fe220c25c889a929b08347b0492f955e28b455b4875955212e455f4873841a22b2386c4b5152d17c627e82550af9148629d85a50a4114ee12082ca896f087c29d8e4308021024679896f07a600cc721840108120c64192801f096e035c2f884b12166114c230812319e6438438685e91b011c366c1870c90c312742538a568e1b28fc2db870d053e3f22386c49d138d17c625b8e430802102467983d30066090418c8327064a00c406c82cf1b6e0f0c0bf82cb053a169429085f108021024679870d0bf615e2386d0e10bd2114c0918da28be3438444088890952218229dc0d7043e1c3472183d30066007c19283190be23bec204861105b616d41e1887309620b4c859907908c214fc2a885e90a76298479d453b88a6048c2f48a7d0bb2147c29d872d0e6a1a4435582a705e60a7c122849d125d21ce4a68875096a21ca4a6c409080217a461f853f158633ba2f8c3d306320c9400f80331c86)))) (q (q (ReplayFast.packedGroup 6 0x5bc380873d066e1b7c4208f7f152905be3cf8ff50872118421685cb0b5e14fc0b78205053a118424e879f0ebe1c0419b87a1896a20ba3cfd0e114b110e6230841f093a17ac39e87110dbe375c21c81290f3b20843f990ed0ff51b9e25a89568a7f0f1c8298ddf0dce0cdc252853f096a259a102c53b059600bc102472f8b023ae41dd442b9e060de2102c03308560812371c6e30d4a1cba3b5c5e90e5736943ac470b896a27d2365c05302751a4e09490548c0f0a7c3af455b89ee0174109417182e2284423688108a7f17a438544698bb21cac3034421823a054a196c47922010c6e70786b682e311a42408824814302842ad8f0715320cac0b8853f0636108453b431b9c9e21d438886db065905c643a831b1532028419582d30a861cec38886e30db605c40b786cb11e212e434946cb82de414c196c8fd027e39e218dca990142156c1958f0706361b2c529431b85a60cb42a7809702f61dac7f1904d0636173402e834520363cfc01a476b90ea14fc3b5431b8a9e1734633831b20991dae3b588e3083e12e44bd476b948e12e451e462794ee272414f8a8f107604a47de8f7e8ab72a64313855b14c2290c49885430a8a0a7c3f9875f82523ef43b5455b8c4e17a4050855b15320cac3af90431fe20b6c3ce89ed13e643ec404479d8bd21c3c35382f51a46076c14f8827105a402c41c475f85a617a40b8816f0e761a9439e86e70dd21cbe1e38d7b0b2214dc391c55521ed1ba625a88e08c4f189c372ca610d96152c25a89688d9712d45254627921a2a6419585eb0e221b6c25a8a6d025a20c22adc0a115320b4c2a7855b0b9a406c633904d00ba0c6c1a28dd91e7e36f218dc05d06362614109455b85a60284528849b0ab621d454c853f0e7a05c4373816f0c4e1a4c5588a7b139a2a4c26d85c720a11a4e25a8a4d20a629c2313c70f0e9a12e43138693053e1b2c4fc900b13e51b2e84a84bf0aae2a32349c4bf1379194602e8d8b06a5189e4ac8a7513da4304313455b8ab6160e55a84b51541156e25c84bf151d14fe4aa84b914c112ee017803308550f1609490f8865b3d642a789c709f20174767428985120a1c06341719eb2153c5288fef09f2126c14e82091fa904b6094876a824b15ac20a85788143028454c832b12a6049454c8a79025a118c548412d956633bc4e58cdf053e3ebc7e9832918ce2aba092ccef12a62a64195873d0d9a0f14092905911d60f1c26583e3086637ea092c3c5083e2a641958cef12a61cf436f87010872048c092812d0ca224840b884b512d505c667789530e7a1b9c20f83290d261c446eb82d3030230fc7e985831af60cb40b7808f097614fc0b885a50cce156c80d8fe30bf6182c30781a9035a15b41758f308ab71f0c2ad45838b06297a349c29d053e14fc51f89ac8ca312e449743c59532261a050c0a115320cac53083c508ee24342f48f8f1e7616ec4de458389ba28b21e2ca9911e10cce23e8aaa814302841e28477083e17ac54c832b06f60b4c199873d0e223e3c38086df0dce375c39783290872048c092812d0b0619440b78f590a7e0a74516465188ee107c6bd85d91ae21a4c3724583865211dc16984e71252160c0b78f59067235c22c1c7a10f4611dc79b8313067a1abc309820b1ae10cce2f583328a7f0b4c6e044d58b763d12211c54f20990f1654c832b14860f1421188f7078e14fc2f587111bae1cec352873d0d9a160c14f82a5041226bc19484fb09aa168429b85550c15160e25a89b08a7f17ac25a8f8f1361108e54c84b911f5108625a8a6c878b2a6446f432b894a4102054c41f078e11d41978411086e0f8c36586dc8143060405080a9094a180c195895319de1cf42f986cd0dbe1a6429f8a2913962acc3dd87bd12e6295423a832f08223ebc21f8dcb19320f8c2108423025a06e41e284c90ab61ba229fc9530be61a6439e86e70dbe2a640c0853f1a62107c21c8701024a04b4197832d133e1eac3d48945146a35ec25d81710cce156e30c820b21d514fe20f895314c6283c4d68475053e1c047e9832918ce297a19cc20909f50cae252847706560ce45308f9d0e5a35cc23b8ac3132e1cf419786df1f26161c79d4339865611dc2f58333083e17ac23b8f9d0e021cf42f98f8f0e5a0ce4197832d0dbe1b9c34c879f0f3a267449384391af6049425d81710cce35c41058618865711dc1958a6114a626941f2c5e91f1d0cae23b85eb06560cce29f89310b7a1c8a195c5eb08ee1c3c7c787010e5a26441948df318ce26a2054ca99148641047b5873d0d9a156c4dc8a79142e2a143db89610f72291414f8411078e3fb41f283330656160c24085f30d32368c152820b049238d408586510151160e53c90411ed61cf45228a85078e1b341f2809d13720a7c2f986991932074c87585830492048c71a816f0349156e52190411ed6156c4d089b30ebe284a4d0c5f30d321cf436689a108fe264c50a829f054a08244d789bb865226d62a784fe935f0f1c26583e293431c3c396873d0d9a3e3c4db899312560f1c2088df31fda26d41948c668ab7268c3af8a0281432a644dd84a510ea26844a9873d0be61cec36686df0d321a944d78a2913962acc3dd87bd12e6295455b8475065e104414f8faf087e3f741f185910842108c09680a107ee1314152820b0492186429c855b0d7126be4d78a1908ea) (q (ReplayFast.packedGroup 6 0x425239ec17901b51bee00b802700d201bc1ac83bc88cb1bec23c84648e6b11ec2428824883716f420d46fb94de20ac2388a1688cb206423288328ddf0efc8618d96878708341e1468f819a0bb229bc4d90a6d19862f385e9150d107e20f841d13e5164e2d2859185661782277c2d305d605e4163412d883e253a050c0a1025a13bc48a457d88d6120c417453f88ee4282277c0a121c20284096857d09de028409685e90e1e1cb485689bf1b0a20ba277c12d0f51135610690d51db910c621288a2843f087c27742058a8217a410687111bae1be4377412d840a04b429f846b086212742f589690a9225344e04205825a14fc241846b086212742f584d509621fd42a08461041a1c446eb86f905563b7409182048a7f14fc218812d01421642154c5490551164624e85eb0ebe25a452c90148a7f10c40968541093a14fc2a0873c8a7f17ac80a8f8f1259106e10685490d1e106c10685bd053e0a9434a86990df61cd42788f530bb110c626a812d14c210c425385ef12961edc258820d0a7e164c26c859108361654229832920623b722c9c7b7139242d487e45918d1e269229fc7b702461eac28f44318f6e10c429f8fdf12c910c63af846b216a26f42f4894c8553083438886f91bae0aac15281230b261984229420586521152096c2a9025a12742f58697086208143dc44318d2e164426c8431153d1ee624e85eb0d2e1c86388895d187d08161068933040a25aa154c4d5025a1a5c677897315662a4410689cb09b212c415487210e211ede2dd85bd13791eae235848310591a5e2a48541130513563d58697014223cc25287b712ee17a44b3879f09a91ede3d580a10d2e23cc19687b713a211dc252879f1f1d1ede19684a50a8a11dc7c79015137d1eae34b87a9814204b448b47a3883e10d23d0c0f108251d7e2a4873d841a2afa380c5eb1f1d10d62de8dec886333bc21884d9096a2aca218c7110e021cf2217c435085e10c45c8469781421e7c3af84a50d2e11dc55f820d0a7e3e3c26a892c8ddf3b7421982aa8d2f1d7c252812d0dde27644c18a9f053e0834231841d054a298c34b83371f951bbe096875f094a17a426c87111bae1be43d0820d12d61bbc49947a1825a1d7c3ac90eb13591d7e096875f0f461e8425389a314760a7c2de846b0bb21cd44a4820d1ebd1e8e2a4854112bd1e863d0820d12be255c49585e912dd1e8655f846b14da26c43cec5e91ec11d7e4b08a850a9217a410689b921d61a642f984a714891cf625a89ca8e57121c515468f853e1a3a389c2b31fa11c3614f90a28e17083445742a9853e1c0420d82a88e030a7c2e487128ddf0a7c2e490a68dbf1be4377412d81421b7c096870c8dc717c44ed46df814204b436f879f09721b8c373c4b512d91b8e24e88750be61a6425a820d21d6271236fc0a10f3e04b436f887510c225d410685f30d3243ac4e646e1896a293236fc4bf11f91b363888da30db64232330c32909e10abe25282ae8cbf12e476346079bca43aa2e0c4b9097e20b229cc4d90a71162e252849d14e514fe2f585e912e110e6106903117dd0cb62f585e9154d09a66f38f6f054d05be348865e82db01bc134412d9e0e02840968915025a05bc050857d0bd223543cf816d11ca104454d88370bd2104454d87a082db1c2c4fb412d825a1704050812d093a129c3cf832d13ca136424e84a71572252c14f820d054a1a5434b86fb0cc23b7427783970736207c0ed8a49028a05b2196c12d093a129c0b78a06825b05bc050879f025a0cb421c86070a7e162c2c78a53066225c410690f48c0f27ec21cc5eb087214fe3888dd70a7e104454d87f921da201229fc95121da26aa21cc93d129a263a196c53f0bd6289a096c12d02de02843cf85e9065a10e430386cd08220cc43888a9b0df23b7410687f68c0f17a43888dd70df2181c1988edd041a24ea21cc0a102de04b419685e90f3e1c446eb899721da2502196c5e90f3e10e419686cd08220cc41e38e288d9b17a43888dd70f3a1c3c35381db0c4f3d04821432d8bd21e7c3888dd7065a0f1c3918ff688731e7c21c85e90f3e1cf438886cd1bae181c208833107c70f1c1f14607927243b44c5443989b217a416989df13ba24dc4c484b1041a0a7c38884390b560aa2096c16f025914fe4ce894d12850cb649f90ed132104b625280a10f3e04b41968627144a2a9c41b8a4f082217a4371432d894a1e7c2f5853f0dbe181c0548411065a2102303c8170c0e266236fc8210c0e269a29fc4a513ce278405489fe825b12943cf812d0c4e14fc8388a27107625c4094820d0dc114fe25285e90dbe14fc20886e30fee083439546e3894a2a6a29fc9970a7e205236fc81f0a7e2692313c8091692263429fc12920bd04b6252879f0bd6107c09683370a7e41c47d7453f866e129405483c7220a1c0423c87f0825b17ac252873d0e221b7c6eb812d0f3910e61e385eb0e76409488886e282df3c1c0b784390c4e14fc2f486e7090e29da373c5cb1f15189e2e584a71bb6121c51e453f887205bc050879f1fea121c4ac8a73129a26ca21cc16f014210b42528ff508c2189c3cf85e90e7a238c36f8439106e43ec5454439866e1dac21f820d02521fda0b7c0a105a605bc7fa8487093a17ac3cf87111bae12d43738a6b21da26c2102c29f084a3a620b7c49d0bd61e7c7fa84610872) (ReplayFast.packedGroup 6 0x12bc3874b9184da03dc7104b7f89521c3a310c2570c412dbe732871e8ffb16cc3fe812b0f952d7e2a3821e969316f46f790ea960737ac4e44a938a922a4a57cce3b1ef92b0e3148076958337ac03e4ab381d61c9a18cc1f906311b165818b0915f62be43628b049053120c41447a98f5216bc23b812910652ac6095884c955f105c2c047a98b6623ba2e0c5c10f512aae0e38ea09543071c6c04a9f895a368a54dc5e909b21ed254bc5b305b23c12192c32507a92a5617383069527083410f4a8d8aa613e2545c0fb03c92a262d88e410aa63c4251fc0e9147d17f62fd85fd03552a1e0fb8f28878716dc2a483c281e7012c0794a858962114a541c099102d06a62fc85f7035129ee13f822694f30ff47484a75807e0c4c1ed903714d929c612483db113d29b606f807a94d7100c1bb44ed866213b2533ca67030e060c5f94a6797d206246534a5f94be2f4a531ced714c3007c0424a5f986a0614613496183ea0ff44b04797809e220a3b7c76f0f2e09245f34a599f9a036a52ac03d00f1294e816816902ba323a528c0390149292e0ae8c1e94930e941b84a47862a0fd41b149ff807201e21a3c01b148d0a2e02e8035068e27fa0f9c1f3048a0a2a523c03106a929160ab8bcc947f09c41474a3b81fe3c3a51cc55309ed28d607d8f00945b07fc11546458c8a07240d44a27809a04ea50cc407063e0de250bc505201a19ec383852c942b3cd41b18a13801a2846009821c8b0b15142b0456587fe1592193c551186d087e1938585043d0c9e19385d6940f03a473f807a94070fb420949ff80ba086a4fac2cf05920c2c0e3881693cf0b54740431980ba0c62313c70f0d4e189a4f1c5511fe5260e23389831e9d278624b8cae93bf14242828d3c93bb09cc6a949db9576151c531464380c2190a3b9c099012a09943b944758076042c0c180e702e611d403c49d987ae31a24e8c1c308b224ca4e6c3fb201d27261fa831506c1271e08581b302e527061cc83db1de9193601d864c937b06ec0a449b99c42007c1ea49b381d201ea4d7c2db0c1d26b66a58d3b0a0e34224d4c4a70e1d269e16982c693430ff40f88960933f04ac61747818a8e416a3bdc77b096a1e024ccc1291839264e1a4903a887f12b421f498f88be340a4c4c15902ae2e024c3cf7900f526162a882950af5260e39686d91b9125ee2a7897786923f8a30fc1f10c3e344a33fc0410cfd25d61f79000929b055c4a645378a8214da29cc5410a7125ce2a08fea8087038c021497181c23c7a057c553015d25be032903292db0a0c6d7496b80c6389a171c2d71ed906de0db82e292c314246dc848e929b06d44994727872a00fc03c400382ba40041c48da90e4e00440018f1692830134042483980b60d4a40bc1031c991f0e2b580da8f770ba406d47b7859e360a39ecc5b174205646474293815a0a4a392cd57175620e45de45c385a603441768f4681e703cc059449389be0d1c27b44758cca18aa232c5130b59083e2528ac0832b129c85640af89c2083c27c4027953202842a780af209a083c10884dd18ce205c04382bd1b8e0d4c18b8493004e00b40ca87f70b0203343478103045605446988724832b0b6414b8e010a3a146c2d285690e7a349a057ca970a9e253405084750422021c107846505b2205c6ec854f09ee16a426f8d2712c206540c880ae88eb26d4232c0a10926205c15e85c30a9e1194108808706a60c5c7d28d311a122e846a58d3b071e141c46b44659b8e045c249849b057a0b64121826d04de08cc14b80890f7611d4232894112d604a462d447588ea069478490051cfa256223ac493030206441618f730cb21edc4b687c308e925b66028c9d173125ae5418a4514f22a141e3908092cf072c0d2496589c225224b0cdb5006a05ec693495d806a05ec74447c385ba1f0a4acc56f0af1196632c8b7720562d624abc09701320b2a4aac7fb0afd0c6604d831892a7153c4a64951809e021a362c3150a6a142436246518a9e319c328904c929f0144043494d8fee1d5e3fd857a815f124c03580af1a621d5a14dc7fb053525262a784f8928b033c14d493b89623fca2adc0451db107ee2d481fb0ab5205e49d81e10a9e205c0504941908a20f441588190152208a49ec02f1e5d24ee41280a08eaf21843ab493980ba13da18cc319006924de23b8fc290c3218461d8b5f02ba3072499c109029124c614a826e90c321045b5816318e921060ab815916fd209615c8774902f0a543fb4815897212fc54847c388fe205a2e1c8150f86153c41280550426138427b417782ee06a40e481208563170c158483f88be2dba40ac0ad0f86153c40a84fe90730e045d848258f8626d2096c12d19be29e240bc99308ee267a40ac25f0fed20262a58252823b04742d647c380ae1f0c7b8880890230e1c1d08b9c90131f0c7b2880580ae399a3fdc0cf0add1b9e37389748f871f0c12f80ad0a9e1fda3fcc56f0afd1fde2c08419080a15ea234c5b708d11fd603290628fe7076c3f8c4a70822134a3e1c0570f8502a62a180a88f870b642a785b109f2137c80f47bd856617923ddc92511f6247c48887ef025216e46fb47b9897222e2227c4b1084e00d4098844e8f6f2e8464e8c0a88eb1eac4f1847513dd1eae23b8f5082e340fc0b847a9907e1d7e25a8834822f016c09d4115822a045c2d646078c0e))) (q (ReplayFast.packedGroup 6 0x1674309d0cb160a0f6c29a8a0c8b3b15d458485b10b66090c20a90cb0df605dc58281b107f20f6c338401786ae1d8c2ba81210b36166414a85510486005c28c851700da100c0bb859d06d60eac3098b13167639740fb8f1d02d22b7c02c873903122bba309c1b100c200fc309825704be2c3458e8b1904fa36dc0b48b17209601e2309c5af0c2607dc78e805921960af43d68b31165a2b640b1803f03122702309c0d100da01c42fc85b304862c641368ad502d207fc39c8035030204e402f459d880636b4019822a802f1d8c2ba8061002e01b47d2822d04622c6c58e803303de2c342ce8eff162a140c46b459d8aea2c7413e8091048610548658177162e06c429a83f91c31005e1ab87630aea0a542ce8e5d04aa17d43c88613004a005c78e47919dfe1da43b7c79111ad184e2ba83570b3a09542cf85f9082a1d440bb459d8b6216cc58d8b1d16162c4c282891311ea0cdc47343578ec615d42d8859b0b3216cc1a883a50a2e0d5c116907f163a2c54585828114f10d5e2d885b3003a3b020d4c2811d4905de2d885f9052e15447518ea7012a3ed2090c5af052a0af40bb8121022617dc2cf85f90b660a5c14a81eb027206ac12b8db282ef1dbc2d88d67161e00f4090811115e6008c014802f0b66090c06c817702ba04e457e81811f36065c5938ad90456037c0528b1f0c720ab47258d1282ef03642d88d67161e00bc0d48b2902ee07c41158b1e835316c42d98ec482ef1dbc0118029005e048408885b11ace2c3c0898af502ee3e6c57e80e715e6023c01e8061020e06a431486530c261a041898b2b1b6e2cb20d4c76314a905de5798b2704562c7c0f886a28243008c014802f0bee167c2fc85af0b3a0a5c14a82bd0f5a29c40d4812115e60d5c06d8177039e2c9c11587fd055a2c7a1abc76f052a16bc15e87ad0b62359c58787951662212c018801b0b661f1c1ab8b291f562cca0d4ca710b5e0a5415e87ad023206a40e48a9e83532bd457e81a903061f2254fc295052e07aa538c76f052a16bc15e87ad00520a5c0ac816315e62bf48028ec290970a542d782bd0ec62ccc425815902c62bcc57e8a5983923912425c5b10fce1f7427583b116511f1e3b780710062006c2d885b30aa21f1c1ac83ba8f8f102c2bc47b18b5e404a3d6c5af057a2bb23cac76f004600a42fb859f0bf216bc2d9859d052e0a543ca87ad01b605dc15e8aed02ce1ebe3f0812b0f911eb62d785b3082a34c23cac5f70b3e17e42ce879503d605dc0f347a58f4a1ea23cac7a50f291dbe00d8297052a1dba3d2c5af0b66118c23588f88f2b1ea457884d115d51e4e20583788f231e44282850716811e46592850316451dbe6cb876c8ecf397c20947659562233a3b1c29706f61d943b3876f0ec62d0c59c8b3f071e022c56447638ece1dbc3b18b3d166e0e2c1c78b3b14762b1a3b1c37b0ec51dbe3b787670eca0dec2d885b306a22ce23b7c37b052e3b523b3c5af052a0af43b3839b16651d9e14a87670edb16bc15e8ac48ed316bc15a8b328beb00cc00f85f48ecf0dec239476586f61d941c9839508e62b2a3b2c37b0b6216cc1a8837b167a0e842398ac68ec716c42d983508ec316cc09c81e3057a2bf40b18aec8eb700441b047519b66073c162473783f608522a6c54d03b6075c425454d8fb607643e4453381fe2502239c0fd01110f9e1d284f6849704ac54f4021898e1cdc014801908e6060409a87510eb611cc0938021003200a40c081350e6e1d443b08be70192025429981d707ce2f0c12583df0ec6153431e871f1b2e2d5a3b1c0190056139c2748219185914ce093853300411d8601084830eb71d843ad83c70ec51d4604d8095012e2fdc3b28cab03122fb2239c73700421d9c23982d31df911ce3a884730ed91d9e39b8095012e1d9c0d28b4d0246008406983e68a671d945f3853307cd1d9604d8095012e2fdc614475d824e0f9a39bc0d1019207ac5c281e4898f129c24e87ae81a71ec43ca402181a61efc06984c70ee200840168019012e0b4c7448dd905ce12e43e344c781a61d940eb80d1019206040f284c703021d940148019012e04d40938c20898f1d940eb80d1019206040f284970302026c04a80290032025c655813517ed034e26380d3005a0de4069802d098e36b426380d30042025401680290032026401580970f1a3f3c16787371cc60b2c74483ab1e5a04ec2d482fd05f606943b487ad0eba084c27d876e8f1b17342c8478b8492091c621476f94e21dba3c2c2cf12ad1dfe2d285a90a2d1d5625490d68aaf00e465244c78f22131c2ab82b2898f3f443c98785098e1dfa2abc02101a2034c0648a59012a00a400c8099012e2fcc17382cf197616943d285e105fa15bc77e81350f1a1e4c3c587550ece155c0938c2a8f5b025400c8099005609943d68218970b308c0504b4f9e5206925a6c2d91df9297e5f58a5e8f5b025404c85530f592d2e5a68b85169609145a74b85848e09245c24c158aa21eb6168826a8f4b16946aa4769803200a409a80d102a2025404b87a50f5a1da43ad814518291dbe04a8097034a026c6238c5f09d61dbc5ea4a71812a3e445384c05978a13ac5e84a71812a02646248c4f17ae29c46304bf38132025c5c9c2cf05911cfe39f8eaf02e92d365a68b83049a2e4a5f7c5510ce52fa62588bb185ae3d8a5ccc5e90a86) (q (ReplayFast.packedGroup 6 0x1c145ed83a10a5a13446028f2d17b127660828bd714aa03f45a2810517ae04045e189d9178e29e45e98a71045929e60808bc301fa2d140828bd701ba117c0014a718066033c1bc4a5587da0fbc5ea8a1917a52766048827907e21d124e0c15d09f508e613882450471244e22f84fa84631ad46bc823117a614041b3838f17b5212e0b4807e8ffb38045e247cd875e1f262688bd88f8f403475e8bc48f8300845ed47b180d203f406d47ad84e609e45e58ea917911ea61f88f888f4b0c7c6c447a1836a17e60d985f88f2b0df45e8805106f6021a3c8c3630edf141c5ed476d838606fc2fcc5f9177d1d8e07d8f89168a1d8c01e876889f705445df426597922f145e58265048a229a101c20303fe2f2410480cf01fa2f2c13282450eda0ea45ed84fb180a229a3b6c0331b591ade1828bcc8a57006c041404986221d8c1f780210a56035c5e580f100920d8435b840917aa19c47a689d88d6f03ec76183d188be2efa024c4eb00920c4435b86b113b22f5435f86330d7a1c143b18769168a14ac06b840917960f44296476981d601ea1e8c507178e01b435f86331c7200841f7806701e21a841e88b4501f6036c0d881cb0d7209d45e740d7979a1d945ec8d9517a23ae45e283110ec60fbc1828f0903922efc22f83610d6e1ac44ec80d717a914ae3b28bd91b2a2f44188876317ba001c2818f7717961af475c8705180a14ac2e98e6b17991d9607d835d081a11843b283b901111d960288d988ec70e241c2837d168a1d865ec8d9517a10f460498bd5000e0f445ee428d848a0a323a8c2c1057e349a260c09120b90a3e07f828f06f63af2147c28f01da3aec5e1428f97b60a041fe85090ea21c5c2b1868b142a0a3c17084c1179d1d4628483fd1c72392c1b18013091d1cee07681b90e051ce66db8bd4898309cc28283ff09821c0e28286c50df7024404786d397921b2e1618bc08d8b09cc032821d1c0a07bc0fa824317920afc16182c10a7506a628281a90d8300040058e108b0b024c1f68ea4801f2efc7c6800e801b2f6c003c6c10a060e1c13b80f107de019c567828d000e0d8c35e8e390e0a1bac369852d1a52158c2c287a1094e1cec3528f39098a1ae2003c27701e2140c1c383ef00ce003400383670d7a38e437586b9098313142b14007801a09dc07883ef00ce001c26086b8800f0c445e88013000e09dc07886c1051a090c28183870c5a392c381807b044a14b45a28bc709ce014475f8bc5048a328c5e446c18a060e1c13b83ef0d161a1c71c86c106ce184e25f85628bf33dcc5e045f79df6036a2fac7cd08ee1f522cecccd16ee058463745999ae6274a1abc16102ce05a460b427b84f639447fe425f85a21d420d7c1af049209145f141af97be091c63d412181ca0f641f687670149005e14a80170eda06bc2d885af052a0ad457e81210f62365475d8a3b1c2e0d5c3c885990ed22cbc27583e111c9048614a85af056a06bc57e868915e6048457684590f51048609085f4835f005c09085b3052a1db45138295002e1db42d782b503a617dc2fc824315da097c0d78ad912e218e471c86130aea1d243b18769166a2ca42ce83ad165618f61888f768c270a542d782b515da090c12f8ad9002e1db459789710c7a1b5407085af056a16cc26887b109120ebc1da837b16562ca41f78eee829706d422d814a8beb16cc5134517803e0dca12fc017052a385c3b640178b5e0a5415e8017024216cc14a86cb0f5a1e940bbcb310b5e16cc2464017852a1e443b18017052e0a541218739030216bc2d982bd027205dc3d6401784be03ac3b18017007a0a5c14a82430f22145c0528ec90c71145e2d782bd0b6606043b081390f5a06240ac8afd03922bca12fc763002e00f42d785b3052a090c12f82bd0f222cbc06f8a6d0c5638ec052818102721eb442581671661097e3b185af0b660a5c14a8243057a1e4439c818104be04e43d6425f95b21ce40c081778312061c57e902715e9005e3b1825f052a1e440bb825f0c2609542fa85b11f66005c0908297052a090c37d851707c216662d787948a2f03ac2d785b31f621c7c31e82bd1f061eb436a815908262bcc1f58ec282ef097c30982550bea16c42d986c50ec6097c30982550bea005c3b28ae502ee432c57141778aea2ba412a859b15ce2b5c2d88fb30b3214d43e3872915c2145c2818fa50f821dbc20a81768f8f2ba42cc81c703962b443068add0c0a125c55a4765852a048400b86130f8e090c06f87651f611f1e2d785b3057a3e0c3d68b2f02b22964579476584be0a543b287918b5e0af456c476584be184c12a85f50b5e0a543b2879107b61e5615e8b288f2316bc15e8b2c8ecb16bc86582bd165d16762d98764802f0a5400b80e701be2bdc72e8ad2802f1d8c00b81210b660a54121825f06ae1e445808adf0b3a1ce40c08189027a2bba3c8c2550bea1bee2d885b30d8b01741ac4613852a0d5a00bc01704bf0a5412f83578b5e426200bc295002e0d5c30984cf15c919c61eb8a028c27048414a82430ec616bc84c803f0b66167403c87390c5606040c48e3b027a3c4c578459d8b66058c7c187ac86af16bc15e8afc802f01842cd8599052a15d43b18357002e2bdc5808b091cba095401f8ad30bea2bec13e859d160e184c1d590cb0a2e2c147d283db0d8916762ba8b0904fa2b4c580876308c2) (ReplayFast.packedGroup 6 0x26f45ec400f80ea2f5c00780d517a60fb439c414182be2f62007c00f178601d4041c4cf17ad003e03a8bd701de003c1328bc70362020c0e381cb168a2f045e7808f04fe3a92077c0eb01de144a007c50101aa2f4c03a8bd7001e2d140248bc30f9a03545e980d906ed003e28080d517a601d45eb8265178e01940d880d90282003c1b98f69062e2f540498f910c7d05061328bc704fe08845e787610f420c92007c50106e22f640a08bdb0f920004007437181aa2f4c0d883a717a200fc32180930d6d0d961be8ee281ab01d45eb80d5177e07240a540d580ea2f5c06a814b899e2f0a06ac07517ae0fbc1328bc70106071c0e58b4517822f3c075845f0e8101d61b88bcb00ea2d140248bc304ca2f1c06683650bf22f64296865d0d462efc1e880d517a60eb43e3874481ab057c1328bc70296035438b43d197b601d45a28265178e033428383d117a6007c77646a386e22f2c03a8b4506ca2f6c1328bc7019a074475c8bcf178a365c13f81f1003e0f4411245f986e22f2c03a8b45076e11ca1b2c371179601d45a2867b0d7e0d94239452d8d7e0d945ed8075168a09945e380cd0e920214296801f07a114b603a8b4506e22f2c35f83651b221c1c5ed8bd1180a0e5c296436597b601d45a28265178e0dec1db83ad07662f645e98bd10a0e115c1b2437197b601d45a28049178609945e381b104e603b41b8837b075a2f4c28383fb14290f4628085071b1a2f4a1b8cbdb00ea2d140668749010a3af45e88c05003e26d446a83811b122f4a03acbdb04ca2f1c2fc80e7178607240e381cb177e2f045e782ad00ea0dc4351865b1b520014706862f07a2140453d40758bf203a45e580750e8b15d45ee45f98e8a09945e381b10bf22f4c283838f142a09fc5e7876101aa1e86709807e8bf309945e3874503621e845ea809312da17e403a8bdd0ec22f3c4ec8bbf12fe00c40a949d984fe0ab43a585011f2d1d860e581d1178605745df45f98f422f540498265178e1d140d880d90bf22f743e48bd90ec239dc4decf2d17a11d861328bc700ca06c431487611f411f261328bc707461f224b6c7a117aa024c1328bc70e8a0dec1d58bd902821f2603f86290c5a194c7908bcf03a2073c5df8bc108b23dec4de47a184ca2f1c3a281b11b420dec1d583a517a200fc0d48bdd001e1d861398760801f05041328bc700ca06c4701808f178207340e7800e83530a040d4474581b20fec1fb8bd317aa0c7c1ea400f801e2f3a38bc2ad179d1ade50c8bd48ac703b40748513978601245a240d5836207440e78bbf1ef603521e8c07700fa03ac1cd838f17ae2f446c78bd286e307240e38bbf1c3e2f02192c1cb03a2073c5e18745177d0996132822b019a00746cb8371064a2efa1b8cbc30396071c10081ff059905a65ae808482832f647c6816903922f0a03acbdb02822f0c0e480751f1905060b48bd900eb0dc40a08bc700ea09945df437187fa0fcc1fc8bd317ae2f54113c3ab1b4105062828281036205045df81c91786039c0d4837b071e0e6c1d08bd317a20dc45eb4141850205745e181cb179e0ab4113867b0e3225b203ac15d1786072c5e7860507fe05047c6855500c6144c075807517ae18441e885630e2e38e435b88dd07562f4a35bc45f06cd144e0e58bcf050618141ff81c71782023c0d886490e32144a2b1c1cb179e0a0c30283ff0a270f442b1432597b61adc5ee8b4501ce03645668e01178a00f4117822b0a02144c28a8df917a63c9419247459c462f0235bcb450d6e0ffc7008bc50e8a1d96516809117911d862ba8bca864b0c945ea46b784fa0ea22fcc0610502141410e86f3000a2b0a297c06f0042036a262c28107d6100c203856317ae2f541d080eb098a1612290c0eb0c85134620a8e9c823b09f45ee8271179604744ec43d18a0208ba1d4ca2d17910a365eb87c917850996115802f02a501261328bd301062f6c0248bd90eca2f5c3a48ebb1b32301400e801b1cde2efc22d822d0a4223fa13dc3ad14c23632132c04917b203ec2658bd701af0eb476a4083978e2f6c07d808317ba09945e58eb90112365c5e2837b00a2035a132c27b17a62f6c07d80891d760dec1d48bc501af301450b4083978e2f6c07d80d7179609ec5e9808301123aec1d48c05136a099213dcbdb00922f643b28bd70e922f44188838b0a0e09cc07d8d971d7600dc5e28c0503e214ba024cbdb01f628ec0448ebb17ae0ebc5e2804917a5035e5ed80fb04f628ec0448bd7075e035c5e9427b978e2f640348bdb00421a245df84590d6e37742ba824317ae035c5e9840b01063e6c3d88bc9179e071c0fa82ad04f62f02024c0490eca1d820a6c37b07360dcc18b8bd08107102c07d806901323f9c5e780db1d8609fc0e38bbf055a3dec041865b1c1a05340f8822281073c345ec83af0106007c4bf414d9d762f12005c6490e323852004c0090016053208ec0910a2a2f4c03380dd019e0334064811d168a03fc07d87b117ae2f0c5e583ef04e209143d08e04823b14545e98bdb01ba00f41c7807b0c5218c408e868d179609c4146411d820a2f5c08e83ef07e62f4c28a8bdc823b04045e1810517ae0374066803d0a02024456684d117a63c542fc827d17ba143c28983d102a2046c08e45f980c21d142fc86f289a304045e1810517ae033c01e8bdb07421da428082090c62))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc3a1421d80ea2f3c3028049178606e41ff8bdb00420354034800f01fa3a9c5e48e25098219ec077871917ae159429a87a517a901d61ff8bdb004201245e1800f0e7601d20ffc06517b6008403480010d161a1c7258f33044a40345ea81ef178a0c7c0278034829701240a541e380ce03bc1f581f703fe2f145e482710eda08820d4cbcb0ac6102c2038bdd17aa08b40fb81ff178a08ec5e441758ac60004007862d00fe05447c64147876210620a0cb45017f039c5e18563179603bc5eb800f179a02f61828e4480470e3c7bb400d83723e82004c1051c990006018800117a600241f584c48013002475a8bc6801309e45df8009055a008c5e7400980022f4c0068bdd0a1209e45df81c308be02fc08380bd0012391a011c141179600340078bcd05f60bb487b82ba801b05045e58279177e070c0008bd308be00345e080bf020e003c1fc80231c8e051c1568bc3179e0bfc080817b03c5008e018809300462f520a3c14117960fe413c8bbf038600045e9845f017e041c7158e4702ba29141568b4504ca2f3a0a0c56304f22efc0e1800117a6117c05f80138ede004a011c40907a9004e79a8a1306d100360008bd304f22efc03180bf011e06ec75a8bc7001a2f2c00985630a02117c1fd86490d7e28441b4400d801a2f7413c8bbf011e00045e980bf004600a400783f90282036c3d88101020a2d145e18bd702ba0fbc41f4141801a2f7413c8bbf0376023c0008bd300c602fc1f58409080a19245ea8bd70d7e051a009c00d17ba09e45df81bb011e00045e98063017e2f2c2b180130c921afc0a08409080a2f545eb8147862a117c0ba8360828300045e98279177e003c0068bdd1796117c014802301b6158c0dd80bf011e018c00986490dda00c43fd86030992125c232401380020fec5e9400d80022f4c75a8bc70a1209e45df8107004600a4007800d01ba03bc06d8bd708021cfc5ea400d80022f4c1fe8eb5178e142413c8bbf0376023c03180bf0c8e192470686bf0282051c5e5800d091e2d14009800506d20514701414784f22efc75a8bc702822f341568bcf00022f4c1fe81bb017e023c03186470dd614240078c0e828300045e983fd04f22efc0dd80bf011e3ad45e385090e9502f60008bd304f22efc08380230052003c06e80ef01b62f5c2008dab17a9000613c8bbf03863ad45e3802904f22efc00082ad179e02fc0a08501017a003c0a38bcb0e522f5c07784c117920b0c5e0808f043a07c43a88bc4828f02fc2b180bd028214042608bc904f22efc00082ad179e1b1404786ca817b02f45a283eb004600a400780db01fe06a205ec3eb04f22efc0118029001e02f40ae8bc30f52036a05ec147017a0fac0188512828f051c0d4c3f117ad051e01883eb020e030c13c8bbf0c52194c0a48dad075611645ec414180620de413c8bbf017e041c018802f07d6101c201840b045a2f545eb8bdd178e070c04980ef028e38ac1ba8bbf06f605040d48b44828f100c5eb80ef04f22efc03183eb038602fc2038bd501261bcc31480010062051422c837517b20e9c1d78bd10e4e2d12000c279177e018c05f8107006200041f5840708062f545eb81c3012603bc3248e470daa11645ec814706ea0dec1d3867117a1051e0008279177e0fac0e1840317ae03bc08380bf080e2f540498e4700c6191c375840b17ba14043094001806236b413c837b028e36a4317828d168a0dc45e3800117960f447c683a7051e2f421e8c56300fd0006017800f07a200021b8c28d168a051c6d4862f0cb638341bd80bf0a5a0dc45e580bd00010a3602483ad075e0a321b8c37b017e0dc403d452d93660dc60028222828f1db42968bcf06f609e45df80bf020e00c40118029028e05041bc8b450a023e340ae83ab17862f5c7cd80ef07e20dc2296c37b04f22efc05f8107006207040a383790a0205045a28f8d07562f5c1f880ef00020dc61b88bc70a2b14542bf43718d821d2a0a0c049075e05045e1400184f22efc05f8107004600a400780db0e521ec406e810117ae2d145e1815d036a051c4b58da9000218bc1b843d187a23e045ee428f8d422f6a006c5630a1232a45e2800d051e2f5a0d4c1a917b5144e03f837b1b59143e5ea8501143113161fa846587aa2f521fcc0230052003c06e80ef07e7036c2028bd684f3003c0aa40bf9d6a02fa0bac3890f2a2d12060c50f08c902fe0118029005e003c5e3827304f22f2c5e480bf1d46090205fcbc705022f742048bd508162f4c18a802307da2f5c13c8bc904e62f2c13f8bcf018a030405f81070062006c0148db505860afc5e081750cce38e46938bc503e2186401e8b450f2a1e421f6c28117ba003c20287ac8453141414082250cf61c642624025805e003c27d83f301de14040198063038600945e381ff1792024413e86470dd6158429a90c517a900960e180ef03de00ac012800f050208a4048809317922f540fc8407178a1ec406d8b4502022f0c112815d1c3a18a474142298502018c1f980ef03de003c35c86471c961bac11482ad179a303c5e743d187e60ff41fc8bd717a62f5404d872886e301e4192c3a117b50996034800f01fa0bec3e087c305d9088604882451c0905a607f808881ab003c13b80758f622f2a007c075168a003c1bd80d517a60364066816880eb003c03a8bd701aa2f4c06c839f072a) (q (ReplayFast.packedGroup 6 0x63b6800f00022f1c37d800701ba01245a2806101aa380a000c049168a00045e281f1000e037400780050c52387411180130cfa00945e582391792089413c8bbf0df60b0c4b781bb1781004e0008bc503e200143148e1d0446003c00380dd00922d1403080ef0df61bca002c001178a01245a2803d04f22efc00380dd019e01dc7c6815d17863e240a0806b00d22f42000c279177e001c0658049168a0004037815d17863e24039862902822f440028e0d002602440498bc906322f52009c00704f22efc06e8ffa800b001c13c8bbf00922d14037815d17863e24039862902822f4402e80050d9e04045e5800f1f1a037411282230a0203bc0a2801317b62f4c3818075074e401c5ee400580922d140a08bd1000e032c064800103de001401a806b062e2f4a039c00f00922d1413c8bbf00de001c06e80611c3a1bec37980ef03763aac369406f801e09e45df86fb038600945e58279177e001c06e80cf00922d1403086f30d72380c3fa86291c96001403f822506f60d7c280837717a5009600786fb04f22efc0038101178606d40828bd701ba033c0248b4500c21bcc7018629007e01fc0128bd107122f64034cf2d17a5003e13c8bbf000e03740248b45179e07040348bcb02022f0c0ae800f20922f1a034c00701ba01245a2806104f22efc5e781c1017a1ae472586f30c52033c0348bd1001e2f1c15690490e9614b4037850100e601ac7668bd2801f01245a280d504f22efc5e781c100922d14030800701ba02f437986290002003c70189c1178601ec7c4406980922d1401f800701ba01245a28001001e050403b8f8900d102f613c8bbf179e1d945e382ad0eed01ee0248b45000e0374192807a80df001c06e8049168a01845eb8f89020a2f0c0db8bca804b0e7c4254013800e037400940078eda035c5eb80c3017e2f4c0128007178e09cc0248b450ac601bc5e8803f072a190c36080930a1d01be0a58bc90132030c05f8bd300de00940038bc704e601245a2856300c2003c18b80bd0d72024c5ea840701b502f605f8bd3028636b40a180c3017e2f4c0128007178e158c2038bd501260dd428080bd0d8a2f3a0a5c0d717ae030c05f8bd3004a001c5e3827300922d142b18061012207d42608fa70d721404341862d02822f4418b81431ed2401c5ea8bdd0a6a08f20a1c049168a009406b8bd70c5a05045e880bf17a60dec1d38174828300fc1ca8768817b030c0128007178e09cc2b18001001e02f43a540d7817e2f4c201800f0a5e2f6a061c0bf17a601bc00783f107ee2f5c7168bd4817f035c06180be81df0004007814309f5035e0038bc70ede01245a2802504e6158c0778bda817f00940038bc704e601245a28563017e14045ed83fb01dd02fe0128007178e01245a28bdb0a0e1e243a340bd855a13ea036cdb717a5001e036800f000e2f5c7168bd5017e02f45e940bf800e2f5c036800f08061f0406d40bd800e2f5c0368bdb004a01245a2800f0042036c2028bdd0a0609dc3b6861a800f01b40128285001e2f6c01080db000e06a45e981e30459001e5ed8025081a0a14003851517a5001e2808049168a00942b1800f000e2f742048bd51d261af434684cf178607ac1778a3f05222f241218ca2804b2f2c0128bda80d70e243b4406993822f0a012c0250a0205340128021001e14142838bdd02da2f4a012c0250f0e2f340128069001e0bec7f882ec80d301245a2806d178e01bc5e9806b017e2efc000800f179e09fc0e080ef20920fbc4e08bcd17ae02f45e1402580d22f74010800f004a2f1c06b80da804b05040348bdd004201245a2800f1d3a00945e98e01178a02fc0a5402580420004007872906de0db45eb8169006e00946d3416980922d14010800f0e522f5c1d087690c621c1429885d3099612445ec4141828205361178bc6829701245a2838f007a0fac000800f00f618a435a891306cd05060348bdd00922d14007828101ae3a9c5e481411c4a3874314814b17a60ff4077414b80922d140a68049168a01fc03d803f04f22f447c68317074e0dca06bc281004201245a2800f07d6035c0778bd30e52101c5eb8bd50742161411481bf038a07d45e08bcf05862f22077c38f0c29035e024814080d300840248b45001e00245eb80db01de0fac205840917a62f5474980930d7a38e470680691e4a00f45e28fa5178e3c847128bcf17920afc16182c11a4d01a6007802100122f5c0248b4508122f542058bd31d261afc3198e3901260fac1d080ef0ada01a45e3876900922d1406ac03d0ff901a60248b450002003c790807f179e270417682ff1785012606a804917ba2f6c0108069001e052c1f940d581fe052c5eb408580a2365a03ac317063e2f445ea83930ce101265ed80750a0214145e380491f4a2f12024cbdb00ea140c5e98505178e14040248203045901265ed80750a02140c5e980d517ae14145e3804917861f340428f750a2d035607f827a80eb052c5eb807517a60ff45ed874917a20e0418883630d7a383406a80d7178e03fc034800f02d238945e440d7845e155403a80d70a3505a620a8ea681af2f6c0a58bd701aa03fc010800f09a103560a5816917ad01d603a80491786100c041407597b600840078075178e03545e580fd1d39035687980ff01ad01d65ed802101aa01245e181b900ea2f3c10e8bcb0ac6) (ReplayFast.packedGroup 6 0x32340ae8b9e80ab099c02a826a8deb237429489188de714a423d88f28ddb09ec22946eb902614a4417436d8ad20db428d443b883a04a42dd90650e5a1b6421d84eb0a3d1b8625283328dbb179c2f48abc8da70a7c44d46cf8bf615ea365c6cb097e2342365c8dd03d307a442688b10fba050446841e98d8207a2362c5b312751b0612480a08837136420d414183ae11b40a046a58dea1a9429c46bd8952129c43e46b7834e3242311c315134110d6194894708690fce7b9864483d307a4467401385ce2fcc00983f303be199c30841eb9efe188c0f545878b76396a107c0f7016907a60f4910303d21adc10785f90b0e107486388cc8d6f287425a8a24817b1dec05e40f18ef603c213dc77b04f508463bd8210851f1dec14742258ef60892351c77b1c5900263bd80088d2f1dec7cc45f78ef617da345c77b1e950a2e3bd828a8d0f1dec54146838ef63cf233ec77b0f7519ee3bd88168ccf1dec3e1465b8ef627d2169c77b05a50b963bd82e4889f1dec227464d8ef636d2323c77b1d1118fe3bd8fe68c7b1dec7cd46378ef63a8a30dc77b1e6118663bd8dd481b71dec06d40358ef600d2213c77b084d184e3bd8d7483d334c410786130c3228142a3833703d1186610785f9083a1864507861b215918661078d310bf2431a309c20f0c3104fe7dd813e8b0f281450f8613143507a62fc87111f5e1b6c2c38f3b03d1186e2a38541141918662fc8a31141228bc2a190ad143907a650781e91441185629188d68c270f1c19b8ff508c21d4c36e87090e4614da114c229210d0b5616a830c8c0b357424b8cb8816f02dc7ec805308a5130626484c08c030b9c34f45f98bd223622e1ccbf099e339a2cecda912e9166e20e85968b0b0fd44ee456d853e0f122b2c5431cb502e605c80788ac7112c08b456191b6245c292891c8a6716e42de88bc8a6316a42d285ab1ffe1472297c43d054e163c2ca8f5c8a5b155430345198962115228bc5a10b46121c6e7451587b21c7a078c09720d1038e0718c0901e23002071c0e301ca347a289cc0d0312333a204c5bb081102f6213845280f702f403d4425884a27b202ac0550431143e25c84b51445142617384fb859e0b12276cd4f13be342a268c78b000101de01d80e702c601da262c38309891326705846d10311316771803f158108462a98211015e3f6a260ce0b10661204510449f8b4a16a428c448f8d2e25e42a28aba88eb151c44f44658a4a135c27644638d4e26bc6f3445982be2d4a108c4f71e96084427f41f381d207ca21fc0df1f6d06f60de81bb192510e66488c7d09d6322a208cc3d131231da204c5bd0b6e27121fcc815156d08a62a38228844b040c11240d78962035a0e0c1b303810fce16b8a7c85270b5c14943ed87ea3e8a160c3ab058104762cd811c86cb0fbc1b243d181be27fa193c295064d0ea601c8a6c86e3056c4e8436f88ae273218fc183138d00b6016831e8633154418c4369876e14ca1b3c0f91e550b4e169895c86c7151c3b5433f8a8a10e2192c0e91e490c860ad8840863f00642e1431985aa24c2054c49f01510c2e29490b685f30c5c19084528583100c71742bf943612fc515428f859e3a22146c0f51e550a0607a906684f701646f44279848e2942132c2f90c01094e0718636838b0e0431e400b838a002a128c54f0ad20db4872411d8b4216a408e42498aa22a5a122c5791c0208f6524851a84770a6411cc54f155d08c62e690191c024132114c4ab0e2908962028f9880e70b540394223825610fa110c0a3095e35f4129421d8a962dfa101c46f0e6906be2258dc4835306a40d78be0827b24f409e4141828a05020ffccc3190605745c741f58b7a396a0f8c2cf152907ae235906483d3118c02441e3842a08642a88e7280070fbc00141c182c611d20dbc127025221c20b7c16f02ea23920d4c09d035e31e41268c8482eb3ea40b7832f11a905be68e8fa882db13ac03e9035067d05ae085864c82d30fdc7c3414d819203440f4414b8a8e150c55e4143822605fa09ac0531cf5035e06b81351546160c09a8a4d0a86217c43a849b08c2121c41a8a2303ae104464c4135826a12d452b413581ae04d425a872b156d04d62c1854310be21d423081350b810506093816b02de30ba09ac1d70822126c64c411d9e060dd2077c4b51221035e2c1885f0b82035c2a1849b08c21d7206bc6e114ad03562a88ef08197154414a8580818b15442c040c38062007c09a40bd890602f205fc4771051001e0038c0317f609145ff40bd88da11e45374091991a31640ac8b9e8107071c545407b80f620ac231883280ff1cf403f8c1902ce2d9203fc16102b62d6203dc477207901d640d8477104501ce14a830680df294c2ce406d8a96028c257825080d70d2422885a7207501a605981a48093107419b84ab086d009616985b31e09004e16b830a801f013477c4007800e34641248ce2800f09341238ce0800b073c4b34001800a2f1c13c8bbf0002001c7008bc5023a0ea2002c0051786001c00080cb07da020a002c001000e04045e58271179209dc5ee8273178e031413c8bbf00922d140028bd3001e18a422f8230801f001c0808bcb000a2f4c0008273178e1d8c3fe4005800209c45e4827717ba09cc6bc8bc6800300041fb8bd507f601b2000c00f04f22efc0248b45000205745e68e951785))) (q (ReplayFast.packedGroup 6 0x8840368431016a16cc0f884370a9e264c1a4806b024a16a42d084e1136a118421582130a661cbc24d840d0bb21ccc37884d2886f07c4036879f0ba60aec0f3854d15fe10ea1e7c61511fd07c621885d305721edc0f88aa11d410b362f585e9065a148c55640b5814202d207bc2a305d605f416640b584420f3c86c8467016a08e407b8436816b119c86c80b5086f1c0c0368533079e174c15a84370bd22b6c42d88ab014623a2233c0a108f910de2ec8f3b08ce1cb452190b90db211ec21b447d879e11be2a785b109663fca233c8b5113a22fc45b85e90a8a3d12218c0a108610f3e03680be877b36dc1e783bc887b2a0423e8842886310f4110846f00d61184218806d1112119a237c43100da1c8a218c43d00da0884218846108de01ae4c9834900d6138438e89b488df179c3cf843a84271bb4109443180da358c4eb8430887b1c0c036843d21b2119e42f89d708de248a21ec06d13ae4364218d017085e11bc372442f909e150c42d406d814201b220dc2b9060d081625f871680170ffc005413d8bce17a444c406d844201b44bd8ff118ce108c1948fd9041204f486c8204854b0a944d184af10d90a9625684ab10d5081610282a5113e106c521879d12bd106e20d88651306218a20dc29f133e04ac3a88467087a150c4b442a5926a24ac49684670ed5081610290eb0d32375c20d82a510b617a42a287108837290c47b85e90be50a960958001087a028c125c54511d1081642488b50a5a22ca036c06d040a211c257889e840b0814440824b0b7a126c2f7820d083610bc43f424b91d212bc42d420589322122036c79f00da22742de88a711562a6c21888a480db01b42e982b504420814230824b054a121442b8915053e17a46d181270fcd121603685d3056a0884102846104960a9410a84b7041a2c42152c215109222ec459820d01462fe2102c215040a16f479d85e91622083448a406d80da0a9438884b71bae215c7e087e6854b180443a406d917e01b4102c8490eba1f62036c5e90e221be46eb8461040a22d42f48849117622cc10684d900da0a9427882ab04660a741948123059e0b2c162879508a1081610288ba8497354439e42218496088424284b10a4e0284242c485109a233446c8543095e22c42fc87631f1d12161258221090a12c4260852785b21d82260c0a1090b149c110891b117a216447385e90b7a150c2578747090a3cea237c5d90ef21cb2125c6cb08de088412584c11f851d867b1830a89830b6411084c11ec6126c3b089370bf222c446c88d309b61e8a3b0c5f9133628cc50584770a863e3a009c2950025092e1108fc30d9617e442688b111b20a7c125854311991d4e3b082668ea312b409591068deb19f42b746cb84423f0c11085271236239c054890a89830884185447b841226ea237c2211f8624dc23785f91162129439c8f8e88df149c45e88a9123612942f485451f1d088623d846f096208842d9850a88df11bc35e82210d9611bc26e8a8d0ba6082437a84c121711bd62fc899d132226542a190ac8443174c3658ff1004e11bc39c84230412319c19486bd0dea088239cc739127e150c4a147398a8a152c50646f58bf23d82110c5f9133a249c43489910a8a088470d82850ea51bce466884d17322362365c46f0d951bae87587b889470b44176868288df128c2e9846f056a3fc4013854d0922079c7058ccc88df1e4c237465190222e7c1c78d388a5334ec1c78ba089473fc429485f10de9126625784a3134911be23f846f0846082485c846f1fe221d463385d30652009c44e8849093222ca237c65108de12143754651814214a43c888a7122a215c2f485450e723e3a296c0a30256000223dc6f30846082423d87a10f32233a23dc6f30ca2108c1048c671fe2153c3a8847b08ce09143d589950a5a288a3a8c6f30846082463383290ba63fc401387512172230a3a8c7510b6e1db47a747a1a17222d221bc7a10b1a10da3a8c4ad0ea11e868108dc911461514481476b8f4216543b547a196aa3d3a328c7930ca11d0615c8740847b08f42bc479988de23ba328c6510de51e560e78d768de73fc437947939cd21d02379c79311aa1e4c20486f30fcd1e4e29486ca8de714a4379879311e60a7c3cc479391621e4629488ba8bfb044c2fe478b8f26182a3c4c0f71dc91e1e1048abe8ef7137480c831713011d46255884e8ddb006c1a78751092616c401084f70b4e168437647798bd21c3c5cc8545113d134e2a684d28ddf1d9437747778f260eea3b6c72d0d22425c3b6476f94d223ea3b6cdf5086d1dae7a790170e5a1de452147658f2615e23b1c46b11a11d86765826a8ea710347b24751804213fc27c834f0d1507ee2d481fa8e9725444a784fe8e8f1f7429387e88e8b079c2a68ccc83f707ec27c47439b223d923a0c77500421cfe4c280cb044a01ca08acdd302291cf67ec80f307811cee2a389a88e7312bc47247358be212fc30a472b8bce10ea393c5230a8e239a391c723123110ee0f588ff110242b20f5c5230c2a065447340bf817e10ec47f87e703d623ca21dc5230c2a23d421d87e88e47148c48f46158a46240205fc0bf0a4615f2185c30b0c2a0c2c46a4719890611ac3f14717897223f238ac0210c6e0312383c34b0e0e0f02384c6590b811c1e02684508e0b105420b80da8e0711dc23588ee8df7) (q (ReplayFast.packedGroup 6 0x75600b84b100d716f42eb872d0d221bdc2f48461185e048c22a8e0b00d60d242be4121890601fe03f88bf00fe04843f5413580b2085a090c12100fe005c2de85d50e5a1a447e0885a8243028400b85bd0baa1cb4348870d00fe092447b407f80fe1f64090807f068617a400b8ab91cb1048603f82af026a005c2e982bb03ce333c0ea8120855f04d403f801710ce17a41df8543131504d61b5807f026a0abc1b685430666268a1b6c07f06d6005c09a82af06d90dae00b807f0bb61cb42f488bb0a822ae4387407f80fe005c2e982bb03ce153466741338a86227a098c1530cb1031609981310d1501fe05080c5026a005c2e982bb00fd04d616c84b11ec503162e982bb002e03141b581e7026a333a1b5c0170d8203142f4858b1cb20dac4b143bf89523962062c0c50b7a15042f4832b1e7506de0db87da818b005c1df849b01890efe00b854106db17a472c436b8a861b84410436387062e8a1a1c5450a8624a2185c4a703e901a60aa8f731caa03340e4806882fb15145bf41218242219a014c02902f908a623b8228859b0c2c2b0427981be09e2001c0e700050a860cd84490271097e2f48f42848b0184701422180ca187a109c061130d05b65f9865a807b00f40b6416b82ce05aa100c0f5151107c6255836283d738fc3414135826a0764405413590ee076c3e8412183b61f2a062c5db0e5a1a4437b85e909b210d44b9406b8a8225cc035832909361152060c05b06b102d62d6831d088a20e203fc48d1a9501b621289ea80d7396472d85bb0b7a120c3ff405f82aa39240e4830880ab11dc23589b0802f005c0358551152e017c00b806b0aa2088403f806d024a01542498349017e0de4397405580be01ac2a8801700aa16cc7a4849b016a0f3a036c05f00d601fc06580170aa20884010806d0422124c05f801b0182095400d824501b2128a060c349092615fc3fd8d970eed01b643a805f00aa01b205ec5750c1501fe0358221082e105403f81eb00be005c2d98551004210ac7a4821109360f3c02a80b5859a42b203fc0c10442105402f806b004202d4122821100fd02d603582d10442105c060805f0412275c20a80170aa200843a9856f047e1b3c05a821106921bb421480bd089a048c230851e8183088400b80b5017f0d244da40b590ea017c02a843a80ff0154395872280bf005c0358551004a017c00b806b0aa208844bb802100fe02d4700836d042616ac150849f043202fc38340b580d601fc14b82d100be005c2d985510442008405a80c11c4209b411f84271b2e02fc1e083bf0686193478540c1844201ac05a801700be032c7f8801b0696054c05f83c1009a079c2e982b50a9a31bc6188ccd02b6170205fc06b1fe20b4403f80170b6615cc10280d6816b01ac2a8805f0af101fe035855100be1602037c5ab0b4a3ffc24f405f802e01ac3c986c100d6088420a8ff1002e174c01082b500fe15d431b80b504020eac52483ad093e097c1098257047e017c213806f08a1017e02f806f9caa079c03785c080ff0b4420b855112ee3fc43a9823f017e359c10c804f00b201fa05fc551082e3fc413781351c42344400d807f83ce054c38440558e4e23942a18914802f07c403585510442008402a80cb00fe0844057801b0062005c06c812505da0b4a00bc22100d6008403f82110062005c02a85510ba61c54066848d0ddd01fe05f801780d601541108021002e08441288423048a031403540178e0601fc2b4802100d6030431b8055019607c416c8179002e397412a8dc3217e2d3a00bc06b00aa032c7f885d303e2030400b822100fe15a401086370812390c19581790aaa21d415a812105b618f423484310b85048616c818104860dec2e98021134e0b24298825706d6193401b848d1a86351c0908c0a840328b4115820104bd03060358055018901fe02a8a3700d5015603585d30e820884035802100aa0844018841507aa174c15a807f0182088403580210422105420b8485085607aa060c06b00aa02bc1108021042200c420a83d50ba60ad403f822d06f6119c38180c104aa0de42468d3b1a8635346848d1b062a2582122c2a3042503061bd89b51b1e0ec469d8d431a9a34243118ce880ff02bc2d8855106f6140426e8c6708460f9c3a483b10a62184c03f857501821c0c69d8d43174234842c28d0880ff1544122405580d6174c3a08221082a01ac0f8802100aa11f431b847b00fd11f602a847d08cd121611084150add11f61108415082e07c4010856f01b611ee27782eb0b4a183a233c06b0aa215ea03fc7350e450156110841500d607c401080550c6e15d4381807f1c02127c109407f9d2e01ac2e982b5044202d40bc83ab1492350c6748cb51a6a125c275890880ab088420b8415004201ac0f880db08ce3fc42e982b505b215440bc8dc300aa086412d804f00b206940e4848d00fe1702233c7031d2e088420b84150042036c7f885d3056a07c40bc84090bb21cb4233869119ca32b437584971221119e20488750656119c2748f3a88cf21d420485f1086110de2de85b9139d10c679d814b09d22972215c2eb02f907c60f885d305761c0c2468744842718dc12a825e83e31e4c035417d85a200c400d864702fa036a0f5c551004218dc333857a832b167c29840b58efe146c516825e80d70284035406d879e07ac0ca88e480d7) (ReplayFast.packedGroup 6 0x36dc68240779492340c1fe810519f609dc07f8b8f00c203e45fe8039011a040c66180dd019a0c347cf862d048a01dc0ff83778cee312a186c103198606ce0d981b5195e3dcc641428985721072127c851024e1f82099c2e70265062e25481271f82075c0c542358bce1252105c4290619031e31d83dd07be0fdc04980e112e2031c0ee820b046a0a24127437586f60ddc6ff837514d600c40a983c0835306a420d8466873b0e74252838f070e2df2252ccd707422dea23cc873122d09a614f82dd04d1118e26e85cd1c022602153c4a5025211e423186910db20a9c2ca90908a2f005c5a4439d873a2e0226fcdb72076137c86583ba89a3019c04983f50d7112ee2fd8a3b0b0111663b283ba87d3401c77f8578864f13441c0839b16f502762a383370eb208240658985064e0c6420685550466027429c86c907d10fee32986b508be0fec3ad868086af12ec0fe432190c20d5c22c832102ca2d8a22cc35708b22d5a278cc51172a056464344d199a20e3c5bc44838aea43da23ec52510b11116222817f0a7511de61c8b7d02b231ca1bbc37706ea033c53044758e623eb221ec3fb1a0510de1a480c509ed107620e8308861712e4185442f89b6097a08ec11d1bfe13da0c5c66b03151076750830688370004268824d18990f963ef83370fc10be610687d68187030c17c43c38a92083485d434d883a17142cb427b82f60b2a0dfc1bf038631aa019c27b006641ea196c21500e50c2e25f888c85d316f436982d2843f005c17482d30412087c2a08b4913550ba600b82d304122d7a0fad05b03e90b4e039806a8527028c1e38c1284970a7c2f38da2827f04a409f42298a2e177a005c283001500f61cd803c80e701cc00b82290ba6092c2a8829518460a4c15282e90cce2612125c017014208a6039822906320b9c4f38aa10c3615ac2748cf2845308a402a879f1ac62a4c45188ab0bd2161a114c05500e60b9c440869f0f3e10dc1968e5a80e7005c16986c100e608a412542d380e6015407ac88911da21d40a580f4849701cc02a824b14b903d62c3890680e703d403986c106561e0425c88e281eb015423e87e711ca2454241908e80e70b4c2e9832706320ae43ba80731b6203d431f424b950212ac5408843087a092a169c01700aa0b4c3cf834d0786179c44f830b11390b4e169834c845323ec11488ec869b22bc549891885a723942538474854b0b5c20d40c58b4e03145424035869e00d2125c12907c9088e1a6834505a5015602a822300d6004c21181328447028402a4133930a032c03ac4050add01560998017084601547ad8075054a268c4db85e90ac901d609990d90446015409980748447108c09980551eb6005c2eb872d085e237c5cc88f680eb005c03a88f680ab088c099824b00a904ae09583e48447092c21180171376088a1f2cfe91eaa1752111c2230e5a17542c485b90ea221ba111c6d904462122125c24b002e16f414f8df1025610ba125c13321b216f400b84770baa1cb4348899f07ca216a099c0bf002e108c29985d70e5a1bcc23f8133117212d445b41339ac6147c099870111c504ce28f801700d604cc12584f08a3f147c37488e28a3f01ac099854311b2092e00b84230a66175c39986f10ba61fc40e98824843b111c1804133802e108c2998d630266396c2f585e9121904ce00b84230a66175c396842f043a04cc455421d8bda0874125450796de10fa282c5ff04dd13c62fc86bd1cb111d62db85e71ca6396c39684f10a7a11d2278c8a70a962392003c09900420254003877289d3101430844d38d4a413a260c9e914020f1c4fe44b794b6276a251ce4902aa07244f3449fa13e29fa24ec909096a23fa24cc499138617144ea44998b8e172454e4485998232040ae8b8a88fb127425388e288f7041420c4469983640a2233c4d1188111360ed844c840f119c103853b088a050a233c2cb0856050a226c80d03ae21ea222c241085510ee16282ed08570b140e782ca835306a40ac8b4a883f10ac3ea43998732107c5b044359f2e29ac2bc44319722099a0fac1f513a510ae0ec880c8773432c6db83b887f3205449783f888533adc38d42ad991a34bc1568d06884f028c4044411892e2eda1ceccdb071233621ccc41102c6292a186c399061a0e8c1cb839d175110963928d5720c20d0a1cfca5f168e0e0c5338001073e0614612439f98660e0c61a4399861a0e7c1cc839117750e7e5d6839f1ac10f066508f8516d50c361e0830d07260e545de430d97720e6c6b742258d9e0c341128306883f26245b643338666352a1b6c36d0ee910266d88e2e82c334240b08c8287cf148432180df18110f3e1e785050a0e34fa1e7cd030a0634321e0cd651abe0e845d543bf85f6090427d436d98461cfa1b5cb89171a14d45c142bf8a1e0afa1a1cd5720ad0cce8228ba2855f0abc19983a107262e6a199cba3072a34da15dc651174635241c48d3c856f3e5c87b42af9a922e7c1cd8d32842f026404a826c83ab3fe45c7417d8a8a3962090c5511f8d01b620f806c80ff17a40be406b80d6048403f846b106101ae035812100fe11ac3ff40758b7a17a472d406b8242174c15b80750b7a01fc00b81e70bae1cb4348806b0bea075400b81d9199d07564cf880680d717a4035849b03ea150c3ef4075802e01fc09081d50bd2174c03a85430615)))) (q (q (ReplayFast.packedGroup 6 0xec4681843d1a02117c18883611c721ae414182751a1a15d467d412383a6330c03b80431a0e03cc73e81e481e7010c683809b171e342c079839b071e3404087ca491a0503ce07981d31986010c683810f0582342c28d83cf11ad043e0218d0703a6330c2028e2e81e700245fe809b171e00e40218d0703a6330c03b837b07560ec46858021082a03cc2ba869719f633fc13a8a0704860282079cd011a06342c1bd800917fa026c5c78d0d038a1afc31983a88137010c6838a3b03a6330c04d8e611895026e68480431a0e1d2468081d3198601dc091815b0866320c0e48d9b146a408c28c80f3032232bc0878d050136100430c8224821f00245fe83db092e28f2079c12303a6330c684815b1906366c03b81c9204600247b981ac8013074c661810f032e312c0ce819f0086341c03b8b1f01e62e3c0b3803b1a120b0468180090832100420285771a0a34346858cfb0a060c92004c1d31986043c0cb8c4b01e62e3c0ac8c8302ce34240218d0714b20b040e480951a16058400482ff1a1a18441e790471d6233fa0b0c0431a0e074c661810f032e312c0798b8f02ce34241608d03076234041888d0b06f60564641843d031e32bc0e4803b011e042c04a8cfb01d2084c791867b079d03ce0e98cc3021e063c0cb8c4b033a067c0218d071ff203cc1db8d0902b6320c1b68644821f074c661807703ca385c5c781d319860724641815902c1010e0218e170086074c661810f02c302c4625410f83a6330c5c78159014b069c641404380863404178810f01b20c0c5c781611e5a2ff40e98cc3021e0c0c1788c83008634045c7816102b2312c22581cb19fe029403180e5011a2c7c68582e3027206640cd85728607010c68080770109043e08784cb1a110b8e68683cf0015043e05281d319863c2405281d319860bc46418b1f00ee010c6808e09171e05646258eeb19fe018c5fe80e503ca06040c682e3195e043c1f88d9f19f2096405042f183a6069c661427987b2020a019cfb30065029603b80431a0202145c780a5048f0e8468540a5848e06045fe8077008634040428b8f007233ec0528cdd0cf239943b440a5848e06045fe8077008634040428b8f007233ec072805d075218ac71d8279014a33e41218e6c852304442b142479a1601dc0218d01010a2e3c67d8bfd01ca074c661824707420ea442686310c661a3436a83f10826028c0f382ef0521091e1bd8cfb008634045fe808d081a074c6618077171e00e412383a7087a07940d881cb07ce09d467f4247971e074c66181ff9a1205840b38e751895020e0728767014d010e03b804306f60e540448b8e80872ff4041804307e20f8407281ff04861d9c78941ff87e20f8407281ff03021d9c2ad41ff87e20f8407284130da21b5471d855b03a6330c6ee8303163e3bac67f8b8f00c202347508aab03620724657864902c2061c1418c4b1a1a0a842b9404381062e3c67d8bfd03fe0f8431c871f0086090c12341ff85e22e3a041cbfd070a006c027804d19ba312c68584eb03fe0f84022833d0106340c35983af068210cc684408383a6330c31c855b0302061c0418cae867b0f8402281d319860c4419e86af0d6a0d9422f81dd9ce2320a0e9c07703a62e3c0ee8c8302ae38dc625438580ee365a0eec1d3171e0774625816506ef34240ff83b702690a1e70b8bfc83ff01dc04441dd83a62e3c03b808083a701c40e98163189639540ff4135899e341a06ec1c1195d01de03b8d07019e03341f884cf198603ec30d8b8f17fa077409a80771a0e037474683a883bb0a1c68180cd019e01dc68384cf1986186c5fe84cb1a120f840ee4287819a033c03b8d07099e330c30d8bfd070a34141bb80cd019e01dc68384cf1986186c5fe810119f60a1c06680cf00ee341c2678cc30c362ff407d8b8f07e204d406e87670e3d0e1603b8d07099e330c0808cfb019a033c30d8bfd01f62e3c1f88135062a0f6414385150c7218d471c86ad139212d41e4437780ee341c06783e120063402178c62d07510a1e121824d048f091c1ee8cdc826b01dc68380cf06f604d46848391070a34047698d02826b01dc68380cf026a342c1c981dd9e5a340209ac0771a0e340c1c38d0a80ef03e407f8bfd171e0ddc21f80ff171e01dc0d98a49026906ce5c78d03030b0e3c68541359a0204161cd8d0a80ef040c66181b30c5e19bc3158e3b0c52198c1bb80ff171e040c66180f917fa041467d80dd00ee312c0c481dd04f20bc467c8cff0586381c6574077830a03fc03b83bd06ee1f7203bc62b1c7603fc5c780f917fa041467d8d05050e340c03b83a51a020f6c78d8a750086090c12384e719ba04d467c40779a0a0a1c03b8d02850f061468486290d6a115c4e44077830a342403b8d0d1f2e234428885e30991061614381851a090a1e0828cfb01f22ff40818cc301fe2e3c1fe8c4b044e0f020c2c103198606e406e810519f603e45fe80ff171e0ddc317866f0c520184006827504e233fc67c828703ba06141618cae850f041467d827506ee03fc5c780f917fa2c841438507193a0f7c3aa43fd8c5638ec0c4867f12e209e466e824307bb36fc67c43c19a060ddc066862907f619dc641437781fe2e3c0818cc3019a0dda03bc103198606e407c8bfd01fe2e3c1ff810519f601dc68080611f3e18b43508d0a86ef07fc0b18376861b) (q (ReplayFast.packedGroup 6 0x43e00480031896011c05d80790c52003c68283f706ba041e78c83fb1906043c67d8575079e342a053c00f1a0a07344f080a6802b02ec0408d01002a2e3c083810511a1041e0018c4b01023404023800f1a0a0fdc004837b00f218a435a8ee31a060eac0634015802a320c0018c4b0246041c0859011195d048e00a8c83021e33ec0918cf904fa15d46864123802a320c0878cfb010234040078d050006312c00480990aea34341418cff03a21ca46818123026e342468a8bfd07b6342c7be8f270389048e0018c4b030206243108bfc821f01dc13a827104ee33fc67c8d0d01323b8200ac00f1a0a020468080031896253401f8b8f002a2ff47fc8003189604240078d0507ee00241bd83ad01ca340a01fcda90c5e02ec0408d01001200fa040c0810e922e3c685838f021d02060918caf012e051c0e680810293003c68283f70006312c004807700c200ec07380790c521ad4356800d01b610142018d0d1a060c544e48a47096a15641e641478006312c0048c830e922e3c01d80e700f218a41fd810e8247003c68280031896125c0e0808082330e2c68540f195f2190206fc10b195d037607080e703aa2ff2052cff917f9026e31986d50ce1008e004874e801f003c6618135001e330c06e82270135003e0018c4b07a6340402380dd00ee2c7c0078bfd004610041608e2f1a060dec1db8d0b01be343405281c481bf10042b88e41137102965c780091581008e6838171014a037c00483d31a02008c5c78ab30c52194c34040df8006312c083810903b9008e143800f800603741e98c4b01be32bc0c3800f1476008a06fc3d31a02000c625800901be320c08480f10232340c21e868108be197435f8ee30702342a08cc22701b903c606f8c830006312c08483d31a02002403b8d070232340c20380f082330df41f780e58d02117c32e86bf1dc5037e08c8e7081bb3a5c09140c7899a3422053c003189607240e680dd1985003e007812281070fbc041400f801e341c0728003189601040638d03075e368468283d9014e18d435680df1b2a058206fc3af1b42341468380091a0233d425a881c818f341c0018c4b00820fbc0638d0101070f841be8082818f003c03b83b50115003e6838003189601040048b8f1dee340406383d1001e18a41ec8d0501be340c00484cf07f6029466140df874e3682063cd07048e2e3a011c003189632bc0c38b8f01be00246808ef702d6341c68482271a063f5c18883d11a1618a435a80231a1a15c42ba907680c701dc76a898e802b06d40018c4b0212018c0c4804101260024590894d0caa195c6d48e3b1c1e19b47be812f07b610b4680805107660d4c18780c70029026e2008077013606445c7409b8326340c2008003189601dc0cc86290c5e1ad4337809b030206244dc8bfc8137002403b81471a02342c0e28d0d0aea06e467d86a30292026a0a3c40100ee051a0ccc0e70006312c01d8d030012061403c41939a06064c5c780e70006312c01d8caf0802002403b841906f60ec403c81c11a0218a425a86b5087a3b8a0c9c40100ee06461db841882e336dc681414981da3aca09bc36f06363b42088cf651b22252206ac3af011102c61d78ede8137073c67f40818e922e3a02dc62d007f39dc685400f87a2037c7794003800600fc06a8d010136003c00480b106d2137c1f287e6807f0354680809b06f6003c03b8d0500b604440408b8f1a1600fc09b805300b205c45fe403f81aa340403b805b01022e3c01f8d0501360dec004818102922ff41e880df07b63bca0a4cd050012064c65784970fc9016e6418d050292016c684417199ba13ac53a414981aa3404001809b00120da41d58b8f1a060fd4262800301360eac4c7405b88c2003c02d40d58006026c00783b10163342402dc5e500f5004635a865306c200440a440038246341c03b805b0162064400480031a02003c03b81811dee2ff40d081930346035424640039986000c1488c828007026c1d38d03076a2e3c22f800280b7341c04d837b001e00240b88d0100b60ed41d38b8f1a06066409b81ed020e320c22f859d0d0106665c78d030012065c5fe83d10c520a441fd8c8282e305c47308b8e82e3003c09c80090302065c0b84191801e04e20b8cef717f9035606a867282cf3b547eb409b8136003c0b88d088137122c007c00f0136048e68480f38996341a058ce37171d003e2258d010136341c2168009001e0dec0798d03062202c40b38b8f007e048c559416780ee38da058c44b1a020f845fe80b102c3133c66140f3890e112c6808d0b01e60f5c18640f38012005c411400f8896340404d8d07085a002403b80f31a06003c6d08b8f1a0a0e5401f8ab307ae0c4c09140f388963404224809b1a0e0df40794123a05e18aa079c00900ee203c24883e117fa014c772835b0165026e03b809b1a0203cc76a8419080a048c1b48fd7057e43dc24841239a0634241bf845711a103ce04d8e971a0a048c6848d01001203cc6c9816102ce2ff41ed846b1045059e03b80531dca092473341619afe20b2091ce97090e342c6828009002e208c42283c7107903ce00485c08137112c6858017001217943f6408d871a116c021cb0307a100260e98cc301362e3c0ff800917fa026c5c780df00c202340218d0703a6330c03b80f303ca06c40e581c919fe320c091837b0756) (ReplayFast.packedGroup 6 0x22e205dc4b510a902e625a87e48127128404940b189021fca055c11b02a5029e2998498814b16a4103409b852a0efa049c54307c5020e2308342808b011404140738fba234403984bf11b901ce049904300e5024e46888b1053e0b6c6f184bf0d3a237435482e71bce2312039c8db00d6236c039801704122d24458407d8a9e01f2046c7110a5e375c1948339055502066b3817e80fb319c2118231062e118a03cc4db069901d612a857b00ea1602033c067052a308c03b823904222614065840518461bd4014c405005101de4c280cb080a38bc09989e680cf032c1b6855318ce0ae4524823080c7153c21b802680c338f42a78c6704620e9c18b84632099016e66c8cd507062e02025c6c1090e012c02d8a91112205044e5405b890e012c52085eb0e22375c02d8fc11821016e25a888e8097121c3f680170d82118402587cf0ffe16f441885d50e5a2e6440e404b843e11842dd85d50e5a1a4402580bf041212d4875880080970ba440140478a9e10da021c4ab066a1bf4232404185ca01aa01fc15716cd00f649c84f8804300843cd87710f8a1ecc14987be80770f3c27640238e16246200ac2f90fcd0046256812a801f1fb47e887ee801b3d9475c854f20761cbc19184588017169c27a8452801316842c84003801a330c01e80231a02004400583a51a0e003c68283d917fa0a3418b8057001200fc5c7837b0006312c01d80eb00f218ac7078181050232bc085812f085a005201ec009007e2e3c005837b0006312c01d8011004634041d28d0701d601e431986d5001e280c682402380160dec0018c4b007e2e3c01d8009004618ac03e40238006312c0118d090866002401f8b8f001e3414189800b00760dec685803d19ba003466180770d62383c19d83db17fa3b2c0c0818f01be3b42011c00b06f600fc5c78011001e341400483ab074e341c0118d008017002c68380a50021002e0078d0500163404189803f171e0024075839515660f5c81c862909ce1ab40f4850f19e9002e00883171b5a25fc6ff800d1986069c008803f171e292468380eb1a1a0fac0018c4b0076003c68280930012320c0e1800b19f609dc122400b9a1a00fc5c780eb0a0201840068cc3001e34140498041001633fa020c2ff1fe242c201fc0411a1200fc0794041802201dc06a403f94761d2400883ad08060034661803f1906072476f403f8006312c6848d010866003c6828313008e00441d68d0b072e3fe45fe83db06761abc32983708023003466181a70021005610083588023340c641845f007e00440018c4b190604240078d051a060c541fa8067001a330c04980431392005432a86c31c760fb41e58497195e012c0c0818f17fa01040558617048607bc11b824119f1012e0068cc3038e0dec295817e802b340c64180031896042400a40438006312c08480090d7636a4340403f9906340c0078d050006312c0048b8f007600fc0d98043139100fe4c78c8280472acc075809a8023000c6258c830212003c6828d0307ea00240118d07007e34041ed8bfd00223f5c07240438d761afc6d48633017224ca008c003189604240078d0507ea00346618009009634441408d9d030232bc68481bb06fe116c76880110c9500fe64180231a0e340c01f8bfd038600346618043171e3654684845b0006312c0078d05001224cc32e86bf02322722021c00f1a0a0024021808d1a11010e0078d0500120ec40318185008500fe64180231a0e003c6828d0307ea003466180031896002458f8367100a063c0cf819d195e06ec01f8cfb0e922e3c01d80e900b634241d88e2f080a0d6c28d8d0b1ec60b3202dc38d08b601e40088628807f0d9c02b82611c81008e0078d05001a330c1ec83d717fa340402b828d0502060465781bb0006312c084800f1a0a008c32a8665092e05ca011c00318960424681801580121a02006c1350372003c6828003189600240408d01008e0054063800d06f60edc1d58b8f1a06039c03c862d09a100360638015010234040078d050006312c01f8023014e2ff407083db1efa18e431a8e3b096a195c006805b129a01846818c83171e100c0e680b0814f031c04080a51a06029c68a8fd6814f00540018c4b0102340402381b9001e341400480dd09a238e431680a68047008c00a800f1a0a020468083130006312c02383f7037200240528d0301ba134402d8e390c5a1b0c1e4832f014f01e44e480bb171d029603b8ed480b700540078d0507ee06e4049806701ba190201fc023001e34140408d010626000c6258caf092e0c7c33486c702d20f6c1978bfd03820752011c003189602046808047001e34140048023195e042c0c18497007e04ba011ce7d002a0204680800f1a0a0fdc0dc80930012029c0118bfd01b602945c7806100b61ae2052c0230149036e07381d4804700540408d01001e34141fb81b90126000c62580e103120f6c01180f0814f025c06d86c1014d036e0408077171e059c0a440a7810234040078d0500123fe45fe83db103500fe327831e802b01dc00a803f171e029c05d8a631a0502ee22b8376814f0eb41db8d0308ae342201fc0bb0006312c0408d01008e003c68283f7001200fc082837b00f218a405381071a05029e1bd8003189601dc1d584031a12342c1b880211906029c06d41058102340408280811a0201dc0878ed51a05))) (q (q (ReplayFast.packedGroup 6 0x1ac03c80350652011a007c00f116d01e62308ff500f5011e1958713123a241446088f912420a7c2f48078806b3fc42a784ff1bfa13dc2d0878b006a0084075854f09ee1684307854f09fe3ee417580470e0a01ca023c54f09fe13dc2d08ff11bfa1e2c01a83bb00e500d62a7804709ee168401a404780a21d246dd8f64806b16c427f84f70b4e1e5a012c00f11dd008601080bf1f72049c01080bf1326169c09581250b62011c0f3893d02321e5c15e8153011d0086095802100aa0372010c54f004216043fb80ff024e3bec717812b0b621cdc012834f09ea02d408d8882804b153c0108737127a1fdc06680c909ee169c27080c50d1613cc0bf85ff0a750086093854f092600844bb8349017e1e2c05e872e80432a64010854f024e3bec23d85790ace04ac6b180250922082c07e8940804b23442fc8739215a0302010c54f024e3bec23d812b09260f546d68025025e083c04a80210182153c24981271df611ec15d8d9102221ec427f84e11ba203dc01a409580aa005c6c882bb1a7a352462e8c0d1f2a35141f7851304f1008604a80d3098e008402a87190f0d00962a781271df6049406f8025029904be092812b0579008604b81a5004100fe0518399073a0e841c3803f16b504ae0928712824f049403581268183030446841278b96037208bc54f022d04962a78aa50b4213e42d28dbf0a11048e0d4889d108e0504451411b88420ae4047411980b2220a08bc951129e13f2087c21505a502ee05d8220821702ec65441078176318a082c0bb1c09040669b83631a7903c6167873705890126024871281d70dec24584248093180c82182e7122100a648880eb005207a4024890e80db2a8480e40498b962a942e585df020201242a089f7106e0a9c53940498b96177c08085e91bb6118408285e90b96177c6ed846113e627944f6806d13ee3fc402484d901e227e2082c32b0c4e1c440ed86db105a20dc40f8049104d03c636b861d131900a601480f0820327ec53b82a7107503c6389890e805301cc01480f081e701f442a88fd028222e2078c54f0b623fcc05084b3154a16844c940eb81e203ac02a82090a2e265a078c06b01d6153c01482d31b7e1cdc28440298a9e049411d8c23130a032c33e8029042103ae10f890881d32da404480fb01fe35247fc8c0d1a7a3d9c4a78c5d1a6e144c02240e5859e0392073c685084d03962e582b901c30c1c308830902022fcc550866681bb243c25a8904818f0bf40f340c1896a28a205dc783096a1df2059c12904d102c605886df08c902ae44381d913d1028e2348476813b39cc137408f8cb201f2046c8cb10ba24942f3875480ef113420f4069802a075c5fa405380a601f403b8141018d014e02980bb00ed014e03b807d08da014c5f4806911e212d403b406980ee01f4034808d053e031a046c4ab078901a603b8ff5097e23b2029c2d700a639247b980ab058d014e04e8053011e028c03482490119023e4728215113e083463f408d80fa04ec4cc88de80d3014c71e88e701460274047807d00ee007c36088df025230740728a2701823a6c03940538d8202cc0518069013a023403e805302ea0d4464b4053803e01a471e8ddb0b42172c07380dd00b2289c02980ea81bb0c8470b808517ca325c1ed83b9193d02ce05180691c7a023403e80dd0d82045c1a883211bb602cc04240dd81460274034808d192e03746b5900881bb38f403e813b02de0c846ed8d970167172c07340a380d238f404e82d7011a3bf4017801b0062113c7628c9702de376c2e58e9b01ce365a034c1530946006c034409d80ee01f40a2808f80ee376c2e584bf118502362f282d700fa01dc2d782ef05fa0c140d381df03c238fc046808f028a027418c819f06b5027612181810b5e3aec04e80b301462d440ac800103360d6a059cebb01ba314c692818d150e3ca46588cfd03f219d468b40a3814609cc13a8e011a1d028e652803703c5023e12181811926322413a808f18fe3aec5b5809d0aae2f9204ec2631c81023e13a818100fa38c45f28e17032e390412e8b6b03e613c2046c1a7030201f410a808d18fe324c64482751c622f9470b819f032e063c78880b316d631b422a8c97006e03a404781bd02de0dec25e8642811b051425f88c30cce378203bc07d00ee23bc470809d11fe240c25581290bd2150c6ed85a101190276470807d00ee23bc45b8903053e0cdc09484d5114612ac070809c80ef01dc25888b7053e38f448088e1120617a4051807306b62ec445188ff0a4a0cfa051c4b11bb608a42d188ff06b6129c15488a280ef22dc03e8853024e01dc47f8ddb0b96238448384af0a8e092a03bce3d10a622dc03e822900ee228c47080a3031503be14f8337220d03ae8558e9b0182045c2fe84f881cf033c20b82990ff103960a2835f08e20dd464d8e5518c9038683786fe8187030c6d640df8c7a183a03fcd63002e037c7f2807f0e59037e43a80170dce05f42c1407f861612fc25c865f00fe2a3a06ecc8902b22e5a06dc39900f9035626b83c2817304a4127407d81721f8a007c07d065612fc2e980d51fa2178400788fb0b422524104813e81ab0354159407d897e03542a7848700e61d2c03e811d004a079c2a6839d1cfa0554389891f11861fbc1af814518e1016e193805a8013002427b40d5897e3c1c07740c7896a) (ReplayFast.packedGroup 6 0x13642a085e91d1d02960558e5701e5025602a802d001613642a08233001e025407b80550bd20b6c7ab804902160f1c0558e56812b0154016800b0a8208fc16880a90aa202bc13780ad014a1b04195800f012902be12d821900b2039a04ac0af017e025407640a585d60292054c1cb0152003c78440a98aa216040e5800f1c89029616c8fc50492005e01485f6801f005c00780730092029406f80a900a9005e14a85510b020a5405e8103002d02f614a80bd01a1003e4c28115052a15442c08295082a003c2b741159fe20402005c00b122d044600587208087002c02140dd8016037203bc00b00ed0236005808c8157002c055404b8016012a087c00b1239043600584788217002c2604107801604b2080c00b07f103f6005848e81ef002c52040f580161e9a079c00b13d103c6005885c81db002c49240eb80161e3a074c00b0f35037e00588ea81af002c45640bf8016232a057c00b1181029600588f880eb002c445406b8a4a01ca031c00b096d01560058920802f0ae416a400b80d6005c033801700ea01542e9800b1f72018a006c4b901ad002e03582cf002e01d400680550692153c81d81fb014a002a03ac01700d6019c050806b08de005a005c93d09c2002c2ff8444802f01d405780bf002e03d205fc2d30412087c00b8e530e5a1a4425f90eb137d02be1698075021e174c10f8249017e09241958209043e1b7400b80df0e5a1bdc0fa8017040a02ba073c26b05860692072c2e7172503865b88497174d02e605c87ae816b17ec2824063816a018a03dc07b0229034e03d8356806701ec019406f80f601ba068c07b13c5032603d8aa8810701ec7ff407f80f60c7201ec07b03f9009603d85ac802301cc15781010806030a006c0250ba601cc0068075004e010400b807504060cac01e80110cc223dc0be88a0807b005c03a813d1cb2216c2a28846801b00942e980d10042009c2a781fb00fe13742118c67007a01ac00b8fb9127a0a2c73681f7022e1dec11e85110ad20034066817f197603c2006c07b00e61fdc20c800d043a1c6a03fc0250a9e124c2e980d10042009c039805500d6005c1f480d301923af427a808300fd0326012854f01a2008402a806b01a636fc24983e9002e13dc3fb80f100f60bec13280c9088e352a069c2990ead0346069802481930094039846101a20322012c02500d5037e7a78598804b01cc23f82d30412009410f82052172274a068c0551d7a03fc3a140c9866614a41c583a31739012606880490191034674288fc812b179c04a40c9819201ac48740c9921e087c0648067014203ca064c90f065a01ec121890f004a24444f1849b01922a9a04dc07b0a15025604d80948193005c82d8543129600b452740af829629748278a6480f702bc0bb85af0b6601ea05fc53f093d02be2d782b8812b1c3c2f9874d0129026e2f986990e1e1d3434d85bf09ae1ed484a8c2f05ba0ac472b8235021a157c2ae815708ba041a014c02900eb0094035404389ae136c55d40298052172c04d40298052172c48b4029815e172c47c8905053e01d419588eb0b96173c48e84d70b6a180c19b80430b3617ac01440af8b96230204dc041006901d62e5807a80c301d417382cf00c22a8417382cf00ea0a22030c061054901d682182fd1fa1018618280e0804b0b9c0728aa4801f0b9c0b6901d00da1a1a006c0e9057500260168009015e0184114832b00a601d401a8285001a02fc104809b00fa003c012870d0ada1a54470885301ce228a04dc02d01410036016854f03f6002403a800d129225942d0809b0bc10036057841500120184006832904520824195805308c201f43498024815f01cc03e800900ea02bc17d80d0815f153c00480c900ea1d2c02986c500c210d414c802d0bc20aec2d08419129213dc6d8893d015d0346064800900a600b42a7807503f616c4180844712b613ea064c0090916014a01fc07d007e01ca004c54f0012032403a802d128a0acc2f283b108f503263c68075005a25f401a829a817f153c27f83b112b102be2b1813080eb01d403cc0530f7901d6016854f0b0215ec202803500ea0ec4633856e80eb0184016803512a50106033806b01b900b606282d100ce154c06f84f9147200b402080750ef616942e68079062e25fc76b857f04aa10ea03cc06b0412146c2aa88c11196181c492407581be00b4020855309f203141688067023a01ac03c80af092602fc03a8593058902fe15a84891a6226b448e40af85a2154c01e84f900ea07aa03cc067005a0314858856f0d1e42c420c897c808302bc115402d8aa6037c27c8e01005a037c4c980be805b037c51c8079005a09442e68e3d1e5a1472016ca3900ce031401680af04460944020806705d901e606f8a39068a154c01e84f9018a0b440338079005a0844326817b00ea0b2a03cc0df14720d144c98553007a0314168806701d642c417680d10c9a01e406440eb94720d144c98553007a0b442d88e3f0c8e08443268079023e17442d640df818a019c2d080d30b220fe2069c06700d503264ab8041819a01041fc40c580ce0306035871301b902fe2d884b30a1502f615c8474816b09240104095a12a0ffc16e829f0d561a6431282f305ea43ac6e680ed0372042a03cc2d109662fba023c0790e26011a03cc9f1097e27aa023c06b13dd00d60108ff1024a)) (q (ReplayFast.packedGroup 6 0x253c2ee844b088200fc796831700f6085401f840b00de3684024807d0732028c021857f004a12e4271807f00460dac491402781ba014c243800d1bfe00544a7844b005600b4013830500120d1c0a9803e804f00ac01680d9004d00b606e8053090e39f2015c0dd001a014c243894f08961b040aa802b0016102406d402b81ba014c243800d002a05546ff894f08961b040158e9f007d00ae06e805302aa121c0068dff129e112c360803f1b62009a014c93d007a0a2a00ac015002f0374029800d088e034200ac09301ba003400b87490016002406e8053090e0854006844b0d8201045d18ceb002a01a40ac86b7199d005e06e800d00a6121c4a78fcf1bfe00d2006c0dd00a6121c0068f67010e28ec044847316d20074067801708a6184c013401781ba014c243800d08e612ea006c0dd00a6121c360800d0b42172c2e685dd06da00442fd85ff0092112427b805f042a01f402e8062802301cc008400d859e005c06e805300922a94006401781ba1b040298487008e005c01580291b42030c02480d9005a00cc0a184528057037400b80530bc2121c36080c7060a36c4036802b01a2009c0ca851d0b4e0322015ca2d00f2020a00bc0dd0d82014c243840901ba014c24386c10ce6012c0618047002e037402984870d82030c03d80d10ae20854034802b0a3601cc242807c8097037402984870d8236c42018405002e00ac28d807b01a201cc10a806901022e2a016c0dd00a61b046d880d9090e01242218d7701ba00cc6d08ead005a028c04640479caa1084229402b81ba08bc04185a7210500a6016802900aa3582014c047005200ac5d7402d8096010c016805b1749012e0258bad00c22eca02acd6900aa2eea023cba9192a334c0ae807c806700cc02380670052015c5b940679ab6125c65b4047808600b4070403380661814023806680e701cc06e404b808e012c6ac4035806a2e7401a808b1a79024e7e780dc811b12e43af408b808634e2040ccf700aa33c203fc4e50482143412c857880f7002406e40798b5610ac6bb82ca80ef0cdc1e380930d9214da036cdb10185018e5c38c7d02b2311201ac063006a016c5cf406380c62e8a033ccbd092e35b202ec4b90045015e24b8bb480a3001c4aa400f801e3502020cc5d008231546ff8c57006a016c5ac8c5901fe022a020c02d005631645358c56806710445ba40219812347c1268ce6802732340ab8cca801f125c659400b81ba002406e800b0b9a177c52480dd001e002c2e68355032a01fa007c0dd001617341a58e7d0036376c0a88a491f9e015c028805d003e007411582b30a36260418c85750ae237443628032801701b4005800701d9002e036804100160b340078067017d003e16680210bce103419480df01ae386c078400b8bce01b408783290692002c26b800f01fa037c2538012801f0104036800f017d010603685e7081a0ca403b82cd01be00840788e1b0082035a03bc06d081a0ca41a4800b01be1b042a384a701d60bbc30185e701e2023403b8e1b05c20b7c7ee873b013e1a9c261810505ed01b6036807380e601ac03ac901000e12fc48f407380121272036c3b100f1018e0258d4880c30df4039405b870e01ca02cc40f00e501561c1807280970e240394047872a01ca021c3a100e500d61c78072805b0e4c039402b870201ca014c39b00e5009e00387f88043001c01340199202228c06a88fe802f016c0394013821a3a3a003c013000e032c06040138026172c0148021008d004e0508aa5006a1c4c01540079fe2001c175801905a200b400b84ef0d8205e4009829d0b4a0b2430682330aaa1c4c02a80490bd6043c0058043014e041c8358538802f006400382eb002e026c168855105d6126c01680cd1fe215ec3a985550466410c08780550086018c12f4019800e012c00c85cb0bc201b4159404b806a011e050802b81ee01542f480fd021a044200cc00705d6005e2ba8610800f3fc4003870500e6011c00c8551018a026c02587f70af603e42aa8c15016a08cc10480172086043c02a800b0a4a134a00bc09b0aa21fdc07c80b50412305411982d1013a15ec2aa80ff0206126c06280731fe2182400b82c31bb60adc02c80af00564344030842f1125018623e84d280b301cc0c0805906a20e7c03d8e8680b31124223839e809715d424180170c21011e1738061203a13a430c40198e260062015c885112a225c43c80b10fa5006605080070e0a01cc7f8810f00aa00d407b800b0a4a043485e4007800e03141688120800f026404b80e5214a006401580070412086c004802100aa03a407a832b0bd215147b04033842a01f440281af0245005e05482db001e15441688075002e01542f4802d00161504080809b05d6092424d80a50066099c13684311a221e2400d82b5029e023a019c09b0936092400585410412011c2d585a5054602ac194833100e6012c0198450808f0b44040401782020b442a88075008e099c14b8217002d011e03a80a905b6003c104810105d600a402a802d00c617a402382d1001e02540a880d304320ad402c804f011d0256151827a808f002c19580a503e2011a040c081059501d6054809504ae0b0c03a802d05a206ac00782db00aa126c03182850bd2361c05f401785d6005a03ac02d00c6003c02a85e905b603c43aa80be808f011c3aa80748157) (ReplayFast.packedGroup 5 0xa809300ea00040a9802f0126055411680d900620de4003856f00750006049801f0002008c00484bf002601f445b80b311dd00060008003000e01ec00c85e7000a1b0419584bf001d001603d8181003e090c124802906a205bc5cd80050542068c7738c9d180d00166458b9b18aa056403e4001803e00040268dbb147601446cb40018006002c0028000801701ec70b804f042a3ae416c81e2800b001c013800d0056071c2d289a6800301f403d801f1476001470b8e0903021b0400583af000200446638cc9008a2fc2000cc570002011462a401182ae076c21c8020801701f400f8e09002e05bc6458157198d000e00f800b00460074049801116d23fe423980891c1225440438a3b0092038c066801b000a05fc003807b045e06fc0128003005a019402c8cc50b8609fc02e824302090046049801f0016008c019844b08920042019c01d011d002e09c801d0172002c618402d9a560184696400d804a0032015c5e101b900a61ad80dc8017002c2a6402780163b6a012c00b0d1d008e24380dc8043002c464401d8016079a009c00b118d00360058ee8800b001403e4009800e0062002c00500122e7a002c005199600346a3815f02ca32347198c58801b037400e8005090e00840098c59009a289c8558d970226033c006804880430374005801d090e385c0028ccb1c663dcc62c81a503b606da00ec0051ece021c0448c59003603340a88012800b002c07d8e171cc21a247f08ebb1b2e021462c8c8d19ce007401b8d3302b604246a383af03ce3b6c69c822b000a0c440018d2f055a02ea004c00b01ba01c40118ccb03ce06040128c09007200247e7822f0006008400580dd1bba3c241ad81c903360242010cc091a3e09cc1298243042a0082012c00b03ce067c0cb819d07e60242011c07102c61bec72a8c58803f179406e4019920e12d402440158566002e003800b040a23b2005c0dd003e002c0048007002a032c4c2840d0aaa012403b86e2802b0374005807d02520064255800900a6118400a401f81ba002c255807d025200240298461117e03bc48a400b8016001c3b7401981ba17bc2c7858d1f7e014a00bc94f147602240438c5518b2033c00f806106e6315a00ac79f0d99003e00c88ff00d62402006c3d5001d002e00b80dd004a00540298487001a009c0118a49032a1e144a7800b0bba112c22080830a3600b433d80da804b008c01681548047008c7b981531c92006c018828e80470374013800d00a6121c00a894f0bba111c22584410d82008c063830500da2fcc0ca8029004a374403e80b70245008e06e8007004e00340298487002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24995 : (runProg 6 (evenMask 217) (s24995,get4 s24995 0) p24995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4805 u76 76) u91 91) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5648 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),(R Z6982 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z5006 u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5778,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2260 48),(R Z7213 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3521⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1643,Z6318,Z1643,Z1643⟩,⟨Z2613,(R Z7589 u28 28),Z2613,Z2613⟩,Z3787⟩,⟨⟨Z652,Z5306,Z652,Z652⟩,⟨Z1821,(R Z6791 u116 116),Z1821,Z1821⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R (R Z4158 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4853 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z5678 u107 107),Z935,Z935⟩,⟨(R u57 Z2091 57),Z7053,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3326⟩,⟨⟨Z263,(R (R Z5063 u20 20) u84 84),Z263,Z263⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5813 u107 107) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 Z2356 62),Z7283,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3609⟩,⟨⟨Z436,(R (R (R Z5188 u20 20) u84 84) u117 117),Z436,Z436⟩,⟨(R u65 Z1700 65),(R Z6411 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z7693 u28 28),Z2665,Z2665⟩,Z3833⟩,⟨⟨Z695,(R Z5453 u91 91),Z695,Z695⟩,⟨Z1837,(R Z6844 u28 28),Z1837,Z1837⟩,(R u121 Z2955 121),(R (R Z4325 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4890 u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5712 u102 102),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2164,Z7083,Z2164,Z2164⟩,Z3384⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1484 93),(R Z5865 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z7409 u116 116),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,Z3661⟩,⟨⟨Z493,(R Z5250 u109 109),Z493,Z493⟩,⟨Z1738,Z6650,Z1738,Z1738⟩,⟨(R u62 Z2777 62),(R Z7754 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3876⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1870 u116 116),Z6885,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u57 Z3030 57),(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4926 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5746 u102 102),Z1118,Z1118⟩,⟨Z2242,Z7147,Z2242,Z2242⟩,Z3437⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1563,Z6074,Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R Z7510 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨Z555,Z5275,Z555,Z555⟩,⟨Z1787,(R Z6746 u116 116),Z1787,Z1787⟩,⟨(R Z2848 u56 56),(R Z7810 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨Z798,Z5592,Z798,Z798⟩,⟨Z1937,Z6905,Z1937,Z1937⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4830 u76 76) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5657 u102 102),Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z6996 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3255⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z5011 u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1196,Z5788,Z1196,Z1196⟩,⟨(R (R Z2289 u107 107) u112 112),Z7244,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3546⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1655 u128 128),Z6346,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,(R Z7593 u28 28),Z2632,Z2632⟩,Z3801⟩,⟨⟨Z663,(R Z5431 u91 91),Z663,Z663⟩,⟨Z1825,Z6800,Z1825,Z1825⟩,(R u57 Z2941 57),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4863 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5685 u109 109),Z943,Z943⟩,⟨(R u121 Z2119 121),Z7062,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨Z270,(R (R Z5068 u20 20) u84 84),Z270,Z270⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5826 u109 109),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7300,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3616⟩,⟨⟨(R u26 Z456 26),(R (R Z5211 u91 91) u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1712,(R Z6538 u28 28),Z1712,Z1712⟩,⟨Z2680,(R Z7716 u116 116),Z2680,Z2680⟩,Z3854⟩,⟨⟨Z701,(R (R Z5459 u91 91) u102 102),Z701,Z701⟩,⟨Z1848,Z6858,Z1848,Z1848⟩,(R u121 Z2962 121),Z4505⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R (R Z5717 u102 102) u107 107) u109 109),Z1082,Z1082⟩,⟨Z2175,Z7090,Z2175,Z2175⟩,Z3390⟩,⟨⟨(R u71 Z318 71),(R (R Z5121 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6010,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u47 Z2427 47),(R Z7446 u28 28),(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3671⟩,⟨⟨Z515,(R Z5258 u102 102),Z515,Z515⟩,⟨Z1752,Z6716,Z1752,Z1752⟩,⟨(R u62 Z2790 62),(R (R Z7761 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,Z6889,Z1893,Z1893⟩,(R u57 Z3034 57),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4954 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R (R Z5753 u107 107) u109 109),Z1125,Z1125⟩,⟨(R u48 Z2247 48),(R Z7165 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3449⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1589,Z6098,Z1589,Z1589⟩,⟨Z2573,(R Z7527 u28 28),Z2573,Z2573⟩,Z3753⟩,⟨⟨Z564,(R (R Z5281 u107 107) u117 117),Z564,Z564⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,⟨(R u120 Z2857 120),(R Z7825 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4080 u102 102)⟩,⟨⟨(R Z808 u112 112),(R Z5606 u102 102),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1950,Z6924,Z1950,Z1950⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4839 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5663 u107 107),Z909,Z909⟩,⟨(R u48 Z2041 48),(R Z7020 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5794 u107 107) u109 109),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z7255 u28 28) u116 116),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3564⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R Z6363 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z7613,Z2656,Z2656⟩,Z3817⟩,⟨⟨Z682,(R (R Z5443 u91 91) u102 102),Z682,Z682⟩,⟨Z1829,Z6813,Z1829,Z1829⟩,(R u57 Z2945 57),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5696,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2149,(R Z7072 u28 28),Z2149,Z2149⟩,Z3357⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1364 u28 28),(R Z5831 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z7349,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633⟩,⟨⟨Z473,(R (R Z5218 u91 91) u117 117),Z473,Z473⟩,⟨Z1724,(R Z6554 u28 28),Z1724,Z1724⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7737 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3861⟩,⟨⟨Z705,(R (R Z5464 u91 91) u107 107),Z705,Z705⟩,⟨Z1855,Z6865,Z1855,Z1855⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4911 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R (R Z5727 u102 102) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2186,Z7114,Z2186,Z2186⟩,Z3417⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6038,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u48 Z2472 48),Z7461,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3690⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5264 u102 102) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1759 u102 102),Z6727,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7777,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5495 u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6893,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R (R Z3069 u91 91) u107 107),(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z141,Z4981,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5760 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2251,Z7195,Z2251,Z2251⟩,Z3498⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,Z6150,Z1614,Z1614⟩,⟨(R Z2585 u58 58),(R Z7544 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3762⟩,⟨⟨(R Z620 u29 29),(R (R Z5288 u109 109) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1813 u107 107),Z6771,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u120 Z2907 120),Z4116⟩,⟨⟨(R u1 Z814 1),Z5616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6936 u28 28),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,(R u62 Z3191 62),(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4847 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5671,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7043 u28 28),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5053 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5806 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,Z7273,Z2320,Z2320⟩,Z3570⟩,⟨⟨(R u65 Z424 65),(R (R Z5182 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z6386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z7641 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩,⟨⟨Z690,(R Z5448 u91 91),Z690,Z690⟩,⟨Z1833,(R Z6839 u28 28),Z1833,Z1833⟩,(R u121 Z2949 121),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4878 u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),Z5707,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2159 u58 58),Z7077,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3375⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5855,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z7375 u116 116),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3645⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5236 u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1730,Z6610,Z1730,Z1730⟩,⟨Z2741,(R Z7749 u28 28),Z2741,Z2741⟩,Z3868⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5471 u91 91),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R Z1865 u116 116),Z6874,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u57 Z3020 57),Z4583⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4916 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R (R Z5739 u102 102) u117 117),Z1106,Z1106⟩,⟨(R u47 Z2196 47),(R Z7132 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1546 126),(R Z6062 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z7472 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨Z548,(R Z5269 u109 109),Z548,Z548⟩,⟨(R Z1763 u102 102),(R Z6738 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2838,(R Z7801 u116 116),Z2838,Z2838⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u48 Z774 48),(R (R Z5504 u91 91) u117 117),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1928,Z6897,Z1928,Z1928⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩⟩,⟨⟨⟨Z163,(R Z4987 u117 117),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5766 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2255 48),Z7203,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R (R Z5155 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1634,Z6298,Z1634,Z1634⟩,⟨(R Z2608 u116 116),(R Z7568 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3778⟩,⟨⟨(R u93 Z628 93),Z5301,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1817 u107 107),Z6785,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R (R Z4146 u20 20) u84 84) u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5627 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z6949 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126),(R (R Z4780 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4807 u76 76) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5653 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2010 71),(R Z6990 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3211⟩,⟨⟨(R Z189 u76 76),(R Z5007 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),Z5781,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2261 48),(R Z7217 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3524⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1646,Z6322,Z1646,Z1646⟩,⟨Z2619,(R Z7590 u28 28),Z2619,Z2619⟩,Z3795⟩,⟨⟨Z653,(R Z5308 u117 117),Z653,Z653⟩,⟨Z1822,Z6794,Z1822,Z1822⟩,(R u57 Z2938 57),(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4857 u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5679 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2093 57),Z7056,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3337⟩,⟨⟨Z267,(R (R (R Z5064 u20 20) u84 84) u107 107),Z267,Z267⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5816 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 Z2358 62),(R Z7285 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3611⟩,⟨⟨Z440,(R (R (R Z5189 u20 20) u84 84) u117 117),Z440,Z440⟩,⟨(R u65 Z1701 65),Z6422,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z7698,Z2668,Z2668⟩,Z3835⟩,⟨⟨Z696,(R (R Z5454 u91 91) u102 102),Z696,Z696⟩,⟨Z1838,(R (R Z6846 u28 28) u116 116),Z1838,Z1838⟩,(R u121 Z2956 121),(R (R Z4327 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4893 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5713 u102 102) u117 117),Z1076,Z1076⟩,⟨Z2166,Z7084,Z2166,Z2166⟩,Z3385⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1487 93),(R Z5871 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z7413 u28 28),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3663⟩,⟨⟨Z499,(R Z5254 u117 117),Z499,Z499⟩,⟨Z1740,(R Z6682 u116 116),Z1740,Z1740⟩,⟨(R u62 Z2780 62),(R Z7755 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3877⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5479 u91 91) u107 107),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,(R u57 Z3031 57),Z4701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4928 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5748 u102 102) u117 117),Z1121,Z1121⟩,⟨(R u48 Z2243 48),Z7153,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3441⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1574 u29 29),Z6078,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2548 121),(R Z7520 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨Z557,Z5276,Z557,Z557⟩,⟨Z1788,Z6749,Z1788,Z1788⟩,⟨(R Z2850 u56 56),Z7811,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R Z805 u76 76),Z5596,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1945,Z6906,Z1945,Z1945⟩,(R Z3120 u128 128),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4832 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z869 26),(R Z5658 u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u71 Z2022 71),(R Z6997 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z5019,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R (R Z5790 u107 107) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7249 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3547⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1656 u128 128),Z6350,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2634,(R (R Z7595 u28 28) u116 116),Z2634,Z2634⟩,Z3803⟩,⟨⟨(R Z678 u30 30),(R (R Z5432 u91 91) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1826,(R Z6804 u116 116),Z1826,Z1826⟩,(R u57 Z2942 57),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4866 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5686 u109 109),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7067,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3352⟩,⟨⟨Z272,(R (R (R Z5069 u20 20) u84 84) u117 117),Z272,Z272⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5827 u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2365 62),Z7301,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3619⟩,⟨⟨(R u26 Z459 26),(R Z5212 u91 91),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1713,(R Z6542 u28 28),Z1713,Z1713⟩,⟨(R Z2687 u56 56),(R Z7733 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3858⟩,⟨⟨Z702,(R (R (R Z5460 u91 91) u102 102) u117 117),Z702,Z702⟩,⟨Z1849,Z6859,Z1849,Z1849⟩,(R u121 Z2963 121),Z4507⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4908 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1086,Z1086⟩,⟨Z2177,(R Z7097 u28 28),Z2177,Z2177⟩,Z3412⟩,⟨⟨(R u71 Z319 71),(R (R Z5125 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6022 u116 116),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z7448 u28 28),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3675⟩,⟨⟨Z518,(R (R Z5260 u102 102) u109 109),Z518,Z518⟩,⟨Z1753,Z6717,Z1753,Z1753⟩,⟨(R u62 Z2792 62),(R (R Z7764 u28 28) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩,⟨⟨(R u71 Z739 71),(R (R Z5486 u91 91) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1894,Z6890,Z1894,Z1894⟩,(R u121 Z3045 121),(R (R Z4736 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4955 u91 91) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R Z5755 u107 107),Z1126,Z1126⟩,⟨(R u48 Z2248 48),(R Z7178 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3454⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1595 93),Z6110,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2576,(R (R Z7529 u28 28) u116 116),Z2576,Z2576⟩,Z3756⟩,⟨⟨(R Z569 u28 28),(R Z5283 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1794,Z6760,Z1794,Z1794⟩,⟨(R u120 Z2859 120),(R Z7828 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4084⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5608 u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1977,Z6925,Z1977,Z1977⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4840 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5664 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2053 u56 56),(R Z7025 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3317⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5042,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R Z5795 u107 107) u109 109),Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u112 112),Z7261,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3566⟩,⟨⟨(R u65 Z418 65),(R (R Z5178 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),Z6370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R Z7616 u116 116),Z2657,Z2657⟩,Z3818⟩,⟨⟨Z683,(R Z5444 u91 91),Z683,Z683⟩,⟨Z1830,Z6818,Z1830,Z1830⟩,(R u57 Z2946 57),(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4874 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5698 u117 117),Z1023,Z1023⟩,⟨Z2151,Z7074,Z2151,Z2151⟩,Z3359⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5833 u109 109) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),(R Z7357 u28 28),(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,Z3635⟩,⟨⟨Z484,(R Z5220 u91 91),Z484,Z484⟩,⟨Z1725,(R (R Z6562 u28 28) u116 116),Z1725,Z1725⟩,⟨Z2729,(R Z7743 u28 28),Z2729,Z2729⟩,Z3863⟩,⟨⟨(R u7 Z707 7),(R (R Z5465 u91 91) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1857,(R Z6867 u116 116),Z1857,Z1857⟩,(R u126 (R u121 Z2997 121) 126),(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5728 u102 102) u109 109) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2187,Z7124,Z2187,Z2187⟩,Z3422⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6042,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R u48 Z2480 48) u64 64),Z7463,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3691⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5266 u102 102),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1760 u102 102),Z6731,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 Z2816 126),(R Z7780 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z758,(R Z5498 u91 91),Z758,Z758⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6894,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3071,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨Z156,(R Z4982 u107 107),Z156,Z156⟩,⟨(R u7 Z1135 7),(R Z5762 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,Z7197,Z2252,Z2252⟩,Z3500⟩,⟨⟨(R u71 Z361 71),(R (R Z5151 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6194 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u58 58),Z7545,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3763⟩,⟨⟨Z621,(R Z5290 u109 109),Z621,Z621⟩,⟨Z1814,Z6774,Z1814,Z1814⟩,(R u120 Z2908 120),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5617 u107 107) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),Z6938,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4773 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4849 u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z5672 u107 107) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,Z7048,Z2083,Z2083⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5807 u107 107) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2348,Z7274,Z2348,Z2348⟩,Z3574⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),(R Z6394 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),(R Z7648 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3824⟩,⟨⟨Z691,(R Z5449 u91 91),Z691,Z691⟩,⟨Z1834,(R Z6840 u28 28),Z1834,Z1834⟩,(R u121 Z2951 121),Z4248⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R Z5708 u102 102) u107 107),Z1046,Z1046⟩,⟨(R Z2160 u58 58),Z7078,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3376⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5858 u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z7378,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3647⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5239 u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1734,Z6614,Z1734,Z1734⟩,⟨Z2744,(R Z7750 u28 28),Z2744,Z2744⟩,Z3873⟩,⟨⟨(R u7 Z716 7),(R Z5472 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1867 u116 116),(R Z6876 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3021 57),(R Z4641 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5741 u102 102),Z1108,Z1108⟩,⟨Z2198,(R Z7133 u28 28),Z2198,Z2198⟩,Z3428⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5136 u20 20) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1553,(R Z6063 u28 28),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z7481 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨Z550,Z5271,Z550,Z550⟩,⟨(R Z1764 u102 102),Z6741,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2840,Z7803,Z2840,Z2840⟩,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨(R u48 Z777 48),(R (R Z5505 u91 91) u117 117),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1931,(R Z6899 u116 116),Z1931,Z1931⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4989,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5767 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,Z7204,Z2256,Z2256⟩,Z3506⟩,⟨⟨(R u71 Z365 71),(R (R Z5156 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1637,Z6302,Z1637,Z1637⟩,⟨(R Z2610 u116 116),(R Z7578 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3780⟩,⟨⟨(R u93 Z631 93),Z5302,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1818,Z6786,Z1818,Z1818⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5628 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6957 u116 116),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,(R u126 Z3207 126),(R (R (R Z4802 u76 76) u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5654 u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2013 71),(R Z6992 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u47 Z3231 47)⟩,⟨⟨(R Z190 u84 84),(R (R Z5008 u102 102) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,(R Z5784 u117 117),Z1182,Z1182⟩,⟨Z2262,Z7227,Z2262,Z2262⟩,Z3531⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1649,Z6326,Z1649,Z1649⟩,⟨Z2620,(R Z7591 u28 28),Z2620,Z2620⟩,Z3799⟩,⟨⟨Z654,(R Z5309 u117 117),Z654,Z654⟩,⟨Z1823,Z6795,Z1823,Z1823⟩,(R u57 Z2939 57),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4859 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5681 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2095 57),Z7060,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339⟩,⟨⟨Z268,(R (R (R Z5065 u20 20) u84 84) u109 109),Z268,Z268⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5823 u109 109),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7295,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3613⟩,⟨⟨(R u26 Z450 26),(R (R Z5192 u20 20) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1703 65),Z6446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z7701,Z2669,Z2669⟩,Z3837⟩,⟨⟨Z699,(R (R (R Z5456 u91 91) u102 102) u109 109),Z699,Z699⟩,⟨Z1845,Z6856,Z1845,Z1845⟩,(R u121 Z2957 121),(R (R Z4328 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4899 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5715 u102 102),Z1077,Z1077⟩,⟨Z2171,(R Z7085 u28 28),Z2171,Z2171⟩,Z3386⟩,⟨⟨(R u7 Z316 7),(R (R Z5115 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5990 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z7434 u28 28),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3668⟩,⟨⟨Z503,Z5256,Z503,Z503⟩,⟨Z1741,Z6713,Z1741,Z1741⟩,⟨(R u62 Z2781 62),(R (R Z7757 u28 28) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5480 u91 91) u107 107),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1874,Z6887,Z1874,Z1874⟩,(R u57 Z3032 57),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4936,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R (R Z5749 u102 102) u117 117),Z1123,Z1123⟩,⟨Z2244,Z7154,Z2244,Z2244⟩,Z3443⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1582 93),Z6082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2556 u117 117),(R Z7525 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩,⟨⟨Z559,(R (R Z5277 u107 107) u109 109),Z559,Z559⟩,⟨Z1789,(R Z6754 u28 28),Z1789,Z1789⟩,⟨Z2851,(R Z7813 u116 116),Z2851,Z2851⟩,(R Z4044 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5600 u102 102) u109 109),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1948,Z6913,Z1948,Z1948⟩,(R (R Z3123 u116 116) u128 128),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4836 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z882 26),(R (R Z5659 u102 102) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2030,(R (R Z6999 u28 28) u116 116),Z2030,Z2030⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5021 u107 107) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5791 u107 107) u109 109),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7252 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3550⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1658 u128 128),Z6354,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2651,(R Z7596 u28 28),Z2651,Z2651⟩,Z3805⟩,⟨⟨Z679,(R (R Z5435 u91 91) u109 109),Z679,Z679⟩,⟨Z1827,Z6805,Z1827,Z1827⟩,(R u57 Z2943 57),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5693,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2136,Z7068,Z2136,Z2136⟩,Z3353⟩,⟨⟨Z287,(R (R Z5071 u20 20) u84 84),Z287,Z287⟩,⟨Z1358,(R (R Z5828 u109 109) u117 117),Z1358,Z1358⟩,⟨(R u62 Z2367 62),(R Z7310 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3620⟩,⟨⟨(R u26 Z460 26),(R (R Z5213 u91 91) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1717,(R Z6546 u28 28),Z1717,Z1717⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7734 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3859⟩,⟨⟨Z703,(R (R Z5462 u91 91) u102 102),Z703,Z703⟩,⟨Z1851,(R Z6861 u116 116),Z1851,Z1851⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4520 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4909 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5724 u102 102) u107 107),Z1088,Z1088⟩,⟨Z2183,Z7107,Z2183,Z2183⟩,Z3413⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6030,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z7449 u28 28),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3677⟩,⟨⟨Z519,(R Z5262 u102 102),Z519,Z519⟩,⟨Z1754,Z6719,Z1754,Z1754⟩,⟨(R Z2795 u56 56),(R Z7765 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3882⟩,⟨⟨(R u71 Z742 71),(R (R Z5487 u91 91) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,(R Z6891 u28 28),Z1897,Z1897⟩,(R u121 Z3046 121),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4956 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R (R Z5757 u107 107) u117 117),Z1127,Z1127⟩,⟨(R u48 Z2249 48),Z7184,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3471⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5147 u20 20) u84 84) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z6130 u28 28),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R Z2581 u58 58),Z7539,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3757⟩,⟨⟨(R Z571 u28 28),(R Z5284 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1797,(R Z6762 u116 116),Z1797,Z1797⟩,⟨Z2868,(R Z7835 u116 116),Z2868,Z2868⟩,(R Z4088 u107 107)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5609 u109 109),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u7 Z1981 7),Z6926,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z3181 62),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4841 u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5668 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 Z2062 120),Z7037,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5043 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5803 u107 107) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u47 Z2296 47),Z7267,(R u47 Z2296 47),(R u47 Z2296 47)⟩,Z3568⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),Z6374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z7636,Z2658,Z2658⟩,Z3820⟩,⟨⟨Z685,(R (R Z5445 u91 91) u107 107),Z685,Z685⟩,⟨Z1831,Z6825,Z1831,Z1831⟩,(R u57 Z2947 57),(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4875 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,(R Z5703 u117 117),Z1024,Z1024⟩,⟨Z2154,Z7075,Z2154,Z2154⟩,Z3372⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5834 u109 109) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z7358 u28 28),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,Z3642⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5221 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1726,(R Z6566 u28 28),Z1726,Z1726⟩,⟨Z2735,(R Z7744 u28 28),Z2735,Z2735⟩,Z3864⟩,⟨⟨(R u7 Z710 7),(R Z5468 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1859,Z6869,Z1859,Z1859⟩,Z3018,Z4570⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5730 u102 102) u109 109),Z1103,Z1103⟩,⟨Z2188,(R Z7129 u28 28),Z2188,Z2188⟩,Z3424⟩,⟨⟨(R u71 Z327 71),(R (R Z5132 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1541 126),Z6046,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z7466 u116 116),Z2507,Z2507⟩,Z3696⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5267 u102 102),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1761 u102 102),Z6732,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2825,Z7798,Z2825,Z2825⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z770,(R Z5501 u91 91),Z770,Z770⟩,⟨(R (R Z1923 u109 109) u117 117),Z6895,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R (R Z3092 u58 58) u64 64),(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4983 u109 109),Z159,Z159⟩,⟨(R u7 Z1137 7),(R Z5763 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2253 48),Z7198,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3501⟩,⟨⟨(R u71 Z362 71),(R (R Z5152 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6254 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z7547,Z2596,Z2596⟩,Z3775⟩,⟨⟨(R Z625 u29 29),(R Z5291 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1815 u107 107),(R Z6777 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u120 Z2914 120),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5619 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z6939,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3204 126),(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5674 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z7049,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3323⟩,⟨⟨Z247,(R (R (R Z5058 u20 20) u84 84) u91 91),Z247,Z247⟩,⟨Z1235,(R Z5809 u107 107),Z1235,Z1235⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7276 u116 116),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3575⟩,⟨⟨(R u65 Z428 65),(R (R Z5185 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),Z6398,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z7668,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3825⟩,⟨⟨Z692,(R (R Z5450 u91 91) u117 117),Z692,Z692⟩,⟨Z1835,(R Z6841 u28 28),Z1835,Z1835⟩,(R u121 Z2952 121),(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4881 u76 76) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u29 29),(R (R Z5709 u102 102) u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2161 u58 58),(R Z7080 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3380⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5859 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z7390 u116 116),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,Z3649⟩,⟨⟨(R Z491 u90 90),(R Z5243 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1735,(R Z6622 u116 116),Z1735,Z1735⟩,⟨Z2745,(R (R Z7752 u28 28) u116 116),Z2745,Z2745⟩,Z3874⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1868 u116 116),(R Z6879 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 Z3022 57),(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4919 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z5742 u102 102),Z1112,Z1112⟩,⟨(R u47 Z2202 47),(R (R Z7135 u28 28) u116 116),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3430⟩,⟨⟨Z334,(R (R Z5137 u20 20) u84 84),Z334,Z334⟩,⟨Z1560,Z6066,Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z7491 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩,⟨⟨Z551,Z5272,Z551,Z551⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,⟨Z2842,(R Z7806 u116 116),Z2842,Z2842⟩,(R Z4012 u76 76)⟩,⟨⟨Z779,(R Z5587 u102 102),Z779,Z779⟩,⟨Z1933,Z6900,Z1933,Z1933⟩,Z3107,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4991 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1145 7),(R Z5775 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,(R Z7205 u28 28),Z2258,Z2258⟩,Z3517⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1638,(R Z6310 u28 28),Z1638,Z1638⟩,⟨Z2611,Z7584,Z2611,Z2611⟩,Z3782⟩,⟨⟨(R u93 Z637 93),(R Z5303 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1819,Z6788,Z1819,Z1819⟩,(R (R u120 Z2928 120) u128 128),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5630 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R Z6961 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3208 126),(R (R Z4803 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4828 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5655 u102 102) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R Z6993 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z5010 u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1184,(R Z5785 u117 117),Z1184,Z1184⟩,⟨Z2282,Z7234,Z2282,Z2282⟩,Z3545⟩,⟨⟨Z387,(R (R (R Z5164 u20 20) u84 84) u107 107),Z387,Z387⟩,⟨(R Z1654 u128 128),Z6334,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2623,(R Z7592 u28 28),Z2623,Z2623⟩,Z3800⟩,⟨⟨Z657,Z5312,Z657,Z657⟩,⟨Z1824,(R Z6796 u28 28),Z1824,Z1824⟩,(R u57 Z2940 57),(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4860 u76 76) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R (R Z5683 u109 109) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2117 121),Z7061,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨Z269,(R (R Z5067 u20 20) u84 84),Z269,Z269⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5824 u109 109) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7299,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3615⟩,⟨⟨(R u26 Z452 26),(R Z5210 u91 91),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u65 Z1704 65),(R Z6534 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z7713,Z2674,Z2674⟩,Z3840⟩,⟨⟨Z700,(R (R Z5458 u91 91) u102 102),Z700,Z700⟩,⟨Z1846,Z6857,Z1846,Z1846⟩,(R u121 Z2961 121),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4904 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5716 u102 102),Z1079,Z1079⟩,⟨Z2173,Z7089,Z2173,Z2173⟩,Z3388⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5998,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u47 Z2413 47),(R Z7445 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3670⟩,⟨⟨Z514,Z5257,Z514,Z514⟩,⟨Z1746,Z6715,Z1746,Z1746⟩,⟨(R u62 Z2789 62),(R Z7759 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3879⟩,⟨⟨(R u71 Z733 71),(R (R Z5482 u91 91) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z6888,Z1879,Z1879⟩,(R u57 Z3033 57),Z4732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4953 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5752 u102 102),Z1124,Z1124⟩,⟨Z2245,(R Z7156 u116 116),Z2245,Z2245⟩,Z3445⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1583 93),(R Z6094 u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2560,(R Z7526 u28 28),Z2560,Z2560⟩,Z3739⟩,⟨⟨Z561,(R Z5279 u107 107),Z561,Z561⟩,⟨Z1790,Z6757,Z1790,Z1790⟩,⟨(R u120 Z2856 120),Z7823,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5602 u102 102),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1949,Z6920,Z1949,Z1949⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4838 u76 76) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5661 u102 102),Z897,Z897⟩,⟨(R u48 Z2035 48),Z7017,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7253 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3563⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,(R Z6362 u28 28),Z1659,Z1659⟩,⟨Z2652,Z7601,Z2652,Z2652⟩,Z3806⟩,⟨⟨Z680,(R (R Z5439 u91 91) u117 117),Z680,Z680⟩,⟨Z1828,(R Z6808 u28 28),Z1828,Z1828⟩,(R u57 Z2944 57),(R (R Z4181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4870 u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5694 u117 117),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2147,Z7070,Z2147,Z2147⟩,Z3355⟩,⟨⟨Z294,(R (R Z5072 u20 20) u84 84),Z294,Z294⟩,⟨(R Z1363 u28 28),(R Z5830 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2368 62),(R Z7322 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3632⟩,⟨⟨Z462,(R (R Z5214 u91 91) u109 109),Z462,Z462⟩,⟨Z1723,(R Z6550 u28 28),Z1723,Z1723⟩,⟨(R Z2690 u20 20),(R Z7736 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3860⟩,⟨⟨Z704,(R (R Z5463 u91 91) u102 102),Z704,Z704⟩,⟨Z1853,Z6864,Z1853,Z1853⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R (R Z5726 u102 102) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,Z7113,Z2185,Z2185⟩,Z3415⟩,⟨⟨(R u71 Z322 71),(R (R Z5128 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6031,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u48 (R u47 Z2463 47) 48),(R (R Z7451 u28 28) u116 116),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3689⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5263 u102 102),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z3973 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5494 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6892,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u121 Z3055 121),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4961 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R Z5759 u107 107),Z1128,Z1128⟩,⟨Z2250,(R Z7192 u28 28),Z2250,Z2250⟩,Z3472⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R Z2582 u58 58),Z7541,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3760⟩,⟨⟨Z599,(R Z5287 u109 109),Z599,Z599⟩,⟨Z1803,Z6764,Z1803,Z1803⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z7844 u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,Z4100⟩,⟨⟨Z811,Z5615,Z811,Z811⟩,⟨(R u7 Z1984 7),Z6934,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3182 62),(R (R (R Z4767 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4843 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z5670,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 Z2075 120),Z7038,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5805 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u47 Z2310 47),Z7268,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3569⟩,⟨⟨(R u65 Z422 65),(R (R Z5181 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),Z6378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z7639,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3821⟩,⟨⟨Z689,(R (R Z5446 u91 91) u109 109),Z689,Z689⟩,⟨Z1832,Z6835,Z1832,Z1832⟩,(R (R u57 Z2948 57) u58 58),Z4232⟩⟩,⟨⟨⟨Z35,(R (R Z4877 u76 76) u109 109),Z35,Z35⟩,⟨Z1030,(R Z5704 u117 117),Z1030,Z1030⟩,⟨(R Z2157 u58 58),Z7076,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3373⟩,⟨⟨(R Z298 u102 102),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5837 u109 109),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z7372,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3644⟩,⟨⟨(R Z488 u76 76),Z5235,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1729,Z6602,Z1729,Z1729⟩,⟨Z2740,(R (R Z7746 u28 28) u116 116),Z2740,Z2740⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R (R Z5469 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1862,(R Z6872 u116 116),Z1862,Z1862⟩,(R u57 Z3019 57),Z4581⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4915 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5731 u102 102) u109 109),Z1105,Z1105⟩,⟨(R u47 Z2194 47),(R Z7130 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R (R Z5133 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1542 126),Z6054,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z7469,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨Z547,(R Z5268 u107 107),Z547,Z547⟩,⟨Z1762,Z6733,Z1762,Z1762⟩,⟨Z2836,Z7799,Z2836,Z2836⟩,(R Z4002 u76 76)⟩,⟨⟨(R u48 Z771 48),(R Z5502 u91 91),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1925,Z6896,Z1925,Z1925⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4985,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2254 48),(R Z7200 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3503⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6294,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),(R Z7550 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3776⟩,⟨⟨Z626,(R Z5299 u117 117),Z626,Z626⟩,⟨(R Z1816 u107 107),(R Z6783 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u120 Z2920 120),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5626 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6940,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,(R u126 Z3205 126),(R (R Z4776 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4851 u76 76) u102 102) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5676 u107 107) u117 117),Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z7051 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325⟩,⟨⟨Z262,(R (R (R Z5062 u20 20) u84 84) u102 102),Z262,Z262⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5812 u107 107) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 Z2354 62),Z7279,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3579⟩,⟨⟨(R u65 Z431 65),(R (R Z5186 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z6410 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R Z7692 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3830⟩,⟨⟨Z693,(R Z5452 u91 91),Z693,Z693⟩,⟨Z1836,(R Z6843 u28 28),Z1836,Z1836⟩,(R u121 Z2953 121),(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4882 u76 76) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),(R Z5711 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2162 u58 58),Z7081,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3382⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1475 93),Z5862,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z7401 u28 28),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,Z3651⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5247 u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1736,Z6634,Z1736,Z1736⟩,⟨Z2772,(R Z7753 u28 28),Z2772,Z2772⟩,Z3875⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5475 u91 91) u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R Z1869 u116 116),Z6884,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z3029 57),(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z87,(R (R Z4920 u20 20) u84 84),Z87,Z87⟩,⟨Z1114,(R Z5745 u102 102),Z1114,Z1114⟩,⟨(R u47 Z2207 47),Z7146,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3433⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1562,Z6070,Z1562,Z1562⟩,⟨(R u121 Z2541 121),Z7504,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z553,(R Z5273 u117 117),Z553,Z553⟩,⟨Z1773,Z6744,Z1773,Z1773⟩,⟨Z2843,Z7808,Z2843,Z2843⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z787,Z5588,Z787,Z787⟩,⟨Z1934,Z6903,Z1934,Z1934⟩,(R (R Z3118 u116 116) u128 128),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5002 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),Z5777,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2259 48),Z7211,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3519⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1640,(R Z6311 u28 28),Z1640,Z1640⟩,⟨(R Z2612 u116 116),(R Z7588 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3783⟩,⟨⟨(R Z647 u109 109),Z5305,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1820,Z6789,Z1820,Z1820⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5639 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6980 u116 116),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,(R u126 Z3209 126),(R (R (R Z4804 u76 76) u91 91) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24995 ok24995)
