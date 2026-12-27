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
private def s28531 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422362635) (lf 101165807566880) (lf 286739)) (node (lf 8338730055520019054755) (lf 7822320301741961707564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 1144050653250650202) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528440295513) (lf 909828288926007304) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1663115) (lf 125353386082390) (lf 909818389160394790) (lf 1663115)) (node (lf 1062952877763625100) (lf 15435874380) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151174) (lf 137998776467478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522841) (lf 6272613637970259607564) (lf 3522841) (lf 3522841))) (node (node (lf 12013756563) (lf 105559156588568) (lf 936859785516154954) (lf 12013756563)) (node (lf 140200686117051) (lf 9372062984415078187066) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789635) (lf 111063023444042) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 7231817312605183361044) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397517) (lf 864776896402423836) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 9150611991234194735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 8191029983444245594120) (lf 1941733) (lf 1941733)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 1106026) (lf 8191327234213792120864) (lf 1335443)) (node (lf 6912598055) (lf 954857686116761644) (lf 6912598055) (lf 6912598055)) (node (lf 14966989007) (lf 1130494775062216712) (lf 14966989007) (lf 14966989007)) (node (lf 1007725) (lf 7674737322161552801800) (lf 1007725) (lf 1007725))) (node (node (lf 253963) (lf 125351439925259) (lf 7969885243834116915238) (lf 253963)) (node (lf 16040583343) (lf 17046683734) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1130493677161185312) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260711) (lf 747674507178983436) (lf 3260711) (lf 3260711))) (node (node (lf 116558702747780) (lf 139646433067032) (lf 936856481612562500) (lf 116558702747780)) (node (lf 106115691421881) (lf 954868680159297600) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099004218327990436) (lf 1130534361642156102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539291) (lf 6272631656766815633428) (lf 3539291) (lf 3539291))) (node (node (lf 8117414157133615890572) (lf 954848888681562140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453641) (lf 136347495645260) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712428351662) (lf 720650710391455752) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 9328754712) (lf 972859988790083606) (lf 9328754712) (lf 9328754712)))) (node (node (node (lf 13221601413) (lf 102261695397895) (lf 8191120070829955956772) (lf 13221601413)) (node (lf 7046832137) (lf 1144008871808679980) (lf 7046832137) (lf 7046832137)) (node (lf 1728595) (lf 738667312957390860) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 5534689831825006821388) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7600842271574581133446) (lf 85767678558232) (lf 104465953177648) (lf 7600842271574581133446)) (node (lf 2031801) (lf 864793388137316410) (lf 2031801) (lf 2031801)) (node (lf 12765696389844702937114) (lf 1130514568150859812) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473717) (lf 972854491231944716) (lf 3473717) (lf 3473717))) (node (node (lf 48930482233367) (lf 139646433181720) (lf 999917871512141912) (lf 48930482233367)) (node (lf 15235326147) (lf 9150611986836148224064) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 6051162634893771505672) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 747678908983590932) (lf 3359083) (lf 3359083))) (node (node (lf 12819095707) (lf 9371981903129110954012) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614661) (lf 1026937269984641108) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 7674584199774221926408) (lf 679987) (lf 679987)) (node (lf 85771235721244) (lf 7010483408616565243930) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 4899151881) (lf 126452897726540) (lf 7305793448880598712356) (lf 4899151881)) (node (lf 26941055131661) (lf 12885770304) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 137998641790996) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 14026940553) (lf 12885426200) (lf 882809992917844030) (lf 14026940553)) (node (lf 9224227824150619963546) (lf 102260621803578) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943691934) (lf 1130511270018580522) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178821) (lf 909804097522712588) (lf 3178821) (lf 3178821))) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571876035) (lf 954873079279550536) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 7969660047360073564168) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 7674737328758622568468) (lf 3408249) (lf 3408249))) (node (node (lf 864779649745649808) (lf 7084387488397454164012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829174317131) (lf 1117018059967332438) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224480056518695862450) (lf 765686706665242632) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94563100622859) (lf 8191210137324945391642) (lf 94563100622859) (lf 94563100622859))))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 972865486348222496) (lf 1106053)) (node (lf 6778363941) (lf 9150485875051465343020) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 1117018059967381604) (lf 1695823) (lf 1695823)) (node (lf 206716307046488) (lf 101164197412872) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 80999653353768227677749252) (lf 136348502523990) (lf 855785095410728998) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 14227783764) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 1130494776270176282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 7453205258689818394636) (lf 3277083) (lf 3277083))) (node (node (lf 5704425491) (lf 1144019866924613656) (lf 999917876880851032) (lf 5704425491)) (node (lf 140200551866527) (lf 8412616123096857378880) (lf 140200551866527) (lf 140200551866527)) (node (lf 1035953273856082082) (lf 1130512370872401982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 6051252713483388846100) (lf 3424597) (lf 3424597))) (node (node (lf 121506572230797) (lf 9150449837458353291292) (lf 121506572230797) (lf 121506572230797)) (node (lf 927851487757353094) (lf 1117002666804592712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324327) (lf 6125012661583527231496) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539327) (lf 738672805482364950) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1089541) (lf 17046757502) (lf 828753601907441700) (lf 1089541)) (node (lf 126455045701766) (lf 1116987273641639980) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 1130507969201946632) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 8781541966586139164680) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 1117019160754192486) (lf 936839988938145830) (lf 1302673)) (node (lf 1466419) (lf 16643981402) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1130507970812559392) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244331) (lf 828755799320117260) (lf 3244331) (lf 3244331))) (node (node (lf 10256524826167014998022) (lf 1035944469373550616) (lf 7969930297422576746566) (lf 10256524826167014998022)) (node (lf 106115624304824) (lf 9371900858127027437632) (lf 106115624304824) (lf 106115624304824)) (node (lf 65428391796839) (lf 138002266128458) (lf 65428391796839) (lf 65428391796839)) (node (lf 3408225) (lf 7305649324896429572116) (lf 3408225) (lf 3408225))) (node (node (lf 4228128799) (lf 9371900838335818137628) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 1117018059967332428) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973843152) (lf 7453205256490795139080) (lf 15973843152) (lf 15973843152)) (node (lf 9328869400) (lf 999900282413105174) (lf 9328869400) (lf 9328869400)))) (node (node (node (lf 1105927) (lf 105558217064459) (lf 909817289648767012) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 12482871354) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 137998104920076) (lf 14295916739) (lf 14295916739)) (node (lf 1148555360443678942) (lf 6272559594774731063308) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3288473613) (lf 1116978477548142616) (lf 12348882992) (lf 3288473613)) (node (lf 34638576115739) (lf 9150449853951027707962) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 101164465848332) (lf 3391803) (lf 3391803))) (node (node (lf 48929945329673) (lf 1144040757645852696) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 9372062987713613070400) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 7453115184498247565320) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 855765297221992468) (lf 3506539) (lf 3506539))) (node (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614601) (lf 1026937270387376212) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007267) (lf 8781388844198808289288) (lf 2007267) (lf 2007267)) (node (lf 85767946993675) (lf 7674566195271317061658) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 900799099506311300) (lf 139646433067019) (lf 882795693897973796) (lf 900799099506311300)) (node (lf 59926672416781) (lf 116561655005256) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237781) (lf 1130534358286712852) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 6051225687487578062860) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 704536) (lf 1071961177267748926) (lf 1543675923)) (node (lf 12685107373) (lf 954865381624414266) (lf 12685107373) (lf 12685107373)) (node (lf 6376005665) (lf 1130522265135022122) (lf 6376005665) (lf 6376005665)) (node (lf 3260743) (lf 8781650055176219508748) (lf 3260743) (lf 3260743))) (node (node (lf 837756402579759242) (lf 10469720092) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907571875973) (lf 1026930672914841672) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609034) (lf 5903633718300100444168) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506553) (lf 972858890352525332) (lf 3506553) (lf 3506553))) (node (node (lf 2886000675) (lf 8486340038001930223660) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1144040757645852758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 101164196954120) (lf 2023543) (lf 2023543)) (node (lf 1026915279751708683) (lf 6125057710773940551712) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1597573) (lf 704523) (lf 999900283084193824) (lf 1597573)) (node (lf 125905692565637) (lf 94564040409132) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1144040757645885542) (lf 5302214727) (lf 5302214727)) (node (lf 136905573990584) (lf 8191210127429340741640) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 95118293082253) (lf 139647305891926) (lf 972878685722574886) (lf 95118293082253)) (node (lf 4228243495) (lf 14227947604) (lf 4228243495) (lf 4228243495)) (node (lf 8120901719) (lf 1130507970409906202) (lf 8120901719) (lf 8120901719)) (node (lf 3440925) (lf 6272631652368769122316) (lf 3440925) (lf 3440925))) (node (node (lf 5704491029) (lf 1026930672914726936) (lf 7674737355146901635140) (lf 5704491029)) (node (lf 9371810785588751483038) (lf 954868679756578880) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134568226422340206660) (lf 1130525565012131902) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359063) (lf 828750302298767380) (lf 3359063) (lf 3359063))) (node (node (lf 103914654638221) (lf 8412616103305648078876) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 116555346772044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 7231817306008113594376) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1105944) (lf 747680004737122326) (lf 1105944) (lf 1105944)))) (node (node (node (lf 4630618117) (lf 954865381221548043) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 2617548809) (lf 94565114265644) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092566125297862) (lf 1130517864806744072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126034063100707004) (lf 7969930263337716285448) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1433739) (lf 139646433312779) (lf 8781650069469870669862) (lf 1433739)) (node (lf 102266595197074) (lf 136354743648356) (lf 102266595197074) (lf 102266595197074)) (node (lf 16644776148) (lf 1130525562998865952) (lf 16644776148) (lf 16644776148)) (node (lf 3457325) (lf 7674611223571009454092) (lf 3457325) (lf 3457325))) (node (node (lf 86871553228934) (lf 125351037157400) (lf 972886378143219782) (lf 86871553228934)) (node (lf 106115490054304) (lf 105560230510656) (lf 106115490054304) (lf 106115490054304)) (node (lf 61029808136231) (lf 1130534362313244752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 8191093040436098662420) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 1144000075715493916) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 136347495776332) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 720650714149552136) (lf 974947) (lf 974947)) (node (lf 136348502523928) (lf 909809595080851478) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 581639) (lf 105560230330379) (lf 1071946878650023972) (lf 581639)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734814781461) (lf 1130525561656688652) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 864785690750451736) (lf 107759119401008) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 900822185827434554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604055) (lf 1130512369261789222) (lf 8523604055) (lf 8523604055)) (node (lf 3277119) (lf 882782499758440460) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1035937872303718472) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 5682263782215928414216) (lf 7047274597) (lf 7047274597)) (node (lf 3309935) (lf 882806691967041556) (lf 3309935) (lf 3309935))) (node (node (lf 4362346525) (lf 116559775957036) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 1144030862041235540) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635)) (node (lf 85769020735499) (lf 7453250302382673575962) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1138699) (lf 1026937272333533268) (lf 8191291207615796346916) (lf 1138699)) (node (lf 11068532859376786243596) (lf 126457259802696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406036) (lf 1130494776001740822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303))) (node (node (lf 5570256915) (lf 868376) (lf 972885284000301124) (lf 5570256915)) (node (lf 12684992669) (lf 102261695660090) (lf 12684992669) (lf 12684992669)) (node (lf 193520355442720) (lf 138001460478000) (lf 193520355442720) (lf 193520355442720)) (node (lf 3490121) (lf 828744804740546580) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026930679425286276) (lf 1144024264971305032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 675614714117668872) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 7010456384819777716246) (lf 3375485) (lf 3375485))) (node (node (lf 11476967587) (lf 7379562415175108132908) (lf 11476967587) (lf 11476967587)) (node (lf 13826089098) (lf 125351439925338) (lf 13826089098) (lf 13826089098)) (node (lf 8523800679) (lf 936823494652854280) (lf 8523800679) (lf 8523800679)) (node (lf 94567328989228) (lf 7231862355198526914592) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 1597575) (lf 1138778) (lf 7674737335355692335136) (lf 1597575)) (node (lf 125355399856260) (lf 1144008871808434220) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 1130485978969063432) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 7969876220142187741192) (lf 1007707) (lf 1007707))) (node (node (lf 774698310208405636) (lf 7114276875) (lf 7969876236634862157862) (lf 774698310208405636)) (node (lf 12819226795) (lf 15301640278) (lf 12819226795) (lf 12819226795)) (node (lf 5973385289) (lf 1130517866014703642) (lf 5973385289) (lf 5973385289)) (node (lf 3244321) (lf 7453223273088327909388) (lf 3244321) (lf 3244321))) (node (node (lf 85771907383428) (lf 5771984920) (lf 7674755369545411149892) (lf 85771907383428)) (node (lf 35738356162593) (lf 105560230428736) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1130514570432561222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 7674566191972782178324) (lf 3391835) (lf 3391835))) (node (node (lf 8117288054694580748428) (lf 1026906483658948636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259987013) (lf 139646433149004) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718415) (lf 693629116385280008) (lf 17114718415) (lf 17114718415)) (node (lf 102263909990424) (lf 765694403246637078) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 11074084997) (lf 102263910252602) (lf 7305676355290286866468) (lf 11074084997)) (node (lf 7046750217) (lf 9371972904725949218860) (lf 7046750217) (lf 7046750217)) (node (lf 12396576851988690042896) (lf 1130534357481406472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438225983) (lf 972852293282758664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 10469212184) (lf 972870983906361386) (lf 1695879)) (node (lf 20669825044) (lf 139653412798566) (lf 20669825044) (lf 20669825044)) (node (lf 52232909840411) (lf 137999715532836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 8781415867995595816972) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768341) (lf 139646433148952) (lf 8191327257303536304202) (lf 18143619768341)) (node (lf 5033746499) (lf 1035933474257322048) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 7305658332095684329492) (lf 3506533) (lf 3506533))) (node (node (lf 10805829783) (lf 8486529180390187106332) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874249) (lf 1026937269984608340) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007699) (lf 828752500516749320) (lf 1007699) (lf 1007699)) (node (lf 10469212171) (lf 999881587628425238) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1630343) (lf 116553870311435) (lf 909828290805055524) (lf 1630343)) (node (lf 837764100167843978) (lf 12885524544) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1531270608053633044) (lf 1130491477332590612) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 94564040146968) (lf 114356189265968) (lf 9731940489)) (node (lf 105015911211163) (lf 900822187169611834) (lf 105015911211163) (lf 105015911211163)) (node (lf 17047478478) (lf 137999850209318) (lf 17047478478) (lf 17047478478)) (node (lf 3440961) (lf 891789699013197836) (lf 3440961) (lf 3440961))) (node (node (lf 85232590957989897477251082) (lf 7822194192156302082076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128261) (lf 954873077937373256) (lf 46734412128261) (lf 46734412128261)) (node (lf 8121032805) (lf 666607514862911496) (lf 8121032805) (lf 8121032805)) (node (lf 3424627) (lf 999900282278887444) (lf 3424627) (lf 3424627))) (node (node (lf 106113677893777) (lf 126455380754476) (lf 106113677893777) (lf 106113677893777)) (node (lf 972888033719779464) (lf 136347495645270) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056371) (lf 7969741112153366380552) (lf 2056371) (lf 2056371)) (node (lf 11543085067) (lf 936849887898239002) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 614411) (lf 1117009263874179083) (lf 999889284209819684) (lf 614411)) (node (lf 1062952877763674276) (lf 14227767372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232775721031) (lf 1130512368188047382) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 8191048000041778364428) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 102261695397912) (lf 972886383511928902) (lf 14161191059)) (node (lf 11732417495893935505438) (lf 1035930175990972474) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 138003608223792) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 6051225691885624573972) (lf 3342667) (lf 3342667))) (node (node (lf 1279039888305635348) (lf 837755298638151708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 1117002666804461640) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 7305586267904576503816) (lf 7315693645) (lf 7315693645)) (node (lf 3473789) (lf 720658406972850198) (lf 3473789) (lf 3473789))) (node (node (lf 12013854883) (lf 8486367059599694495788) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1117019159478976602) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 1071931485487235080) (lf 16712130791) (lf 16712130791)) (node (lf 12483387450) (lf 828753601639006240) (lf 12483387450) (lf 12483387450)))))) (node (node (node (node (node (lf 548883) (lf 622599) (lf 882793492458635296) (lf 548883)) (node (lf 1351717) (lf 900814489514475564) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 1035953265735155812) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1693419988264484952) (lf 936849886690279432) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1155085) (lf 126452897726550) (lf 972868784883105830) (lf 1155085)) (node (lf 1433647) (lf 868428) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1130534358420930582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 720652909414711308) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 1026926274868150296) (lf 972888582535184458) (lf 14161240211)) (node (lf 140200686117039) (lf 900825483691229248) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 7305604288900155785236) (lf 3342673) (lf 3342673))) (node (node (lf 121506840682651) (lf 8412580074508629049372) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217821735768226848774) (lf 9371972920119112007752) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 675614717875765256) (lf 1941677) (lf 1941677)) (node (lf 3408255) (lf 720658410730946582) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 1138794) (lf 972865487422292000) (lf 1597587)) (node (lf 10847144907794593103878) (lf 94564040491052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 1130496974085505032) (lf 16040730831) (lf 16040730831)) (node (lf 25502367852) (lf 7969885227341442498568) (lf 25502367852) (lf 25502367852))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 8191246172719034187814) (lf 81605370723245044590002182)) (node (lf 1071961176664260774) (lf 15301640282) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120901705) (lf 1130494776672829472) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 7453232280287582666764) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 116554004594712) (lf 972885278631592004) (lf 1237015)) (node (lf 106115691421857) (lf 8486457142587358347328) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074083391570215076) (lf 1130517869235929162) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244383) (lf 738671705970737172) (lf 3244383) (lf 3244383))) (node (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 139646433181772) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960209) (lf 828750301493461000) (lf 16040960209) (lf 16040960209)) (node (lf 116557561364504) (lf 82470351798294) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 11074183301) (lf 102263641948218) (lf 765702103586127908) (lf 11074183301)) (node (lf 1333122667527831560) (lf 9372062976718496792620) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839167571) (lf 1130493675819008012) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388927) (lf 5903624713299868942348) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187857) (lf 1026906483658555416) (lf 114361557975088) (lf 1187857)) (node (lf 16644571321) (lf 864793388808405050) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 1130517866685792292) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3506485) (lf 76972793659404) (lf 3506485) (lf 3506485))) (node (node (lf 48929945346057) (lf 1035953265466703896) (lf 1071978764487688286) (lf 48929945346057)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 6124949611188743929864) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 765693303735009300) (lf 3391851) (lf 3391851))) (node (node (lf 14966579355) (lf 1116978477548781596) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125765) (lf 116555346821204) (lf 119310502125765) (lf 119310502125765)) (node (lf 13651140118577370775602) (lf 7969732104954111623176) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 954848892238331932) (lf 7231844337501482516506) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 79791760533807327459983364) (lf 126450682920971) (lf 7674728330355460833316) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785989) (lf 1130507970007253012) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227913) (lf 675616913140924428) (lf 3227913) (lf 3227913))) (node (node (lf 14027071633) (lf 13422362648) (lf 891817192172601406) (lf 14027071633)) (node (lf 9224218816401005428890) (lf 1035930175722324026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943691934) (lf 1130512369530224682) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195205) (lf 8781559983183671934988) (lf 3195205) (lf 3195205))) (node (node (lf 102815008776339) (lf 10469605404) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 8191020976244990836744) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 891794097059708948) (lf 3424633) (lf 3424633))) (node (node (lf 105563922088080) (lf 7379535393577343860780) (lf 105563922088080) (lf 105563922088080)) (node (lf 58829979623499) (lf 1144039658134208598) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 7305676339897124077576) (lf 2040053) (lf 2040053)) (node (lf 94567328743468) (lf 7674728324857902694426) (lf 94567328743468) (lf 94567328743468))))) (node (node (node (node (lf 1138821) (lf 14227767307) (lf 87967909937184) (lf 1138821)) (node (lf 827429) (lf 9371846803936382615596) (lf 827429) (lf 827429)) (node (lf 5436465227) (lf 1144039658134257764) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 7305766411889671651336) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81000833945388945089052676) (lf 136347495612427) (lf 891813892429758502) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 14227816532) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1130496975293464602) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 7674566187574735667212) (lf 3293467) (lf 3293467))) (node (node (lf 1946361877) (lf 109956263641112) (lf 118759604682840) (lf 1946361877)) (node (lf 864796144299262110) (lf 900825485704495168) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 1130514569895690302) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 6125039689778361270292) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 9371810766343270563868) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 1144024264971468872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833871) (lf 693629112627183624) (lf 61030076833871) (lf 61030076833871)) (node (lf 1105931) (lf 7231862349700968775702) (lf 1105931) (lf 1105931)))) (node (node (node (lf 872488965) (lf 17046683659) (lf 7305658340891777351716) (lf 872488965)) (node (lf 126455515504774) (lf 1144008871808516140) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966972615) (lf 1130511267736879112) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 7674755336560062316552) (lf 1941725) (lf 1941725))) (node (node (lf 1433745) (lf 136348502524010) (lf 8191327237512327004198) (lf 1433745)) (node (lf 483379) (lf 17046683738) (lf 483379) (lf 483379)) (node (lf 136903762026697) (lf 1130512368859136032) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 7010528436916257636364) (lf 3309867) (lf 3309867))) (node (node (lf 84023517438318590189256710) (lf 1117009263874179096) (lf 8191291226307494019142) (lf 84023517438318590189256710)) (node (lf 869299194305118368) (lf 105559156768832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 1130534361910591562) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440993) (lf 7453223277486374420500) (lf 3440993) (lf 3440993))) (node (node (lf 2080595991) (lf 85767947468828) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 1144039658134208588) (lf 57729796874309) (lf 57729796874309)) (node (lf 1949904) (lf 7674566185375712411656) (lf 1949904) (lf 1949904)) (node (lf 125353386082328) (lf 101165136936982) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 73735) (lf 105558888153099) (lf 936838887815643172) (lf 73735)) (node (lf 90068884532267570048622602) (lf 116560715481146) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 101164466003980) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678910) (lf 666609713886167052) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5435957261) (lf 1144000075715018776) (lf 891820483057057840) (lf 5435957261)) (node (lf 34638576050203) (lf 9371810782835944980538) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 1130496976098770982) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 7453340366678639755276) (lf 3506491) (lf 3506491))) (node (node (lf 48930482233353) (lf 136347495776280) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 954873077803089992) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 8190984947447971807240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342701) (lf 972858889278455828) (lf 3342701) (lf 3342701))) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 9150611997831264501844) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007219) (lf 6272640657369000624136) (lf 2007219) (lf 2007219)) (node (lf 85771235835932) (lf 6272631660065350516762) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 109960357789828) (lf 116557292945492) (lf 7674737337554715590692) (lf 109960357789828)) (node (lf 59926403915789) (lf 13422477384) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 1130488178931875862) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 6125012663782550487052) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 737304) (lf 891820490707484740) (lf 1812111379)) (node (lf 12685107357) (lf 102260621885498) (lf 12685107357) (lf 12685107357)) (node (lf 5973352481) (lf 1130525563669954602) (lf 5973352481) (lf 5973352481)) (node (lf 3342663) (lf 5903633724897170210836) (lf 3342663) (lf 3342663))) (node (node (lf 837755303000948874) (lf 125354795368476) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125908377182341) (lf 1035937872303800392) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176133265261609002) (lf 6051207670890045292552) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539321) (lf 999880488116797460) (lf 3539321) (lf 3539321))) (node (node (lf 3422904355) (lf 837764095804915756) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 136347495776342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 882780298319101960) (lf 8523817079) (lf 8523817079)) (node (lf 1026915282369413164) (lf 6272631663363885400096) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1138823) (lf 1138774) (lf 101165808025632) (lf 1138823)) (node (lf 94569074278532) (lf 1026915279751970860) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 1144050653250650218) (lf 6375989323) (lf 6375989323)) (node (lf 2056315) (lf 7305793433487435923464) (lf 2056315) (lf 2056315))) (node (node (lf 95118293049477) (lf 125351037190155) (lf 999900283486847014) (lf 95118293049477)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 5973401625) (lf 1130511268944838682) (lf 5973401625) (lf 5973401625)) (node (lf 3490077) (lf 738667307924226060) (lf 3490077) (lf 3490077))) (node (node (lf 5704425477) (lf 1117002666804314136) (lf 7969885260326791331908) (lf 5704425477)) (node (lf 1144019871287591070) (lf 105558888251456) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13134568226422340206628) (lf 138001460822078) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424599) (lf 7231844334202947633172) (lf 3424599) (lf 3424599))) (node (node (lf 121506840682637) (lf 9150485866255372320796) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 1117009263874179148) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 7305604282303086018568) (lf 17114718439) (lf 17114718439)) (node (lf 196619) (lf 828753600967917590) (lf 196619) (lf 196619)))) (node (node (node (lf 4630683653) (lf 102260353220619) (lf 8191102056431446442020) (lf 4630683653)) (node (lf 7046750245) (lf 1116987273641672748) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 1130522262853320712) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 8191291192222633558024) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 1144050653854679160) (lf 101166478655530) (lf 1695883)) (node (lf 20669939748) (lf 139653278580836) (lf 20669939748) (lf 20669939748)) (node (lf 136354006204616) (lf 1130534359092019232) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522861) (lf 7969759128750899150860) (lf 3522861) (lf 3522861))) (node (node (lf 86871553228934) (lf 126450683002904) (lf 999907975907491910) (lf 86871553228934)) (node (lf 1597507) (lf 1116998268757917760) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 138003608305758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 738671709728833556) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 1026906483659063324) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 139646433312844) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 6125057697579801018376) (lf 974931) (lf 974931)) (node (lf 136347495104523) (lf 936831192845123606) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 1122439) (lf 1144019866924613643) (lf 855785095276511268) (lf 1122439)) (node (lf 6862972516324592599178) (lf 12483117114) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 137998105378828) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 94563100622872) (lf 936857579513495600) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 900822186095870010) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 1130514568285077542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 7453376395475658784780) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 7084324429206577840156) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 109958276939848) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 5903624711100845686792) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 891813891221798932) (lf 3482023) (lf 3482023))) (node (node (lf 4362346521) (lf 11543429164) (lf 4362346521) (lf 4362346521)) (node (lf 119311039013001) (lf 125351037190230) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603)) (node (lf 85771235967004) (lf 909811792090628122) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 106507) (lf 1026937269984591883) (lf 936838889426518052) (lf 106507)) (node (lf 95119232770189) (lf 13422641224) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 1130496975025029142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 17046683672) (lf 999906881764573252) (lf 10134659219)) (node (lf 864795044787617948) (lf 1116994970223067194) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585318751787155488) (lf 138001997414448) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195211) (lf 7674521155976508391444) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 7084387479601361141788) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 1026930672914874440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742821) (lf 828744803935240200) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 8191048005539336503318) (lf 3391869) (lf 3391869))) (node (node (lf 12013838499) (lf 864785691555921964) (lf 12013838499) (lf 12013838499)) (node (lf 13624688778) (lf 1117018059967332442) (lf 13624688778) (lf 13624688778)) (node (lf 8523800663) (lf 972852292208689160) (lf 8523800663) (lf 8523800663)) (node (lf 1116987274916986924) (lf 7969732118148251156512) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204363) (lf 15301640203) (lf 891800694129475616) (lf 1204363)) (node (lf 1026915284114751620) (lf 954857684774584364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 1130488177992351752) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 8191237149027105013768) (lf 1007675) (lf 1007675))) (node (node (lf 774704907479523466) (lf 136348502523994) (lf 882796793409601574) (lf 774704907479523466)) (node (lf 16040452267) (lf 15435874390) (lf 16040452267) (lf 16040452267)) (node (lf 8120901717) (lf 1130525562596212762) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 7969732107153134878732) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747794) (lf 6040420376) (lf 909834883848290372) (lf 116558702747794)) (node (lf 175926223028272) (lf 1116998268757835840) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497435301) (lf 1130517868967493702) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440987) (lf 7969714097152671875092) (lf 3440987) (lf 3440987))) (node (node (lf 8117414157133615939732) (lf 85769021128732) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 125351037190220) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 6051252706886319079432) (lf 17114718383) (lf 17114718383)) (node (lf 105557411430411) (lf 882787994900496406) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 13221568645) (lf 1026922976333217803) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 3288637449) (lf 1035922479409578028) (lf 3288637449) (lf 3288637449)) (node (lf 14027448521) (lf 1130484879725854732) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529118) (lf 8781623031379431981064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433759) (lf 837755296490422296) (lf 93465468076074) (lf 1433759)) (node (lf 1573049) (lf 16643981418) (lf 1573049) (lf 1573049)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375413) (lf 101164465389580) (lf 3375413) (lf 3375413))) (node (node (lf 13745439023113) (lf 125351037190168) (lf 8191327260602071187536) (lf 13745439023113)) (node (lf 13356277955) (lf 105560230543424) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 5534653800828964536328) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 7674593213570546450452) (lf 3539301) (lf 3539301))) (node (node (lf 12819112095) (lf 1026906484061798428) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745161) (lf 116555346788436) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 7231862342004387381256) (lf 1007667) (lf 1007667)) (node (lf 10470121500) (lf 6051252716781923729434) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1122313) (lf 9060401228) (lf 936849888569327652) (lf 1122313)) (node (lf 837765199679471754) (lf 12885639232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531272257522401300) (lf 1130493676355878932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 666609717644263436) (lf 3350935) (lf 3350935))) (node (node (lf 10805715085) (lf 1026915279751708696) (lf 999917870841004080) (lf 10805715085)) (node (lf 102816351084699) (lf 9150485882748046737466) (lf 102816351084699) (lf 102816351084699)) (node (lf 14966964382) (lf 1130534359494672422) (lf 14966964382) (lf 14966964382)) (node (lf 3506497) (lf 7674755338759085572108) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 954873078205808712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258185) (lf 828743704423596040) (lf 7047258185) (lf 7047258185)) (node (lf 3473779) (lf 101165002719252) (lf 3473779) (lf 3473779))) (node (node (lf 864779649745649808) (lf 11543593004) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 972891882211819656) (lf 139646433181782) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795)) (node (lf 11543863340) (lf 972878684917268506) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1155211) (lf 1144030862041055243) (lf 1071946878650482724) (lf 1155211)) (node (lf 1062944631225090188) (lf 704588) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775720983) (lf 1130514567211335702) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 8781343810401557757964) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1116994970222805016) (lf 999907981276201030) (lf 10403111059)) (node (lf 96114251527134608856825886) (lf 9150620990736868098106) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 16845176880) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 6125012668180596998164) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635340) (lf 837755299711893532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687899719) (lf 1144024264971337800) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 7453160220494521352200) (lf 7315693613) (lf 7315693613)) (node (lf 3506557) (lf 828750302432985110) (lf 3506557) (lf 3506557))) (node (node (lf 15235080355) (lf 864785693569187884) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1144040757645852762) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 855785093397463048) (lf 17114783975) (lf 17114783975)) (node (lf 12886007872) (lf 8191102054232423186464) (lf 12886007872) (lf 12886007872)))))) (node (node (node (node (node (lf 548899) (lf 622603) (lf 891800691847594016) (lf 548899)) (node (lf 3020202019) (lf 8412616112101741101100) (lf 3020202019) (lf 3020202019)) (node (lf 12249124496039062568972) (lf 9150621013826612281444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 206716307161192) (lf 972878683709308936) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 24740957921293) (lf 126450683002891) (lf 999890383049981990) (lf 24740957921293)) (node (lf 3288719403) (lf 16643981388) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1130491477735243802) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7231844329804901122060) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 1035933474257109016) (lf 999913478834339920) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 900825484362317888) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 134704671424600) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 7453178241490100633620) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 8486367050803601473564) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 1035937872572366920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 8781325793804024987656) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 6125057705276382412822) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597603) (lf 16644104312) (lf 999887085186564128) (lf 1597603)) (node (lf 95668720124038) (lf 1026915279752052780) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 137997836484616) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 8191246156226359771144) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 126450951569419) (lf 891803992664358950) (lf 1187979)) (node (lf 4362477613) (lf 15435874394) (lf 4362477613) (lf 4362477613)) (node (lf 5973286937) (lf 1130496975696117792) (lf 5973286937) (lf 5973286937)) (node (lf 3457321) (lf 8191102043237306908684) (lf 3457321) (lf 3457321))) (node (node (lf 47830433718291) (lf 116554273030168) (lf 999906876395864132) (lf 47830433718291)) (node (lf 106115691389089) (lf 954868681233039424) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820014244) (lf 1130522267282505802) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 8486457122796149047324) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 1035953265466703948) (lf 48933166964745) (lf 48933166964745)) (node (lf 15973843152) (lf 7231844327605877866504) (lf 15973843152) (lf 15973843152)) (node (lf 9060401176) (lf 855785094336987158) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 13221666949) (lf 102263910383674) (lf 101166076002340) (lf 13221666949)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130494775330652172) (lf 6107603027) (lf 6107603027)) (node (lf 140204310257855) (lf 6051198665889813790732) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1140957193) (lf 1035913683047514136) (lf 118759604551728) (lf 1140957193)) (node (lf 16644571321) (lf 864793389076840506) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 1130525563267301412) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 972878683977744396) (lf 3522869) (lf 3522869))) (node (node (lf 18143619751945) (lf 125351439925272) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 1116998268758081600) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 6272523563778688778248) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 7674611227969055965204) (lf 3441003) (lf 3441003))) (node (node (lf 12819095703) (lf 1144000075715657756) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 1117009263874228308) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 8191093033839028895752) (lf 2023669) (lf 2023669)) (node (lf 85767678558219) (lf 7305631313796454940698) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 79174032212100) (lf 7114162187) (lf 7969876235535350530084) (lf 79174032212100)) (node (lf 59926403964941) (lf 139650862661696) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 1130514567077117972) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 936836693155217544) (lf 622616) (lf 972881985465417790) (lf 936836693155217544)) (node (lf 9224227823600260169882) (lf 102261695545402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376071249) (lf 1130514568553513002) (lf 6376071249) (lf 6376071249)) (node (lf 3211591) (lf 936825695286984716) (lf 3211591) (lf 3211591))) (node (node (lf 6862900449933387776138) (lf 116558702215196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377215173) (lf 9371900862525073948744) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 666607518621007880) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 7674755343157132083220) (lf 3449251) (lf 3449251))) (node (node (lf 105563922071696) (lf 837764093791649836) (lf 105563922071696) (lf 105563922071696)) (node (lf 58829979639883) (lf 126450951569494) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269)) (node (lf 954857688062918700) (lf 882790196339834906) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 855785095008075808) (lf 1204357)) (node (lf 6778363941) (lf 954857684640301100) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 9372063007504822370404) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437720) (lf 7453340364479616499720) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 81000834017446539126980612) (lf 139647037456470) (lf 909828290939273254) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 137999044444186) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375389) (lf 7969714092754625363980) (lf 3375389) (lf 3375389))) (node (node (lf 46731190542357) (lf 954873077803057176) (lf 122058139566174) (lf 46731190542357)) (node (lf 1144019871287689390) (lf 9150485886046581620800) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 59930430971941) (lf 1130517868430622782) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490133) (lf 6272613642368306118676) (lf 3490133) (lf 3490133))) (node (node (lf 103914654638229) (lf 900805692481929244) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035937878814244998) (lf 1026937269984591948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324303) (lf 828747002958528520) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771235328024) (lf 7969732112650693017622) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1409359877) (lf 102259682131979) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1026915279752085548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1130512367248523272) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 8191264170624869285896) (lf 1941693) (lf 1941693))) (node (node (lf 1695889) (lf 136347495776267) (lf 972868785957175334) (lf 1695889)) (node (lf 12550824099) (lf 126459138850916) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 1130514567882424352) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375405) (lf 7305676342096147333132) (lf 3375405) (lf 3375405))) (node (node (lf 10256777031044749778950) (lf 1144030862041055256) (lf 936857581124190278) (lf 10256777031044749778950)) (node (lf 106115624304800) (lf 1026926274868330560) (lf 106115624304800) (lf 106115624304800)) (node (lf 61029942616103) (lf 1130525566220091472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490145) (lf 7674584206371291693076) (lf 3490145) (lf 3490145))) (node (node (lf 4228112411) (lf 1035913683047989276) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 126450951569484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1933520) (lf 7969714090555602108424) (lf 1933520) (lf 1933520)) (node (lf 9060565016) (lf 8191210135125922136086) (lf 9060565016) (lf 9060565016)))) (node (node (node (lf 188423) (lf 105559156588555) (lf 972867685371478052) (lf 188423)) (node (lf 90068884532267569981440010) (lf 12482986042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 116562394103954) (lf 1130507969470382092) (lf 116562394103954) (lf 116562394103954)) (node (lf 1148555360443547838) (lf 7010429357724455305228) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214731785) (lf 11543085080) (lf 936856480001851440) (lf 2214731785)) (node (lf 32439015923739) (lf 900822185156345914) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523604059) (lf 137999849750566) (lf 8523604059) (lf 8523604059)) (node (lf 3522875) (lf 7305793435686459179020) (lf 3522875) (lf 3522875))) (node (node (lf 10330573011789929414664) (lf 139646433312792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 109956934762568) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 630578721601978376) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162479) (lf 81370840170516) (lf 3162479) (lf 3162479))) (node (node (lf 35736342732825) (lf 109962706092076) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013061) (lf 1035944469642133588) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056439) (lf 747672308155727880) (lf 2056439) (lf 2056439)) (node (lf 1026906486276390940) (lf 828753601236353050) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 109960827576454) (lf 116557292978260) (lf 891802893152731172) (lf 109960827576454)) (node (lf 11068532859376786292772) (lf 13422510152) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510330671253) (lf 1130491477466808342) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 15301640216) (lf 909834889216999492) (lf 1812127763)) (node (lf 12953559213) (lf 1026922976333447226) (lf 12953559213) (lf 12953559213)) (node (lf 193520355442768) (lf 138000118644778) (lf 193520355442768) (lf 193520355442768)) (node (lf 3408201) (lf 6124994653782087483412) (lf 3408201) (lf 3408201))) (node (node (lf 837756402512576650) (lf 126454307012636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276696404162) (lf 109958277021768) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288176133265261412394) (lf 6124994647185017716744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3187075) (lf 5903651740395191353366) (lf 3187075) (lf 3187075))) (node (node (lf 6644129827) (lf 9150422824656682041388) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 139646433312854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 891787497708060680) (lf 8121147495) (lf 8121147495)) (node (lf 1035922481624170540) (lf 738678303040503840) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1204359) (lf 1106010) (lf 7305793446681575456800) (lf 1204359)) (node (lf 125355869642914) (lf 94565114150956) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 1040507) (lf 7453367386077380771848) (lf 1040507) (lf 1040507))) (node (node (lf 6346382602072256233604) (lf 126452897726554) (lf 101166210678822) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 1130512368456482842) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 828752500785184780) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670547) (lf 1144024264971190296) (lf 8191246189211708604484) (lf 117108525670547)) (node (lf 1144019321196232862) (lf 105559156686912) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134550210374361710628) (lf 1130534361105285182) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490135) (lf 7305631310497920057364) (lf 3490135) (lf 3490135))) (node (node (lf 121506572181645) (lf 9371846795140289593372) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 6040502348) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 7674539163777948139528) (lf 16040911055) (lf 16040911055)) (node (lf 1138712) (lf 7969741119849947774998) (lf 1138712) (lf 1138712)))) (node (node (node (lf 9463472261) (lf 102263641817146) (lf 747687705076613156) (lf 9463472261)) (node (lf 3288653833) (lf 1026915280154820652) (lf 3288653833) (lf 3288653833)) (node (lf 44535523156041) (lf 1130525561388253192) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975227967) (lf 936823496263729160) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302663) (lf 1144050653250650123) (lf 891806189405732906) (lf 1302663)) (node (lf 20669939732) (lf 15435907174) (lf 20669939732) (lf 20669939732)) (node (lf 16644776136) (lf 1130494776941264932) (lf 16644776136) (lf 16644776136)) (node (lf 3178801) (lf 8191120057635816423436) (lf 3178801) (lf 3178801))) (node (node (lf 10134634630) (lf 7114244120) (lf 8781650087062056714310) (lf 10134634630)) (node (lf 4765294659) (lf 1144019866924793920) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1130534363252768862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 747678905225494548) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 1116978477548650524) (lf 6375858207) (lf 6375858207)) (node (lf 57730333810761) (lf 1144050653250650188) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 6272631650169745866760) (lf 974899) (lf 974899)) (node (lf 139647037456408) (lf 8191327228716233981974) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 1237127) (lf 109960223178824) (lf 882806693040783396) (lf 1237127)) (node (lf 783720904639398026) (lf 136351925076026) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531272257522516036) (lf 1130534357749841932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 954857684640038936) (lf 972886377069330480) (lf 5436088337)) (node (lf 105015911276715) (lf 8412616119798322495546) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 1130517866820010022) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 7379472334386467536924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 1117002666804346952) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032807) (lf 6051198663690790535176) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 936849887495585812) (lf 3359091) (lf 3359091))) (node (node (lf 87045020344130017658339344) (lf 11543461932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 972891882211819716) (lf 126450683035734) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056419) (lf 7453232278088559411208) (lf 2056419) (lf 2056419)) (node (lf 1116978477548142603) (lf 84669375053850) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 221195) (lf 1035944471588290644) (lf 8191327236412815376420) (lf 221195)) (node (lf 130303739125901) (lf 136352864600136) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 137998776008726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 954865381221548056) (lf 107764488405060) (lf 10403094675)) (node (lf 1564735) (lf 1144016568389943354) (lf 1564735) (lf 1564735)) (node (lf 193519952724000) (lf 138002265882672) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260747) (lf 7969669061156398088212) (lf 3260747) (lf 3260747))) (node (node (lf 15944730714125) (lf 837755297698627612) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 1035937872303833160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742797) (lf 7010438362724686807048) (lf 7315742797) (lf 7315742797)) (node (lf 3416479) (lf 693636812966674454) (lf 3416479) (lf 3416479))) (node (node (lf 15235063971) (lf 864785692227010604) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 1144039658134208602) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798679) (lf 999873890375565320) (lf 7986798679) (lf 7986798679)) (node (lf 12483354682) (lf 738678306798600224) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 1335435) (lf 15436144742) (lf 909815092638990368) (lf 1335435)) (node (lf 125355869642884) (lf 954857685043019820) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 1130491476527284232) (lf 14027448523) (lf 14027448523)) (node (lf 2089211) (lf 882780300735184904) (lf 2089211) (lf 2089211))) (node (node (lf 774704907278172292) (lf 136347495645195) (lf 7453376409769309945894) (lf 774704907278172292)) (node (lf 12819226791) (lf 868438) (lf 12819226791) (lf 12819226791)) (node (lf 5973385241) (lf 137999044902938) (lf 5973385241) (lf 5973385241)) (node (lf 3211559) (lf 8191093036038052151308) (lf 3211559) (lf 3211559))) (node (node (lf 116558232961156) (lf 125351037075480) (lf 7969930296323065118788) (lf 116558232961156)) (node (lf 175926223028256) (lf 1144019866924712000) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820260036) (lf 1130525565549002822) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473755) (lf 720657311219318804) (lf 3473755) (lf 3473755))) (node (node (lf 8117414157133615939724) (lf 1116978477548535836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852103) (lf 126450683035724) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773452495) (lf 6125039683181291503624) (lf 140203773452495) (lf 140203773452495)) (node (lf 109960223064088) (lf 891795194289455126) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 10000375941) (lf 1026922978950807610) (lf 7674611236765148987428) (lf 10000375941)) (node (lf 7046832165) (lf 9150620983040286703660) (lf 7046832165) (lf 7046832165)) (node (lf 14027399313) (lf 1130488178260787212) (lf 14027399313) (lf 14027399313)) (node (lf 14093884496544902529086) (lf 999873891047030792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695903) (lf 900805692213133336) (lf 7674755355251759988778) (lf 1695903)) (node (lf 16644571321) (lf 17046683754) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002698) (lf 1130511269615927332) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391797) (lf 891789696731316236) (lf 3391797) (lf 3391797))) (node (node (lf 48929945346069) (lf 7114276888) (lf 972891875701358672) (lf 48929945346069)) (node (lf 13624713411) (lf 1116998268757950528) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 5682227753418909384712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 7969741118750436147220) (lf 3359079) (lf 3359079))) (node (node (lf 14966595743) (lf 9371972895929856196636) (lf 14966595743) (lf 14966595743)) (node (lf 99135754527527676485877828) (lf 1117009263874195540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091)) (node (lf 837755301926486044) (lf 6125039693076896153626) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1677795333) (lf 6040420363) (lf 999900283352629284) (lf 1677795333)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (node (lf 121510599237843) (lf 1130494775867523092) (lf 121510599237843) (lf 121510599237843)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 1116987273641295896) (lf 118754235842608) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 9371846811632964010042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17047478430) (lf 138000118186026) (lf 17047478430) (lf 17047478430)) (node (lf 3522881) (lf 7969903243938975268876) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 102265050841116) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 8412670170690432434248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032777) (lf 7305577260705321746440) (lf 8121032777) (lf 8121032777)) (node (lf 3252619) (lf 7453367392674450538516) (lf 3252619) (lf 3252619))) (node (node (lf 88521290514576) (lf 136350985551916) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211803272) (lf 1035953265466703958) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1859763) (lf 747672311913824264) (lf 1859763) (lf 1859763)) (node (lf 837764092583575559) (lf 999900282681540634) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 1269899) (lf 9060434006) (lf 101166210220070) (lf 1269899)) (node (lf 1062952877763674252) (lf 737356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 1130517865746268182) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408153) (lf 6051252709085342334988) (lf 3408153) (lf 3408153))) (node (node (lf 12013723795) (lf 954868679756480536) (lf 108864000032838) (lf 12013723795)) (node (lf 106115691405487) (lf 1116994970223198266) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 138004682096688) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 6272586620770541846548) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305586188) (lf 7379562406379015110684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630687883331) (lf 8486529204579442917448) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 7674521149379438624776) (lf 7315497005) (lf 7315497005)) (node (lf 3539325) (lf 7010483406417541988374) (lf 3539325) (lf 3539325))) (node (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710733) (lf 136347495776346) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654621749478) (lf 882806691161735176) (lf 139654621749478) (lf 139654621749478)) (node (lf 13422362631) (lf 747685506053357600) (lf 13422362631) (lf 13422362631)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1138764) (lf 936836688792387616) (lf 77978150488493595035746308)) (node (lf 368677) (lf 8486403088396713525292) (lf 368677) (lf 368677)) (node (lf 12249124497688531337228) (lf 9371981942711529554020) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 206716307161176) (lf 999900281473581064) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 42334217805837) (lf 7114244107) (lf 91266444820518) (lf 42334217805837)) (node (lf 3288719399) (lf 17046683724) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 1130493676758532122) (lf 5973401685) (lf 5973401685)) (node (lf 3244315) (lf 7305631306099873546252) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 1116998268757737496) (lf 114361558171728) (lf 1220629)) (node (lf 140200551866543) (lf 900825484630753344) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007331) (lf 1130511271360757822) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 7674539170375017906196) (lf 3391829) (lf 3391829))) (node (node (lf 121506572230805) (lf 864776897476165660) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486189767) (lf 9150620998433449492552) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 5903651732698609958920) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 6272631657866327261206) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 747687701318516772) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 94565114232876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 138001058430984) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 891787499989942280) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 126453166194790) (lf 8781559997477323096102) (lf 1187975)) (node (lf 11215908654132681342992) (lf 868442) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901657) (lf 137999447097376) (lf 8120901657) (lf 8120901657)) (node (lf 3195179) (lf 747674510937079820) (lf 3195179) (lf 3195179))) (node (node (lf 47830836387863) (lf 1026937269984591896) (lf 8781560015069509140550) (lf 47830836387863)) (node (lf 106115557171361) (lf 9150539929242110165056) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 7231862348601457147924) (lf 3375457) (lf 3375457))) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 125351439925324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1949932) (lf 7305631303900850290696) (lf 1949932) (lf 1949932)) (node (lf 9060433944) (lf 972878684648833046) (lf 9060433944) (lf 9060433944)))) (node (node (node (lf 13221798021) (lf 1116994970222805003) (lf 891802890870849572) (lf 13221798021)) (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1130496974353940492) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 6124985642184786214924) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214731789) (lf 85769020735512) (lf 122058139484208) (lf 2214731789)) (node (lf 1531963) (lf 864793390150582330) (lf 1531963) (lf 1531963)) (node (lf 14832795804) (lf 137999715991588) (lf 14832795804) (lf 14832795804)) (node (lf 3359035) (lf 999900281742016524) (lf 3359035) (lf 3359035))) (node (node (lf 48930482233365) (lf 1144039658134208536) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235342531) (lf 1144019866924957760) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 630578717843881992) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 101165002260500) (lf 3457387) (lf 3457387))) (node (node (lf 14966579351) (lf 9372062967922403770396) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013063) (lf 8486529211176512684116) (lf 119311039013063) (lf 119311039013063)) (node (lf 2056437) (lf 738665112659066888) (lf 2056437) (lf 2056437)) (node (lf 85771235803164) (lf 7453205266386399789082) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 900799099506311300) (lf 136347495530507) (lf 8191237164420267802660) (lf 900799099506311300)) (node (lf 26941055082509) (lf 13422395464) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 1130525562193559572) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 675616916899020812) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 14227767320) (lf 104465953521726) (lf 1204243)) (node (lf 12953559227) (lf 1116994970222952506) (lf 12953559227) (lf 12953559227)) (node (lf 6376071201) (lf 1130517867088445482) (lf 6376071201) (lf 6376071201)) (node (lf 3227975) (lf 8191327223218675843084) (lf 3227975) (lf 3227975))) (node (node (lf 711654513434574986) (lf 10469687324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853765) (lf 109957203279944) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 5682272789415183171592) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 936830093333495828) (lf 3473785) (lf 3473785))) (node (node (lf 2885984291) (lf 837764094731173932) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1117019159478976598) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 8191120055436793167880) (lf 2007253) (lf 2007253)) (node (lf 94564040146955) (lf 936833391868379162) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 1335429) (lf 1106006) (lf 972878685319921696) (lf 1335429)) (node (lf 125905692565667) (lf 94563771973676) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 1117019159479009382) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437688) (lf 7969849198544423469064) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321394720901) (lf 139646433148939) (lf 936849888703545382) (lf 86321394720901)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 5973401673) (lf 138001058578458) (lf 5973401673) (lf 5973401673)) (node (lf 3391773) (lf 720652913172807692) (lf 3391773) (lf 3391773))) (node (node (lf 5704458261) (lf 109956934729752) (lf 130854232637544) (lf 5704458261)) (node (lf 1144019871287689374) (lf 9371846814931498893376) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57731139018789) (lf 1130522266477199422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 720657307461222420) (lf 3539285) (lf 3539285))) (node (node (lf 121506840682645) (lf 7822320292945868685340) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177416278150) (lf 1035944469373550668) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438291535) (lf 7010456377123196321800) (lf 69826438291535) (lf 69826438291535)) (node (lf 94567060045848) (lf 738672809240461334) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1409392645) (lf 954865384644313146) (lf 7674593222366639472676) (lf 1409392645)) (node (lf 3288653861) (lf 1035922479141044268) (lf 3288653861) (lf 3288653861)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 909801898499457032) (lf 1810621) (lf 1810621))) (node (node (lf 1302667) (lf 136348770959466) (lf 999890383721447462) (lf 1302667)) (node (lf 12550824083) (lf 15301689444) (lf 12550824083) (lf 12550824083)) (node (lf 14564360392) (lf 1130517866417356832) (lf 14564360392) (lf 14564360392)) (node (lf 3440941) (lf 7453250294686092181516) (lf 3440941) (lf 3440941))) (node (node (lf 10256777031044682629126) (lf 6040502296) (lf 8191327255104513048646) (lf 10256777031044682629126)) (node (lf 106115624272032) (lf 1035933474257289280) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273252903) (lf 138002668781648) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 7969732111551181389844) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1116978477548617756) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 1117019159478976588) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007735) (lf 8191075019440519381000) (lf 1007735) (lf 1007735)) (node (lf 9329000472) (lf 882787997316579350) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 319495) (lf 1035933476740448320) (lf 90166933192740) (lf 319495)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 1130514566540247052) (lf 1744981) (lf 1744981)) (node (lf 1148555359906676926) (lf 7231790286609372577804) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3288473609) (lf 837764092583575576) (lf 972885277557686320) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 7822320309438543102010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6376087583) (lf 1130507971215212582) (lf 6376087583) (lf 6376087583)) (node (lf 3162431) (lf 7674728317161321299980) (lf 3162431) (lf 3162431))) (node (node (lf 10330573015638421438472) (lf 1144050653250650136) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 46734412128323) (lf 1026930672914759752) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273498697) (lf 5534689829625983565832) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 855785094202769428) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 11543347244) (lf 2214830105) (lf 2214830105)) (node (lf 114912455598217) (lf 1117009263874359380) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651)) (node (lf 1035913685531148316) (lf 747682207518474266) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 109960827576452) (lf 116554273030155) (lf 8191264186018032074788) (lf 109960827576452)) (node (lf 11068532857727317475340) (lf 125357748158536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 1130493676490096662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 7010456379322219577356) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 15435874328) (lf 936856486981271620) (lf 3422773267)) (node (lf 12953559197) (lf 1026922976333479994) (lf 12953559197) (lf 12953559197)) (node (lf 1585318751787155488) (lf 1130534359763107882) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3457353) (lf 675621311187435540) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 10469851164) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 1117002666804428872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288167125515646877738) (lf 6272568599774962565128) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3219847) (lf 828747003898052630) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 9371783753541599313964) (lf 11208532131) (lf 11208532131)) (node (lf 113263322349706) (lf 1144050653250650198) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147479) (lf 909801896485978120) (lf 8121147479) (lf 8121147479)) (node (lf 94565113888779) (lf 828752502127362080) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1335431) (lf 737291) (lf 882793494874718240) (lf 1335431)) (node (lf 1026915284114751620) (lf 1116987273641558060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 1130484879457419272) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 7674728314962298044424) (lf 1007723) (lf 1007723))) (node (node (lf 702640716170477700) (lf 126450683035659) (lf 1071957877524906022) (lf 702640716170477700)) (node (lf 11745452199) (lf 737366) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 1130514567479771162) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 7305649320498383061004) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670533) (lf 116553870311448) (lf 891820485338775620) (lf 117108525670533)) (node (lf 1581121) (lf 1026926274868248640) (lf 1581121) (lf 1581121)) (node (lf 13134568224772871192612) (lf 1130514570298343492) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359067) (lf 7453205263087864905748) (lf 3359067) (lf 3359067))) (node (node (lf 6936696433977169445004) (lf 85767947386908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964805) (lf 136347495612492) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 8191047997842755108872) (lf 16040911023) (lf 16040911023)) (node (lf 102263641554968) (lf 8191102048734865047574) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 10000343173) (lf 102260621656075) (lf 828755800930730020) (lf 10000343173)) (node (lf 7046832167) (lf 9150611975841031946284) (lf 7046832167) (lf 7046832167)) (node (lf 5436448841) (lf 137997836943368) (lf 5436448841) (lf 5436448841)) (node (lf 69826975096895) (lf 8191327221019652587528) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433735) (lf 774704900767711256) (lf 909820588183650346) (lf 1433735)) (node (lf 169328146415636) (lf 136354877866086) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354006204616) (lf 1130496975964553252) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244337) (lf 765688909446594572) (lf 3244337) (lf 3244337))) (node (node (lf 10604437638) (lf 136347495612440) (lf 936859780147445834) (lf 10604437638)) (node (lf 5033730115) (lf 1026926274868363328) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 138004682096744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 7231871355800711905300) (lf 3457381) (lf 3457381))) (node (node (lf 10805829787) (lf 1144000075715526684) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852041) (lf 116554273046612) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007715) (lf 738665108900970504) (lf 1007715) (lf 1007715)) (node (lf 10470088732) (lf 972859989864153110) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1368199) (lf 109960223211592) (lf 891813892295540772) (lf 1368199)) (node (lf 837765199746654346) (lf 109964048269376) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1531272257522515988) (lf 1130488178797658132) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 94563771711512) (lf 108858631045168) (lf 5436219409)) (node (lf 105015911276699) (lf 8486403096093294919738) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 1130525563401519142) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408193) (lf 8191246158425383026700) (lf 3408193) (lf 3408193))) (node (node (lf 85232590831888008332066826) (lf 774704902915325980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1144024264971223112) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274569) (lf 6124985639985762959368) (lf 7047274569) (lf 7047274569)) (node (lf 3391859) (lf 972878684514615316) (lf 3391859) (lf 3391859))) (node (node (lf 106113677910173) (lf 125355869110316) (lf 106113677910173) (lf 106113677910173)) (node (lf 936859236700815496) (lf 7114276950) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403)) (node (lf 1144000075715018763) (lf 882806692369694746) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 352267) (lf 116555346771979) (lf 972867686445547556) (lf 352267)) (node (lf 846771849111306380) (lf 139651399532616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 1130507970141470742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 7674539165976971395084) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 102260621656088) (lf 936857586492899398) (lf 12013707411)) (node (lf 69823350956091) (lf 1026922976736215098) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 138002668585008) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 675621314945531924) (lf 3293515) (lf 3293515))) (node (node (lf 18143888187405) (lf 7822257242551085383708) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404100) (lf 109958277054536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742765) (lf 7231799291609604079624) (lf 7315742765) (lf 7315742765)) (node (lf 3441021) (lf 6051252714582900473878) (lf 3441021) (lf 3441021))) (node (node (lf 11476983971) (lf 864785692495446060) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 126450951569498) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 74773770403848) (lf 17114800375) (lf 17114800375)) (node (lf 12482723851) (lf 747685502295261216) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 1597579) (lf 15436177510) (lf 936836690403262496) (lf 1597579)) (node (lf 6912532515) (lf 8412670155297269645356) (lf 6912532515) (lf 6912532515)) (node (lf 14027448519) (lf 1130493675550572552) (lf 14027448519) (lf 14027448519)) (node (lf 2056379) (lf 7453376393276635529224) (lf 2056379) (lf 2056379))) (node (node (lf 139275) (lf 139646433181707) (lf 7674737338654227218470) (lf 139275)) (node (lf 16040452263) (lf 16643981398) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 1130534358689366042) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 738667311682322444) (lf 3227943) (lf 3227943))) (node (node (lf 954848892909928580) (lf 136347495530520) (lf 8191291225207982391364) (lf 954848892909928580)) (node (lf 175926222913568) (lf 954868679890862144) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260004) (lf 138001997692998) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490139) (lf 6125057704176870785044) (lf 3490139) (lf 3490139))) (node (node (lf 8117414155484147122316) (lf 1144000075715411996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874311) (lf 7114276940) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 6272613635771236352008) (lf 140203773452463) (lf 140203773452463)) (node (lf 9060319256) (lf 936831191234248726) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 11074117765) (lf 1035930178205564986) (lf 7969759141945038684196) (lf 11074117765)) (node (lf 7046733833) (lf 1116987273641803820) (lf 7046733833) (lf 7046733833)) (node (lf 114912791167120) (lf 1130491476795719692) (lf 114912791167120) (lf 114912791167120)) (node (lf 14093884496544902398014) (lf 1071931485487693832) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695919) (lf 85767007469592) (lf 8191264189316566958122) (lf 1695919)) (node (lf 16644571321) (lf 139654620758136) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002650) (lf 1130512369127571492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3424565) (lf 909804095509233676) (lf 3424565) (lf 3424565))) (node (node (lf 18143619768329) (lf 136347495645208) (lf 999913473465630800) (lf 18143619768329)) (node (lf 14161584323) (lf 1144019866924826688) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 5903588682303826657288) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424615) (lf 8191102047635353419796) (lf 3424615) (lf 3424615))) (node (node (lf 10671579287) (lf 1035913683316555804) (lf 10671579287) (lf 10671579287)) (node (lf 99135754527527676485861384) (lf 1144030862041071700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059)) (node (lf 85767007469579) (lf 6272613645666841002010) (lf 85767007469579) (lf 85767007469579)))) (node (node (node (lf 1677860873) (lf 125351037075467) (lf 101166076461092) (lf 1677860873)) (node (lf 26941055131685) (lf 126456722931776) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1130496974890811412) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 12482723864) (lf 130849266532400) (lf 10805715081)) (node (lf 9224227824150620029082) (lf 102260353368122) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943691934) (lf 1130507971483648042) (lf 139652943691934) (lf 139652943691934)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 105563585773596) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853827) (lf 8486457146985404858440) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084363) (lf 7674512142180183867400) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 7674728321559367811092) (lf 3375481) (lf 3375481))) (node (node (lf 105563922088092) (lf 139649520484396) (lf 105563922088092) (lf 105563922088092)) (node (lf 1663051) (lf 125351439925334) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 8781397851398063046664) (lf 1728691) (lf 1728691)) (node (lf 837764098019508268) (lf 7453340374375221149722) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1400971) (lf 9328869462) (lf 891803990382477350) (lf 1400971)) (node (lf 8707709974640019669132) (lf 15301640268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 1130525562327777302) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 6125039685380314759180) (lf 3490073) (lf 3490073))) (node (node (lf 14161207443) (lf 105558888153112) (lf 1071965575314260038) (lf 14161207443)) (node (lf 106115691405471) (lf 1144016568390074426) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 693635709696950292) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397525) (lf 864776896133988380) (lf 88521223397525) (lf 88521223397525)) (node (lf 98530627489893313900199942) (lf 1026930673317609544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429720636300764741676) (lf 7969669054559328321544) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359103) (lf 7674566193072293806102) (lf 3359103) (lf 3359103))) (node (node (lf 15235113123) (lf 900814488574951468) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 139646433312858) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929)) (node (lf 13422878792) (lf 7453250305681208459296) (lf 13422878792) (lf 13422878792)))))))
set_option maxRecDepth 524288 in
private def p28531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1341428659253b105c209929c98b3089400781ef257a316461b823b198d4b0e30e861f038a0c52960d2070542187430f92aaa57f08ec65a52ab83820c52941c0f5243d316611e82411842307c0f78212987731649418c3b02e230f2941c17702e6315a62ccc59190a05d461f4c6f81a630fa467d283240e0a8491292bd001a00dc01c92ab243e04c4467822f18b604e463748cf845e233a95ec0530c4a019407085ac919f187c46788d9007249b46438153116d04c602a81c50261494e30e92530b414aee1fa92ad883a16a20edc32501be076a949c2ab25254a0e11a8237186d1ae69418c6b034a31b22c7c6b9009e19cc35080a30b1e088a93fd2ad24fe311a95ccce52352338a95bc1e90a62088a95acc7318be308c959c13b02514ac606780c918294abe1178235183d4ab61338261196d4aae01c92a9845e3282953c1c525454a9634c86638eba198a951c055026d4a8661791a918594a6606180cf1842014c94c529f8aca334a94eccd32352334294dc04d014649340975299819e0324610921918894a5e30e847f09c6335a94ac0d701454a4e15991d105a14a463c086c6a51f038c0f15247819e0324923926318294a3605e8314a51702041f8528981a6033c60e528785661bfc302528580f60262941c1a703563212940c47b17ad49fe12f8c42a33300dc8cc527d99a614c468c527b8ede199a8b0c5c30c4645843aa465f8cbe18fa93cc0dd007e025293bc76f0d4d019e1e48066a4eb10ac9305273834a05cc051808b24e319b43b68664a4df01ec01a8094a4db18a43138035006e067a931c41d24c51bae20a84191a31196e37580a30cb619da935c671014549a605183810ce2499e3ae86e6a4cb013c0288cd0a4c701ec1f84385867211fc1c252618c3a138a92fc02104b5497691c8ca6a4b7105420c925999ea46a4679521180fa484268ed1a91a39495e0769196a4ab035c2078658a4a7102432c5251806e01928cbd1970145493e3ae8678a49b19e43ae8670a32f19cc35cd197025119660518675054e196435c524ba2ea16a2924c07500ee322a923c0d7019e30c2906c07b03164832922c0350131483e9078660a4870a74920c05704491a263a78688a47f32f460f839b197d48f630f81f704b548ee03d8096a473060491552378ede1a1291ac6290c4a187c13e828100fe0a649185233850248c60f8825aa45f109c271522d8ede19ba915c61f245301f40b452278c52187c30e83310619489630f861d03760c9418852238c3a0c52910c0d900c9487e0e091eea43b03cc098521b8c3e087603f821ca31b02048c65219806a01923a1c7750e85484630f9210843b0a6412b4215842a003c10e521787a201aa90ac07d2421484e2718d34a42303ec0b6520f8eda19b2906c03d0129482e20b84131a4246a469552098c3e187405a80b70629481e31285a6a40b187c30e9203815202ac18a520180ae47fe14e91fd83de0892035c05300d547ee31285d50b8e00e401d8522a3f3456430151f780b20cec1c651f5802247ce0128212a2df00ec8b7465f8efe197c3b8c7710c4547c606f8064a3df187c8f6c07d02d947ae21584e2861f1254515430d861e02ec18651e98b26192a8e8d1d10d8d07ee0fc81fb0bc1479e2f184ab0c1947962f38630a3c7073c27845538bda154c30151e18bd6474a37fc7610d7b1dd435e46538ca61bfc21c41e181c607828efc5f506f612028eec0bf09c1476e8c88026a3b3074c18e51d789da475638387750e51474e30a863ea3a31e0435d5193856a1afe31191930d7d473e21985a48eb31d642e147098eca1c2238bc7170f021a3233fc61d0bee192a32ec65d0cfd473638291cb8f021c5a8e4c5e30c191c463c08710a38f187c16f82e1055a09528e2c7650d7d470e01080230a1147060ff829b04a946fe177863084a70a6412951bd852e09528ddc603237313b48dbc7630eca1caa8dac5e50a3a18ac2374489891246ce2218454a36307cc0f891a2a35f0b7c8d1807f03e20a6412a51ad86020b7a8d5c62f03be07740dd8328a3530204212834307e9469e8d38e31073e388a8d3d19d1c6a0e8c71051a58232008410c42e38c3e0ba417151a38c3e0b8a367c0a9015a136a17dc289054e0bec35a876d0d9d468630e82ed0c61467e05680bd03b946761da839d1c4d466e02c8388a333014c06f80668dd31ba48cbc74f0cf54656311873523271d943bb519183e607d42f0518f80b210941c4518d884e0fd28c5c5f709b1462602c860d0bf20e428c3c3d300cd461621780c0a30703e42265181884245fe0de84daa2fb037c8bdc05300c9079630e917522f1077e0f280a903bd18462f18610a2f330bc25c8c34a2ef06f40ee43ef81020cf41f744dd883e01641e0833b0715136626e80bd09b145d60de91738842137a8b8c053083e0f241c5516f80a603841e7806687df10741f7516d883e0f241c4516b8c460c6c3b987750dad45a61788630a2cf18641f1857522cb12f48b1c6230e2e45863c08770a2bf181428987610e671dd4399515d8c461ac43a98778a2b718641f184c2a2b31d7c8abc7810efd45562f784970c0d454e0818166a2a3176c2e885470a82453e14f8224a29b11242258026a297181c8a4c5b5056508b60fb82970459451e30c84cb088e12f21dec48f086e0ef28a2c491094629aa1dec37b0779) (q (ReplayFast.packedGroup 6 0x328609b92c5193d0fb62b283ec8d370b248b043e78c3a18e425c89b683db0a3c65041eb87e2348a0e2c41b025a068c05e80bb0096187434d8c8d03d633c40dd81c50392481c6538c7519f21684002813f01da149c67d8cf3074e105c23f812b0dd20e0a0f5c41b0d3602f405d80af03d6496c67e800519e610441f88cf483d7106c976869b19ba0a3c0968c8d059649240d180bd0176012c309861d0c3e028c337876f0d0a1a9c3798cc519e646a467a8003000a33f42b28aff15e2093412583eb0c6a12ec0b4c1ed03d615f48b040058c3a05a2001c28f0596000c002815b07ce0932662c12d08364bb4924869b19ba0a3c0d1804b014619c43ae86e7017a02bc67d83a7198a0e04199833925f5331605e80bb0c3a149c2958cc49a4311fc94d46eb8dd634842088d2aa6274bb41208ceca6230904694530f8482344a4f0c31905962782986c6a10512337a34dc41b198e1a6a985c413082e342c8d48d0885274c2c1498295199d4c2e66d82911a29347668e8d26a61312e467a5307991208d464652fd8aca2bc291fc0cf18e92b0e12e82568eaf1dd43ab85c289a7134c561441b8836482e11a91fd847233ea68fc04302310be616582f899b302f4054843e998b168467e4cbf80ee01cc03c8ca5188e339493184e919cd0a3602d828c8d430a3c1428cf082d314f42d0412d82d2070c0968cd7198e331411f8d3282d305a4096841b99b209046664185805600b4622818518b905a605e80bb015e18740b484130836105c90585a10a7a0fc468c416983821a840b4823f1a2505a635092ed02d2347a650c29519dd05a60b486e70eba19c40db81a30096016c03b828f051a028a350c1690dce1d7433881b70382068c0258cc7260e32ec6508077051e0334051416982d202ec05a86a125fa47f405e80af0096016c66091a907ea32fc199833d08fe48fc1bf5307a5da331c65b52fd8d4202f405d80b5015e089401283f5047e34a2350d2ed02a204dc3508565198e32dc68fc23f19d9331e05d80b523f91a860b480bb016a012c112822b03de149c1c286a1199208fc69b46a18a7a32fc11f8d1e8d3708ec1208cc682d348340b4412da41a04b411a8c74825b06dc02d812d051b03349448ca6825b07040a88137036e070c0d180bd0176012c11a823119e233e465392fd051a1d3c33d869b025a4c0c35053058836482a981c61d0c3e2aac17b8a4c825b19ec0d1804b027e132c09646a1834602bc025861f027e04a40ea80e702de05aa2c5c41301450a3614681e900ee187433986a10146088c293858b0b42482c69a5301a59e2b1a916c007014648b432a52ff8cea0924355c7250d554bf630f8cb919ba48c603f9230826b015409a52fb87ea33d2345c1ad00ea1a2a369c05501e61b4a97cc1f104f94bde07981308da706e4099468b85f2055436987250d154bd696e86ff8dfe4b32938d27101454bce01f827325e307c410952ef99ba0b2c67852ed80fe47fa36cc6d9063d4bae14f85a68cd317fc16046638cc619a2974c2cb04914b9e22384cb097d4b9603b8248a5c70a9418f52e18c52189414051ff8c3e47fa364c7750d914b7e029803723e14b0638186d50cd548f602c841f06760e2236cc7630db1483e11e8c9ca3ff07dc14b825aa3f7187426c51b783960cb2640c60518db188c3b087750ee51a963a986a498af30640b4cc750482320209bc13702d123e6051920f00c504de6368aa70c3a2af447c8821026e315c0db91ef004213346308c67046a137c62e80bf044904de4788c6d104204ec8db8c6b037204da8dbcaa70c3a2af490681b723de31d4010823518e2089426680bf09be31fa636cc6d0c3a2af455384cd09b230d2636c8f901be208431385c70bae23c40328039007647ec23a8aaf1522082c0878c5a82d331b40b44c8f8c520cb247cc1690c3e23e403e80f502d605fc636c629259e4b4417a832c92f725ec636814b183125ee0a18141183923e60b492cf25a20bd431488431836014c01b806501be0cb2421cc8d04823272363c05501e604d235cd1b709e105a636386b9192233fc15d861f0c521894678832d02d206dc91c8cbb0502081c4f546b98c3a187c363830d108a210c35c92c10c3e18a43138c8f18ae0c940cd897b021623e235cc6290c4a4a0c6478c8d23fe321c103822f0d72322413c829d247947fe9418c8d240a47fc0218c89046a019460d46c78b8e1754309862505560b4436387810d760acc101820b0a3e2aba96ec5eb0c0905a603e86290c4a187c19681b702da05a491c8021002a00340ec821300ca09f4614825b046a0a5c66747198eea1c6296dc2a1240d4b6627891b70c0d1d8e3b28762a5af19d405152d58e2a1cbc3c347078eea1c1a969c2ab05694b3e18b861f259e294a968c61f259e2b1a57bc54d15ed4b3e30e8abd05ee298231fc5f309a218fa966c2ab05654b2e68584151a294b2603e861f04b2095c01080bb23dd4b1e1e685aca42306dc91c520d837e48420c2c07d0c3e03d40c2816aa3c3036c906477f8f021dfc8f052c59916159464b5227a44e481a95ec039257945e68bc8c1aa5871874150861f0629489e30f82a10c3a0c5435c81bb244d4a6621180c098b30a141438cca919f10bc26f46b9919e481c96082a1244a4b0c35c921b2492187430f9209061a0c5418b81c918b231c4665929919ae) (ReplayFast.packedGroup 6 0x344204805f026e012c2c78bdb00ee028c338875d0cf232d402585311957320c9598c688b1f0de42e685d50a96034420480bf0166012c30e80ef1a56334c41a8c7b18ca07a403b858e88630de430f80b3025a05b4011843307e610c263fccb3247231522c7c13b0b1e2ae25edccef0a62332a47bc47f1989194e02f842f0c6e10a420480b3025a187c3298c971a4e48340b68c7b01ce348232dc07d0cb520d602f812d0c3e325c672865ba4be05b2329c05f026e0f8c1254637836206d463f920d1935092e03c83a10096028c329866c81df012c03c865b262d017e09680ef0186033c068805f262a33dc03d92070542108c904405f81de034406780cd1a66017c125933926a633e2125c0ef019e4c5466e807b23fe333407780cf23f9017e31b842301de033c09680d10496017c678463781de0f8606880cf19ed017e16580ef1a66187c02f88f681df481c41a80ef1a6618a430e861f17b60f849828c531a1a18dc1658af115ea163469a9175065a32cc63bc319158918de07783e1259646a431b43e197b603bc2048c77000a07141f08d090822342a1f0c1c51a66187c165928107c22bc263bc0ef081204b430e8c772616138c6884c7798ee4c2468e8bdb1a6604b4314861d0c3e0b2c9319175065a2b1418c8caaa4c7498c98c8d1ca4c703bc68e8235253931de9848d1d17b603bc204841118ee03bc20b84111a660b2c99a82450c52189430f8d2724c609f4628929f84c2279a68ec0ef025a3474679925908264d6293cd30314b534760778411082e33d41f88cf897b703bc0968bdb260a314c92d8419082a4d3468e525b99de01fc8ff823519b53436077934f1a62105431b91a91a45314e92d8cfc97b703bc0968bdb18a64ae4209932919d5314e20b932f07e233aa5edc4092655092e67b8cdd05362f6a077d207106a481c9a78d0d00ea012c077824b25da4c34051866f0ede1a9c3429313261e0a7c02b8d3300ea04b430f82cb1072056c000824904c24c2421180c101ba09046294cb5a53e336a125d207269e3434077824b0d4232d4961424ba69e3434125934901de4d449ab4d0d835a069468693448497092c96186a101de32d669980750096187c051866f0ede1a143538235199e0b2c41c815b02b200040b7824904ba098412f8c4524f232d2125c37901de4b0c1259356a58703bc9a7823519a903be90380ef106b04b496140efa40e33c40d680ef25da20d2077d34f19ee108c67881ad1a6601d4096804b0c26187430f932d014619bc3b7868526ba4964995926119ba4bbc0778cf8a6bb33c40d6934f19ee0de41258835906a33729adc2cb14994d6693a8cf8a6a304b4995483580ea012c35080a30cde1dbc34282451a6604b430f92ef106a056c07380ed26a14d5e11a8ccaa6ab33e423f8c74a6a733c49a58cfca6a304cc63a534f88664c229a6d2750c6d4d2e30e861f059618e457a5349884610b468d53478ac6157c8b043ed86720fb2575c61d0c3e2baa9a2c1ad035e344231bc40925161baa078c17307cd03be5788af502b615842b3863701e203bc8b046f38ede1bca9a1c04706e14d0601183f2a67b028c926812a9a6734cc30e812d267a138a686c61d1a1a45d4654533f81020fd2904d20901814cf6699842f25fb108497e4ae38b122b8a655d27519554cee2b28a52a647348c698856526454ce630e8ca722ea33da001c6850d4e1bcc001532386f217542e6861f26463352002c29f00094cde18c8ac6a66b1874096840909bd4c960d680752649000e165828f035a01d400153338c6a4582998c421085e34c21f8c081084e0fc2930c12d24c14cbe1bc8411081a33941258d22a65b0a241488ccca657189414d8bdb0b594ca630e812d119d4c9e30e88cea64b03b494d53238a9614c457c53218ac64582699cd33240d4c7e20e928aa63b020405f83f0a63700ac04652fd8c4a1692699d2fd19f209046995319846a335a98bc40b00960ce41d08380a62b033c0628c48a62308d466952fd89724bf4984c6250b594bf6211928b25034c4467a4bdb8c3e01fc12d801717b53456627827d13c309844f04bdb8c52189430f807f04ae096c06081f117b5343e66982391a5133a612f922698ef4a2c6854bdb81ba0a0233bc61f051b01fc14d825b004a10a41fa424b884617542e6861d00fe47fc14d81eb8a8e16820e2c08108520fc2096c12d038a033c64681c5019e106c05e80bb0c3e0a340dd81bd0cee4a2c0f5930917b6092c6888d271a6a0b2c97e424b8c3a07ac30f824b15d72bd42688aea84972f6c05d80bd083607140678677261207ac945828d037606e41658c771a2a342c2b2824b2502343a125c28d037602f40e280d10cee2f6c1658d0d049634225edc0bb017a106c0e280cf01a219dc98481eb051a06f40dd81b925da02d430e8cdf19c631cc6758cef19ce18e45ed847b19d20f1c5bd8389067633841d98ceca6130014679424b8152092a97dcd3508fe320a91fc4b919f119de14681bd037206ec0e280cf08364bb430f923f03d64bbc67c847f15d507ae0e280cf051a06f406281eb189233e4931930883d70a340e280bd037a03440578d2d097207aa146c28d03890f861f08ae084970f1c21f41698cee028a001c6130c3a187c2b284bb00062bfc125824d07d618d40b452c598fe12e463d4cfb88d612da662c13b0255))) (q (q (ReplayFast.packedGroup 6 0x1d41fa82cb03d2162c337876f0d0a1a9c124825d24de19840b7815902aa03b4962458b8cda33dc6578d2d01a6162a336c40b0146035c06a8ca68cc3036402986290c4e49bc90e819a886318a419686270c3a067446786290c4a09f430f83f5059610c425c897915c22b144f3808703a230fa20ad32d035a01d40168c211862308c612804f01ae102c16581e9014619bc3b786850d4e092412e826104be305460f807b007e10548f080db182e0254075816f02a9105630e88cf0829194e0b9895c83d700b430e8c3922f207ac61a40f181e230522c7c0a9016a00b490c8c228863187c6288cb11a5a05cc1fc8974882b00b461a8c3109d23072096c61f02590fd66738ca509d233aa1c4c2cb267504b6529812d14990a4e223916684970b249994225884203020f6c00f00c90236938808c83d718e45554185859212ec31a9346825b0f8c52440ef805a187c614917926b501be01d806e80bf00d4910402d805a4b6c30f812d244600b602f802d1922187c03e812d02da0054010920b199e453c9034099881210440028d08805b017c096861d005a026402b92ed07c2071407791a90102017c09686250c3e061464a816d00464aea0c2c081025a187c0f58185268205b20c2c05f025a012c30e8c8d18d6492464f80cf0832028c338875d0dce061499f8333067a324c1cd837f08fe138c64d41eb825a061499f80230265061631292ac81df48bc31b4099805a46a41ef809924b208d46684099805a0264040812d0c3a187c0f5920d02da008c1fa8431083a109c63e8d311a5a18e423f8aa08133017c0968429267e008c8f79306805b017c09b809901de4bb4650920d196a026407792ed1942187c03e812d02da03d401180210b1e48340f6824b009618740c28d1918f63194672802d027601dc11280a308124c142718d26844b015c025866d0eda19841124185813203bc9768ca10c3e01f4096816d01ea008c010858f241a017c09b841b03da092c025861d00f20614051840908261054909418580be04dc976865500ae012c336876d0cc206142b28ce318be00b409d822580c60e4c11280bf071106161208d3681df092c02f812d0c3a07ac90680ef036218dc8f58c7881df092c077931124b103be04c829303d601f4906858f0c3e04b40b6802101ce03d40778653048a0614629841524b50616964825d00f2187c03e812d02da03d4073922b02de163c906804b014619b4338876d0eba199433c867b046a06140448c4504e64afa33dc04b18ea4acc63046538cf6498447c424b8132017c09b824b25da3284906858f196a07b48fd8ca10c3e01f4096816d01ea039c90683790dd6017c09b804b0ca601e405186710eba19e432a86a10aca4bec6628c688d43012c62f88f719d519565ed8c828ca7012c6728c7b18ca349c03b813b08fe4cf220dccf519ba159467e424b8132017c0f5824b0c6e19542188d0c8497026414981eb0c3e01f4096816d01ea039c010920d0b1e187407784e301320a4c0f5807d241a163c30f812d02da008407380f501de0de4375804b0836028c338875d0cf2194c04c829303d6483430f807d025a05b4073858f06f21bac11a824a883717341bc85d50a9601e46958c7b1a4e49f423f8884849733d463a935500f24a6a077c61f017e096c655409980be04b430f809901de106c02b9309053e001464a807d245605b406080f50c52189c12541eb80be4c1a077c099025a18a4313861f03d601f4915816d002a03d40779309053e0304125c0e301ba0682077c09903d619542c780ef0536092c687465580be04b430e84e30c6d163e09680cd019e497498a424b8672104403c932d0c3e01f4096816d01ea039c906804b014619bc338876f0eba195433c824b0b1e194e6388c5d252e33122c7c61f00fa04b40b680f501ce012c0f48007005a08d4630424ba6ae33720f5c05f108503be1bc85d50b9a18740f54099825a187c05980b9017e10b404c816d004203bc6798235044a3342077c61f017e02cc096809902da008412d83e101ea483402f842f0c6e108c05c80ef044e149c12543e18d424c3466e424b8b1e34bc1208cf681df108c12580ef1a1d092e66a823519ed03be19c8409265a017c217863708460f84025861f017e02cc096809902da008412d920d01ce03d441a8077014619c43ae86e7026e18a41d0858f0ca6092c1bf8527260649e41fc935524a60cb4123923915d6314204cc05f085e18dc21183e1085a102405680bf016604b40258c8d192e326464d8c95051201e412580ef07ee0fe42938c93187a010404c825d09d2494c642831703c519ee30f807d025a05b407a80e7241a017c09b804b00f210542b28c5f18e604ec094867b0e9e19cc05180cd018a329491c8c4691f3017c31b861f00fa04b40b680f501ce48340258cef1a6a23e403b93050cf61d3c33980a3019a031463f4ca180be3282686c0bf0166017c09b812d0c3e108499884271932348c0b685650042096c6734cab8812017c09b804b106a01dc05186710eba19e447c856518f64acc63248f9809632aa41ac409017e02cc025805b106a01e4051924d2569163e1d080d1081202fc059804b01de20d463d8c6500ee00b409d88f88863187c05f80b3025a05b4010825b01ea039c906805f026e10c4213858f196b06c46418c7b17b71594639458f83da) (ReplayFast.packedGroup 6 0x15c90c4005885a0012001c003191a322411b8c9c8007000c02f8cce83d70a6c2d0406780a600e4034405f99e208dc689400380ce189430e80032496017a096c61d049204b20c2c4bb22c103c60168c2322f24d2c61a405f800600b402f8c2f19a633d4218822f1981017e0018067005a03c40c28c2100a6017c0f54185830a07ac34292f3255d07ae03f86290c4a187c12680b7015607ac218828103da09620c2c07f005a187c61280df08620614007803525c209620c2c02d22f63092078c067000603c434281ea81e310d4001c067265a06b403a86290c3a187c1968003015e02ec0788cd319ea34ac656804f0632034c9688a4514ca0b2c2c68ce515861962078c003017602bc314832d00ce187c07884c9038e061412b824d04e6088c65192a9194d088e12583190446336c1178cc8849749e425d861f19fa088c967916714921874124c2f7150d088e93c84bb0c26187430f824b25a10616314832d265a187c0c28223194a0e246594223a4f212ec0d680750c26187430f831901a64b441f28655009a028c339874f0da2088c2b1855f264a291453285f30d35088e0d682f919dd061630f841b25de4c02078c629065a019c20a80f1194e33f41118cf8800718a41968067265a06b403a861d0006334c67a8d2b195a0c6412482a31a4e0b240c284e2854700b46178053195a34ac31486270c3a187c31c8b3f1596054c4c5926d033a036427484e71a46461c692424999ea32b418c802d185e014c314832d0c4a0a8c67287dd059601ec06c824909a5000e0338003078a0f9c078424b8ac6157c522824b14c90f9e30e92fd09c50616027807f0c3e02fc210825704ba09cc92a822f198503c6314832d00ce03c433c802d0c3a30e460e9179186a0c6431c8b3e81e318a41968627033a093405b80ab030a18a4313819d01e232cc65883e724a230ea0c2c6130c3a187c18c83f5044631440b9898112e6262c0c2898687eb34d462a84b902e62602078c02d187230740788c34878b18a4196932d035a01d4016861d184a33346538c5319fa088c67c82c9006a0364271804f005a30940298421085633dc679866d067214c4338875d0dce01a41c98380859318748ee824d80fe18a4312861f2466095a111c61d097218e459f81d31281000e314832d00ce18941518223082a0f14029800300f60364124c0c103d310842d4400380ce18a419682230c4e189430f827d033a0b2412684150c3a45cc0338629065a088c313819d05920b2c312827d110a105430e84e303d2013c165932d035a01d4204842b00061dbc337866d2646346a001c2cb00ea1a9c001824904c23152164c6290c4a09f4309861d0c3e33bc6528c47063205cc4c0895312e6262c4c384bb0aee0b2431a9320878b00b430f8c39184630742b282cb266d088e996861d0c3e106c6668cdd25de314c67e884115fe2bc431c800319f21dbc34e9275256e33ca033c6250c52019c03f829b0c3e095c12d81f10502005c00782232442187c14d807f04b607c40774223805a488461240ef805a4abc610406780ce334c67a82371a51019e30e83c5017a02ec2d080a9016a17542e68625044606f421a83f500ce03ba21ac4350cf603bc4bc8660886b18a4312827d005a308c66e8ceb0972162c4ea42238c3a0f1405e80bb0b4202a405a86290baa1734312832d0446163c165843500cf00d42d680670a8d10d6016861f184a307418c8a44844718a419683c5017a187405d85a124f2149c99681ad00ea189c312861f04fa06741fa82cb086a088c126cca313c23112111c04f03d2088c0f4804f0d461a7c392875d0cea1aa4126824907ca098463780a2886b187c653865318910fd666e8ccb046e33b21e2d32d035a01d401683f5185e334c672804f03d20b2c421868519ca33d40168c2f0c521874312861f04fa313c13080c913ce09244f786a70ede19bc05184d51a4e45d4691840d13ca346421a83ff13c60f1468b484399ca0b2c67a86290c3a0cb46568319119e134e30f8ac50c3a2b2c2698d268fbb339467a86290c4a187c68a43f58c3a0fd4421917511f225e433d86850c3a45d4077467b85964cb40d680750c52189430f827d14a619ec13080c913ce1f744f584b907ca335c05181e925fd294e016861f22f24a7c60a49798596038c30e9175005a18a4312861f184a33e425c8839086209e465c89e704c6491462448f9805a308c07181dd24da45f247bc2cb06322b1c56283e31581210e1fa84230c3a138c20ac629065a105433c86a18c52189c312861f04fa067435082cb1086221425c8cb113c23142442c61f158a279c18c8261187d210e30f8ca7189233e40b984b912f11a8666e8c47194a33ac0b983190972260220ac02d0c3e308c6128c1d22f20b2c63b43f5882a0fd466582cb0d421a146668ccb19aa18a4312861f04fa31141fc826113c91a861fa8ccb05963334314861d0c3e0cb46518319158a12e44678cd687eb10541fa93270d4120d620592948dd7279c1f189e48d431984342c03522f919e601a80532441198631486250c3e09f433082cb0cf619e467b8d2d04c212e44f3467b8c52189413e861f1892314425c858b13cd19e630f83f913ca2b84130923e8cc318a4312827d19ba311c6758ce709720fe4508858ba4fe10c601c917c87eb1054996861d0862233c06c804f035a)) (q (ReplayFast.packedGroup 6 0x92413649ef804204624f0c03d2509260605f843e92f307241854697a46e1a5c0ea497385fe03024abc04706dd23e693d869691ef1a1420048cf885604a2442c42b071d210e215919a90830aac167483587fe022a3eec371004a08623c0c41f23351df619d836e8ef700941b847798bc618c23bbc62d0b591dd68d882128eb71d6c1854773867604a23b7c2cd22c11db601f923a8ecb464410d475d807245ea3adc2a10c191d6620f81288eab00d491d427b8d9a188a13bc27b0c5a09da3a9c64709c11d468ca85168e9f036c942474da39612f23a5c03f01ba48ea3a3c0dd25091d0631186cd063906460c881930c611cfe1a0833f0bc11cf601b917a8e6f199c35484ec8e6b038c21f472f88021cb634f86668e4b195c38fd1c525991c561c984b4812f00f40c58096811b01cc046465f8c2a197a389c0c724e51c3603b92e887db01e41f6438588260e12381c5e323111bf626291aa8df7010c8d246f98c3e46ba032c1a700c91bc6039931a8ddf186c949402d805a45e2375c04304251b9e1db919c80c7187c8d6404b8096018a2b6c6170ad915be30b856e8ad7185c2b545698c2e15a2260c619098112f630c84bc82ab01d40aa415780ea055a0adc07502b50e060288380811301cc04443eb80f20faa1bfc05106fd0e0e028838282b301d40ac412f809a04ba095c04d02550fa603c83e8811701cc045463b8c2a18ea167c61b059d130e30c84c2897f186425f42d38c360b4a168c61b05a118f630a863c8dc71d943ac46df8eca1cfa36ec7650e251b563b287348ccb1dd4332468f8eea1a3a003c75d000d19463b686508da31db43a646cd8dbe1b72362c6df0d991ace36f86c48d631b7c35946958dbe1a52340c6df0d011aa6397872c8d4f1cbc38f46a38e5e1c52350c72f0e191a7e39786fc8d3b1cbc37846938e5e1a4a34dc7530e8d1a163a986fa8d071d4c377467b8ea61cda32ac7810ca919d63c087408ce71e0439e457f8daa15fa338c6d50e0519be39287508cdb1dbc37146238efa188a333c77b0c4519963b986228cc31de431146578eee188a2e1c75b0b8519563aa85c28aff1d2c2bf40078cae001a328c651000d194e14c830104b5095e0d282568c9f1864973463f8c2a18fa0edc1bb03b519362fc91e68c9718748f4464980fe470231bc07f2379094e03f82528c6b01648b6409d80f6027228fc5e50a3d0fce04083f28453015c114422780ae089a115c0570455096e03f825a84ab01fc12a425980fe0962309c61d0c9d183e30e864a85bf187c16f460d8c3a19222e3c61d0c9911c62f38470871701641c5406d80a601b204ac07b0129026e03d809a82670154099451d8bca1472292c5e50a4914862f285208a47179429144778bce11da239c5e708e511be2f3846e88eb179c23a406980a601a22c7c5e30c1d0b9630f82e485c3187c17042dd8c3e0b722c6c07d22a5059e03e816682cb01f40b2416b80fa05aa1c6c05907190e3e02c838e8b1706b431b4563805a4a822afc5f92391139e1a1918e845b015c11644d5805a30e2269c02d186912ee0168c3288a700b46184435805a30ba20dc02d185910560168c2a87eb00b461243e7805a308a1f2c02d18410f860168c1e878b00b460e4391805a305a1c4c02d18290be60168c1a859300b461442a3805a30da12bc07501d605c40aa42498d8207963a986b083330bb413c419783724a8a0b6c1990c5e065a09bc45311cd04b6096817302e2394a096ce8902ea3c5a04bc07b01b6025a094c059072103c68cf84e08147134451140998daa1be2027c6650eda1a0a001c0991a06000c04c8cfe8007000c0a88099026e18a4194804e8133000c03e802d0c3e02640db816d002a00348f88c2f185201e40db922b02fe05bc91c920d005a18746128c192562305460b8289009a06c401780f10112199c3b7866f106a028c618841322ea30d2078c02d04ba09849648c22813318a419682ba80cb03a409c812880bf00b4613404fa4f20f8c0968a58800b01340278c708007000c0168c1b257a32349078c8680070264001800519e200b461480df25da337c68580570c5218942188065197609e401b803524da00ec12f8c63189a017c6834099800a000c02b809901e2037c032926d03bd03c6002809901be000c02b8629065201b4032800f01e2015c2e385d50b9a0b04114860d07961502078c0990006015c00280df00ca003c8a7409981320b2c002800325da00b431486250c3e3094078824903ca2b1415289e704f209360f7824a83cb00b40f293088493000c125800f049103c6016861d0c4a30e492580f084934bb412480db00f600b461280570c52189430f829f049607bc60f827904be02544f381d7230a45e2125c29f248109260168c25185e18a4312861f04fa305413086eb13d50266002800325da015c0168c2301be339466e86290c4a10c40328279006e00d4936803b18be311c93f8ce100bf05d41fd8956800b000c976924900be342c9038cf11952034c0d2802d18524bb41f0861d053e001404c8d0900a20ce405186710eba1b9c98484230b42149c6898381073245bc683405f8c520cb400192ed00be33d46568ce506320b2c8fd84d2844702a405684e280bf000c314832d04464c248fd80e10c520cb4976805f0d41088e976802d0c3e308c61288f7183907b61cf926880bf) (ReplayFast.packedGroup 6 0x1e3e3c784ed0e521af496687f48f1f0054004811d04061e5c3c7810f0fc91e5e101805700a61eac11882331ac913be15d80150012047467c879709de1f9496686c30d5213ca3f2c203040e082c3f291a510e133e62fb80b9016a33e4192882f89b6171a3d5cf411e3e08f479a44ef89de1e5a3c7c20704161e3c8d287aa8f2f20bc087879689df186c08784ef0e5242a43dd4cf980ae014c67c51899e9a356411c8f34a1531af42b892cd0406082c29287aaa05f043c8c28cef25a537066e08c7d2311370602b8053215246b481782391b8146b602b8053046608fc6eb50a980ae014c71a90a9046241ca8d5c235046241128d2c5850a49467602c8057231f13fc2a351898012005c10c51878172029c21f5185821e324241ac10101ee066a075c2e905bd013e06581af02ea12e441a804f01d545e619a839706fd45b6262846e9f5b00d47d651538076485a8a7c42d0715435680582351ff9055e05e80ad03c503ae075817502ad433e0fd924082b712e40ad4fe1864a0c9c16e4fbf869617827d6c0d900d13dce330869b0ad13c5e34d871c8d7719d435d49a39e2e230c08789a29e2f042c08889269e1b1d8439985108e2f12fc0bdc71702f53bf62fb91c89d53187c17386309cef164c69bc5fb0c1934d62be84008eb30f643ac83dc9a6700dc0354d318b7e0ada697c4fb0a2134b62d985b519e534ae0dd8ca688a316f4228851693c318b4315819d13c2066a694c4ff0a39101e2be80870cc21a142034d27899a12f2692c36106d2009a104c57b04120a941384d2380820272690cce30f29347632b87f9a38a0aca3cac7950ff1346e30b88448c9717ec3254d1984ce3aa267bc57519ed224627c916090ff21fc26688909a2f17dc2c748198bf2163a409c01d24811f6e24987bb995213c23cac7db10261eec177879490271f6c30d8cd70ee2472c40c81530c9e204a68ac4db0c25344e15a8d118d661dac3034d0f8aea1fc2686c07b001601fc00e821904fd33fe33d86c099c70bb403d807f19c53356083819e8f2b186c66b879519fe3352685cf0902e6391267ec6bd25991f0e3e182c099bf01fc66f8cfd02e605d47864cfd99be01ec03f8e4902e23a023e1ccfd05de2b0419287c29a13043c15a8cef1a05341e1f184bc9a071274406c44508ad1f0e3fc8795055633fc15a86c30d661a8468187c31019340e30d80810006178c26286310ae2188a67fc07b00fa041c087819f098a203267eccfd0f76042c3ca4cfd8f761fe43ca82ab056a1b0c34981cf02f2054c40c47c3891a204a3d1c7c3021604443d147c38f1a043c3e14cf99e1633e46a9448d8886123422b4cf984723c7267bc4fb048e33d61f1856e99e7115c678c2b519df1acc3874ac180f6006c005807d158205b2676c00b003a084a673c0af003604ca671c58304f93386330867b0a21337e03d807f00fa39b47df81771df93376005801d0431225e44b856a99b7186c33242cf8c360b3a66bc5771045335615591928cc7133425f402b8056012c33186f099a705dc0b88e7698a7314c32b4c7598ea1152668c62f0661333e7ab8fdb02ea3b12135c6bd0cca09ac15c42cf8aee091c3b89291059d07f60fe81ff0bc133368a384910996332e38c8cc98e5213c2142c077050a4b5a662c1ef044d330e1209094997717c431e4cb98376030265ac42d071d1dfe3bf875e996713ec28b4cb1994e030403e91a2995f0fe41fb8e4e995b010c08e4cab835603b40aa4ca98d52199a653c07f05320302652c10123d9328e023802683cf079c13192e4994310642958380993b02fc0568227001e01a264dc1bf01f604ca64cc1c105b20a64185425385b2094a614c2f51851324e27c85129923110c24384568ce719cc3984c838886320a646c4f1190b1aa43c34c83890e18fc22b87090f09048607a816482370484006811a98ff1b543a24c7d8b0216b263dc5810c6131e62f182f10b0618c21bbc6150cc10db61b6801106ed31de8e485cf0a3d31d6350866698e715cc6124c7184060aca2b6c5770ee219d42b64c6f8cc21a6c2b74c6b8bb6147c28e8047067e0dba634c6750d5931962e082b498c701d403b8c3298c31ca42764c5f86ca46d262ec4cd0981315603a80791846111438d8c538e12115a628c5eb0c0d313614c83109893140c2808026988b0ba43184c3f8b360302358c6b104dd30f62458c2e912f1a6c330486390c6225a452c2f50639218e452857510c5225e452861700ea01e403b86670ee21a9c33a856f0b7a130c44b4c398c4616bc30342d38c361dc4155929105a530de6368602986b1a1438e4c3385560b4a618c1f104a9309603c8077184930be6368606985b01d403981d102f530ae3278c27984e1c6a614c1cb0655309e3b18606984b13ec2b74c23888a130a610c07b01b6030260fc00d042523e619d83c3233502260ea88f901110e16020923a836b06d40d58384836b06d47b881b31fc106d60d881ad036a3dca1c2c1af035a3eb2112c1bd01c60892097c04d08fe0e14374812e819303241fd80310119307660e90d50762432a60ec39b074a433a60dcee30a623b4a60cc0412509305e1e9806c982b108426d4bdb8a12178257fc0bb03c52bae262863095970d1c1a285e0958f064c91d4ac58e7e0dba561c41f07152b0608e84c50339294e371871b097929262cc860c8493)))) (q (q (q (ReplayFast.packedGroup 6 0x36aa00cc46707263a1a004c01900120dcc43a919d0c1612ca05bc053016e0f1243ac05700a633ec43a852f230e375a43ac10f10e933ee02991871c691c5610f8cfb0e2a36ba7cbcdaf072612d42728139043e33ee67d804886fb18ec8ac8606809f013c10f8daf0f3e47ec233839306fa02dc743cf971d0d0df61d0837c995332a427a40898426148a017c02f02ee031c04451fd80e601e475151ad8e0e11526d7c21f0726461c907479f9b5e014c90b879f1c0536be10f83a707420e4c05c80a7087e441a10fc393043e461c02c80571b5e429411a90d69b5f0ee46d74dc19b820eb41d9912c90c30bdc904479d8462411a027c4e910c100ce019804e843f014c02c8393230e38848fe821e89cb0e4c05c80a7087e13943ce805900a6488c8d68e12a4473d9c70e83951c6946b671083ab1c4d3d9e1cf91ac9ec3132405c80b500aa014c00c801518ae4cfc8f7847f005a21f23cecf6107660eb43ce839300b2461c8964f618f3a139402c92171b8344441dc91169abf16046944d5d8ece182267dc47f0f491e761d383a1073613941c980b9014e10fc89044e589ca0e4c05c80a7003200246ae836f08d633ec0298393003200241b7846b0172029c3ce8d5e9abb016402992171b823d847b38d5c9b833704272522185d6059a90ec6b3057115262f7860689cb152490b921d241e01640298e2109ca388a90ed20b00b246f290cc3a3075e384a05bc0b9016e006499f92250005485e1c99186a41f0164029920b234e483c1ce8e34a427484c88983bb222d484e1d883b322610e961cd83a7074a448a907c05900a6469c71c520b874a0e9c1d0913ca4131dfc96e51ff9c4e0e5c70e51fb872647ea674cce907cd344668892d29b8311ac6e051fb803200241b751bda37a0edc1dc9130a37b44a41dd912c9ecf0ee47b14cfb87423d9a2a4c3930172029c02988610a9233ec6afc43f1abd33ee2a48861072601640298cfb230e38828d6c3991c2d468627d85730a25427e27f851e9ff73fec6ee4cfb872602e40538549087e2184024805319f6427c7184cfb80a621841c9804919f6385c1cc8e348e2701d43894fc584060ae22a4c54910c20e4c05c80a700b23f148d083bb076646b4024805919f6461c88851ad887e44a28d0c3930092427c8d04fc5872601241cd83a7074a3f1425a91229f8b0e941d3854910c20e4c02480b9014e33ec21f913c8a9321841c980b9014e15247b3c3a7087e3d9a79cc6bd0571152602c80571e7208e47b145458a92173c2a24fa3873643ba743c019001243ac1b84e739ce63f140ba8e869ce705dc0b88e7290c321841dc83b71f460e4c8d0c04900b212d489850eb8bca31ea854c5eb0c7521860248861213f128c247888890c301647d1805310c2388a7d1c04900a60e7c1d0839d0e2a38e279fc7611b0f1af41594d5184164b3269eccc91aa634e40b98d509993332469f81751b0d33260bb81711a7921861c98049096920260938dfe8f3f01640298dff073e38223cec05900a635941cf8d5c8f171c1c66444ef80b201540298d83073e35e21bec05900a636c41cf8da6809346f4277843300b2014c00c800900920df43ce84ab07ae31f41ba437d8092087c277437b8b021472110c2ed0661087e21b879e824f0e841d690ea809346f405c80b506f612ac02484db1e7d01268de837b095613bc84f860b009202e405a84db215101762c291a08093015411c82351f460054004811d00b2014c02e80491ec604ec713405d80ae014c7a0813b1bb9012600a8009023a014c00b8049233a0864430813b04623cca024c40d002a002408e80530092203c09381250f16202440e810f0442087c1be8d6501a20174916509f8b1e17e48d6909f1e7e2074297910c86f746f427787ff23f647f41d08053073e015c6ee860b0012005c1bd919d043221867fd8dc686f747f421b886106f6203a8fec05900ae014c0308dd31c4e08dc6f651fb89de014c2c791ad213e0e841cf8e3ca3bb161431851bd89de10cc02c8053237a0f6c3ff51bda3ba13bc8de805900a638dc1d0912e9f0b11f47c251dd89de10cc02c805307b64772815d02b047641fa8f8c22f046237ca8f5ccff056547a611a81491e4547866b8813d1ab146f68d691c889df46f48d684ef239147768ee8493094a21528eec79d091e1e928d6c0b9016a46b28dec4ef00ae203c8d791bd238342ac11c9140a37b203c2498790a35f016402a80531c6e360423e8e24a35b17dc27051439c0a05046b95135827235ca899d133027e051477851339e2204ec7bd50b19afa04e46af4dc1802a002408e44ef89de37027cbc0b5014e078c17781dc89df1e4427780b9016a12ac2708f3f1f2e42a60298e3d046e37d27cbcf3f00aa3e5c11c8fb89f2f3cfc09d80150012047411c8f6a9e7f015c02a8053002a00246ed8f970276047479f50a3a15242bc851852b216142a685491330a5a44d2854c52f0a62450a84fc05921f5409636687889ff708bc6fb4ef3827e05147794df1a38a1caa277c4ef1b8302e40538791087e015c0298dc11c6a375c11b8df09b8301843ff4daf80b2015c1d38239213d33e611b8db689df345c24284ab1b820f3427748719b3a08dc6d047e5847209047fb478f9ff636bc11c902489df17dc05c80b505761e3c2778301105d1e3e0e5878f0f570c043cbc2e70659) (ReplayFast.packedGroup 6 0x4ace8f58516a4f717b493d4fbf86ae15d433386571bca1a7c36a840504c632521a4c3491f7d487690e8622942715cc5094089804a004404452af89fa16242b44ba78852030250acba70af615e450a4ba7946a15f45d3515d841a3252509c5770aea284a7f5cfeb04a90d2e043915d04dd02261a5833d01114ab60e88740a55312445dd52958e721cec35986a1252a0ada950c111093637be6968deea53f09e413e803f247603742d6529d845e0c6a94bc487172d4a562e08458a52715d42b98ba8a39f161c8e749998aea15cc4cc50bf883a42fa940c20b192511462288454a4ff174c031527d883a4cfa93dc54d0c0949e636186b30d42188c2dc8458816f15e405b520b8aea482a3c5c4d10f16324293ac44318a549ce1ab857918e949c626887baa4df0f5401d83daa34f469c2e352698416498e30b926189f615cc92fd1950a25497630b84fb0ae63dca92dcf390c0d311630f8c449207240c4c152598946129c4885255817a0c4a929c4d117a5494639491e2a49b0bb43bc524b8bde33ea356c02100461ab412d47e7817602f43f34c618e323182924d14717cd4916011801102391b6636c8606a47f12445dc5239890e2f82919c5c1056547468e88840a45f1a8439c47e18ee231bc8e587e0984f07fc0f8851e8fcf1f9c12d479f8bd6126c613879ea10342043c24def8c0e1d8435e87071bdd33ce2428cf2a07b185481e522d89fe488a915c1d102f948969208544a44717e42a05217a38a0ae2861d0c3200213a48635213899a13445db520f8222043c4654e99893a3a62905c4fd18dd3ce679c87608f3f111469346e78f3e1b9a8e6c4451846473422a51fd89e6472c39351fb8022086286ac5c50c6142fe21485a8986730cc8e892cc8eff1dfc30350bd83e2148a85bc2110a4542063b192dc8e8b471415a46e38dc61d12820c1b7018140f6332876125b940ee297863698df185c6374903839e240a816c45b1fff33bc15c4feb8536169a7e5c1f7052e096a7cbc3c70a893d9e2fb85c69ec3126424d848716dd3a6624c8487121d3a4624889229bcb185c2b98de49bdf319422b4de589f631ba6dfc6150bd630ba68dcc6d0c11343e2f78c2e99f712446174cb383a232a205bc54d016d327e06f806c8fcb1f9486a412f836604ba64bc5dd1f2d32562b98cfa92b710cc4ad43a5874e3d9a0d7c3a52425056e0d7815a8e1b0a3c38643ed88220fb2645c1f9045132262b98cb283c306f40f04ac781b62b1a032c04d00c91bc606286f080c70b9c031454b80ea01e464b91a9192a01dc64592ed191219dc64f85d50b9a152a443c61f02d6008c91480bd267e070400147ef816a014c02c841b017218747b084e309a51e760e1879c8fd315f468746b18c36346a201c1c30b1906060c0840300e601e42c185810d62085474c46b18b02160c3f444038806060403980770b06160410a87e91d211ab605f933e8807160c27786ad0d6202fc14d933f0686100a358c4ef04aa009499f8429084a100e30b857100f201dc2a291fb10c5060635887ef0302037406d858300f201dc20180ab09de37ba3f0c5bd0985100e85f90bd09d23ffa0c0c6ad0b061f842b885810136185c03a807900e601dc44390bf1fa206047ff84e90805221e942803f006a13bc3f48079209236fc11a902c8fdf1ac444380ad01ba4cfc01280110b06379404e858104361fba443c58301364a140078011007e4cfc05f841d04aa1fbe03a80770b021fa47e59041207a06042748fea8fd3082c10387e88d5b15c403980770fde1604450820d04de1ab48e588869bcb02ac05682550fcf009499f46b18ae201d403c807300ee132435887ef0b022284106826f0d5a472c26088988d6313242b8807300ee185c1f890811bca080c31186b10fcd379603b8079207601cc7578583216e47f406c8de4a3fb01cc03b80791d5e4a1401a8de584763792840c3f10b0613bc84080ab1bdf09540f8807900e647f406c8deea103160c27783f10b02420410a807300f247f674c91fd045e3afa840c4ef250a00d401f8def80f242046f78dbf046a41226f7c22f046237ba840d02d210208ec6ea51fb89fa31ba2a5c5310a96218a612c42b11f11f9e2b8807500f2160c2c087e9184a1d2435384c10fcd1fbe2c187eea3f3185430c889e910f01e44439147113146f630d8660a34f174c16e4c6983de4902201c6610d0a100a3f0c58110be160c2b8807300ee1f84106886504de31a461251878ba24722815c021001a08627cbc2df05ca0ba43244f0d83de08a2743c5dd0a8d375e0e584f29b5f037404d4753885e07243a9411f8086047a67dc3571965256e1d08dc08f3f1e7c8d346e78f3e38d43738e3890eb2d7408889908f3f482c8de479d820647b23aac0d90ea91c562f0873f0cdb141c01346378bd647e431d4511862a0c4c17391a289df07dc31b44e5a05608d43ce40fb81f604c2259c2070416256a1adc3a907fe00c42068335092645e4372866d093a0d6a1b9c06d00d602b4008919a843f15e428840b78bda13e47868604809f126c248886a801301540298009043e0e4c05c80a7009e02dc21f8d7c816f0024277404f80aa0e841d392171f650026272800902761c52004c009043e0e4c02991872445006622284548013013c1c98daf0f3e087c27280b9014e014c7cb8715027602dc0048019087e)) (q (ReplayFast.packedGroup 6 0x81449a4a419a4a1472331cd27099a198c1f192e5171d20060038c7b05d6160440085f9233a357c84f804710060d849bd939726f1200e0238c6b1482084a400c2eb10024ce463d93b70cce1944353815110062aac552c64f17324ecc5df48038cce1a9c332878310062a9454b84d125c9201602391f306dd200e693866307c629e2400cc7b0eeb0bac99c93b70cce194435381510eea2ffc3278bec8eeb2a443318aa68df30084012844c8dc34e842c092bf0a3e011c3ba4651a74216049d5851f0552080c68e44998cca1e0c31d435d86024d8a19bc6150c2e304a102c10f1a05044e2cc843b0b49001e0038aa9022611149b6411398f64dbc9a986670d4e2f3c5c983e3260d001e003934f0226126c5538617185e05562f78a96822731ec545410989424b42003c0070932126c222861907260bac9db86670cae4b6c35086a7238a1d8c1a68457020e04240898155040a05449d086f9055231c2102c49b088a456c303914b266a2f920aac34d09360bac28589cf040a05449d081552295081640188050936308c19b835d0dc21944102914a8df30bac37c47fd8bde30f2343c4c90b8d154e2c0909e893331ec506849915220f8c30c84cf8cce1a9c8a38a88893331ec53c435983a60c7a1a7c44507c612641a8843708aa1004342870a800f05bc69a800715524d4c63d8a851ec24b6c1a88a7482ab080c29040078aa6001c9a7849b26d229b433383510d4211542d98c2e800f154c9db84450c32126c16393a725b6199c311876106b20d441a786a10d4e1acc40087fd14e6273422b915b22ce042426781550d0e452c10280068aa729f49db86190936199496d876114ce0d342a98d5f150134d663d8a93141a4e9453c8a8b1a6a128c53453bb869a4ee62c085249a6b19943b086670d3e2a4453489d107c610dc2a98d35151e0d346af53b7a76e15f42ba89daa76f2a0c8dcc577139d2e468dc8606941b28342be8575144128365c8857714191be69d086f92632148c007862b0e9d4ed622284be8e9f066c3a7819ea76711148ad53b1801e00941b753a78e0e199430c85b90c2e4e9c22a53af8b32136a9d6cc2f0b6631d29d5d3a10df2147a3cfc3e30f3d4ce630b9338a6cf30e4359936705654d3e9a785750aee2842331c4450cc54ea626689f6a74f2e7c1a88b76a74b186430b8bc2a74717b454753a18bba140c98c539f854a0c6a888c0af22214e762218c74a73701f40099386a733084c28f5397804211345205395a6ee0b727b0cf61228a24ac2498bbca7274244702823521894e462f585ed15714d962fb830126be19fc21784db015e4d929c7c43718c14e36945938b884e10a495a5389896a11ba9c3c2df05c201fc9bb538591ba124c514538380fa01fc1705381885e45fa9bfc93f09262f629bec5c126d94dee05280af03c62b029bcc2eb26ee009c0b09318a6ef0ab41578026a6c70b8416f807f0ba64d8a93fd27f26bd4dd630c87712396193c2618b1307c62cc29b9c93507c624629b8d3690cca1dc436b91cb063a074c474864f11d54dbe30c861717f94db65548a9f150a2aec9b5c4cb22cd4da630c8617154d30e63b58c38a6cf16ec2da8c2ea6cb070c888536386024d868e382e10536183a324c2dd0c9217829afc3010b8d4d763b891cb22b54d6e1f18d269483179430f82ad0a061782396c72d1a69286652085750aee2862520ca410afa2eca9acc6190ee2472c8a383e3150d4d5e24884a316e131862658c61228d4d568aa8beca4af013492b52c3894a4b0a632cc65097d4d4e9a985750aee285a9a9ca3f0afa2ec263dc4c505d6179430f8c7aa6a30764196534f946215f45cf534d89a22caa9a5c2a905654d262c08778a68f054416f53458ba2117c8e44c7198e2148295fc51d257e14929a0c5470a864cf6216919aa22302ec0e491c69a4f185c3b891cb0cc21a6c2668c5d1a4e05442de85b30ade197c1229110a67746441095217a42e1aba99cc6150c322ffa66ac6570cc247140f282b704de020c66a52db8c324b6a99bc6d7063d1e2e243878aa66b080c27f8520a66713448f1533184ce0ae2997c1cf0f754cb619e83f2a6571b7438d4d138bd62af23a2c7450b5e16ec689515fa2be1d842df8d86a3d716d48f553298af2199a79ccf390c114c9e266865ea64b073c0bc53238b063112990c6910d2a471431185bb056933fe67f8c9296db12442518b6ca06740cc11c8dc4a62708349895253899a494a698d1c51a614c6e030814ea633468c16f829904a94c5e0a8911185ea0b821d1c3b5075e0e8c88853138cae471436a82b72626145a98ac04506e11d1661786570b6a1d12989c34d020e11d2988c047008611d2044c58101114c3e152916aa61b16042d24b8d8aea15cc5c650bda17a0952977c57325dd4c2e10382b2a6134c7c94584290b554c1e8a38bbca60b111c5de4be58bda17bc5f2530388862f62980c5830b494bfe8ca8d2ea5fb043c22b50bd8a0642f297dc63b239e13b28a4c6b322914bce9208546a5df13ec1058512a5d315dc33352e78bda30ba972c5890be218ea96dc44518e94b460878deea59f42fc9454cf199e2116a7dfc6171f7d4b2e268863aa593121477e52c599fe0ae2961c1d319514afe2ee86f8a57b1b3497152b9a572199a95dc10f11794ae63509184a56f178c75452b58bee18327b9c5871ee5) (ReplayFast.packedGroup 6 0x325454248d9830a2a4c46c89358af615cc51048d991b208344e848d9a6ce1f6e2488a888e9b2aec4ee8a9f1a3a2aa239cc4ab16f51cbe2cd935101811c9e9178c94880330d420046978e9a1cc2227cf671a12136a137c4af1df9095e15d8d16830b001c39380070e5e095c22784d90bc61a5c2628ea90ae209bc5538a9d0c2a1dc48e586650f060bac3279147166a05440c282450b7e33544ed426f8c2a178c34b84c51d5215c417584fb0e722a5c30a85e30d2e131475485710cc2079433d86650f061ca42f984d10c764c2453e82150416322483783fb07ee1594276826f0926236234bc697142a1a5c30a82eb0cae1c2455389350c2a19943c184cd0fb60bd419681cb1522121c3dd46978c2a0bac2b984fb0d2e1ce69ad8d27030a29ea34bc6150ae6198433d869714462edc8ae8b948d2f185453e8a8b06ae121c9ce42578e5e113c003825715562af42f184c51d5215c49ac8aa084af4ce418b816f058e47343b8865723961c2434b86570e121dc48e58aab152a2a9422282050e72095c8b38b988e73132c25c8a2b1f7e2e6234bcbff17da2f4432784cb230a095e32b87090cca1ca42438c910f7613b412b81a501aa1a5a34ec69d0e712c7636a872a956b32348e947db8c7e2a72397c0070e5e1c9e8e6844f15461c9c53f82eb26b62aba393cbab18161c9c5f1472f800e113c39791cd26720bac3ed8b1d26b62a743b891cb0cca1e0c26682eb0be618fc59a91470c9e18ec17a84ef030a05442c384f709f20b7c55a85d30a852c7699c877123962af41f1914715411f6e8e68b1d26720bac3ed8a8309f6349c0c28a0f267247343ba88e4830b1dc48e586650f0617cc31f864f167206123edd3390fb52c7699c82eb163a2cfc5a3935b13f52d1e175935b0cca188c3b88b310f061acc8e5820d0c7e193c17a815126960b7a59fc4cd16322c4c27d85f3088e197c9ba916116730bd40a882a905bd1cbe00391cd089e4ce43978aab239a2d1c983472fa6722cfc58a8b3b13ee083496186650cc21e0c33d92e5192a2ce4590872f0c9a2c1a665c4931996451a3edcb991242132c3ed530791d61f6c54b4b47a5a21dd40514b358c9e4c5c31f4b1d963a2cd459f8727168d4bfe087921ca5f704ec7d052e9869a145a3edc1d30fb533561068cd48147133405152d1899a134449752c3899a4d3295fc58913f14af627d856aa573185c97f52b38c32185c518519d8c32185c5f8515981be068268ec64f0d4e340a684c67f085e3d9a5efc42709b52c5e1a4933e921f3c5c2b4444f85d64d9422744cf841a3472227c007099e2abc267844f000e185c53791cd121e29fc21b92c31276185c21b92c30cce1a9c1f191471261243e30b91cd162e199c3538b3707c6451c59645b78a9e324a267c44f000e47342678a7317be342448785b70b762e7c1a98a31041a4aca684cb3b17bf1864530890f950610dc96188f08d3f18645bb44cf889e001c8e68617099e1a7c5ef890f086e0d4c32b92c30daa322410688d897bf185c32b86d514b21cbe1a98c89041a27da34fc007089e29b4267c617239a133c34f890f086e0d4c1f1872e921f185c47286650dae12940e987bb114b13244528f668d3f133c30b91cd0ee2472c53383e3228e49742c392b50992185c96487bb03a6243a267ca570c2e4734333869f14b210dc1a983e30801113e1759365099e113c77e84ab1515133e22780071dfa121455391cd0c2e199c53e86a1099e24ec95c8bd2899f0d5c8ca845b041a043c46c444f800e0bac2278efd09562a4453c8619239a0f8c2674727888e4daa227c619239a3bf42429159089e4b6c33383570d4225148c28bde889f473477e9159090a113c2fb85e30e4e05448ce82a9090a11148e68d0925b6459c1ab84cb126147365098a14a2b3121422286190cce1a8422b810f11c930f626584f08e4f0f8c9d98c3d239a1a9c393835722b2340c46d5159a2b213c468184cb1449467630f9319234600848ce51f3959604a28cec025089a07f261ed1cb0cea30f28cac617232a32528acc1d314b900f60cd819d007a04721a7c921069e24528a5c29f219d34d628e80470425192630f86488ca319445ac84931219340e30b92e898f7181c8ac863c98d717bc6154be58b0e132495a4bbf817e0a6c68a490183a6236207fc0ff0269200e09c84f08dc31ca43c186e08eeb074c95e8622897f472c25f466383a61eea328c48f094a248a244c4af0c21001e003848905d64d9463d87752672198c63d82eb0aea1dc4332865722ae472c39487090ca205444018a8b07c63174552480382a24ecc2c08a97090e46144a086e18be6134497d466398f6001c24482eb26ca2a0c17586e10b0201f40a881610cc634a484f88030bf2011c1b0919d272e009a331d339276e198a401c5810bf2357c401909e8cc729f433386a70cca1e0c3318a8690031d3c020819e89134edc5df86170b02001c4008c7b05d619440a8815f17ca122408984db1ece0bd49b88b2116564ae448044898cae1c2477e8a7d1a0628745018a2318d61222681c6230d6612145458c6b18ea31c62e0930a98d70d445364be585d6185c32881510ee219d433386a717ca30f61f1915b098216f426485690b0e4ad25f2c6670d4e0bac32881510c9e29ea5dfd3b7154e31ec17586190cae199c32887090d4e054432789359776))) (q (q (ReplayFast.packedGroup 6 0x3b062ae8a0a9d6716046194a07a626281a74dce9b21723b04131904c9d373a6c12f82671d653a6e74d8261207d42fe304876b0d9a4e7a10ec3f5000608741f04f81807201aa69ac2071e7133a601d806a9867482496a85a68fff00243ff48fb8afa36fa33bc5810a3d0d3e1778317260616042f2834f098a3aa431888fb04ba0a0491a827d0422083c00192ed04b619dc356806b07be46a43f390bf24ca0a0c26a91ed07ea0b242b184df0832152c958858b0cb123ee2f2858105de131431888fb03b201b41c483f507ce000c85f808981124cfa1f3d21b244e09841f348fb8bca0bbc31885d51d524d8c29182ef033a068490f86ea869f4c141a741f38bba07cc69a434f9f020bbc981858126da0d3c1078ce904f90d3e7b0834e91bb07048f6434f9f02307c6568f81183e4db4101930302da05448f680a9017a06fc033843f096e3bd446e937114322534496834f1281237647d894b11ba091c61953718b0216942c392d106f9307e0108c1ea6db4d840035365808e14729b1c7ef033a068403e921f01ea4a0c0228003067a009a982c1d926093e0678d8581213e4b549044f1b8b02169a77acf811e36358409f8ef4825703a40954f819b5a35fc0a28f809b5b04e409d8daca6c30b04110535d86de140428f4ce9865a27a614c825a92e727a44f384cd12e5087610e8ce8a43f009401091ed243e02f49add33f00054cd68a6938897fb13342688bd8946328cc5798c0d17f928be5188589145d4c1e14e8226a6074c1c99a8581260600fc10985030a394d6615085a082bb05740cd81b90209304e6098a42a69f0bdc18e4cd599aa4e7a9a6c3991c454c0e99a93b899fb06149818bc499ab33f436b4a078aaa281a606c2471819298e66a8a6295af15742aa8ad6a357081c6194fbf9f7e36e48d59028a697081c9665347815602a41884c139826091c58053138aba4c4a99ad30713f631f298bca092627155c51e486190c20df295fd391185d27ee020874690c327ec43089e993d216244f5430f861e290a4fdd2bf13f54b5605580ad0b413efe96a8fbea61f108421f530781224c162c09208a5d316842d55209a41216b2842cded08fe35c26facdf5210a09046ed4df5846e08e46fa52e5853e089a904c43f0846169a63dc5eb18f50df62f5837c95c7074c21b84f48c6f4b7431b87690d522b8c27645a9887e16a2571c6150bd6482417b8c3715c610dc2ba8ad895c72b8c57250c7a126431c11a8e06a5ab08ec1178dcea5870f34954c2bb0c2149be897852f215547ae70490c9046a42528e8c4c5229a009c08a8470a2c7126c52546519d321942888c9412103132c49c4fbfa0fa46ac6f44d5d85621cfa66ac2f714a930e607b80f90bc123662f588d88f17043c3c54c2b972a41f411c8de8981b4b3417b91d0977717bc5cc4b95846e09046e74973a10242a217ec2fd12e52db6178809104f912a6254848b0952128447f48fd89364aa2254cb1f092e23f2187c30f1415127e24f84a912452d0624d8b61092a2eea59fc445097d2ce61ed926f22f52cd605580a9062515a627d856891470d5c4514a358ba6285615d858e94270bac0af9110897f12fc3b8463b8be62cd431d48d98be62a7a455c2eb0612057c16f48a386aa2d523d6c3070b36183a0c2c445260905562628470800f001c0aa8185155d1d3624884a71261133e24d923e830b001c5098185000e055430b924b153106160038155030a28dc2bb82eb099e30345f9935b1751133e0038155030a28dc2bb861705d62e540038155030a2f84267800702aa061451b85770c2e174c3b891cb17e6228c3278b3f02a22d02267c155030a001c51b8bf305d6185c2bb877123962cfc59c8be082ab1d3415782ad0bbe06140aa88d9098a133c242847108de045c4558b6d094e0d7c3d687af26ed22ae45788ab1296009c252835f1711133e3a68155099e0aa40038a1518721acc159820d13b5133e0aa8185147e1d345a388d9098a177c9b78cd482ab133c2628a3509f615cc30b874d0552177c0aa93131856349e24884a711ad133e51a85730e9a0aa40aa84cf1a3a30aa267c5730c2e133a51ac18513ba28d426284fb0ae6185c3a682a90bbe4c4a687c61726b932368f585128cdb14143364b35a5aa120a3a6cc8d0e9a2cd467dc491153932363a68b35094e124467d8619146a131446b8573090a083432b91c50daa0ae4644810719192ce69a3864e966b2cd467d874d000e186459c8a27142a343a59accfb0e9a15cc6158573166930ae30c8d0f13a5018e2f7806302a230aa3bfc5eb0efd2a9655285129a3b124424d8a1a99f71d349a7815582aa34749598cfb1445347661a8b3899ab083432b8c958daa471415c82b3020e16fc9748474991b0d3423b474d830a1d340a88c8d05d6468c1228619146a13140c28b4713ba0bac9be8cd4991b06145544c6b892231aa61ac491094e24ba5a3c57b0ae628fa51acb4711b2001c5468c35146a185c51291cd0ff930d65a3800711b22a34557857709362f461039366968f23645a34b9586ba05445f991630c9e2f825a3c007030a2ac25a0c2eb26c12cfe5a085770c2e0bd49874b398af62cd61069366954f164c2d34aa58cf63572510c5870ad5236600391cd11b2288424d9367041a4acc3fe89d29443061455d81850c2e195c36a8a21041a2772510c18511b2) (ReplayFast.packedGroup 6 0x1a1a004c04f226a1e4402c8009016a029c02a8493002a03348d78fb5027e40840f183250b8d005602484b1104a179c24987ef0a921d843b486a923c61edc26280b705de005431840b7809202d405382bf0ff6078c0924059816e0a4440780590cd20a4202cc485017202d4270882900b2015c268837d21f6424c2c3903b0a8a2072148c82519aa012205bc009016e223414887b50ace47244594567911a02e405a84e100aa15243b486a919aa46bc7da813f09e10a4624987b4816f203c66a80b9016a138405b80b9016a13848d7804900ae1ec424991c0819b016402a8fa9221211f487d40b78922015c85580551f6a46bc05b813f019a069c3d384910be61dfc1488566816f12442f992d8801342cc0049197001202dc444468ba04a4d3a05bc4930f61002600480b70092209205bc009016e40dc44440b7816e0024265889a8b8b442c87c852f212102de26885f71051002600487fb016e17143d384cb0f4917162f486070ed61b342ff8009016a029c02b805303a6078c18f82bf1b4608d47fc45678c0e1da4354875f0e221d8438c844718d6451c276848300ea102c92b412583a6404205bc009014e02d40f185ff0172136c15f805500a63ea47039011027e1e42004c009105202dc8a090bf101e0c5c2f487910efe0df414a881522aa1da435491e30ebe1c443b086bd088e31ac2788483024a04e4969868a816f465c85f406388664c02004c009009f02d405c84da802b15c433286171041002685f8009228200542f486070ec21c6402782ef101e20543fa87b702a6193a027c5e90c0e1d8402782f5102a186438c86c90bd2203c3fa8447228e0aac42087570ace2082027c5e90c0e1da435491b709e100262fd84910012220a00ac5fb228242fc2f485c50ba602d400a927f02a2059c05b8855098a013c436806310d521569918006816f0164029849b0c0e1d843af87690e0e1c6438886a9276a13b443e88950866110c8d991df069a0f5c42b40098012215402c8053090a013c42d83d9001221541a68365016e22028cbc491094e1e928b4c57920794506407913589962052899c443090140ee298903a809703340ea92a5009544be1cd9120a17f2094859c049206f17dc66a4ec1898a46fa697c36506f5335640784d11051321609d81391b61195630d82ab0ca930fe2c185a6984f1604609c3651a5115a62b98568969315cc95e4b438c3a43aa58cc5731a5d27b62c289ec8c6f185431b4b018c3e487a57fc04d232d188611891e884d32bfc310826904d64cda57fc6650cae1b5c8e29331063d2bf62768c8523a52bee282919a95eb17dc30682a11ecd167e2fd859f0c1d2b9e2c08aa695af0444969436f808a0dba564c0e3253128fe2cc8c3e947b0c1418180c094633d5c702813b1f4d28be0488280942f06bc70c934d1c71281e8a0912f074e38da4fec5d10ba604124fcc2eb015e02c4189939a93eb036494249f18a020d8c28e47ffa6ba149229dc145027235c21dec53b0bc10d3e17b88de8637112c8f642498ffe092498182f113e20c6c107834f077a4dec10884c5266927ce1f9800293e30d3c1de82bd19d2017c26285e50b0245a412449ed8a06083c28f4973984e096a1dec2490b023acc84f820f04220d3c98182f100d60b141de82f1096e09f412792411ec24e4a47bc0ab15fd21860db91ec8f0b06ec0b646bf84b602ac05f829b0d7d1cde94580028d7f10fc2d546bb8a0619da2d4c02702c24e1a1dec27d04b602ac05f829b0b510c6e2c08280861f41dc71c8231215909ee2688736849309ec6af8581213e080c18d834f069a001c99c914526a61afc1de824884db091c136427b800e0c6c13d830f26ae1e1213dc007069e09ec8a2831a8adb44cc6d191351ab509265a48a431602304c152820704924d2a29ac55d1a3509ee9a9827b0a690f9e123934b0d7615aa13dc27b0c2a2d145a18ac916362cf4123858907c615b21c4c3f507ce0e223c4c1c302d90c6e18d80070c6e286443087891485218650c80070c6e2f447608d1a8f132c0410387248f0b2ed458082070e5b15f4341c61b0e4918de30c861b15e90c6e1a785810636357c84f834d0406001c30a863726a61afc1deca31077a4d4c5048a3f142e27b48de843707c623da31bc0070c2a31442f587610d7a18dc9668c2f0c7b15f42bb8ae48c6f31443b086bd259a27ac4f285751b7d0c6e0038615069e0c6c29a86bf26a609ee30a827b0c2a2bf45738af3040e0f8c31e431b8636001c1a7858118a21d8435e86830f1218dc56b852504064b32341ca070d064ea4430431b800e18541a7834d063614d435f93530c2a0ef61de827b84f640da1decafd15ce2bcc1f1872c86370d341a78c510ed61b343b086c90d7a001c1de86830c6e2b5c17b831b259a097c42046378c6e1e1417b90be8f0b1e142668ae08d07281c430897305ee31ec2668a2e877b31443b38683077a1e266df857d0aee2c621deca0707791cb656d8ae7086e15f439646bf959227f458d8207259a15f435f47858afa40f21dec9f313e227e41de89f48dbf01f403f91a28a6b4c5c29a463d8c7a15dc3b886570cea471495792cd15f518f657e82f719a914d64f689fd147a28fc17b85f109fa162431e87830f0a1e2435e86df0d9a4b3494e8534a06f0bdc9cf4d19a166346481b50b9a5aa16aa81fc1c905bd)) (q (ReplayFast.packedGroup 6 0x14449ac868905ce174c45788a9025e163c1928ac1046e1f3c6a38d8b02e636820f6c099000202c400e9241016202bc03f807d231e07b42fd851089c301ec03f81e19a8a07846a0825f1a8d078613082631b6d0266413800102b6138404c850f109e1a247b380b3015e136a04cc00102b602643558f6709923bf4242867f09c2002c00e807d0b0216b421981e109da1ef490d8c97273113b62c0807b00fe1b9442284ed0d52340c3ef82f104f91b9690d800683c31b94219848502de078465986f503a2020403f8da90ac2367a37ac07b00fa3324422921b03a21fc41348d3e8dcb185c41146ab800202cc058850f0b423c6a344c0b10166168400e82270d5638a2287c0b10d110266000815b0162143c37280990d131604344409981321aac45346e580fe01f46f18e0b1b251aae297812e8d1313fc2fc854718d2427a287cd170576138603d807f243e1e542c282ed04f9135e2c183ed85d209f21f4c0b1015e1e5418541ed8ba63a1a0f3c07b00fa05b40408f2b1eba143c4c58e52836b01ec657807b00fe3cb47a28e551e063d7a000c00102b70294005917a82b333e46d94001800247a40ad8159025f02c405985a10162007411380811baa01fc0978ddf0a56229a0adc159003602bc058801d044e056c0998d6c82b702c400e82270c6602cc057815b09b6376a0adc07d1b1206ac0408dd50672104400f800b08fe12e426b872324ce0dfc1c9839906e2374204cc0b1003a089c059807f0b42026409781598a5e207a097cdcb0aca377a04cc0b1003a089c0408d5d103d000605880af00fe01f46da80010132174c2884099800236d405880af00fe01f404c85dd0a210266058801d25e502168f38374800336d429391e900a2020403d8071003e002c03f807d104e339c270812f036a079c6b38d3b1ade36046bd84b9051e105c19c81ed1afa00041f683e91b0a0fec70f8d77079a0dc2000c28f09720b2c37b86f501321aac344816902b6056404280010e1907b602880cb03d9079e67384e10a4e01ec00d807f00fa21fc6a58d971bce0b2c1478d750dca49dc91b81e7195637140b781751a3e358a6bac0811c5a0ce4208801f00160e041c9839906e2386a43fc47f10fd1386293808100fa38346c7812f1aea03b4708412f816602bc27040ed81da04ba90fc07f00fa378290dc07f00fa0ba41704de185ce0b826dac593016200749124d459a8a36d41338de09c170b2c70551e9816200749208dd3001647a2714ce290a5a374a8f4c233043236f270fc0b301623bf42af85a0915f01fc6f180811c3e38a42b288af245a229a8e0c02500460ac28dec5830ef146ee26282ef168546de30b85750cc940fe2ac903ea16f16141b590b680cf037c03351af91ce044445c4d878602348228acd870b7e14528cbc5790b6145e62df82b2a2bf4c040034c6d98da49ea4d0c10b134103661ec80d90709338627c8ce0a2ab15cc95c5143894e24a28a0c10f134d44d621e85aca24f165c56443db8b2e169a06cc0dd01b20f6a888d2d12221432610592f4a17f1fbc2d341b7837a06dc93f50b385b6100c32450a78bce0bc4575509d86020ca23bdc00f0ef5421e14e90cea07f082c2d8503b8b0a147a81bc1c3207d3fee81a8ffb1b8d40d681a82350462413a81ad0350476421a814c6290c4a09e410e50258c5618b40ce4017804a007400b800f05d64e52810d035046a371a7e1c4cd21513ed62f784cb23753dc6315862f04f91e9626287a493eb00d44fa4747807e1d1a19ed35b067a000a34bc44509f60d5c10f83e30d2d0116022846e9a0f111c6834f6b898a11d27b1c07f05362b22735c17702e239aa785d0e30a5e4222781c26307f6273a77dc29b04b53bbe20f838e9d4f3a1482f90c9045e4252742ce85047a08cc83e4e85a08a08dc8144e71947a171a3f0c6170fc137be1a9821e9abb357484e852b214d3576297852d224d335666a817502e23a1266ace7102ee3f0a635cc6b1ca1305e60b8e46991b00440344c6b9e2a05cc7814c179df605cc7854c058416081c4eb4bb180724cea4c5c7cd0fd6098c66f4813902603024c2c2351d4d25fe8a1814b027e3e9a484c909029604fc7d0490992fe35c202ac909029601524bfc1411be524266e181411ad523fe177819c916704fc77b489b9ed611fc7b1489583523dc2446c88705f122261e0923c910730bc2f78a6a90db0034436453b838e4a8a02cc0590a7635623d3c047004e0d8c3d3488180ee01d4736487d93be021c543486d80460dc2435c0250046357242dc0e1182d215e01c8219042621562c2851c908323140e98984905307dc14b9240904b31a401c80ab22f5208611580bb2545207601b811c902b2f1c24d8c04901f134440781d303a22302407c8ff039e25fa3fdc7fb1212073c4c547fb83a6074446541998b0606623fac77706591fbe14f822a8b631fbc2d88c8c8fdf457c30247b7822237ba3dac29f19891ec62c985408817102c21c47a7808e086a3d2d14d08dd1e4631784708eaf0b9c170832d036e2b22364c2ed06591a1e77e84850cca1eec36b88a48acf160c75442918a6214b487e412b981215e45d84125849e001a066c1fb045102e60948025045102de0d9847b025502d620b9178814f0f4c070930e80b3051409f8eee801300244074055827e3e32027d2d3009333bc648401585ea) (ReplayFast.packedGroup 6 0xa7c0b480c081cf396c0558e4b0516391c11e87ce81af00ec8bd40d181820a7c3ef40cf9cb6000402980e7019e149c296852b1c8e39441168e4901ae3954068840f0672391401c81ef198a009c055833306760d0c1418e4f1ca60e4c1f5428380d232742b240d781c2138a067c297019e396c78686b4819f0a0c72884191cb6035c72a916f1c9e0e6419a838124ce01442c387cb1c86039c3e38545050a04cc72088292402069c7258e491c9a033c14742858d6a396a06bc2831ca2396c06b8e4a8507396c000805301ce392c11b823d1c8e391401c81ef004e0cec1a3885682d31f2c721842f0f99039e01180e71ca205a4204853e82d30a5c0b48e590a6e02fc3e384da82d300841458e47248639341458e471c96033c3f28e410366008411482852481040608081030a71039e3f28e41009a0a0c07380230da210242158425083e39647298e55036601e40688169253619c423d8e570b220e341c983c30816393a2c8c6d1085639643f28e41081206cc20f8e5501a2039c14184251ca601e494d804d25ae19bc2168e5d0a4e13442c846d18046466c3688d390fd2392a368c7cb07920f2c36847e98482396a29fc411267e394a29cc5390a7e17823f2c7c725450a0e3f282830a6f008492043bd8a6e0ef23f2ce47050e392a3e9c0e100d9034606880d50fa51f1e7258e5b0f8e1f7e11b8e4683fb07f412d40d3878e3bba067c0d3019e1f4e72187cb1a711f1e05480bb2482003c0f7917b1a721f1c72247cf98d239123e6c4e91cb11b4672a86d11c851f2e72d84310d69138e1e48c8d22e10a5e723828b8516392a142c527052e3924725829f1cba013414182850cde164405f80bb0c6618e42718e588f8f08fc72d46d189d6395a147c077051e49aa35bc73f19451ad6722823d1c950ce6725823d1cb50a9e723828b846e396a06bc39f048208f469c8e450862390c06b8ca106660ce472984e90f8d035e35a86d1047a39141208d390862390c11b8e47240239340d480d705160a9c12e840d00a2499c93580770d6d1b461208237047a34e47238e450862480472183191c991ade2778e488d6b14ac1cf828b081a1adc35a92670da232841c1859106660ce42688e530f8f463472c47c1818228fc0f4c1e914911c3630b870c8f7b236c3d8c57d12391ebe2bc88d28f53297417b8a4e8f47297c17b8a50869f0d3c47947a1a01e368c0a18f7a8f33298c55f478d89520bdc8b14745828605240a58eea8e4b1c94131825f1cc51c9672f82611f111c8e907892c8e3f1c7c085810f12b11c7e46a8111116d1c3630c861b15e11c066578f5e8de71bcc7b283fb1ca91bce1ff83f71ca51596008838a81d303a457f40c59a0a178c2f384b08057031401543eb87ee102c2b287010de60faa381c04706e9102e1fb840a8def10b42d246f1885a04a2372c55917cd10e696084388d63231408789a48d5f1abc3588d47046e350a358c23904823a82357cec3130a3532335cc2b23d50d3e1a788e08aff1f944388db08ac307cc10a450d90b6056208ed189023a359411a8f40823b047411b8d5682b33fec28683ed02b114367fd823d047e08cc6e644978af227fa1fec2ef023509b61d083951c3909961d59128836b15d4687415b87821472096c5db0ba21ec2000c26d0036002c0ad816f023204b40da815b02160004005801b02de0464136812d092e337c052807b0ac2073c3a28e4304ca0ff4286857f0cd61bc48bd8d528a1b002c00e850b0a1a086478445618216158400044978002129c0dac7a90f420f8c3d7412d810201ec03e812d0d5e3f1c0bb8e7482b709b4000807b00fa1b9424b816d02b62b0408382eb0d621bdc3cc82ab036a464a37bc001094e1b9224bc78d092e1f1a37ac07b00fa131447f46e584da000403d807d0dca1bd40b687cb0fa61f0430c857526ce4b9c10185530f9d1bd613680010036002c083811902b61bd2372c26d00f601f4372816d02b6041c00086f5836a1d12372c0010ab21f322b0c6af19be15843a246af810201ec03e812d1e091936085874484db02bc05281e303ba09b432680af014a078c67181b48c9b02bc05281e319c6007400582130c9a1ac400086af040e1564392883c8d5f1ac42a980010aaa081c392883e8c9b00042ac85550fd6154c3f641b599ae1fa44e740018002209a009c3e30aea243c25e4001800202cc00f80130251047611c82411e69004e059801f0002466c00080b3002601ec00f801b001601fc00e807d0d56206427687030c9a1f0c8d19387078e23e408e85dd064a05b4403830b0f46084c29081b48d5717e450a41e784c6098479141b5836a079a344c2e70dbd143e2e985dd0a8113b617682e70f2902c61d38dc080030004058882689c3342c77c40ed9cfa3eec0ba8f08816302c427082ba8163004c05780b3014a02c44098081003601f468b88190266138c2d0823921263e4c8468fcd2116425c29580ec89c3348400980af01660294058881300160074185821307db08e4120823f204d0c2e03d800b00fe007413b83ed043109b6671800683db15dc136871f0d5d056e1788ac0825f05d473f400182b6000204cce7318d50006000809903da0fb4097830106150fb603d807f0b0a0fb2185c00b003a084c27082570fe507b605880af1a420c2a097c1ed0132000405980b1015e01ec03f807d0626))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2650c16d000e47b264ec25f1d29325e306831484cb0e641324c6ba24644c41ca913c98cb01cc03c8e7498c3404476381731fb903260d380c8987b0ba416e429385264072528c5ef14a114de8a68474883314dc20c4c2b9f9609f2019cfaf1f66399c7ba8ef71f7200cc7d84afd8bb62bf244ac465230506c601f8218835b15e416941ab835a06ac0d381b11f8106b644a81a5035a3df244ac8951ed93006088921c8ce319c41724b8f96a22e3c1aa8ba496e313342658b708dff1bfc3014bff86022fb617382dc8523443c148909483cf079c0294be791ba05b25ead1450926244a5dfc07700e63ab24d4c585135227b46924bbda28a24dc2528b6e884f070c21391ef00464cfa5ddc5d30bba150a5a3cb47146e15dc6044ba78aa233fa5d1c54f09f237ba5ccc4c922cd2dee31186b31aa12cfe0e19228917f129498d46d7917e15e446144f18bda155430240158e521b5c0e991d9002a13c2520c1411a9d0a8615083109353290428e4723a41e1c8c08589a895ff15e43f54a4198920844292469193da29020bcc1790d221a348e291cb18c924ae495810b228124ae495811111912bf6082866c95d7455c65d4acb9e3a354c1208f0e95833c746428f8292ef15cc5d948f59646162459248bb91ea25dc08788ba91eb044408588f492fb22f40e9897c94c733bc15b4a5d857a19aa3d4c7a915650fe62e985cb0bb2177c0fe402ba27244ec7738e3707f200aa528c5eb1541236646c8abe94930f8c6304a3197fa3002517d383238d0a0e0718282843f131410f49f98be64b2a136c39f04d927861779350937b156486443ed87da40d24d2c61f205126161778a2e92ff187c4c24929817625fa2e4c23519850f1e1e389288a6b172429a4389a46a0e2205bc13d016d02d623c80b4929f007c4a7494d8b062532440c073110106fe0df9214933f03741c246bf83e21afa2d4c2eb0b51262e2bc9194930b18a49b1497f86062efa4bccc3526fd256609e8dac843b187c10e494f801627e24a6c2ed05010d76173835c92830cec1a284749253107c39a492196ce13445bd491785ce4e1a48ac215043207c47b8490f81b60e1246ac04323b5234e0e08ca68b2b10ec2ca85aa9013202487b45358b9e17742ea8534918b045c08a866c915f0a7411547639cee1d8c32548a98a9a2e12453c4d115f921fe2c190a6807b47b401e48719112151235cc5812269152635c854890af133457e484f8b061f9414048458bf248b48c7824d213d03c60de80f0907f4c0436484331bad20f60e9849d09e1208e2f291dc8507108c141472585da0ca2283d307045a0b7222dc11108b5127e283825a892b125424f408381061c94730411f983e047a40fd1c11595204e414880784560a7416e47fba58a324a3f8c1fb25c91fae10587ea8fdb0b9c84e47eb8cc2188c33d86b322f2144a3f4c487052d18fe17b863e8fcb085410c858325f1191e323842f26b1020e04187251f0e099c7cc47df8106098468c47cf9596466a3b1c29d12f11ac63588111021624a23adc0db01351ce63ad85c68e57010c01f819e8d3b07ac9ac82dc890315e42ba8c0a870303d40b342939d1e0fec80b421f8526087c5f78abd043e2e642ba84812672121425589390d3a2dc210fca87157a0a4c240821f07020f8c39c872b129d1ce625589150e57132c0e78cca87031ce4600421f957a15d42409339090a087c1c0869d839e10dc654453595960e321c0c485128244444a484471a0e4cac8ef421f957a1204233862b043e10dc69489412222251c1a98380843f12146948437039e14d45fa84fb06a601842ad83bf0d3a087a29ac3e3099647f48a3429389020a4c5ff894d039e14d4395876326a914d62428c3d17d90a4e24082930a6a2eec24286070a6a24840e78ba3090a1d843b4868f0d52478c25c810b02f114d61f187cf12810a4e24087df0a6a44444a0829312711f7e29a87cf8aea1214326453597462e6449081cf1999120699c89c5090226f427d899f136e0f8c31584851362111c2658c61239e004a240c7cf138e267c4db83e30c5614d44ca8c131362270422384cb09fa120400945358f9e271c4cf8575090a14d23e7c99f136e0f8c24284ab132a4e3c4d846dd8ff6077c8074481892217bc223914709961c6c3b186dd0c0614ac24047cd893630da3e5c7cb0f9a36841188ff68f9b08ec1178d9c8f973fb46cd82351fd11f1e2c189e08f4313640e4864a8f0b15e42b98b9e8da30c0468446b586ae087a338d22105b919be2c185ac8b23008c00881188a6f129c29b40578102015c14f8ba68acb126c8a1453f8996332a068c0d11d863a7c12f8eb68a7318b41944537892612745de44e389a22f5220cc4191256121c49b44259462109477881491ae510960a1813d1ab5106624d8e908817245c24d891e880338dc71d86391c1d0fae17782e702c90e062ba83e30802341a1a5c97f0f410d1e2be834a86870d9423985db06f50ce62e785d118bd0cd62458296854f4a140b6429788860d5c22a428fa2de16b204ac0dd01290a2e175861f0bce2baa142c619167d0a0e1508cb882d3046c2b640e785de0cb2068c0d12176098c82740d184ce098482140cf83821e12029ce4b00a61fa469c40539c96039c0678e5d1cb6000402987c702d2395421180d082d3039c0678e5d1cb6000402987c7054e) (ReplayFast.packedGroup 6 0x170e36882cd86024d7c2b4917f03861b241ae4179859a291c4b08a6d11c6284c0858153039e05e2166c2cd0c3a21fc00382cd14de187443f89cd148e29b45358a6714e6284c67b8f171a0d14a6436800885a3095c15f42cf89b61ce215fca75057e0b3c34b83010c9614a416682cf0c3a220c34b82d08a531a7c6368a70859f0b3c294903f059f170c16742d38bce3b02167cad5059e0afa168c99112222c2432642cf859e28141558b7f169e091c4ad82f50c962df490583e316e50b3e15582cd0c3a1a7c2c182ed10fe2dcc4c881530ee20b4c948824505a2066413e82f50eda036c19642bf857e0b3c489488390fe001a34bc5290b871a5c5a742cf857e244481f857912150afe167816f03be170c58681cd057d170e1678883039e129c2e1488391060b3a2e1cb050b862c1a441c1cd02de077c15fcbbd057d05ee0bd84c2859f0b3c45e81df12fa0afe15f84b5201d0b3e30e82cd10fe220c1678a631409220e5de888294c715f45a748838d3e220c53a40838106050c0f0499394c609da33ac7310cea2d2245ec993094e22f2584d2591701284e53584cb14d9255677d827c9213065c7d5405580aa24247f981431eed242602a8d9a90c321ac1588bda87d30fa451e419f90c2067a43ac5c72702183a3f6c2c106611cbe43583708dab24248044497a3821f3a166ca69092e0b3417383010daa19fc7b386d10bee1cbc3d685e30fda08541ae81c321660cb45318e99095e3a6c4e647ed8602487c7b385f70f5a1b24112866e8e5f0c0490f82e70e5e075c3648a128e17044495d46d5859a125c324c2c10fd915be180921f01ce27840eb8a3f1a2a184c210915e8ad30c04385935e8a6f183c2e98bfe8807100c0b382af0c91125e53484970a6e2c245818b070ad22c2a29bc49725921a7c4aa887516c20b3c32b86230daa1c243668b630ade192c17a853696c32d8443a4b638aa24a0243ac69f16d22d3c43a84430d2e314a4aac955059a001c5b0c69f0b0614a432b8709154e1fac2a8856e92ab2da45a7844316fe4dac5b94537a73e1a7c95689548013002429b4b5d801232aa57ec00915f9235600488d4935300244d449178012245a348c0090d21231600488c48507002414148d38012234a336c0090cd91ade00486b68f8300243e04b5b801231225acc0091ce11e9e00487a68f4b00243d24b558012449a5a8c0091ec52d360049394947b002451e4ac980122b2251fc009147d1d5e00487568b5300242d442fd80120bf25a5c00923a11cbe004872e968300249bb4b1980124e1a38ac0090e292b660048d2495a300246954acf801232c2531c0091841089600482248183002406040278012009a454c009229913860049150892f3d8427088a9169a15e41ab849691531a7c22188a916aa14a492548a99ec21a7c939476f8b062a9a385d3af0c1d1a5e2ba8b7e8b6715ec2d946019ffe461218fc1cd063d170e26585488b67083460044978d3e195c63a87090b6630bc24b456f96a21fa45b545298af215cc5a944e18d3e2e045a78b7f0aea492c5b4449796aa1fa45b74445888a043c53192fc866b096c77d82990c1d0b3e2bd8496859b0b345668b4f16a615cc34f8b7a859b0b341678b5b16ba2d8419a8b9907c6170c95a42cf859a13841ab85290ade2ddc3008b750abe2a9c32584850b060bd4501869708aa170416746978e1619ec8ae46018ade2ddc1ab855122a915be1ab85791a1514a6569856915b113865b9844509c239dc264916716fd13865b9844516fa2dfc27e84e117324ad2270c3e30aea1a7c7b942cd859a2d2c5a78b5516a615cc6828559186d12f6918827c866b111c5ac42cd8d3e0b345b98b5b16f215e432b8709066a2d9a166cacf0ede15e41668b6116c60f8c27d8c6f048e28045688583154e2d7a166c2cd1cee132422283570af21a7c27083e30c0212f438e8aa70d36160c67b8a0889c32e245a092da859b111434f84e10ade2e245c384fb07c615e4637925d036a0b3429491608b87161c92e456f8af21a7c30088a889c311141ab85790d3e2e141f184fb0d2e2c6427084c90e6219ec2c3860d239619d42f493b30ade0b342e14b858d3e33845c244e187c61382568c69f18d91dbe567869f16ba2e042228b7f0aea0f8c0da9167099239dc5be85ed09fa1dbc9054acf95aa2b6c5698acf06ae15e456892da8ad30f8c1ab84451dfa121400c870b0e0a1a6c8e5856917ca12f2682c5ef1699180627d83e3088a0d5c63a9155036a3794300876e986f1a7c6828c369a174b2496d4d0589162d325ead125223612e47f248a396c6228c5c046b58d6a48bc14b4bbd97aa2ef234fc6170d3d2b46568848b159d218643081a09a0718648b24cff821e344267ccfef20ba13a482d4cef9e6a35641188f2299cf0c5429c4cdfa5f63d2a3e5cd6d045e35aa0a5c7cb1212052c0a08055045e35b266bc2311f2133362bf81770d5d332e2ba8c80999308ec6ec426d84da38d4897912c8a1f17742e985d90bbe151c8a5850e92b72dfc1678a0487f30a641fc426d92b609b47134cc58a764a9c7b34cc382061d3a65dd1c91973173c2904cb3898a11da62fc5cf0ba212ac62f4c7f8a0607bc28f44e1963231fc2b440ed81da1382657ccaf02ea05cc78c4caf80a605c47454cab80fa4102076c0ed02ee05c47344ca79d9205dc8094ca3814a)) (q (ReplayFast.packedGroup 6 0xbb42c18ba503310c76044831d07b61b6436e477f8612058a36ec0890b062a9c2ff8b0d057a12c45c046d985da22f21edc31d0112160c55386d8863b02242ae85ff0002250c4d483db001a0b0c8bd811b063a058c17a92a70bfe12c420c86dd084a44443bf431d8112250c2ae83db000226a4006831d247624d24a1c9430bfe0b0c57d84b10ab2046c4d18f56928719a4044416385d2008c0068b4d1632093c0b180c0863b2c3452886070ed61b344b589c112e607444a1831c92e74a84594496b94a2157404486070ebe455c2ff82bd061a00044d48023025227b4114894323a63c2c27149438aaa1e2249ac5831286165c49a8a631855250e2ff82bd1abe27b42c18973248209f43bb916f0cd50f6e00089a9004600344f6858305da30fc91d827d03d63bec1ed82fd02c6245a45ec4c716851e8e2c18001147e169a36cc5550db11e263d18ab88b97172c28746d98ab222f231ac78909b506d621d811f8b3216aa044c089023e15740da80070f1a2bdc56a454383ae039a0dac55d023e02242ff8543036a1604697836516e642fc28193b9090a0b0c0ef8a81147616b423483d3183e04d42b68c7518da2e5436c45438aba047c31a808912d6250c2a146e58dca2d8a4b5c0010b0234bc1b286b90226173c28193b9147a2d6455791770c5e0cb23fec6190c2e46742a68bf68113047c0448b0d1476001c2aa8af8811315744b586b9160e047c04d8b0d023e28ec30387610aba18d44b58581022617fc04482bd0aaa1ff46178bcd0c2e340462583fb175904be04c852f182e39ac0978fbc960f2f940038b0697cb25ac2c085e5160e131c7544b07823e2c342aa8a3b15f32be43fe8c2e95ef186c30b8af715f128ee2f68d048f1b160400084c51a5e0d944be85db18922d6a271c4cd09c518d63c6855d0c6a2dcc2428a3a8c6b18d408f8b608c6b1e3408f855d0c6a12145838b739a5e0d941a185030dd64ee2583c61515ab47345b34aaf8b022a064be82128f1b1e3451dc11f0c6a286495f8555182118d608f93911b7e155431a47fd94762a023c6c11f16191d8e2ea805f22de0dea31aca3b18a62eb208fc55d023e309c583855d023e309c2a1d1cd1a7514162c085e5237d12a61608328823f1ff408f80070aba12a457385fb0b261d8c2a185450a0a16ac57d8f970c6a17fc15e939289531ff408f80070c6e2dcc60084a91a3a0a943c6916a8ffb1574557896b1abe16041b48553023e001c1098c7f10e2161c31b8be50ffa30043b8915709362b525f2c55d155e2dce4b58553023e001c6af8a5104060d3431b8be5186d2abe00085930c960c14181848a93bf02ac05481d9138b0c54073496ba39a2bec69d49358b0213fc2a2815b0b551e363c687fd89362a523d4c5590f510e1e1c384da868f18541a3448b960a16aa203c935143e15dc5e443478c2e271208fc55d036a309c5738d5f0aa60d346918203023e0d1c4ef89d113a6122c5f24347868e25944b789670c2e15dc3fe4347868e2a4453c8617080d0d1e08880530572021c93c8577150506d68e681b50ab2275a0dac5ff036a0af42ae8d3b090a2dcc10a8559180a29fc4b580871d2906d655786170cae47142ac8c0514fe25ac1a382b3259a09142e082a9149e0b9c55191a302a206d269dcc0526cd2dce6d78b729a7315645594aaf8ab22aba695ccd915912be630d861715f134162f78a9a947715f42ba8a3a979b1c1c3328d050c2e2f32629c60718a61d82692cba504f133c60888cf09a2328f49ac4d0f968609222aec55d0d3e29cc5338a6b0aea492a685c0db04f92e661d29208880f2e6420344038386100a1d2c0dd04f902c605883a51c260eac7104d05a75a16e422a4be59a0a17045f24d059e7e314267fc2c116fd21c643885a499ef0c5419646698cd22dfa5e3c5e50a322f1a467c6f1119e1832670cc1f23ea084c2269190996300fc02181a0995713fc8c7833b268131d62aa890498db15545ed4c118c2a185c608464d8a4214942ed864c8d2316143484b87864218c24e0c555138125f6006836b170e27c42f280010a3a176c2ea85cf12f9314e30b8665236e46e2624c1151ed530de50c8c2e98432f7459c4c0ba5ca169a603c0ab2475300624d8a0c97cb31446df8761235a28325eec6f10b492f6e0e88840978f117c2f042a183820a825d2c76d04f92e662198c7c970f0004292851f06d62d6a0f9c5dd03e52e167c08ce90a492e0608d8f570aaa1ac20f9c1f30a3d2dfe1108001050730fc33782830e492df68e18c3896f700443784b739a4627d41ee4b6f8af215cc5d6454989a215225b5c35f1695250e2ac84a7128520562ac85ff1722155440a4217804a004410b4b698c2a2d9a5b0c55916c12d9e2ac924b16c5250e2aa894296c715545ee4b618aaa301a5a7c55517491b962ff854d0dc92c362aa8564961711c41e6847487b700041ed80c096130bb44274b07894e12442ac89309427284c2198afb17212c1621d843d01812bee24d8559247d2b5690990a894c718b42d34a138bd617bc2ac8be2940b15142a1842b15f506c613c81b104f901160228470932317ac2668b9092fb235423a495b870e1512489c1c90181244608a80089217185430b8c0a86fb1344248837c917b2f1c95089b88c9b18ac23744a18582442a168c62b0b4d0afe2508cfe82f30afc16881790bee) (ReplayFast.packedGroup 6 0x3da42aa8e38877708d486843b7897238ba0a2cac1028a22ca1dac6e70efa0ebe1db891107760ebc1da8e16835f285c0d792190ed525fe666811c82e7026469e839b19aa014c4bf81731e011c0637987011eb925fe789839b1e2925f66aa822f1aad0ede48883b707620ea471a43b79c3a0edc8904911922225f41d583ad1c7125f671883b3227925ce262836c92d732146c14283850608824afd19f0e691d9e3b38bbc865f07741974767a28a1d9a4a1c9430a5a14bc87f4943a11614ac84b4935a04638e409f8fb692434cf44384911a24644741dc8e189207490c1964897912e47c46e182352099225e8418cc92061205640a823519bd205679e813b1f290a0e671828290130e6c85247db86061f023c4cc1d046a42641cd90a083bb02ac05d81dc84db2dc449040b1816209b23b5c1af23fd197632e876b07720eac6fe476b9c120eb487a41279012049c7d18e028ecf129424789368d4b221465a92b4824f049c1ca8dfc8ccb02fc946465da20e380c1d990ee8a934b3452644918b7a116213fc07f00f609fa18fc5831a190b0e2ba89e4839b185c3c44163839a058c24888e8848715cc2ba891c839b129c0b1c00902c6298447881cd0486276a0e6c00902c623c453086090ed61b343b4865d0ec21af416181cd12dd0b0e0b188f10586042454842c382c61dfc2a4416382c6185c0048d1b0aea23920b1c0090cca058c16186090ed61b343b4865d0ec21af41218951039b073418f810b102a0ae2332c2c302c600244af89cb021634d2161c1630f1a0b0a121c6090ed61b343b386a5054a4b8c1038243028a3ce2161c009000e1994304876b0d9a1d9c35287610d7a1f6c79c92cd13920a9416192e28fb718243b0820719b62722332c9cb001218243b086bd2696001c52242c3828a090a0b1c7db0cca00242ff82c303be404c0e68162902b08ec0a747db8012185c68d857514b1199633282f10bfe4dec40a87db0aea042453c47db80121f6a332c0090c121d8430b88970cca15d453f489789f615cc1058aa4912b01b47d68d3322b1220e08b811516b5205617884c51a1e181c4d4836513da084448847fd846a40023edc6171a351ea61cd8e088f4705e45b2478d8aee15d44e742a7a546326c36380a903720a9a3c4c5770cc91dfe30e887e82bb04d495180fd02b9119631e89ea82c711944af401b8036058a1f4c30107d11d8e2488fb4867f0cfc44a47578c4e25fa395c17917051b9603a8c6487f30b541fc46d9a4da00d600688870c52189c30f8035006e067a334c617112d17be90f87568abb4e0c5a6454994c223c454e8abd03a615222acc55903a2240a2acc98303a6230a232c1d311710dbe2f0873f08ca0dba2aac13b1f6d126e1848307159d0ef668d8c810bde129c47443458c5618942f08c3919850cae012834509c10c7695192a703720caa0d8c49b0fb504962108423192d02267d281431bf5002609280890b0600240d8861d214d06c61de855d024a00243c68554801302242c185ad011217fc67f855d087a0ef404485830bfe000415e90bf001206c44d4800d22f619aa0d8c31d15ee2d9a004c0890aba10f421d80090f460ef4000877f13521b9418e87fd2495002600485ff057a19a41de8f0d0361002604482e90aba10f433483bd04064e4421d81250b06000469281eb04a20b442ac89a906ca25f4225800908de041c242925a8cd3157409285590c0f0d949dc4559a6720ef418e8b668aab0c745b48b6085f70c6417d454d8c3e220a1dec0890b060ef42d6450f8bbe174c8678bba877b02243b781250bfe0ef428782f1098a153498f82c100062dfc186454d8b064792287c3bd0aba10f409280890b06304c28782ed187e250c007923b1611143e1de80890ede0c3409285830aba304c3d485ff057a10f4860854d0a1e18bc5318587126a12142aa821903de08dc844455586ce010c23b450f8eda160c69287e51052143a2a6c3bd01121dbc18681250b06157460987a90bfe0af4860823d20a50ef609280890c3e19a444180890aba04942ff82bd05d210f42c18c131a4a20a412883bd0432143e01c866a877b160c21e86071a490c762ac8b4f0aea155460141b1861a15543c49089046e43020adc04302d90496044866f011217fc67f8089024a27b42ae8001135217fc15e815b0452003421e8b0d22f612c470282392121056e3b189ed0bca160c27f8d5f02b645bc28784e1187e0ef43354125811217fc67f855d024a2c342ff82bd087a10cc18e80890db2205410181b10f461cac2a641b18b0e157421d808905e2160c0f59359126a005c0d848158fde3a12395c8ab0612174c51d85c70992205236ccc3f011104962ae843d08760004044831d024a165c06085870ede1b643958afb1269250e77d81b0926b1ea463d8d388e571dbc2ff82bd05e2160c0af91b1142606c410c82730072010c0b681b90962109488846d98bfe0af4044831d05e2160c49a412595f6160c17885ff057a24d436c876f024a1ea418690c1048237ea092c6d905a210ec21e8583024a08640f78f97218a0904702412585e2003c3958cb1036204945ae493584f2181e4148e848a9b181c2a68b6f26cd181e41286b30ed6181c45ec5ed155920969668a4e8dbb2bbc2658aec8db30f244128544863b02242ae831d087a19ba18ec0890aba0c7421d866e87b7))) (q (q (ReplayFast.packedGroup 6 0x8d47c24621837606f47b34149829218840a18eec8e8b3bd43a28a4112b2051c6b44a418e8a29046a94b07960e3e747cf8e6306b63e6a586d07521b608bc8554b0782822c1a577caef08fa3e2466b8d70960f401c741900306b640120a5c14b112d2bf680a83a71b492bee414815895ef1b3c9874aa58b062bda395caa520f238f411890ae848f05e4395824716ad155608e855515f604f40a48d71046e35b257dc8151bb208dc6f945558aaa04f40a48d8295f3461c2394af78cf20a0212ac25502ce4c624c0c0ab13012bbe4ad904695d722bc3f7867e80b301640a2811d0afe090411b81391ad92b9678c8dab02763dfa56ac38f071a02b46464ad1910a32d430646fd8dfa3342567c3650bda1472560ccaf1f9232bc6698f06957b4c1c972867e8f4713343d148a98bb642dc4544ab99a163492406c4cd23ae203255bcc1f16b52a0e27e866894e7098c85a45358a6a47dc28e490f8af6243a529c20d25fd293e0bc8b0e944332448ea8aa693af13442f9861524e230a432f41e780a6079c1338f42937b16444a0434986920fca4c9c4f90ea109ee30a827a92ef00fc04a45d78a162e3c1ab85d6921f1854106890e92eb1aa4553496d817602f42d0492996d61e92493c1612345243e32b8d3124bd229e15f88d48f63173486a42bf804a47ea0cdc5ff057d03ee97b80fb03351ebe10a80da8e4b0b0439247a389a226aa398cc9315d61cc22d8c0090f46180410185b10ae62a0a3d1c0090c02080c8cb479fa07a2aca22cc35708b11cb60bc8b568413021c104460181b6058a2ebc35316bd129e568899288cb08340438e9e8713043c30042478a161e8a0bac61d05a500ee62f91e6806f18748ba8003071248440164035a2f61b6433c8039001e4b8401b86270bae00ec23a8c5b0e3e187c12c8cb7197a00441f98cc118860fec01a8c8702ea266c12389748817186452942438be6229a084c1a101ea237206dc1090012036c2ff82430b06338c4c287af060a28fc61f424388aa1ec422a80090485036e06d840b08aa1ec2205c45504870424121845514fe275c602872d149d090e180864b239a22f48ce8c808213002422a810904432acc81f848112ed0426110810925ba1d8439991691251088608484650442160c96e875f22ae1d8439985ff0a9a45a41218883057f129c2054243a5de2e7a084c4650442243c23281090b064b743af915708aa133c44185eb15de24ec15f8bc082130884232858303324b743af915708aa153408484cf11062e6c96e875f22ae220c5e087610e861c1c121879f048a4bf42de8a210b4d1e7e5f882051791090e49d89450f3e249a084c96d171a0424121496d928a04245e4422188ca036e2ff8199129a0b041108725233e036c5684929937a082c8d08ae4921f06644a6887f0a9a3f2c33c80ef81de0fd217cc0ab05f20cb2441cfc3239e26423dec43313211ec68e6903e88cb002422a84651566473481e47a386ae0d4c3d1446588ca40fa3d7c2ef09511d5699f91c106911aee3de87b10f5d17b62ed88831ed516a67998f4d04763592299c90f066111562ff84550a66058c17787548a6711540b186bb0a66066449485ec8a674da42a98009276e14ca1b4c36906c216a22f6c5530bda0662494c9290ade096a3aac4c50c0e343a2f6cc3f0cde16d621181ea88ab2adc004855308aa4e8c53c8a910c2e332a22dca670aea29ca22ac455156e06c222ac5530d7608a40b185ff08aa25343aa8ab888ab154c00493bb08aa1d8430185b50bda33c44b644558d7a1c1c22d845518e2254255bc607156e058c2ff894d03323eb44148ab985823efa55bc0090aa64edc55e8ab9158217b455b4ac18c0a1d8435e930b0b76320255ec009276e2af49598d1a957b4edc5e84ab98946273255bc4a314e12abe31782808c7b070c06044658af215ec4e742c388ca18f41614aa789264cca552d033047e08cc6ed4a9d8472420a540c0b107ae05e2530cbe117e630246838ba894b3349c9c243878b260e1a518c4230842184a4adc4e51ba608bc6f6459d8b3a256a33ac675234128a658d8b4507c62cf2064d0c521f2403c878910321223b147d3828700a2104406443878bf634dc307854103920e1a299c5331a3504ae949812a8b3f0c0c2cf45338a66320250bd29717250a662c180ab05323492509c5dd15f906e695392a303721b224f5d2391795279654f85f5156d276e5148087172d272e5f58487179d27267fa8f8f027e371a4e0c4871525262651f82d09307132c68143a3833e0e8c40048a399222f621a8c351114525ae77990b08a7714ec2e34911a4520704483c1c30b8d016602c8f0f1b4204ec7bc48c98276014a2b2c1e71e4114ce2f68564874701041d1451383a614ca0ffc51303fe19ce98c82550701144e8d18513070114ce48381cf1311095605d82550a270b740e091a2893324444644145828a25ac6b243a3833e4a1405491ec873b02fc92a439789f214cc339851286ab185424c426584ca0e8c1aa9121073a445a132cc6b04ca44741cf911286ab0ea41cb912c86a3260c5e5835106aa2ea24c1c35306aa2e4a044c08921c91ec62bd87b092230744483490597b6241230dc6190c362bca459c4cb17e91df626c876b2211138e2718bfb09962fa23b5cbfd1462132c5f742f981520c520d2c1a5034e0be49068c568aab) (ReplayFast.packedGroup 6 0x45ea08ac4cb136d03de010811501ee19ca09ec97d02922b5c09e87ca92fb33bc4be823b046a3c7a56bc14923c12b3e6fa8fb892a7188494748d1960e40247d081391e9522de4a988b6846723441198ff7047a3ff2119c233045e402a468cfed1fd208dc7fa48b7916e0744468495383a6073c4a94ac78b062a962cd85a694d3188c3a886b322f109ee247827a94c345ec9018efd05811816004860481f303e423b4a3b8a16082c10a906c8c7727b42c083148a4313fc29045158e66082c28a41538c76054a50bc6b315ad1a266f892cc865f1a241974125817a04924f9c4a515c503f607e813493cb038c98742d7947627920e0c1c105ad0d1631683448807100c59f41ff8bba07fa1dac3930769066e0cd8a16824b02fc092408b8062022a4edc10b2649263e4f0806c930701a44f948458b02194a22dca7714de260c471884512c2160422d810f14d20a2c5238a6b259a124c35e86e088b71a7c15c86b308b6188a422c10b05721b0c3548844930716045c28203040e154c28f89cd217e140c7df8315057525568158166908b2a9c53546539abe154c422833b16c116d62d385b50b590cf64c18c3f0cde108c4f68ce305da161418a86b91352194c4aa833d0036208a4aac58513da260c18a86b919c619bc61f84231a21194e61f866f084627b41418ce30b0a0dec16085d5249a344400dc00d08460bb4364801b158e255218acc3f0cde108c4c08cd90e6a16743648653131e0c524c1c66f050616146af82c1111221120a3cf811549050619288af1b3a37640a381411aae4bdc6b6490d9ae2360c11e82371ad631a46b648918aea33d2290c5f9195614823ddc581159e09223b1c2e9121901762f2805c8c37080c30043c38abe16046af884507860cec5b0909e8b3b0bb45cc866e84d3276c4d74153a036405c1cd8db0823312ac08c815304d2153430d81d30ee2472c4c187630956132c8a38a290ec6111c255854d0c36179c2ce91bb16d217d4530889105562952134c1530ec612ac2a6861b090a1eec265898282a712ac55484ab0232054c5c081cb26c2144a0a9c4ab0232054c2898b83136a28cc59e810b264248ac9b78268970712ac08c81530a262e0624286190f76193e2658a9e82a712ac0a9835d26de05443b891cb1552193c4c141538956186c3b891cb02a5167630e8e770bf6167c1c387a109b6176c867859c82a712ac5548153130712ac54f41538c9e25c40a98a548ec712ac554411989561d8c5c08937127e0464223898297031d8c255894b0aea247a3b1c00911d216c44768c7d08661d8c4754b7f8b022b3a1d1c2ef000e0e8a56dc829240209e251cc197254e0cb2504c79719c1270e17e8162917722ec15c49439b4e04e46bc48db938626d41f1899c8f2f4d9428f46a38aea1a0a32fcadb1712282429dc4fd07cd0bce17990ea85ff0bfc3cb429192860a420f8c1f11fd5120e10582071471103e10588da865f0bf45f6429587ca417a0d4d2a70a75057636380ff02b903a6177832e81ab17cc2688443090e1854938927504f6199c1aa865f03520354351840f052a03a424149f593ea03d25b9c04706e212ac3814b6fa2de31f24e5c5db0a3211d247ec8fd1395241696e87610d7a2412597cb0518f9236e10388da93d32ee424e89308fe31bc48e091f28dd305643f8840d881a1ba471f823b20f51ba6120823d1b91103686f8df9047e41421ffcb690f323c2c87340b785b227a205ac0b70dd202d2045c40d07fe0e5404548a7965e154459647c78f8e1de221cd373125d046648f894b07c624fa07cc11b023203e423740cb99ba229a045c0cb0872022a2e4c5c916de00e47534b718cfa053a5b7d17b0d9e2dbc847909309d23fe406f85c98b9241f25b7d07d01c217262e48dce849731fc125490581b64b32420c841120906960d283c496d7187c3f391ee96d32fe430c8baf181e15d41f18771239649224c7c3010cde30fc2119358921b093c13e4491803603040b3824f1bc10ade15b92950d86145c35084908afb15f432b470b8e16263c085890c89cb139444b491389f2154435a45658842244a082c5db0bba04120f3c1e70ac927be00789ee96cf07640604b659962084a1f2c20b07c928de25a8d2f09610f961038a3680d30044034802516d20f945b2801100d22d9a5b4c62525d649025b3c23707e92d9600882a300d3187430f8069015a480c39b4b638c464524640478b83a61e2a5b0c4ff0bf24d0463480bf053e466c9164015821e127400a868b8d7a1c1c5b0463f8d1618fa1f3c57707cd036e10180da96c30ad42e092fc83db0a9410381ec96bf002c651420f8ece34bc20c40278422083c0134b5796820b925a7cb4f16ae389c11b8dd296af090411a90a4969f435c6f6823920fd2d3636482ed15712d16315885b0b5903d60d0819d01ea2072587c0ab015a038457e4841839e210257ed1c90bee4ba250fc207143d0106023804105010e8e26281551966112c1d14aef918a3daa561ce011483381c25c8d8c916722cc9298be290072f741eb4787a29e2b0c2d24783875e2b0c0d7463b95fa0e641d98da6891b121c268844313f218ec3c187870e0e1aa4401848c892f125c8cd42d785ae32924adc6f9232122ce92988b292b304d4951800d015245ea272caef09ca2564117895b08fa35b24accdbd08fa35aa272c4e50476)) (q (ReplayFast.packedGroup 6 0x654875818f0d9224d436a823704820502041c083012f04d40dc8c1e81070dec26e8581217e16045a785a708f211f4567896d22e50116015804506da020c04b802508c9025e015804506da020c1ba800f08c90116015801f008a025c05c865113023364777822b01b2039c8158cdd195a04f43a28a59102a2794564867f08021d3453b413d8056007c66c865111c630543a640e7803e011404b80b91dde260411584e481b300ac92282bf035e04f447140b98056020c1ec80b902b1025e09a92a300461d6466c404580560f740228c9b0d8e04d40cb82a703720ebc0068023013a1c2c1c6835a808b0f740158651075e19bc53782150416011483285510bad011632888e314de082c7c690651b86091c09d890e805700ac20680d900561314177861123924d142e985cf0bf21ec40aa8045012e19e467480d725be0d7c05289e1204a039c5a58a6105b2080204bc02b01b247242e785f90cee4d140aa8107098a0bbc3d885711dfa05640cf88290a4e025c13b863701f3301490e40d98056131417780d9230e11bc28d87b12391036601582152392173443f402b829600ac33c8f81007200ec48a86fb01f24d14238402b82960ec4023873123923bf49a285cd0bf23c342c88471062a40ac10a82bf06e204d412e83930aaa444445c80d9111246a43b980ad017a467c1c281670f1e2b04275802a81b3011c15f837101b2245218ac3b1268a052c8e485cd0b2211c431585f91e1a3bf4398801f007614d418a8c1f026a155488888e3091e281a18ad1c90bf227b418a459193de1bec23686eb0a3649321d8c14b23922be42e885cf236a1bea0a5c731003e3bf43c1814b22222be42c887030762193410591110cfa111c49d43b1a0ea419c6e283b111c6157c3ac467d8cfa082c49d91671289052e3c18af902961c0e39e80ab015a03842af8afc82971e24363814b0abe1c0a3c4c9ef0b22007c36381dd233e49042af812909c9045626881148f071e0c8e493450bf222bc115822903ba27bc3c8832c8173157c05c478382b23bf467480d70abe0d023a5c40f039e12ca398d18b23911c0e07389ef04511a463ae8cba817308ac05f80b88b131544358440da30e45b2153c1350372003415343a9842a3014797428f90523f8200fc55f0d22007c14783a9040623a42068a7b153215e42c446e78f120852348c28f075208543c4801f051e0ea437d8933135a042c786811c8b1315443fd43a987521624587873c8b13007c1d489ef08cb08a40ac43a9803e162414783a915362a644b385510416042c79943a9918224cc48c89310aa2253423288d6851f47242e786770d22307c09a8f0d075247242e7801f007616242c0837b051e046c08e86af0aaa1c7c460808712311a461d491c90b9a007c01d82ed098e208a2c4c01f0d2208a42c4822a8d23007c348876d0e9602ac0568afc8d2319e40ac467d841624722c4c00f180d0d6e0298215180a3cbc79680ed1e4e3ca41ad88b88a4f08b464588af17d912965848214887346bc085810f12c90ea6474801f075210360858966875329ac54d801f075210e44f7822912ce1294206867d0d7a3f1444b443980c2155c6b243a994d633a47d6806d1a663e0456a89590fa602ac06f822b11a20ea411784a51e5d0ea679d8f3d07523cda206c1cf117d0ed628d8214803f157c00f8a9a856f082c2bc8357056d04f609e88968363082c0d84265867233a456a826486731b9c8fb83ae833f0564073c8af01cd065610a8c1f067232b205ad3830f85020e15f87030eb1007e29382ef003e47242e785f7010618ac85f8341016a338c0dc8c3f0b0e067c0ac8203076a06240ca819313fa15540738691123224c449c82f50af2154439843b58a4e18ac2da8f70833f19e43ae8280816b149c00f91c90bee0d04041918b0c5642fc26285cf033e256405a4341815602b421e92e8816b149c3ae80d722f61cf433b8011184245c405a8b0d13d215441059078816b22cc2a8820b147641dc7998f8f016a41a20cfc083098a18ac29390bf05de28e40ac8c1f195a15544744083803e47242e685f70a4e0bbc282815d0f6231e410a800713be094c59c85a3033e0f640ac840d183208b41a08e9b01a2020c2a88930868328ac2c48a26833f19e48bd873d001a067a129d1c90b9a141463c82150bee277c1298025002208a48bd815884a704a4378843b0b55007e29382530682094c008806b0a4e009400f8a6b23ee3bbc3d283b4868300440358025045210e453583410a0a0afc0ac4341802201ac26281af06da0d0431d91f50ced094e3c186110a4e29ac21c838d12f6131432882ef1f5a051c4c78d3300d63e04192800f02da094c74d89d28f07149c5358439071a25ec262862b144a31dc4ab8782944b149c5358439071a25ec4b981ae92f70bbc282889518f206bc1b69315074510e617786110c4e01a44c18a2507e622540ae8325086a25ec21c4a598c220c9444b902b195a04c43a24a258c4e225425d40e992fa22bc074822a937b40ac65647dd808e1f72487c90f139926de17691bc92fb22bc19447cb8222043c46047898cf200e4584474d9e1a0e343c48d7f1c6e11fc7114673937a466a108c06926b506c61038a24829333ec30b85b1036200243a6845504062d8c8a28365090a11542ff85710aee304c52c8d2f0422140463e8759087a) (ReplayFast.packedGroup 6 0x1c603880730f921f1426584470f7e459c3e84073902e067c03a8073013e212c26584470e2e073c3cd409f82ae027c03a8079185a0744346869323961b6c45284c082af47e4038807500f2055c3eb87c918ba1a9c33387d100e215d43df4157833e01d403c807302ae227c42981d102f6111c4474157a3f201d403c8157185a1a3434a91cb18ba188c44c857510b9055e0cf807500f2213462e86a70cce21440cf85751091028624386e080e301c404fc07500f201dc45688670aea1f8444e4071833e01c400387f700e201dc3ec8075235501c603c807300ee01c4050815703063abc372809f1ece2bd40c488dc813f064403881830dca01cc03c80771d5e028404f8ecb268e234a04fc079030601cc038809f1dc602840ab81811dbd027e038807300f2060c05086e505423b2c0df8e6502ae3b7c04f847f08f63b4c76e81a10dca01cc03c8c4f05e232d48de83cb030e44444648d48834301cc03c853d1d463b8411b8ebe8323028403881830dca01e403980771d5e02fc05e865a8313008412d41838142060c05f80bd271610a418881890321060e0ab80a100e2178c03980770306311c4408191034217dc7b381c1162d0686440807300ee0a84755807700e622040df8e611d6a46a45df847f013d06460ab80a1256a0c34039807100ee3ae40ab92b51d6a02840c08eaa8307055c050828d256a060c62681898372055c95a80a100e201d40398e791cf60604737418381421f9a0c0c639013e132c44f4157814201c403a807300ee055c0e181c90dca39b4146867f09b1055e050807117be462c2f1807900e6313c37291ed194a1e7401085e109b601cc03c80771d5e02fc217842b093e064443140a183064e340c1818100e201cc03b83f10312028475a928b00e201cc03b841d02ae3ac42748e8081430b64050816c831301c40c183f1235201cc0c080530c3e178c996928b040a10a40ab81b502da062416d83490bf2218c11682012222043c909418980e601dc75c8eb50c723aaa0c1c07100e60604178807900ee3abc37282d902be3b2c227818302ae068474484c5036a062426c8ede831301e403986391dc6108c2748eda830701c403980790dca01dc75782d91d96057c30f82f109be3b7c43f91bd036a060c75f8e890632133442641818c3e01c40c481810dc9064660d82271d45062630f807105e202841f98181033a13149224181830e31e2050c1572515027e425888f05ee20ca038c071048e06242a5807500f201dc04f80a1214e09d49c68fd0814301d403b8181014221740d68836814301d403c86190142308a0c0c07500ee21640d6883081431c8436286a718c64ca4416409f80e206242a5807500f2027c41d889318c6060436590a70d4e308c439409f80e2091c0c489ed0bee01d403c8077271a0cd47e840718312091c16385f70c66152c048825d0bc6027c050807100ea01e42c18ac7271a06447e38fd30f820c2417d8fde848f06242a5807500f221fc0da8259048e217c42e8c5d0e3a1a6c6398864848f091c2ba85791141091e129824684b3152c43f8583012601d403c807726123f441398c770ffe4b1c8d2425380f201cc129886f06ae1014342837684a701d403c807318ba1c74342869b080a31cc1ab8876848f01d44498873099a0a120dad1f900ea01e444f886910f6308c8e587710aea22c20c4c189036908167b5844907e506d60da8c7884033a9477485311dad06e63f386ad23d906d603c807300ee187c2a581b9188e06d462741b98a962c0430f9211037202dc12d931d000506e62a5807900ee339465f842719d506d63568b6a833f067c3d9819f113a01d403c8181036a21e40dc81cf0faa05d445a8c5d0e421b14631854d108d06e60cf889d00f214fc44541b5821e127462a419f902e1e4c0cf818100f206d48a38810836b01d439086950d8a276c631801f036a12ac40541b5803e12bc3fb828b0f71067e03c807518461c6c38482050f25065e0da83e8832b0c142c187da831f27cc58e8ba282ab4b4c46f414b933a074458d414192d62b9209ed2f9050104de2c18b4c81cf18ac10c827e81b324ac78840d78a26126205cc61d098e0bca04bc65f16d1011627f83868057164c245401f8abe011477e801f00da1f4c85c401f81b202e477e80450cf21b9c4a6801f0056025c24983410e7a45ec1d4800f01ae1544358800704b23a6c4ec40d781ce18b43158571008a036477e8341003e00ac04b84930cf21b9c4a6873d0752035c4d1890b0342001c0e5825307aa10cc65440e7808a036405c8efd068245ec00782290022007c04b849318420f24073855109b222cc93740e7808a45ec0078229003e025c24980d90dce3bf426c84e31619036602285811dfa31dc5c283410eb902e602286e7003e025c24980450cf225346029076812f011433c802b012e3bf41a0873d01ae1d7405c894d081e23b4477855120ee41a409b8f328173035c3484097808a1f4c13288e2810744c485082391c45011601580450b02472463b85cf0f2e0dec04193b10c76084a041c0452392173c1bd834d0b021e5c63b82030ba63bf4015801f06c21ae4610843b0106025c05c92f1065e237c96686c30d7a1a848d986e1125902e619e8044812f184400f802b008a3bf42c08c772392173c1bd83610d72308404180970b9a42fc2aa83fd0236)))) (q (q (q (ReplayFast.packedGroup 6 0x14742e788cf04b601740d685810a4a33b428e8c1f16b600fc2f285db0b9e0a340f481f103e60174014804b017201942e3867103860b92032c5810a3a173c02e802903d2179429285db051a33b460f8b5b007e012c05c87ad04b606a41848c7d160a09fa025c0070096033c167404b8b8e21d431a40298b021494676851d183e2d6c01f85e50bb6173c14681f103e62ffc01482b7009632840b68be7120d012e01485810a4a33b428e85cf183e2d6c01f85e50bb60a340f4825b035209fc63e402984c6160429283170a3a173c0f48ced183e2d6c01f80290bca176c14691f504b606a45738803087a2c145ac81a3037a071c4bf811d0d5e15fc02c80c703aa012c34c890d249e019213fc73512fe258212dc58116de14742e7861d0bca149428e85db176106a62c08c7f15ce302a082c4b100bb096c3038ced020a096c3038d2f0bb606a402e861d0bca2dfc0ef8c1f051a2ec41628163026a089a12dc5810b5a482407085a70b26161c082861d0bca096c33b85db0dd1096e2c085ad2412038408281e90e6a06a430e85e50ac2096c1b58519178e0dbc14b827e84b716042b08c1f00ba04142d68af7241202a4052851d0bb6140c2f68b5b2622059c31793190e7107a62cc81e88353017412b41058bf601740b185cf1a5e16044f8851f0f0e03662fd85f716d20af478682910b92190404bc15701b1017602e8365020a173c04b858104b5025e2c081050b9e147c2fd817500ba174c0f88bff04060d942fb85e906d602741098c1f050a06a42d28587012e28dc19c41a982ea05ac66c813313de06a2142c009050906a60ba84b505821d9c2128ccf1171041616683010bca160402e836b054e0b1c5738263059a0c1416c82db02ea244413f867716b606a408242db8b5a038430e846d170e08ac13f8fbe85b3030451f81250b490b3602e83650b02171c3679208858f01f41ae8d20856f169c2d6859b1a550a9e1b2934508c60cfc22f8b4316de0a5c1918874852f03fc3b382c122160024113428d808609fa13ad09b1012377202ec2750b32160413190bd051a05d414b89111abe18742f28d2100ba0fa43f886b918fa36bc69580e10a4a14743da85030dd6307c09882a702e60a82153c05911c50a8602c88b880bb0a5c2e3858102ea31f457b805d0a4a14744e585030dd50a5e2c085cf0a390a365ff85d3059909d62c08263217a09d41808536850b0524132427f8c3a4cea13ac37b0b9e1834307879504c6160436785650b59099638686ff0586346a131c0bb017e0c0c2cd8d1484b73e04674852284b3085430040d596c616bc2dd928680e301c406a425380e249aa123c0710cb1089e2b6807883fb43d43d490fc83a30d5c1058579056e16fc2e08517245e11620e4c2e70ac20b720dfc551072d065e48089f68137095c0cb86330036142c00f82150416026c2ad81bf0c420c1419687f50c5a216c85f9021209d026e319809b0c9506fe319809b089d06d631083050d91065e0cb8256835f07f437c825a835b0e4c25781ae832f18cc00d8393013619bc7b389e50d91026e55583050602006c1058197013639dc2c98c150b55026e3c285b701360d4c5ce41978e761acc2a4409b991216dc5fb404580c2156c1df85150dd9006e55581ad003605e40da85710b062aa455185f723ce026c1058044813717dc04d85c3037101162fb91e72392121402281bf032e34240e441bf815215a40df40458c2e01145958b2103a22c52100c7a11ced074639387e8836b2aac0d6801b02f206d455441b7836e1eaa0dac1130bee479c0da81c9859a06fe54b8a8b11d640bc52641b997ae2f0c49e902f15e106d62fb91e7013606d42b98b37127600545e041b58bee479c04d86172392121452d80458d0e195c0e98709125e24ec48d82971249006e00d804481372cec5e180151279011612b8aa8807727b42c08efb0b4d006e0da801b037234842c081130d720fa401d861d0a0a150c4c4403b8d72160408983e9013606fc43a8045007628cc4da8ba126a601e44bc80870232073c7464045837e06e4022861d098e43ac0e484f70a0607448e48abd02361ddc1e98439023907465b489b517b22bcc5e28cfd0bea044432a8705114507262c085e50c3a282433b41bf8bee2aa20dcc581022617947548007098e0b342e78d2e836b17945bc8ae70bee3c6c5ba85870c762ddc501853b15a60c04173800706ba100c9af41ad94da058c0d08581003618040f88203001205242b08bff0c121d8435e854880bb160408986b900360fa431784c7065a34bc2e788748037160408986b900ba338c61f866f13da28f400d89a8834316c4004860104062e6c5f8919d0aea2d8a0cfc10f0d1506462ad9268831309841339038830f34643ef82632089060e0c18235048242b20c1ca9d21b906061b9806d01be03848838fad1d9243f46998ce91eb643d4653808a82f70fac2fb84a882af193c554404980920ae206cd10d0a5e43ea06bc4210c79027e9c1849080f3247c49f894b0c3215d41f186670d4e451c49b4077858a046c0ef80d701b101d63b590a316d101ce19281de80e301c403985eb00e901ce039860500e101d603980710b6220ac40d8ae709e2218a039c0730ec21c643a180710b6201d403b88931142217c8ad85bd112101ce3b0807108aa080c38c86bd00ea01e440b92330985) (ReplayFast.packedGroup 6 0x1a7c4b084d1265d065631681810c4a18ac8de4187a69229ba0c0c18714ea058c18b8180830f16c453a418188b6024452b4115822a05ee048816282c313e427e8c08822b04542fb8156822b17dc08a8bcb0bee2ea42fb8be108862fcc2658bf322ce302208ac5f70bf62da427c811515262a7c2a886b5150904560a485f711fa17dc08a8157807600a208ac6170bee17ec5b489eb0416154493040e78c92036e06d85f70c4215a206fc21502b1036e03280e701b6037c44289e502f2327c05885f7003e178c30e877b06da21b422f886080cf019c5758c9f02b1037e00f80e701b617dc2f1861d15d6348468b83250cfe34243f880df08620afc5b983d70b36089206fc62102b2037c51f40e79ece0c9468b40db8c960c9440c40d99a32061c64e8eba813f085414a409181220cf40148091813e02440eb83050d921eba048c7af01b2027c06d815702c20c0c092809103b228f466e84a68123049418180e701820244084862b022a26120b0ca31105d055e04f82ef0bfe0c0425440db813e15bc0a480090bd2036421985b101b6180c3b086bd17224b3436e4115860604949188b6d147903660ab809f01b207641778329016a04520abc0d90602027c0ec81571a4228f20abc09f01b207640598115947e4c02084c2ef021223fa073c2ef00fa0074005807b01ce067206cc09f0bfe036204fc115013e16c445e861b0012052430187610d7a209204fc7af02ae180404f830126021b240db859902c1027e18082e7146210f40db809e82c345fc2b4902b02f649fa033c067057e453c9a18a8082af1ebc17685830cde30fc55281290c021afc94f4129860217bc3d581b716a1045632583011a42164c2cf85fb0c021ebc91882ed0b064c041d2819481e718743aa40d985de1fb2064c4af003d02e608a87a3136101960328097803e4aa2032c065005216042d685a70bca216c04b83cd0a4a357c28e8ced23ea307c3a385db0baa173c0fa896d11aa04cc2c78c0b057602e4177832712fe0a8205cc0650b0207cc2d685a7084600a404b83cd1abe07ac35c85250a3a07d460585cf26b2307c2c782bb065e176c67685e523ea175446a84f70406216c2198587065a072c2558485023a02e4064810f1199032631b8a0d195102e6255848501720aac1f381b911e2111454840b98c6e0b0c6544097878601940148eb280cb01942e7833d142901960328585067a16b42d38423108a095c4c085a080cb16142d68855067a4b0a01dc03f067a019419e803f057a058c01d89ed0aa640ec5b482290b9e14042e480b9119e025a05cc5c916d20c343cc83ff21ce1bc429690e88077136401f803b0192161405c8278819300fc2c282f1007603242928777133e09da064c4d9017300fc19e825700cb058c0ea403f807e009c26c403f867a161401f851f10aa019405c80c9195617e415e85c901b219ac11b806722de430a06cc1810cd5032601f80650172161401382e9067a14d40b180c901b227c407985b5146a0b72079c2bd095a3d842e28b6881b30ba42c287970b6a1572064c33d00ca009c1ce9359166a0e7421f930c817327b411485850f2e215417489ed248620a416e855d0676172a032c585007e1e5c42a851f05d20d84032920110521572032c065007e34bc0d14065807e215403280b90b2a17e42af88f90a8d02e62c282e910aa0d843cb833d004e253c5a089a902c2468c12789ed06d2165405c80a913860af41078a370ef902e619e831280cb00fc42a83610b0a1e5c01382e9067a01944a789a9168205842da91a280cb00fc42a83611a5e16143cb802705d227b419e80c9073a2cd409483850ec60c4c0578b4101720192064c85506c234bc2c2879705d2187c2f29383163226a45a080b9020617f42f0403f804e16142ee84ff007e16d461e4075867a058a01fc027067a0e7401f40658d3a1b7c05489c30a0e01d201fc4ff004e0ba42ee869d0b0a169a013c2e913da0cf42c285e504ba2a94991816301b217742e7850109fe1b7c28381e92612169c0d685c70612126c597878718fa34ac06e828104fa14640138c99007e1dfc12b8971057a055c630403f898e00fc0b680f300ca0b1425a80c8835b0ba40d640d9867a058c2c281f10612036432281e909b5036619e816303e20c242c2879710aa147c2f28aa505d2187c4f68e7701b2090c18587c1165e037413e83f90bc222a456242438b0a16b206cc0d90c8613742d241f190aa161428f8aa5067a192c0f886130b8e16643b980d883e30ba49c185850f2e215436781f116320d8490441f181ae16b20eac20314aa2a143518aba838f1ff46d141ada06e136a0d4c48f0485068e2f284c72645060e6928efb001e48ec09e411385821bf2082c0090779031e3bf805c81730ba430f84c72379020e04182570171020e5948105018e2c8c5928b2911ea17c40418354820b134458f40c78d5602e60b18b26810715d458840659a2e00a431d82ba8097095c15e403f890a3bf402540298052017401f85f7239209bc1e68c7c807f041401f8581022600a4573877304b606a402e806500122da420c80830a5e060c6ec406588321282025c9c1153d00fe02e803f1ec212b4025800914e9012e014825b03520174025403f95ce01741c9826f1ec212b4160803f2215012e402830e807f00242ab8b6880532b9c2c0852523ea)) (q (ReplayFast.packedGroup 6 0x5641d3839b00ca1f741dd827481db3f3c7ea82351b31019e1c985f715a20194575825700ce03bc7b3935f15ea18341828321064a348406080fb0cde16b410a862b0466056444a867922a634cc3a5922901da096c4a840fb8b46143406e84bd0429019e12b80ef15d60194033850d042a06d426d406780ca16ac32380670fe903be2fb86d11a12049408f40b784fa02dc0b64005800a189417782810cf2001431282ef04f24bb40774005800a189c30f82ef08620cb433c8108800b017c18b80050592000c1ef856300a209741fa8289248e4a2c1f884090b16091a002c6270c4a187c12e82ef062e0c94084920101f6069413983f5000a316490392890ea6134c9678247082610d213dc225103909b6010852884cf43cc87684b91fad096e13d825b07560e5476c906d04ce435a12dc25b04da0e7c768826720d109ee13d827f0732433483182671d9d09fe86c907304ce3b9213dced521a6099c8354271885a07ea137c11d048208f49008d5484db41841338ecc84d7019410a42659b2212e470a425ba1a20e7c86542438c562aba079cb3104862cb4589861701e6229c57f40f389f6185c2bc80f30bf2096c105875084b70d5c1a9808323ce041a121c06501e7058c59940c7818e1eea062c0c501e506be06281ae844b03145be420f818a1cba104c0c5103d07f6062895a83f7031424b40cb818a032a0fac0c50a1d07c6062834483db03145c341e9818a1f3a080c0c50201079606286b683ab031443541cd818a421a0e4c0c50acd033606280cc838b031462241b9818a1c520d6c0c51d5106a606281fa8347031486741a1818a1cfa0cbc0c5232105f60628630824f03142f0410d8416287a085c1070cba07f405cc41f0ce501d602485ff020e01d40bd82490076002424a8609017200240bd83471a3625bc2bb895081731edc3b08a91039a274203ac0490bfe01d402e82490b0207cc05c84ff0aa6357c3cb81630012080c6768c1f0f4e4bc40f78a51029221c42cb92090152059c28881c904c902e6024858100ea0174619407580ea01260248162814703149888764812331445594049820e128c04885b1156616c453f84371322006a022c5831106006e0518a5b0036043405c401b808a042c53e80b9003e2aac00d8107086e06a417a84af0092260c169857104f5042e0d680b8808b29f400d8107086e23ac05c801f090a0d4c02240eb824e041a00dc10b017203ac00f84ab090a2a8c1c9801b0c2a2a5c4758a8b09a212348c2810f02f2161c3838c8313aa1ca417a883e81d7296c051c0a301d602e2051c8eb014605f42bd86150ee9028e54b80b9032e012426288eb03a6028c178817d0c7e293430f91bc832f05f44758a8b0f162a5a051c10b02fa18cc4758317009228b40cb84d91446028c3c584930c7e28744f382eb0342082c10a9074834301242628a2d017212ac1058215112a041c0308dc482fb05f405c410b80ca02e605c8163155102e655485b1155202445558009120a2aa40488aab001202e419e85eb0c2a0124003883915e2279c3dd85770f9a2ba205ccaa90f5e097405c8aa901222aac0d18bf081732aa40488aab155200245f892dd0ec22e6c2ba8cda8137031499140498092019405c809b154502e64b48aab11d62a5c085849301710126554804902c506460cf8728809306440d0804883230644024c049155106460488aab067a275453e8c3511f5012654b804902fb2aac086c09b01d7019455140498c2a012408380eb021a042c03289b3132e156c57f410d8092041c032893b032224f2075c8eb003e12144b480b989a217cc30a81cf154e2ad439482f50d1e1af4992817d056a4b4c0a8826b0552293407589d48093007c1c984ab0036046c21c863309b22a2c0248a97003e121430a84d124ea319c2b884c72499012600f84ab0726006c24280b9021a10e45458049040e2752086c9ab176e24bc0cf9250817318cc30a9213017244440868a230b6606b60328bd28347002481e857514222b8401f8b9a830f12045d591a1176503160c380c50bc6179c20c4195899e27aa0c3c5e3058104360868a20830325d436141798af6294a083c181032a041c0bc865314dd05e60c081a30416238c00f8179020e29ac25781ad03720b4c0c3826d09b23e0426941b982f229dc4b08a470d122a9a0d6c1810346007c2428179020e0a2c136869f12c2299c2bc932e834706043558195832a29c20cec24505ea04da0cac18100ca29bc2a8869f0d2e1faa0c3c2ef05a6131444a83e082f306040328178820f18b431586250302061c0ca850b02f2041c1058a0b033a293c3968b8b03da2b744718007132a08240859216820f06740838b03020e06544ff820d16a615c434f8c0d159a001c4c6921d0216238a083c1950416142c10a85710d3e198432b87eb243a1a0c0f291c5020e0acc2df875103460d5c1a68195041606748e282b30552142c10a81790c5618942b881810bc609040dc8c95035a174426c826d07ee0d2483741b994020a9404141ad832a082c285821502f218ac23b84d904da41c442d8dc4834715c40d1904b263e41241fd8e9304e236bc00389e2834710cc1fb85ab038a41220cec62b0c4a06040ce8065136e29bc105869f05561fe44e6857d14cd06760c0862b0c4a01944db8179148e001c53b857114d60604471801f090a) (ReplayFast.packedGroup 6 0x7401385c701ae0b942ef846f00ed009e2e8846f022900760db80bb1862051a005c00b017e166c1838d14801700ac0058b05020e019c00e8583004e026c90485a701ba161c26b8243048a080c025844f04b60124004854f0ce9012e04d858324120374121820309ae0914174813d0b4e161c07080e3004e041c015861d0c8601d464c82d523921a9403e807f016e012c4cc807a80ff21b40f2407b80f62a0c4dc407b80f619d203ec10702de01f41b68173044a347a03ec46908ce05ca033c0e70f55007612b801c8097266c4dd89bf130e063c463401d80162c14083802b04b6012401480090a9e0964931400b803a002c0ca85f723920f4c5af401d804e0ba418f400b801600740ac821b00ca065201ec2b10a12049a019c04b0bee163c15d804b0bee00ac00f803323ce041c033858e8067012c064804b006606d41828065042a007c06d802b15d614343fa4033809617dc68b80ef018a007c662861d04c606bc06d8d210036019401584db089e2c14060860d064219bc2d682150c5600f433c915304f60f2c4fa891100fa03440198bd50e3e226c3798a0e80fb085403e8589134501f60f38701139d00f6072803d1a4602745bd83d6807b18ac047803d238620d40f8407b811a2d3a025c17b02ae002410580090af200ac12d8ba7259a0412015c5930c96012c6c382010b3e00ac18085fb1cee18742d58421140a07ec09681cc8097164c78d8c3f0b2616ac025801d0016086c00080b3014a020403d807f00fa164c30e843f05a2298c06887e30292157c4a987c7079a22dc1494093a0723a5c13090468097192c1008593042a012c049848b053a3a9a049c04b020e206412c8009042a156c82f407585ea004c2c182e902fa01d40248617007e00242b9803b06121dfc0a582790c3e1dfc00485730406024c2ef85d3055e05b41a68353020e0464065847281270ba40c1407585d2160c0be827902fa04a417a80130406024c1848115009200fc031861700ea0ba430f8013032604cc0fe8219057a010c01c82268127024c0e081508127004c17a8203009200fc0d6806300ea05f409482e3030a024c0ad4193855e249a03ac0090296262c03a4185807e0ab410c4151803600fc03181ad02fa0ba48d181510466061425f418392aa468a03ac083255a01d20b6c4fb0ae6185c3a8414b82961d040b6417d809200fc00484fb0ae60914009817d0092185c17a8c6f003609541f1814b0e8105f601f825105d204a42c180b70026160c56d8147857a3a9a05bc2730432010c05b41298b0616b40dd928f0027044c009810705da01e425b8f61028e04a40ff811b00c23582094c2ed0b06044c0098f61096e051c25d817d00f2041c19e8973048e018470c41138b0616b408980e326c1044e00987250252060c08981c883071994901843e8253004c2c183010b3a482435f80dd1299004e0098048819f033c2a14013987e004c2c185ad02130bb46718583087610f468886c901222ae40c1824f025207aa048c2ed000a05f42a1819316a23dc2009c33d001213ec67185830ede19bc61f9135086610ec2c3859701820244076854305ea006c1198275046a004c0cd8857025502462c19135187e165c671866f087603042c384330ede0cf400484fb0ae60bb494f8183048a0bfc2b581cb0e9201e4354823309e60424249809082130cf400484fb003604241f1817a821305bc19e81a504ea0424993819d18dd00ee024803b001215cc1198187003609f602486170cce1a9c683817a8013002455841618012058204fc009013d01de0048076844f00241134079801201e213ac00911b1052e004814a84d3002413441198012046212ec00911b5096e0048b6884b300241f24255801228a2123c00906a108d60048cfc846700243b5422180122d1a0ffc009125507ce0048798830b00240c241ad80120cda0d3c00926a506960049292832b0024413418780122a7a0bdc009150905b60048b1a82c70024521414980121fca095c0091769047e0048bee8213002455f41058012295206ac00913b9031e00489c6812300244d740758012269a031c009025501260048aba802f20a411488af002d011696688ba8013058c022833d008a002422a85ff009233b40634049808a002403a845500c605ec1b281630092348400d837b0d721404048858113961d741a1814910061ef410f409186ca0dec0218ab68093058c1738045001201d422a83650b020dec0f981ff0091018e0228009184e01d2004c04502c60cf4022809102f6344c22a81490406002437f80d500c60b0a048c617001202443c6903c812305ec50c810480c7001c0b180450b02131c0d64049983e140c4e5862f04a9011612c817b044201140bd80490292058c00492dd0ed21aa430080910d9204dc0e5923109ea0a6c031409185da480c14c923107b501260b18ce3009217fc0488587260210ec21e82fd0e4902462d8837d15310116300817b04b217fc2d8816301da065410185b1001202443b0875f0e66455c3cf8009008a061a07dcaef024d03b6002887e81870b042e440b186c61604490408d87320e9c6e882371bd5014699e92b5116500c607d8df71bba0a1c5a7810701623874210930f0e6a037403280c30afe1abc018805102b2085415f825d24fa38bc20883fb0e26023407681a71936360a07dcb4f020e))) (q (q (ReplayFast.packedGroup 6 0x260403c800f24820fb2066c03b008e007c25584c505de2254305811708c2062c03284a501820a8c0668158818300ec03280c081c7024c04d9116816f00ec0238325003e12ac4c1803b003e12ac26282ef112a01948de85ab042a1fbc0ac404785de0cc401d80b7098a01d42c785d108ea345c00f84ab2332011a070d11f227e01ec71940478036136402340b780761314177858f0f62345c00f84ab0a9a260466c8ce6808f00ec25580eb09ce05fc05b8046819f033c70d8e3301463892067c0cf0126026c88a40cfa23e0274895407580761314177807502ea1de495b801f0956225415180010026139c47c8665000501d601d801f08d6117c26282ef09561894070860b01c601d42c284ff195600244008007024e06a408082b080eb00ec31284c505de007c23584ab237a153403a8c19100221b406791ec81c700ec032803b003e12ac3bd886d01c2182c312845f0a9a03560ea803c811b023406a8dfe81c300ec00f84ab103247dc68b84c505de11ac44a828301c203542a6880113024aac29c40d5811a035487e40e19c1237fc000808c81bf043c0cf8b7081b7206401d40d9899a420206bcdfb20a608ec86040d5811e43da068d06d013a41a2057c065007700ec00d81a7030e002c057827c8077002c01d40cb82061132023c17f008e006a05bc26701262b0a046c0b7011a027c70140b7816e3822043c0871ea1031e870809d21c5030e7f3913f097244da05ace2b097238ca058c00b217102663668358812f3fc46dd813f1f1502260eb8b66808f011c880406f80de3d6a043cd5b013a3d4a037c0871ea247dc7a9808d013e356c7aa80e100dd021e03f807d1eaa3bbc7a940859346020415140799c7a0edc6cc405580aa406480f808d1b55015602a809b013e36c202acda7011e406a024c08f013e250a023d10509723f62009c41b013e114a004c5f9231e48b427f85cb049618949a2812680030024032800900aa01242fc8889000202fc21192230a8a17540d140018026011c02a84c50092000403c866d118a2c2c13640798012015402485f922de15042a3829f00f24902019c1e1011a00ca03cc025035207dc0f7933f134901569a280088027002402485f923ce004c025c00b09b1004e444916f0026006c02583ef0059012e0048047009217e41b885cb0341004e0048047009217e400088870026007c22f85cb10da06e2009c01b0026336443681668027336400480490bf2002c26c916f07de00b4023820f001201242fc800b09b247248b783ef005a22240ef846b090a4d144cf8047086600049518a13024e0abc0094047801201242fc836723922604023800f24821432009c1670086004c4b340439a7a023404c401392c629244b74009869a012c0428367001245bc0058013133e01540218221042a29a430a8c410256031c04381628087044c021405584160022021c2bd008608647df882904ee036406a4043857a077c02140138092012c04283cd06ce0f0421e843b22de002c00089290042172c00982bd00f204d4212834b03c623dc5ae818d03760b7c0f9808880270f348b78013042a09641f783a30d8e01e4160805520b202d400d408580960204004404b8092309c4c0855322de012c6348a5c80970124613804b133e33642a9836b22de002c0098213183e07bc0618237047202c48b981331bea1abc84282688093025c12d8085012e096c1b28048818b154454c409780ca03041e68096818302140408aac816f026c88340b582fe1b4c8c080b51482050c88484b91fb502d67b784b91f5102be26684cb023d029e1c9837e814b0e4c1c140a3872a041a04fc39f020d02761cd810681370e840834093875a041a047c3b9020d02361d3810680c3018408340858aae041a040c55b020d01fe1d5810680fb0e64083407b8766041a01fc065007d01de0eb82fe80eb002c4ef406789da02d2031c00b25d101762ec81f48097002c1244043804227bc09a82268067024c0198ead04be3af2019c18914e500ae5318812805300a442d801e80531f4c1e992a88017002c019401d82a6041a005c01d001619ba00ec029022a17dc02e8221003a046425a401d8086002c01481150ba218ac23885ab0c5a00a408a85f70ba6001c32182dd05be03dc277801d02cd00a6015802900ce0aec2c7809f04b601262a880088087002c2d6403f804a003c042877a804f08547df400b801600ac01387ad0455009e005802b045a174c013862d100d009e005802b217d002e015800b0612009c174803f008622ac2a6815f0ade0aa42e982e10c1e09142c382570092006c30c825b0012058416b82350dc62d22021c0270016010c66c82e90b060c2401f80a90056169c6928587048a018c7b3804a80c7161c015864123ce012e12d804902c2018c3344043804e131c04d40278016009c2fb858f036e0aea013c0290056002c03a8309004e012c317800700ee190416b80a9015e02ec06b81bd0992006c12d804909fa1874004825902b230c44bb821705ca233c5ab85df0552010c051823524c6102c097825c80ef171c08a805d01bd012e05d804b1862056203ac309015202ec057861314c6035c517402780160c2401385f72392029c7b3404b861202ec51781c3234d009e00583090176009c3178a2f038600748d3402799b20f4c1e78007036e0c2405480bb015e) (ReplayFast.packedGroup 6 0x19e428e80091876323c9029235096600d2004c1db233e1cda001c6270c52000400186790db245f407a40038076189c00286290b9a163c0ae801b0c3a136400082a309a6315c06c8009078a04e41c8924507e6000c941802c8013187426c84d30366013419282c900060fd414483df248e158c20b847f04a6499c05380a5066614ac9ad842909a9001600d86290c3a187c01082a3001a00140048013083601f420a89fb07de00dc3ab400d8076000408d8065001900860368c9f05f1003600080850721002601d85d50c4a189c2e6858f001214741bc8629000a225410a856307be0872004c03b06f2006c3148627003e33a4612856309a60f7c25c802d000622345808325000a2d9410e4001800219bc0008027008e00ca000c03b003e12ac0068981007600bc00f84ab004e00f400688890012085467480010546182c22f8042801b00ec01e801f005e182c01384ab007e326c09a92a3254e00840068023183e02ec05e82112482245c290820e807f00ec013801f095600bc674860b08be011c0208073233e07740338211007e010e0d18158808300ec005803d004e007c017860b008e00ec2558ce908d6117c02088f90676309400d80b3017e010c06c814501020194028404389a600fc0d1872a808300ec674800900aa08543a5804111da02048368dc7013641ca020c061028a05040248d54807b009c023803d008200ce4cf8032808319bc01ec03d0076007c0138467256e0ed4293803b003e12ac0138ce902b100fe60f81970f4d00f601d803f00ca00ec013801f095600bc67491f70c16004c0ea845f10da1dec01e403f8076009c00f84ab005e33a4305845f000202bc151803f10da0352017c027008e00bc691802f004e011c1768532805f00bc019c03b004e0bb403285830082213a017c0db0076009c017916f0002019401d801f09560854013846b008e01bc704905f081e1d2c09d8909202500be01d8027003e12ac674881923ee0232013c03b003e12ac0138d3300d6216c0368373001e02ac056802f08ea1384031402f8076007c5a280278076007c2558047005e173c2fc860b050600c4315862f0a3a25f401340318182042a017c03b003e12ac2c78031064e011c31782e700f6010c05c801d06420bb402b83170016019453182150e96012c2868829053e068c920844b00361184007816b09b2036404a81ab1e623a7483c8033005d012e03a89c88087027c04780bd09ce10ac00d9229016900c601d801f0956011c018862b0086257c2d640438076007c018845d0956011c02b80ed009602bc0218781057e1432021c03b003e00c4255845d008e015c076804b19b202bc02e804302ce40ac286405d8076007c255862b015a4822021c03b0062006c00f845d0956011c02b80ed00964c7c66c8c15254602bc21f80dd008601e45ea809d169d010e01d801f08d2011c255804301020164461404b8076007c255808f009600ec034801f0956011c02b81e901fa07ec234801b26be017410f84cd019a38f4049912480d300ec00f862b09561bdc047405d8282036407040318076011c00f84ab00f6017404784e70ce610ac00d80bd006202d41c0847480bb00ec00f84ab008e015c3bc805d00d200ec00f84ab008e19cc05789810392168c10a807702b101a601d801f0956011c02b80bf233e107c211801d00ee151405781c9018208543a580d11b8d01760238069233e0174092832c80bb00ec00f804700d202f403d84ab006211d4090808f09ce10ac05a801a806300ec00f8047233e02f405f84ab00ae112400d84610b1a025c421842f00ba01dc03f8030812f00ec05a84e727160174067814101b101a601d801f095601a404f407b8d8e03fc23a4077807608ac0d185db244501a6005806880eb025c03d807d1b7901a601d801f0956260466c873519ed015e30e801b110e01a406184d924fa00b2023c03b003e12ac17784c500ea011c305889500ae02f403b8cd9013f030c0fd808f80ba01fc07b912080ff039c03d807d1c41017602e808f00fe027c709405d81c638740518e2680af00ec00f84ab098a0bbc02388950c1601d402b86f5016e0394077805d01ee028c0498e2681ef44b404e8e3480bb00ec00f84ab00ea011c30584c505de225402b86f5016e0172077ce1d2242026c02e911681cb00ec05b80570dea007c25584c505de011c44a860b00ea0394073808f013e017470940ed8352240a073ce1704824332072c03b003e12ac03a84c505de011c44a80b700ae1bd4305807b00fa01fc710805d8a9a139c0618271041207ec421838d017e006c05a805d063603ea061c2a3082a01fc22940b78a9a00ec0058057003e12ac4c089c480af002c01d8047064a019c0ec801f0956131417788950c1601d400d84d9016e030c2e580e5002603ec2ed8547244620a402b8bed063602d2009c013054503962e580e5130603ea072c03b0bb62d5491140c3807602dc00d84d9003e12ac26282ef112a01d427380c3078e02d2061c03b003e011c3058075098a12ac0bf84751282176c2ef831b051e4d0205ac0c3019a0394073807b016a3652073d11909723f8a072c08f00fe0992066c0cd011e01fc70d40cd9c6601ec88f40c380f22f5404980c2816f006c26c80b7019a00ec262807508ea007c25582ef112a01942a680ed01820854102831b0e9e)) (q (ReplayFast.packedGroup 6 0x121400a88e9032220f200ac007090a00740108007090a007430a80070886121405788ed24e62392008c01b002a002e0058010802b003c00a8021801623ca00ac007004e007c00a84850039007e0058a94803b074c8c2838901be1c3c11d8098802b2a8454488e90052005200dc4cd0035003e000800f015e017c00e821510fe00da00ec00f015e3efc1158229017e2604012877b0065003e000801d000e007c00782291d4d007e42d80b122f5007605786790072085417887e48003001c0008027003e036c00e806d1f02216c05580a9015a136c11585c9218608bc67c401d800e000406d8031015608ac2e4801f001602bc111802d003a15b401588b9040608540108583038a071c863802f043d00760038027015a0e3c00f846b0df6007401e8041046200fa018c0db000e0004013803508d611a40184035815e002c06d8001000e009c00f856d117200ac10182bf042a0e342c18021038a006c233876d01b21364043801d02ee3b1a010c8df006a00843778f4f02e24032015cfbf003e15b400580db115e1fbc786822901ae07e40158034800302bc06d801f023610e47888001007615447ad4041818e37ea01fcd731c0e37a46ff831908fe0022000c001108100ee0008558806f122401d403580020d3a017c001101d00b60008b34805317dc01d4027895600ea011c00101050086000830c803f00040ef40198002297a009c00111c100460008a64801b00045224003807601940018a8c8013000407940078c2200ea002c0010575000e2bc8a788003000401d820300ca00dc60240018076001c00084390006007c242902d05720014473896503022a22001c009001600ec00c801f00060f2c42d86790002001c08d872300a601943378483042a3cb4794887d0115002601d801f0006216c00080070c2a10e4032866f0051001600580011529000e0008007001a10e400880031052001c004800102360084196813700261d6c0f389d08007001400880070012000c2ef88290002149c8d1832b0195001601d8005000e008c08781110016019436b80711195008e01d80050022001c00480010236007c2428c910042013c387832d11be1a0435981cb0026053c2d4823f0089001601d8011000e002400185df088220a4011802105ba019400240218002001c08d9201004216a41378d588047001c3e540058076001c00f8485000a115c3878a170069000e01d8007003e0044001860b01da07740d1400d8002001c08d800d02390066016803a800f00ec03280190046001c08780270053473407c40078076000400c802300ca101c01780070d06292a011c03b00ca0044000866f187e00a401b89bd20560934011832502620162011c583187e19bc04886c880330004473803b00ca002c011801f090a00fc36086c30d7a19ec35080410b06006c00c8357128e028449840418076007c242840f0d7623b40e8835708a100fe01d8065007e103c966800711bd00fe01d806505de007c000831f0cde30fc211803704064b3446f803f01120bfc58284ae807f30fc33785970212260201bc03b0cde00a457d81988047239401b803b00ca002c0118a86806f002c3378433003600dc0008a78806f00ec00f8485021e2034543402f80020432013c03b0b7616e4679801e8023009c0008439007e00ec01380010236010c7a9801f01b6010400880370016048c23f8f59044603c4788816907a21d74141802f0e963c9201fc03b003e009c000811b0082011c2e4803f006e110c24284570e1e1a04778814d063a04d411882ed183e3c92023c0db01d1010e01d801f01b6009c000811b008200441e58d5b1eb609047a34041807600dc01f844301b6002c00f848508ae1c1438791570e221acc0aa82e712fa172469688ef11e627e42688531226500fe01f800111cd00fe01b80270002046c005803f1eb2134454a403f8002009c08d800b01e23c440e7803e806f0a0c01d803700020104013811b1436081c1358f24808300dc01380011342248a01bc0270f9600ec013800102360194141821503623c92008c03719d2216c036806b1ea23d54056801101460e2c7a9403f804e00044b2403da0aa0d346dc803d0126034c82d403da0ae415404e8db8806f01846ad403595be07445764033871603aa017c03b1972163a016c0010191009e01d881900ca002c177801f090a163c14185e9004e00b435d802f006a00dc01989d7129100de01d8001003e12144eb892c806b00ec032800b003e12144eb8946806700ec00f8485122500be00088d7124624e454d89310c2a08341ab8992805b00ec141881900ca08540168a9b0362031482f402d807620644be85c90506019410a8001180a417c1c48407151e2a34297852d037d009e0058a8711ca00ec03280238c2a000453f89cf02f229e2010c05b0b5209bc11f8f22801318b4317800880270774634811c801300ec0018001003e07b495b924d0ef20c9c257800102360024006801311be073c5654013801a019c000811b023a004c01085a9048208f46aa40219e1a085460f81ef15b234a2009c11d10523d346ac8f491e8608fc1658f231dfe307c6638164801b000421c4009800210e4002c00112ca257402789668007000430e801b09b2000c08d800509a60e442668722800b00ec00188870b9a163c31280010236007c00285d507a2) (ReplayFast.packedGroup 2 0x5015e000409a902b01b62084753400181b60004003800f004e004400180090046001c2428019002617d48179185001a1c1400b91570e221724899853113f2002a001c00f002200540038027090a007c47386150006198a00ac011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28531 : (runProg 6 (evenMask 217) (s28531,get4 s28531 0) p28531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h46 h48 h64 h76 h84 h88 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28531 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4323 u27 27) u91 91),(R (R Z7434 u28 28) u88 88),(R u1 Z15 1)⟩,⟨Z859,Z5248,Z859,Z859⟩,⟨(R Z1945 u46 46),(R Z5837 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3079,(R Z6842 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4598 u107 107),(R Z7582 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u88 88),(R (R (R Z5459 u27 27) u91 91) u102 102),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2210,(R Z6228 u116 116),Z2210,Z2210⟩,⟨Z3439,Z6934,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4830 u76 76) u109 109),(R Z7754 u28 28),(R u65 Z430 65)⟩,⟨Z1583,Z5586,Z1583,Z1583⟩,⟨(R u121 Z2541 121),(R Z6547 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7060,Z3690,Z3690⟩⟩,⟨⟨Z680,(R Z4983 u109 109),Z680,Z680⟩,⟨Z1788,Z5696,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6761,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3881,Z7198,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4354 u27 27) u91 91) u117 117),Z7483,(R u65 Z31 65)⟩,⟨(R u20 Z924 20),(R Z5273 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2012 71),Z5980,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3181 62),Z6864,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4679 u117 117),Z7614,(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5480 u27 27) u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z6296,Z2258,Z2258⟩,⟨Z3503,(R Z6960 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4858 u76 76) u102 102),(R Z7810 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨Z1633,(R Z5609 u109 109),Z1633,Z1633⟩,⟨(R Z2610 u116 116),Z6652,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3741,Z7083,Z3741,Z3741⟩⟩,⟨⟨Z704,(R Z5012 u107 107),Z704,Z704⟩,⟨Z1825,(R (R Z5730 u102 102) u109 109),Z1825,Z1825⟩,⟨(R Z2877 u117 117),(R Z6782 u88 88),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R (R Z4008 u76 76) u102 102),(R Z7244 u88 88),(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4405 u117 117),Z7509,(R u65 Z68 65)⟩,⟨(R u20 Z989 20),(R Z5309 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2083,Z6047,Z2083,Z2083⟩,⟨Z3254,Z6884,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4742 u76 76) u107 107),(R (R Z7688 u28 28) u88 88),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5510 u102 102),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2319 u46 46),Z6380,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3568,(R Z6988 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z553,(R (R Z4882 u76 76) u109 109),(R Z7849 u116 116),Z553⟩,⟨(R u65 Z1695 65),Z5641,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z6717,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,(R Z7105 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z745 71),Z5050,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1845,(R Z5762 u109 109),Z1845,Z1845⟩,⟨(R u57 Z2947 57),Z6801,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4080 u102 102),Z7298,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4534 u102 102),Z7539,(R u20 Z161 20)⟩,⟨Z1079,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1079,Z1079⟩,⟨Z2166,(R Z6128 u88 88),Z2166,Z2166⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4800 u27 27) u76 76) u91 91),(R Z7733 u28 28),(R u71 Z367 71)⟩,⟨Z1497,(R (R Z5534 u102 102) u109 109),Z1497,Z1497⟩,⟨(R (R Z2452 u107 107) u112 112),Z6464,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3632,(R Z7025 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z631,(R (R Z4954 u27 27) u91 91),Z631,Z631⟩,⟨Z1741,(R Z5668 u117 117),Z1741,Z1741⟩,⟨Z2729,Z6744,Z2729,Z2729⟩,⟨Z3859,Z7153,Z3859,Z3859⟩⟩,⟨⟨(R Z808 u112 112),Z5222,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1874,(R Z5805 u107 107),Z1874,Z1874⟩,⟨(R u121 Z2964 121),(R Z6818 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4211 u102 102),Z7367,(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4330 u27 27) u91 91),(R Z7440 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z877 20),Z5256,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,(R Z5858 u117 117),Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z268,(R Z4614 u107 107),(R Z7588 u28 28),Z268⟩,⟨(R u7 Z1137 7),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z6244,Z2244,Z2244⟩,⟨Z3446,Z6940,Z3446,Z3446⟩⟩,⟨⟨(R u26 Z450 26),(R Z4837 u76 76),(R Z7763 u28 28),(R u26 Z450 26)⟩,⟨Z1595,Z5592,Z1595,Z1595⟩,⟨(R Z2556 u117 117),Z6576,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,Z7068,Z3710,Z3710⟩⟩,⟨⟨Z687,Z4989,Z687,Z687⟩,⟨(R Z1813 u107 107),(R Z5703 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2836,Z6766,Z2836,Z2836⟩,⟨Z3886,(R Z7204 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4366 u27 27) u91 91),(R Z7491 u28 28),Z35⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5283 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),Z5996,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z6868,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4704,(R Z7625 u116 116),(R u71 Z320 71)⟩,⟨Z1235,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1235,Z1235⟩,⟨Z2262,Z6316,Z2262,Z2262⟩,⟨Z3521,(R Z6972 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z514 u27 27),(R Z4863 u76 76),Z7823,(R Z514 u27 27)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5616,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2618,(R Z6668 u116 116),Z2618,Z2618⟩,⟨Z3759,Z7088,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z713 7),Z5020,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,(R Z5741 u102 102),Z1829,Z1829⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z6787,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7254 u28 28),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨Z88,(R Z4427 u102 102),(R Z7516 u88 88),Z88⟩,⟨Z1044,(R (R (R Z5420 u27 27) u91 91) u102 102),Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R Z6060 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3258 u128 128),Z6889,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4749 u76 76),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u7 Z337 7)⟩,⟨Z1459,Z5519,Z1459,Z1459⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨Z3591,(R (R Z6999 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z561,(R Z4897 u76 76),Z561,Z561⟩,⟨(R u65 Z1703 65),Z5652,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z6725,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,(R Z7119 u88 88),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5208 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1851,(R Z5775 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2951 121),Z6805,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4091 u109 109),Z7302,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4551 u102 102),(R Z7544 u116 116),(R Z190 u84 84)⟩,⟨Z1092,(R (R Z5444 u27 27) u91 91),Z1092,Z1092⟩,⟨Z2175,Z6168,Z2175,Z2175⟩,⟨Z3375,Z6918,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),(R Z7740 u28 28),(R u1 Z389 1)⟩,⟨(R u126 Z1535 126),(R Z5543 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2463 48),Z6480,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3647,Z7035,Z3647,Z3647⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4958 u27 27) u91 91) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1754,(R Z5674 u107 107),Z1754,Z1754⟩,⟨Z2740,Z6749,Z2740,Z2740⟩,⟨Z3863,(R Z7168 u116 116),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z823 1),Z5230,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5810 u107 107),Z1893,Z1893⟩,⟨Z3018,(R (R Z6829 u28 28) u88 88),Z3018,Z3018⟩,⟨Z4231,Z7398,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4335 u27 27) u91 91) u107 107),(R Z7450 u28 28),(R u65 Z23 65)⟩,⟨Z909,(R (R Z5260 u102 102) u109 109),Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z5865 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6853,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z287,(R Z4620 u107 107),(R Z7593 u28 28),Z287⟩,⟨(R u7 Z1146 7),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2248 48),Z6260,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3454,Z6947,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z459 26),(R Z4843 u76 76),Z7798,(R u26 Z459 26)⟩,⟨Z1603,(R Z5598 u102 102),Z1603,Z1603⟩,⟨(R Z2581 u58 58),Z6592,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3716,(R Z7072 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z692,Z4996,Z692,Z692⟩,⟨(R Z1817 u107 107),(R (R Z5713 u102 102) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2850 u56 56),Z6771,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R (R Z3990 u27 27) u76 76) u91 91),(R Z7216 u88 88),(R (R (R Z3990 u27 27) u76 76) u91 91),(R (R (R Z3990 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4383,Z7497,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R (R Z5288 u109 109) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2024,Z6012,Z2024,Z2024⟩,⟨(R (R u126 Z3210 126) u128 128),Z6874,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4719 u117 117),Z7631,(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5497 u27 27) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6340,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3531,Z6977,Z3531,Z3531⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4870 u76 76) u107 107),(R Z7828 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R Z5621 u107 107) u117 117),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2632,Z6688,Z2632,Z2632⟩,⟨Z3775,Z7092,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R Z5028 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R (R Z5748 u102 102) u117 117),Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z6791 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4042 u76 76),(R Z7281 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4455 u117 117),(R Z7521 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z5426 u27 27) u91 91),Z1054,Z1054⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),(R Z4771 u76 76),(R (R Z7710 u88 88) u116 116),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),(R Z5523 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2407 48),Z6424,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3610,(R Z7014 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R Z4922 u27 27) u91 91),Z599,Z599⟩,⟨Z1723,(R Z5658 u102 102),Z1723,Z1723⟩,⟨(R u20 Z2670 20),Z6732,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3824,(R Z7129 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z5212 u27 27) u91 91),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1859,(R Z5785 u117 117),Z1859,Z1859⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4107 u117 117),Z7337,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z194,Z4566,Z7558,Z194⟩,⟨(R Z1102 u30 30),(R (R Z5449 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2185,Z6184,Z2185,Z2185⟩,⟨Z3385,Z6924,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),(R Z7744 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1546 126),(R (R Z5562 u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6500 u88 88),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3658,(R Z7043 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z653,(R (R Z4964 u27 27) u91 91),Z653,Z653⟩,⟨(R Z1761 u102 102),(R Z5679 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2772,(R Z6753 u88 88),Z2772,Z2772⟩,⟨Z3873,Z7179,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z843 65),Z5235,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R Z6834 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4240 u117 117),Z7403,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4340 u27 27) u91 91) u109 109),Z7469,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5267 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5964,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6859,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4635 u109 109) u117 117),Z7608,(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2253 48),Z6276,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3471,Z6953,Z3471,Z3471⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4850 u76 76) u102 102) u107 107),Z7803,(R (R Z487 u76 76) u90 90)⟩,⟨Z1614,(R (R Z5604 u102 102) u117 117),Z1614,Z1614⟩,⟨Z2596,Z6632,Z2596,Z2596⟩,⟨Z3735,Z7077,Z3735,Z3735⟩⟩,⟨⟨Z700,(R Z5006 u102 102),Z700,Z700⟩,⟨Z1821,(R (R Z5724 u102 102) u107 107),Z1821,Z1821⟩,⟨(R u120 Z2859 120),(R Z6777 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z3996 u76 76),(R Z7227 u88 88),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u109 109),Z7505,(R u65 Z64 65)⟩,⟨(R u20 Z980 20),Z5302,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2053 u56 56),Z6028,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3231,(R Z6879 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4736 u27 27) u76 76) u91 91),(R Z7639 u88 88),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5502 u27 27) u91 91),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6360 u88 88),Z2310,Z2310⟩,⟨Z3550,Z6981,Z3550,Z3550⟩⟩,⟨⟨Z547,(R (R Z4875 u76 76) u107 107),Z7837,Z547⟩,⟨(R u1 Z1672 1),(R Z5627 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6713,Z2655,Z2655⟩,⟨Z3782,Z7100,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z736 71),Z5042,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1837,(R Z5755 u107 107),Z1837,Z1837⟩,⟨(R u57 Z2943 57),(R Z6796 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4063 u27 27) u91 91),(R Z7290 u116 116),(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4515 u102 102),(R Z7525 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),(R (R (R Z5432 u27 27) u91 91) u102 102),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6112,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4776 u76 76) u109 109),(R (R Z7725 u88 88) u116 116),(R u71 Z361 71)⟩,⟨Z1487,(R Z5528 u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z6444 u116 116),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3616,(R Z7020 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z623,Z4927,Z623,Z623⟩,⟨Z1730,(R Z5663 u107 107),Z1730,Z1730⟩,⟨(R u20 Z2681 20),(R Z6737 u88 88),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3837,(R Z7134 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z798,(R (R Z5217 u27 27) u91 91),Z798,Z798⟩,⟨(R Z1868 u116 116),(R (R Z5794 u107 107) u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2960 121),Z6814,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4195 u27 27) u91 91),(R Z7357 u28 28),(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4583,(R Z7564 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u88 88),(R (R (R Z5454 u27 27) u91 91) u102 102),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2194,Z6208,Z2194,Z2194⟩,⟨Z3425,Z6929,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4822 u76 76) u117 117),(R Z7750 u28 28),(R u65 Z422 65)⟩,⟨(R Z1574 u27 27),(R Z5577 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2509 57),(R Z6524 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7054,Z3670,Z3670⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4971 u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R Z5685 u109 109),Z1765,Z1765⟩,⟨(R u62 Z2789 62),Z6757,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3877,(R Z7191 u88 88),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z851 65),Z5242,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z5830 u109 109),Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z6838 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4316 u27 27) u91 91),(R Z7413 u28 28),(R (R Z4316 u27 27) u91 91),(R (R Z4316 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4325 u27 27) u91 91) u102 102),(R Z7436 u88 88),(R u1 Z16 1)⟩,⟨Z864,(R Z5250 u109 109),Z864,Z864⟩,⟨(R Z1948 u46 46),(R Z5853 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6843 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z247,(R Z4602 u107 107),(R Z7584 u88 88),Z247⟩,⟨Z1129,(R (R (R (R Z5460 u27 27) u91 91) u102 102) u117 117),Z1129,Z1129⟩,⟨Z2212,Z6232,Z2212,Z2212⟩,⟨Z3441,(R Z6935 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R Z4832 u76 76),(R Z7755 u28 28),(R u65 Z431 65)⟩,⟨Z1588,(R Z5587 u102 102),Z1588,Z1588⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,Z7061,Z3696,Z3696⟩⟩,⟨⟨Z682,Z4985,Z682,Z682⟩,⟨Z1790,Z5697,Z1790,Z1790⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6762 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3882,(R Z7200 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4356 u27 27) u91 91) u117 117),(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨(R Z943 u27 27),(R (R Z5277 u107 107) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2013 71),Z5984,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6865,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4688,Z7615,(R u7 Z317 7)⟩,⟨(R Z1177 u88 88),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u48 Z2259 48),Z6300,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3505,Z6965,Z3505,Z3505⟩⟩,⟨⟨Z493,(R (R Z4859 u76 76) u107 107),(R Z7813 u116 116),Z493⟩,⟨Z1635,Z5612,Z1635,Z1635⟩,⟨Z2611,Z6656,Z2611,Z2611⟩,⟨Z3753,(R Z7084 u88 88),Z3753,Z3753⟩⟩,⟨⟨Z705,Z5015,Z705,Z705⟩,⟨Z1826,(R (R Z5731 u102 102) u109 109),Z1826,Z1826⟩,⟨(R u120 Z2907 120),(R Z6783 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨(R Z4012 u76 76),(R (R Z7246 u88 88) u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4406 u117 117),(R Z7510 u116 116),(R u65 Z69 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5312,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2086 57),Z6048,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3255,Z6886,Z3255,Z3255⟩⟩,⟨⟨Z334,(R Z4745 u76 76),(R (R Z7692 u28 28) u88 88),Z334⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5512 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2320 u46 46),Z6384,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3569,(R (R Z6990 u88 88) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z555,(R Z4889 u76 76),(R Z7852 u116 116),Z555⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6718,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,(R Z7107 u88 88),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z746 71),(R Z5052 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1846,(R (R Z5764 u109 109) u117 117),Z1846,Z1846⟩,⟨(R (R u57 Z2948 57) u58 58),Z6802,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z4084,Z7299,Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z163,(R Z4535 u102 102),Z7541,Z163⟩,⟨Z1082,(R (R Z5441 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2167,Z6136,Z2167,Z2167⟩,⟨Z3353,(R Z6906 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4801 u27 27) u76 76) u91 91),(R Z7734 u28 28),(R u71 Z369 71)⟩,⟨Z1498,(R Z5537 u102 102),Z1498,Z1498⟩,⟨(R (R Z2453 u107 107) u109 109),Z6468,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3633,Z7026,Z3633,Z3633⟩⟩,⟨⟨Z637,(R (R (R Z4955 u27 27) u91 91) u102 102),Z637,Z637⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨Z2731,Z6745,Z2731,Z2731⟩,⟨Z3860,(R Z7156 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5223,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1879,(R Z5806 u107 107),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6822,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4212 u102 102),Z7372,(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4331 u27 27) u91 91),(R (R Z7442 u88 88) u116 116),(R u65 Z20 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5257,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1981 7),(R Z5859 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,Z6849,Z3107,Z3107⟩⟩,⟨⟨Z269,(R Z4615 u107 107),(R Z7590 u28 28),Z269⟩,⟨(R u7 Z1139 7),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨Z3447,Z6941,Z3447,Z3447⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4838 u76 76) u102 102),(R (R Z7764 u28 28) u116 116),(R u26 Z452 26)⟩,⟨(R Z1600 u91 91),(R Z5594 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2560,Z6580,Z2560,Z2560⟩,⟨Z3712,Z7069,Z3712,Z3712⟩⟩,⟨⟨Z689,Z4990,Z689,Z689⟩,⟨Z1814,(R Z5704 u117 117),Z1814,Z1814⟩,⟨Z2837,(R Z6768 u88 88),Z2837,Z2837⟩,⟨(R (R Z3915 u27 27) u91 91),Z7207,(R (R Z3915 u27 27) u91 91),(R (R Z3915 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4367 u27 27) u91 91),Z7494,(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5284 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z6000,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),Z6869,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4714 u117 117),Z7627,(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2282,Z6324,Z2282,Z2282⟩,⟨Z3524,Z6973,Z3524,Z3524⟩⟩,⟨⟨Z515,(R Z4866 u76 76),Z7824,Z515⟩,⟨(R Z1655 u128 128),(R (R Z5617 u107 107) u109 109),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z6672,Z2619,Z2619⟩,⟨Z3760,Z7089,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5021 u107 107) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,(R Z5742 u102 102),Z1830,Z1830⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z6788,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩,⟨(R Z4026 u76 76),(R (R Z7255 u28 28) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4435 u107 107),(R Z7517 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z5421 u27 27) u91 91),Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z6063 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3259 u128 128),(R Z6890 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4750 u76 76),(R Z7705 u88 88),(R u7 Z338 7)⟩,⟨Z1461,Z5520,Z1461,Z1461⟩,⟨(R u48 Z2402 48),Z6404,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3595,Z7003,Z3595,Z3595⟩⟩,⟨⟨Z564,(R (R Z4899 u76 76) u117 117),Z564,Z564⟩,⟨(R u65 Z1704 65),(R Z5653 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6728,Z2665,Z2665⟩,⟨Z3817,(R Z7124 u88 88),Z3817,Z3817⟩⟩,⟨⟨Z758,(R (R Z5209 u27 27) u91 91),Z758,Z758⟩,⟨Z1853,Z5777,Z1853,Z1853⟩,⟨(R u121 Z2953 121),Z6806,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4092 u109 109),Z7308,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4554 u107 107),Z7547,(R (R Z191 u76 76) u84 84)⟩,⟨Z1095,(R (R (R Z5445 u27 27) u91 91) u107 107),Z1095,Z1095⟩,⟨Z2177,Z6172,Z2177,Z2177⟩,⟨Z3380,Z6919,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4805 u27 27) u76 76) u91 91) u109 109),(R Z7741 u28 28),(R u1 Z392 1)⟩,⟨(R u126 Z1536 126),(R (R Z5551 u107 107) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u48 Z2472 48),Z6484,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3651,Z7038,Z3651,Z3651⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4960 u27 27) u91 91),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1758,(R Z5675 u107 107),Z1758,Z1758⟩,⟨Z2741,Z6750,Z2741,Z2741⟩,⟨Z3864,(R Z7170 u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z828 1),(R Z5231 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,(R (R Z5812 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u57 Z3019 57),(R Z6831 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4232,Z7399,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4336 u27 27) u91 91) u107 107),(R (R Z7451 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5262 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5871 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3124,Z6856,Z3124,Z3124⟩⟩,⟨⟨Z290,(R Z4627 u109 109),(R Z7594 u28 28),Z290⟩,⟨(R u7 Z1148 7),(R (R Z5471 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2249 48),Z6264,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3456,(R Z6948 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u26 Z460 26),(R Z4847 u76 76),Z7799,(R u26 Z460 26)⟩,⟨(R Z1604 u91 91),(R (R Z5599 u102 102) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2582 u58 58),(R Z6596 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3719,Z7074,Z3719,Z3719⟩⟩,⟨⟨Z693,Z5000,Z693,Z693⟩,⟨Z1818,(R Z5715 u102 102),Z1818,Z1818⟩,⟨(R u120 Z2856 120),Z6772,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R (R (R Z3991 u27 27) u76 76) u91 91),(R Z7217 u28 28),(R (R (R Z3991 u27 27) u76 76) u91 91),(R (R (R Z3991 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4387 u107 107),Z7498,(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R Z5290 u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨Z3211,Z6875,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),Z4730,(R (R Z7633 u28 28) u88 88),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5498 u27 27) u91 91),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6348,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3534,Z6978,Z3534,Z3534⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4871 u76 76) u107 107),(R Z7830 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,(R Z5623 u107 107),Z1659,Z1659⟩,⟨Z2634,(R Z6704 u116 116),Z2634,Z2634⟩,⟨Z3776,(R Z7093 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),(R Z5030 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R (R Z5749 u102 102) u117 117),Z1834,Z1834⟩,⟨(R u57 Z2940 57),Z6793,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4043 u76 76),(R Z7285 u116 116),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4467,(R Z7522 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1070,Z1070⟩,⟨Z2151,(R Z6096 u116 116),Z2151,Z2151⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4773 u76 76) u102 102),(R Z7713 u88 88),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z5524 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,Z6428,Z2413,Z2413⟩,⟨Z3611,Z7016,Z3611,Z3611⟩⟩,⟨⟨Z609,Z4924,Z609,Z609⟩,⟨Z1724,(R (R Z5659 u102 102) u117 117),Z1724,Z1724⟩,⟨Z2674,Z6733,Z2674,Z2674⟩,⟨Z3830,(R Z7130 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u48 Z777 48),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1862,(R (R Z5790 u107 107) u109 109),Z1862,Z1862⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4108 u117 117),(R Z7347 u88 88),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4567,(R Z7559 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R (R Z5450 u27 27) u91 91) u117 117),Z1108,Z1108⟩,⟨Z2186,Z6188,Z2186,Z2186⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4812 u27 27) u76 76) u91 91),(R Z7745 u28 28),(R u65 Z415 65)⟩,⟨(R Z1547 u90 90),(R Z5564 u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6508 u88 88),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3663,Z7048,Z3663,Z3663⟩⟩,⟨⟨Z654,Z4966,Z654,Z654⟩,⟨Z1762,(R Z5681 u109 109),Z1762,Z1762⟩,⟨(R u62 Z2777 62),(R Z6754 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,Z7185,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z845 65),(R Z5236 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5826 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),(R Z6835 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4248,Z7407,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4347 u27 27) u91 91),(R Z7472 u116 116),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z5268 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),Z5968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6860,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4642 u109 109),(R Z7610 u116 116),(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2254 48),Z6284,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3472,Z6955,Z3472,Z3472⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4851 u76 76) u102 102) u109 109),(R Z7806 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5606 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6636,Z2605,Z2605⟩,⟨Z3737,Z7078,Z3737,Z3737⟩⟩,⟨⟨Z701,(R (R Z5008 u102 102) u117 117),Z701,Z701⟩,⟨Z1822,(R (R Z5726 u102 102) u109 109),Z1822,Z1822⟩,⟨(R u120 Z2860 120),Z6779,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z3999 u76 76),(R Z7240 u88 88),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4399,Z7506,(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R Z5303 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 Z2062 120),Z6032,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3232 u64 64),Z6880,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4737 u76 76),(R (R Z7641 u88 88) u116 116),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3563,(R (R Z6982 u28 28) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z548,(R (R Z4877 u76 76) u109 109),Z7843,Z548⟩,⟨(R u65 Z1689 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6714,Z2657,Z2657⟩,⟨Z3783,Z7102,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z739 71),(R Z5043 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1838,(R (R Z5757 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u57 Z2944 57),Z6798,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4064 u27 27) u91 91),Z7293,(R (R Z4064 u27 27) u91 91),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4518 u102 102) u107 107),(R Z7526 u28 28),Z141⟩,⟨(R Z1075 u117 117),(R (R (R Z5435 u27 27) u91 91) u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6116,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3328,(R Z6899 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z362 71),(R Z4778 u76 76),(R Z7727 u88 88),(R u71 Z362 71)⟩,⟨Z1490,Z5530,Z1490,Z1490⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6448,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3618,Z7022,Z3618,Z3618⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨Z1734,(R Z5664 u109 109),Z1734,Z1734⟩,⟨(R u20 Z2682 20),(R Z6738 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3839,(R (R Z7135 u28 28) u116 116),Z3839,Z3839⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1869 u116 116),(R (R Z5795 u107 107) u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4196 u27 27) u91 91),(R Z7358 u28 28),(R (R Z4196 u27 27) u91 91),(R (R Z4196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4587,(R Z7566 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u88 88),(R (R (R (R Z5455 u27 27) u91 91) u102 102) u107 107),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2196,Z6212,Z2196,Z2196⟩,⟨Z3427,Z6931,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z4824 u76 76),(R Z7751 u28 28),(R u65 Z424 65)⟩,⟨Z1577,Z5579,Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R (R Z6528 u88 88) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,Z7055,Z3675,Z3675⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4975 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1773,(R Z5686 u109 109),Z1773,Z1773⟩,⟨(R u62 Z2790 62),Z6758,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3878,(R Z7192 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z853 65),(R Z5243 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5831 u109 109),Z1931,Z1931⟩,⟨(R u121 Z3055 121),(R Z6839 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4318 u27 27) u91 91),Z7420,(R (R Z4318 u27 27) u91 91),(R (R Z4318 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4327 u27 27) u91 91) u102 102),(R Z7437 u88 88),(R u1 Z17 1)⟩,⟨(R u26 Z869 26),Z5252,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1949 u46 46),Z5855,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6844 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z261,(R Z4603 u107 107),(R Z7585 u88 88),Z261⟩,⟨(R u7 Z1132 7),(R (R (R Z5462 u27 27) u91 91) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨Z3443,Z6938,Z3443,Z3443⟩⟩,⟨⟨Z436,(R Z4833 u76 76),(R Z7760 u28 28),Z436⟩,⟨Z1589,(R Z5589 u107 107),Z1589,Z1589⟩,⟨(R u121 Z2547 121),(R Z6554 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7062,Z3707,Z3707⟩⟩,⟨⟨Z683,Z4986,Z683,Z683⟩,⟨Z1791,(R Z5698 u117 117),Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z6763,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,Z7202,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4362 u27 27) u91 91),(R Z7486 u116 116),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5279 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R Z5988 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),Z6866,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4695 u117 117),(R Z7616 u116 116),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u48 Z2260 48),Z6304,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3512,Z6968,Z3512,Z3512⟩⟩,⟨⟨Z497,(R (R Z4860 u76 76) u109 109),(R Z7815 u116 116),Z497⟩,⟨Z1638,(R Z5613 u117 117),Z1638,Z1638⟩,⟨(R Z2612 u116 116),Z6660,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3756,(R Z7085 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z707 7),Z5016,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,(R Z5738 u102 102),Z1827,Z1827⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6785,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7248 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u117 117),(R (R Z7512 u28 28) u88 88),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5418 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3256,Z6887,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z335 7),(R Z4746 u76 76),(R (R Z7693 u28 28) u88 88),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5513 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6392,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,(R Z6997 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z557,(R (R Z4890 u76 76) u117 117),Z557,Z557⟩,⟨(R u65 Z1700 65),(R Z5648 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6719,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,Z7113,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z748 71),(R Z5053 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,(R Z5766 u109 109),Z1848,Z1848⟩,⟨(R u121 Z2949 121),Z6803,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4087 u107 107),Z7300,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4539 u102 102) u117 117),Z7542,(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R (R Z5442 u27 27) u91 91),Z1086,Z1086⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R Z386 u88 88),(R (R (R (R Z4802 u27 27) u76 76) u91 91) u102 102),(R Z7737 u28 28),(R Z386 u88 88)⟩,⟨Z1499,(R (R Z5538 u102 102) u117 117),Z1499,Z1499⟩,⟨(R u48 Z2459 48),Z6472,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3644,(R Z7029 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z646,(R (R Z4956 u27 27) u91 91),Z646,Z646⟩,⟨Z1752,Z5671,Z1752,Z1752⟩,⟨Z2735,(R Z6746 u116 116),Z2735,Z2735⟩,⟨Z3861,Z7158,Z3861,Z3861⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5224 u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1885,(R (R Z5807 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6823,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4214,(R Z7375 u116 116),Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4332 u27 27) u91 91),(R Z7444 u28 28),(R u65 Z21 65)⟩,⟨(R u26 Z882 26),(R Z5258 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1984 7),Z5862,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6850,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z270,(R Z4618 u107 107),(R Z7591 u28 28),Z270⟩,⟨(R u7 Z1141 7),(R (R Z5467 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,(R Z6252 u88 88),Z2246,Z2246⟩,⟨Z3451,Z6942,Z3451,Z3451⟩⟩,⟨⟨Z453,(R Z4839 u76 76),(R (R Z7766 u28 28) u116 116),Z453⟩,⟨(R Z1601 u91 91),Z5596,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2573,Z6584,Z2573,Z2573⟩,⟨Z3713,Z7070,Z3713,Z3713⟩⟩,⟨⟨Z690,(R Z4991 u102 102),Z690,Z690⟩,⟨(R Z1815 u107 107),(R Z5711 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2839,(R Z6769 u28 28),Z2839,Z2839⟩,⟨(R Z3976 u76 76),Z7211,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4379 u102 102),Z7495,(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R Z5286 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),Z6004,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z6871,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4715 u117 117),(R Z7628 u116 116),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R (R Z5494 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6328,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3527,Z6975,Z3527,Z3527⟩⟩,⟨⟨(R Z518 u27 27),(R Z4867 u76 76),(R Z7825 u116 116),(R Z518 u27 27)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5619 u107 107),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2620,Z6680,Z2620,Z2620⟩,⟨Z3762,Z7090,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z719 7),(R Z5024 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R (R Z5743 u102 102) u117 117),Z1831,Z1831⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z6789,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩,⟨(R (R Z4034 u76 76) u117 117),Z7262,(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4439 u109 109),(R Z7518 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1049,Z1049⟩,⟨(R (R Z2131 u107 107) u109 109),Z6068,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3260 u128 128),Z6892,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4769 u27 27) u76 76) u91 91),(R Z7707 u88 88),(R u7 Z339 7)⟩,⟨Z1464,(R Z5521 u102 102),Z1464,Z1464⟩,⟨(R u48 Z2404 48),(R Z6408 u88 88),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3596,Z7009,Z3596,Z3596⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4900 u76 76) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1712,(R (R Z5654 u102 102) u107 107),Z1712,Z1712⟩,⟨Z2668,(R Z6729 u116 116),Z2668,Z2668⟩,⟨Z3818,(R (R Z7126 u88 88) u116 116),Z3818,Z3818⟩⟩,⟨⟨Z770,(R (R Z5210 u27 27) u91 91),Z770,Z770⟩,⟨Z1855,(R Z5779 u117 117),Z1855,Z1855⟩,⟨(R u121 Z2954 121),(R Z6807 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4100,(R Z7322 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4558 u109 109),(R Z7550 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R (R (R Z5446 u27 27) u91 91) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2180,Z6176,Z2180,Z2180⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4807 u27 27) u76 76) u91 91),(R Z7742 u28 28),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),(R Z5553 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6488 u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3653,Z7040,Z3653,Z3653⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4961 u27 27) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1759 u102 102),(R (R Z5676 u107 107) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2743,Z6751,Z2743,Z2743⟩,⟨Z3866,Z7173,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z830 1),Z5233,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R (R Z5813 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z6832 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4236,(R Z7400 u88 88),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4338 u27 27) u91 91) u109 109),Z7461,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5264 u102 102) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6857,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z294,(R Z4630 u109 109),(R (R Z7595 u28 28) u116 116),Z294⟩,⟨(R u7 Z1149 7),(R (R Z5472 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,Z6268,Z2250,Z2250⟩,⟨Z3458,(R Z6949 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z473,(R Z4848 u76 76),Z7800,Z473⟩,⟨(R Z1605 u91 91),(R (R Z5600 u102 102) u109 109),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2584 u58 58),Z6600,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3722,Z7075,Z3722,Z3722⟩⟩,⟨⟨Z696,Z5001,Z696,Z696⟩,⟨Z1819,(R (R (R Z5717 u102 102) u107 107) u109 109),Z1819,Z1819⟩,⟨(R u120 Z2857 120),Z6774,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R (R Z3992 u27 27) u76 76) u91 91),Z7223,(R (R (R Z3992 u27 27) u76 76) u91 91),(R (R (R Z3992 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4390 u109 109),(R Z7499 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R Z5299 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2031,Z6020,Z2031,Z2031⟩,⟨Z3229,(R Z6876 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z327 71),Z4731,(R Z7636 u88 88),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5499 u27 27) u91 91) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6352,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3545,Z6979,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4872 u76 76) u107 107) u117 117),Z7831,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1663 1),(R Z5624 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6708,Z2635,Z2635⟩,⟨Z3778,(R Z7096 u88 88),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),(R Z5034 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1835,(R Z5752 u102 102),Z1835,Z1835⟩,⟨(R u57 Z2941 57),Z6794,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4046 u76 76),Z7287,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4478 u107 107),(R Z7523 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5429 u27 27) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6100,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R Z4774 u76 76),(R Z7714 u88 88),(R u7 Z343 7)⟩,⟨Z1484,Z5526,Z1484,Z1484⟩,⟨Z2415,Z6432,Z2415,Z2415⟩,⟨Z3613,Z7017,Z3613,Z3613⟩⟩,⟨⟨Z620,Z4925,Z620,Z620⟩,⟨Z1726,(R Z5661 u102 102),Z1726,Z1726⟩,⟨(R u20 Z2675 20),Z6734,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3833,(R Z7132 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z779,(R (R (R Z5214 u27 27) u91 91) u109 109),Z779,Z779⟩,⟨(R Z1865 u116 116),(R (R Z5791 u107 107) u109 109),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2958 121),Z6812,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4115,(R (R Z7351 u88 88) u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4570,Z7561,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5452 u27 27) u91 91),Z1112,Z1112⟩,⟨Z2187,(R Z6192 u88 88),Z2187,Z2187⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R Z4816 u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z418 65)⟩,⟨Z1553,(R Z5565 u109 109),Z1553,Z1553⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6512 u88 88),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3666,Z7049,Z3666,Z3666⟩⟩,⟨⟨Z657,(R Z4968 u102 102),Z657,Z657⟩,⟨(R Z1763 u102 102),(R Z5682 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2780 62),Z6755,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3875,(R Z7186 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z847 65),(R Z5238 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5827 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R Z6836 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4314 u27 27) u91 91),(R Z7409 u116 116),(R (R Z4314 u27 27) u91 91),(R (R Z4314 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4350 u27 27) u91 91),(R Z7477 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5269 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z5972,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4643 u109 109),Z7612,(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2255 48),(R Z6288 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3500,Z6956,Z3500,Z3500⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4853 u76 76) u102 102),Z7808,(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5607 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6644,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3738,(R Z7080 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z702,(R Z5010 u102 102),Z702,Z702⟩,⟨Z1823,(R (R Z5727 u102 102) u109 109),Z1823,Z1823⟩,⟨Z2868,Z6780,Z2868,Z2868⟩,⟨(R Z4002 u76 76),(R Z7241 u88 88),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4400,Z7507,(R u65 Z66 65)⟩,⟨(R u20 Z983 20),Z5305,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u120 Z2075 120),Z6040,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3233 u64 64),(R Z6881 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4739 u76 76),Z7673,(R u71 Z331 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5505 u27 27) u91 91) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2316 u46 46),Z6372,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3564,(R Z6985 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z550,(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7844 u116 116),Z550⟩,⟨(R u65 Z1692 65),(R Z5630 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6715,Z2658,Z2658⟩,⟨Z3784,Z7103,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z740 71),Z5046,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1839,(R Z5759 u107 107),Z1839,Z1839⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4068,Z7294,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4523 u102 102) u109 109),(R Z7528 u28 28),(R u20 Z155 20)⟩,⟨Z1076,(R (R Z5437 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2163,Z6120,Z2163,Z2163⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),(R Z4782 u76 76),(R (R Z7728 u88 88) u116 116),(R u71 Z364 71)⟩,⟨Z1495,Z5531,Z1495,Z1495⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z6452 u88 88),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3619,Z7023,Z3619,Z3619⟩⟩,⟨⟨Z626,(R (R Z4952 u27 27) u91 91),Z626,Z626⟩,⟨Z1735,Z5666,Z1735,Z1735⟩,⟨(R u20 Z2686 20),Z6741,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3854,Z7146,Z3854,Z3854⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5220 u27 27) u91 91),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1870 u116 116),(R Z5802 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2962 121),(R Z6816 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4197,(R Z7359 u28 28),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4590 u107 107) u109 109),(R (R Z7578 u28 28) u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u88 88),(R (R (R (R Z5456 u27 27) u91 91) u102 102) u109 109),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2198,Z6216,Z2198,Z2198⟩,⟨Z3433,Z6932,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z427 65),(R Z4828 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z427 65)⟩,⟨Z1581,(R Z5582 u117 117),Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R Z6532 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z7056,Z3677,Z3677⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4979,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1779,Z5693,Z1779,Z1779⟩,⟨(R u62 Z2792 62),Z6759,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3879,Z7193,Z3879,Z3879⟩⟩,⟨⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1934,(R (R Z5833 u109 109) u117 117),Z1934,Z1934⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6840 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R (R Z4321 u27 27) u91 91),(R Z7421 u116 116),(R (R Z4321 u27 27) u91 91),(R (R Z4321 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4328 u27 27) u91 91) u102 102),(R Z7439 u88 88),(R u1 Z18 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z5253,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1950 u46 46),Z5856,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6845 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4607 u107 107) u117 117),(R (R Z7586 u88 88) u116 116),Z267⟩,⟨(R u7 Z1135 7),(R (R (R Z5463 u27 27) u91 91) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2243 48),Z6240,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3445,Z6939,Z3445,Z3445⟩⟩,⟨⟨Z440,(R Z4836 u76 76),(R (R Z7761 u28 28) u116 116),Z440⟩,⟨Z1594,(R Z5590 u109 109),Z1594,Z1594⟩,⟨(R u121 Z2548 121),Z6572,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,Z7063,Z3708,Z3708⟩⟩,⟨⟨Z685,(R Z4987 u117 117),Z685,Z685⟩,⟨Z1797,Z5700,Z1797,Z1797⟩,⟨Z2825,Z6764,Z2825,Z2825⟩,⟨Z3885,Z7203,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4364 u27 27) u91 91),(R Z7490 u88 88),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5281 u107 107) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),(R Z6867 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4696 u117 117),Z7622,(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2261 48),(R Z6308 u88 88),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3519,(R Z6969 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z500,(R Z4862 u76 76),Z7822,Z500⟩,⟨Z1644,Z5615,Z1644,Z1644⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨Z3758,Z7087,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R (R Z5739 u102 102) u117 117),Z1828,Z1828⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),Z6786,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,⟨(R (R Z4018 u76 76) u109 109),(R Z7253 u28 28),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R Z7515 u88 88),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5419 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,Z6888,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4747 u76 76) u117 117),(R (R Z7694 u28 28) u88 88),(R u7 Z336 7)⟩,⟨Z1447,(R Z5517 u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),(R Z6396 u116 116),(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3589,(R Z6998 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z559,(R Z4893 u76 76),Z559,Z559⟩,⟨(R u65 Z1701 65),(R Z5649 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z6720 u88 88),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,(R (R Z7118 u28 28) u88 88),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z749 71),Z5056,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨(R u121 Z2950 121),(R Z6804 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4088 u107 107),Z7301,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4547 u102 102),Z7543,(R Z189 u76 76)⟩,⟨Z1088,(R (R (R Z5443 u27 27) u91 91) u102 102),Z1088,Z1088⟩,⟨Z2173,Z6160,Z2173,Z2173⟩,⟨Z3373,(R Z6915 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z387,(R (R (R Z4803 u27 27) u76 76) u91 91),(R (R Z7739 u28 28) u116 116),Z387⟩,⟨(R u126 Z1530 126),(R Z5540 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2461 48),Z6476,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3645,Z7031,Z3645,Z3645⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4957 u27 27) u91 91) u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1753,(R (R Z5672 u107 107) u109 109),Z1753,Z1753⟩,⟨Z2738,Z6748,Z2738,Z2738⟩,⟨Z3862,(R Z7165 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z817 1),(R Z5227 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z5809 u107 107),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6826,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4223 u109 109),(R Z7390 u116 116),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4334 u27 27) u91 91) u107 107),(R Z7449 u28 28),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5259 u102 102) u107 107),Z897,Z897⟩,⟨(R u7 Z1987 7),(R Z5864 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6852,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z284,(R Z4619 u107 107),(R Z7592 u28 28),Z284⟩,⟨(R u7 Z1143 7),(R (R Z5468 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2247 48),(R Z6256 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3452,(R Z6944 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4840 u76 76) u107 107),(R (R Z7768 u28 28) u116 116),(R u26 Z456 26)⟩,⟨(R Z1602 u91 91),Z5597,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2576,Z6588,Z2576,Z2576⟩,⟨Z3715,(R Z7071 u88 88),Z3715,Z3715⟩⟩,⟨⟨Z691,Z4992,Z691,Z691⟩,⟨(R Z1816 u107 107),(R Z5712 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2842,Z6770,Z2842,Z2842⟩,⟨(R Z3982 u76 76),(R Z7213 u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4382,Z7496,(R u1 Z40 1)⟩,⟨(R u20 Z971 20),(R Z5287 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z6872 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R Z7630 u116 116),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6332,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4868 u76 76) u107 107) u109 109),Z7827,(R Z519 u27 27)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5620 u107 107),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2623,(R Z6684 u116 116),Z2623,Z2623⟩,⟨Z3763,Z7091,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R Z5027 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,(R Z5745 u102 102),Z1832,Z1832⟩,⟨(R u57 Z2938 57),Z6790,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7270 u116 116),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4452,(R (R Z7520 u88 88) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5425 u27 27) u91 91),Z1051,Z1051⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R Z3261 u128 128),Z6893,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4770 u76 76),(R Z7708 u88 88),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),Z5522,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2405 48),Z6416,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3606,Z7011,Z3606,Z3606⟩⟩,⟨⟨(R Z572 u28 28),(R Z4903 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1717,(R Z5657 u102 102),Z1717,Z1717⟩,⟨Z2669,Z6731,Z2669,Z2669⟩,⟨Z3823,(R Z7128 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u48 Z771 48),(R (R (R Z5211 u27 27) u91 91) u102 102),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1857,(R Z5784 u117 117),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4104,(R Z7330 u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4559 u109 109),Z7554,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1101 u30 30),(R (R Z5448 u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2183,Z6180,Z2183,Z2183⟩,⟨Z3384,Z6923,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4808 u27 27) u76 76) u91 91),(R Z7743 u28 28),(R u1 Z404 1)⟩,⟨(R u126 Z1542 126),(R Z5560 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 (R Z2476 u46 46) 48),Z6492,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,⟨Z3656,(R Z7042 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z652,(R (R (R Z4962 u27 27) u91 91) u117 117),Z652,Z652⟩,⟨(R Z1760 u102 102),(R Z5678 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2744,Z6752,Z2744,Z2744⟩,⟨Z3868,(R Z7178 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5234,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5816 u107 107),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3021 57),(R Z6833 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4239 u117 117),(R Z7401 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4339 u27 27) u91 91) u109 109),(R Z7466 u116 116),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5266 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),Z5960,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6858,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4631 u109 109),(R Z7596 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5473 u27 27) u91 91) u107 107) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,Z6272,Z2252,Z2252⟩,⟨Z3470,Z6952,Z3470,Z3470⟩⟩,⟨⟨Z484,(R (R Z4849 u76 76) u102 102),(R Z7801 u116 116),Z484⟩,⟨Z1606,(R Z5602 u102 102),Z1606,Z1606⟩,⟨(R Z2585 u58 58),Z6608,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3733,Z7076,Z3733,Z3733⟩⟩,⟨⟨Z699,(R (R Z5004 u102 102) u109 109),Z699,Z699⟩,⟨Z1820,(R (R Z5723 u102 102) u107 107),Z1820,Z1820⟩,⟨(R u120 Z2858 120),Z6776,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3994 u76 76),Z7224,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u109 109),(R Z7502 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z977 20),Z5301,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u48 Z2041 48),(R Z6024 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3230,Z6878,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z328 71),(R Z4734 u76 76),(R Z7637 u88 88),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5501 u27 27) u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6356,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3547,(R Z6980 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4874 u76 76) u107 107),(R Z7835 u116 116),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1666 1),(R Z5626 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z6712 u116 116),Z2652,Z2652⟩,⟨Z3780,Z7099,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z733 71),(R Z5035 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1836,(R (R Z5753 u107 107) u109 109),Z1836,Z1836⟩,⟨(R u57 Z2942 57),(R Z6795 u88 88),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4062 u27 27) u91 91),(R Z7288 u116 116),(R (R Z4062 u27 27) u91 91),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4482 u109 109),(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5431 u27 27) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6108,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4775 u76 76) u107 107),(R (R Z7716 u88 88) u116 116),(R u7 Z344 7)⟩,⟨Z1485,Z5527,Z1485,Z1485⟩,⟨Z2427,Z6440,Z2427,Z2427⟩,⟨Z3615,Z7019,Z3615,Z3615⟩⟩,⟨⟨Z621,(R Z4926 u102 102),Z621,Z621⟩,⟨Z1729,(R Z5662 u102 102),Z1729,Z1729⟩,⟨(R u20 Z2676 20),Z6735,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3835,(R Z7133 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z787,(R (R Z5216 u27 27) u91 91),Z787,Z787⟩,⟨(R Z1867 u116 116),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2959 121),Z6813,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4119,(R Z7354 u28 28),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4575 u117 117),(R Z7562 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u88 88),(R (R Z5453 u27 27) u91 91),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2188,Z6200,Z2188,Z2188⟩,⟨Z3390,Z6927,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4818 u76 76) u109 109),(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨Z1557,(R Z5573 u117 117),Z1557,Z1557⟩,⟨Z2507,(R Z6516 u88 88),Z2507,Z2507⟩,⟨Z3668,(R Z7051 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z663,Z4969,Z663,Z663⟩,⟨(R Z1764 u102 102),(R (R Z5683 u109 109) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2781 62),Z6756,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3876,Z7188,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z849 65),(R Z5239 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R (R Z5828 u109 109) u117 117),Z1925,Z1925⟩,⟨(R u121 Z3045 121),(R (R Z6837 u88 88) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4315 u27 27) u91 91),(R Z7412 u88 88),(R (R Z4315 u27 27) u91 91),(R (R Z4315 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4352 u27 27) u91 91),(R Z7481 u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z921 20),Z5271,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2010 71),Z5976,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6863,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4647 u109 109),Z7613,(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,Z6292,Z2256,Z2256⟩,⟨Z3501,(R Z6957 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4857 u76 76) u102 102),Z7809,(R Z491 u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5608 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),(R Z6648 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3739,Z7082,Z3739,Z3739⟩⟩,⟨⟨Z703,(R Z5011 u102 102),Z703,Z703⟩,⟨Z1824,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1824,Z1824⟩,⟨Z2869,Z6781,Z2869,Z2869⟩,⟨(R (R Z4006 u76 76) u102 102),(R Z7243 u88 88),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4404,Z7508,(R u65 Z67 65)⟩,⟨(R u20 Z986 20),(R Z5308 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6044,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R Z3234 u64 64),(R Z6883 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4740 u76 76) u102 102),Z7675,(R u71 Z332 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5508 u27 27) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2318 u46 46),Z6376,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3566,(R Z6986 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z551,(R (R Z4881 u76 76) u109 109),(R Z7846 u116 116),Z551⟩,⟨(R u65 Z1694 65),(R Z5631 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6716,Z2659,Z2659⟩,⟨Z3787,Z7104,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z742 71),(R Z5047 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1844,(R Z5760 u107 107),Z1844,Z1844⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4079 u102 102),Z7295,(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4531 u102 102),(R (R Z7529 u28 28) u116 116),(R u20 Z158 20)⟩,⟨Z1077,(R (R Z5438 u27 27) u91 91),Z1077,Z1077⟩,⟨Z2164,Z6124,Z2164,Z2164⟩,⟨Z3341,Z6903,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4799 u27 27) u76 76) u91 91),(R (R Z7732 u88 88) u116 116),(R u71 Z365 71)⟩,⟨Z1496,(R (R Z5533 u102 102) u107 107),Z1496,Z1496⟩,⟨(R (R Z2451 u109 109) u112 112),Z6460,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3620,Z7024,Z3620,Z3620⟩⟩,⟨⟨Z628,(R (R Z4953 u27 27) u91 91),Z628,Z628⟩,⟨Z1740,Z5667,Z1740,Z1740⟩,⟨Z2722,Z6743,Z2722,Z2722⟩,⟨Z3858,Z7147,Z3858,Z3858⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5221 u27 27) u91 91),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1871,(R (R Z5803 u107 107) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6817,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4200,Z7364,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4592 u107 107) u109 109),(R Z7581 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R (R Z5458 u27 27) u91 91) u102 102),Z1127,Z1127⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨Z3437,Z6933,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4829 u76 76) u107 107),(R Z7753 u28 28),(R u65 Z428 65)⟩,⟨Z1582,(R Z5583 u117 117),Z1582,Z1582⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7057 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z679,(R Z4982 u107 107),Z679,Z679⟩,⟨Z1787,(R Z5694 u117 117),Z1787,Z1787⟩,⟨(R Z2795 u56 56),Z6760,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3880,Z7197,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z856 65),(R Z5247 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R (R Z5834 u109 109) u117 117),Z1937,Z1937⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩,⟨(R (R Z4322 u27 27) u91 91),Z7428,(R (R Z4322 u27 27) u91 91),(R (R Z4322 u27 27) u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28531 ok28531)
