import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954862086109429812) (lf 1071965575314260038) (lf 90117)) (node (lf 15369412773) (lf 8412697168098940895260) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 981901273039814740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 122058139484180) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 1035937874518523976) (lf 8781650096957661364312) (lf 1155211)) (node (lf 26941055082509) (lf 8633913994989921583156) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595529) (lf 972852292208459784) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130745) (lf 828755800259641370) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456905) (lf 1117021359777448042) (lf 11879456905) (lf 11879456905)) (node (lf 3557179412) (lf 9150503894947532996662) (lf 3557179412) (lf 3557179412)) (node (lf 16644776148) (lf 891787499989942280) (lf 16644776148) (lf 16644776148)) (node (lf 3195179) (lf 8191264183819008819232) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 954875276826345496) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 119852807929920) (lf 15235342531) (lf 15235342531)) (node (lf 1876194) (lf 765688909446594572) (lf 1876194) (lf 1876194)) (node (lf 125353654517784) (lf 909818391173873702) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1204359) (lf 981884783385329718) (lf 114361960628292) (lf 1204359)) (node (lf 12282355879) (lf 9150395803058917769260) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478226456714) (lf 8855491114249139077204) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913489) (lf 999917870841004052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552868493) (lf 116557561380948) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 8633977045384704884788) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 828750301493461000) (lf 5839151171) (lf 5839151171)) (node (lf 3293443) (lf 891817190159335450) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 837764092583575576) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150611981338590085174) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410617757850) (lf 101164465160204) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227975) (lf 7453250307880231714852) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 1053962166686400536) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 1117021358502264896) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7453376395475658784780) (lf 135805726941383) (lf 135805726941383)) (node (lf 837755296490422283) (lf 972881984525893674) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 2483134469) (lf 1053944574500093963) (lf 972891881472720976) (lf 2483134469)) (node (lf 96768164659336) (lf 8855355984270085161004) (lf 96768164659336) (lf 96768164659336)) (node (lf 13960323212) (lf 1117021358502264918) (lf 13960323212) (lf 13960323212)) (node (lf 811091) (lf 8781442895090918227990) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 126453166162006) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 9150539922645040398388) (lf 1450033) (lf 1450033)) (node (lf 14497259730) (lf 8781397851398063046664) (lf 14497259730) (lf 14497259730)) (node (lf 3244303) (lf 7453232291282698944544) (lf 3244303) (lf 3244303))) (node (node (lf 84023517438318590189256710) (lf 900819985864507416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 8412670162993851039802) (lf 1531963) (lf 1531963)) (node (lf 6376071249) (lf 855768600991186956) (lf 6376071249) (lf 6376071249)) (node (lf 3309929) (lf 7674755351953225105444) (lf 3309929) (lf 3309929))) (node (node (lf 10805805200) (lf 7527082315773431414812) (lf 10805805200) (lf 10805805200)) (node (lf 1646665) (lf 1035937872303800392) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 104463939616788) (lf 66528037642341) (lf 66528037642341)) (node (lf 1053928081825431563) (lf 909828291610361904) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1368199) (lf 125351036977163) (lf 118754235842628) (lf 1368199)) (node (lf 102816082665643) (lf 8486529189186280128556) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 8855491124144743727206) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 7674755344256643710998) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 1080983766665396314) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8855491096656953032756) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 101164197412872) (lf 5973401673) (lf 5973401673)) (node (lf 3162395) (lf 972878685319921696) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 116553870213144) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192430) (lf 9150666026733141884986) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789635) (lf 8191075021639542636556) (lf 15369789635) (lf 15369789635)) (node (lf 94567328481304) (lf 999900283486847014) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 15235113123) (lf 1080949679992602652) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 8486457149184428113996) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 1071944679626637332) (lf 131407411962027) (lf 131407411962027)) (node (lf 981879286095626284) (lf 114361961480272) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 548871) (lf 1026919680147488820) (lf 972891881070067792) (lf 548871)) (node (lf 125906229436549) (lf 9150611967044938924060) (lf 125906229436549) (lf 125906229436549)) (node (lf 113813212455107) (lf 1080980466318360660) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090831) (lf 118760007204884) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 981896874993221643) (lf 1155085) (lf 1155085)) (node (lf 26391299260428) (lf 98961818386484) (lf 26391299260428) (lf 26391299260428)) (node (lf 132505178546321) (lf 828744803935240200) (lf 132505178546321) (lf 132505178546321)) (node (lf 7919747166) (lf 7969759136447480545306) (lf 7919747166) (lf 7919747166))) (node (node (lf 14027202705) (lf 819740897712504856) (lf 14027202705) (lf 14027202705)) (node (lf 12349513906) (lf 8855392018564662329398) (lf 12349513906) (lf 12349513906)) (node (lf 52232909840411) (lf 936823496263729160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 936836690403262496) (lf 3178801) (lf 3178801))) (node (node (lf 17594132414484) (lf 116554004594712) (lf 17594132414484) (lf 17594132414484)) (node (lf 42336097181763) (lf 131948912230464) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876132) (lf 8781442889593360089100) (lf 1876132) (lf 1876132)) (node (lf 128652189450264) (lf 999890383721447462) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 1335435) (lf 102258876825611) (lf 130854635290692) (lf 1335435)) (node (lf 8486322024707295297670) (lf 9150404810258172526636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1035947767908483158) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796432) (lf 7453178242589612261398) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 112711552966797) (lf 1035944471588290644) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 918833285802065972) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 1071961175254482970) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 981879282806915096) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 9150666024534118629430) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087631) (lf 909804095509004300) (lf 6376087631) (lf 6376087631)) (node (lf 3162443) (lf 891813892295540772) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 1080989262411497496) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 8633995070778330677320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 909804097522712588) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 918820090991050763) (lf 909820588183814186) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 4630814725) (lf 1116994971498381370) (lf 999917877283504216) (lf 4630814725)) (node (lf 1400875) (lf 8486457131592242069548) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 9150612001129799385178) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 999900282413105174) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 131948912230411) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1053941275965440052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 7969759126551875895304) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 8191120068630932701216) (lf 3178773) (lf 3178773))) (node (node (lf 12215050374) (lf 1026920777309929496) (lf 12215050374) (lf 12215050374)) (node (lf 3959767066) (lf 1116994970223034426) (lf 3959767066) (lf 3959767066)) (node (lf 6308954192) (lf 7674539165976971395084) (lf 6308954192) (lf 6308954192)) (node (lf 3309935) (lf 7453250308979743342630) (lf 3309935) (lf 3309935))) (node (node (lf 1319056) (lf 8633886960198017777692) (lf 1319056) (lf 1319056)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 972862187813158932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1080949681804935196) (lf 972881984928546864) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161984) (lf 936857581124190278) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 8855473077860397006892) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 630578715964833800) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 855771900465643546) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1026920777310011446) (lf 12550840499) (lf 12550840499)) (node (lf 5973385289) (lf 999903580008464392) (lf 5973385289) (lf 5973385289)) (node (lf 3326235) (lf 909831589071503392) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897477251082) (lf 128649974513688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844192430) (lf 1053952271081603136) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 6272640659568023879692) (lf 15504007331) (lf 15504007331)) (node (lf 102258473893899) (lf 891817190964641830) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 29140078338053) (lf 8633995046589074866204) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745161) (lf 981896874993303628) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857656139946) (lf 909818389160312852) (lf 130857656139946) (lf 130857656139946)) (node (lf 1053936880133685292) (lf 130854635896942) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 548883) (lf 1053941278180196404) (lf 999917876880851032) (lf 548883)) (node (lf 56628540137507) (lf 6715425585324827770924) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206375243971) (lf 9150566961834990714964) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 936857579513495572) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 80999653353768227677749252) (lf 1035940073810214988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1053941275965259828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360086160) (lf 7674521149379438624776) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2040049) (lf 7674638252865355120666) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 85767678558232) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 1053942375477067830) (lf 30239992635415) (lf 30239992635415)) (node (lf 51683154018330) (lf 1071931485487693832) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326257) (lf 999887085186564128) (lf 3326257) (lf 3326257))) (node (node (lf 88521223397517) (lf 1080980466318344216) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 1053962166686400576) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 999900281742016524) (lf 61029942616103) (lf 61029942616103)) (node (lf 136348502523928) (lf 7453277332776530870314) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1597603) (lf 954865384912748602) (lf 999907981678854214) (lf 1597603)) (node (lf 12416589991) (lf 981879282807078956) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099844) (lf 1035953265466703958) (lf 43985633099844) (lf 43985633099844)) (node (lf 16175194321) (lf 7969714098252183502870) (lf 16175194321) (lf 16175194321))) (node (node (lf 7527046286980976582794) (lf 1117009264881107028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 8855355988668131672116) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 909811794104107034) (lf 3326217) (lf 3326217))) (node (node (lf 83417800140907063963435012) (lf 98961818288152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076626847213796245654) (lf 1116994970222854202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778319) (lf 76972793430028) (lf 778319) (lf 778319)) (node (lf 3342667) (lf 101166076461092) (lf 3342667) (lf 3342667))) (node (node (lf 2214830105) (lf 1117019159478976536) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 8043735289215570313288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 101165136265236) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 85771235803164) (lf 8781541985277836836906) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 90169349832837) (lf 116557292929088) (lf 1071978769856446558) (lf 90169349832837)) (node (lf 58826892337187) (lf 1035922479141011500) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 8855491117547673960538) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 909831588400414742) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 1026940568519524363) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 8634058110177997701172) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907527) (lf 7453277314084833198088) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293461) (lf 7969786161343779700768) (lf 3293461) (lf 3293461))) (node (node (lf 18143619768329) (lf 1116992771199516696) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8486529196882861523002) (lf 105015911211163) (lf 105015911211163)) (node (lf 5906235424) (lf 8781343810401557757964) (lf 5906235424) (lf 5906235424)) (node (lf 3219847) (lf 7453277330577507614758) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 8412535038512355262492) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 8634112164368642523208) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076801099) (lf 101165807435796) (lf 61030076801099) (lf 61030076801099)) (node (lf 810742499986800684) (lf 8781541988576371720240) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 9731907717) (lf 131948912050187) (lf 999907975907491910) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 819754092523339828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965263) (lf 855760904141242376) (lf 7583965263) (lf 7583965263)) (node (lf 136356019617974) (lf 7969714100451206758426) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 3288604689) (lf 1080990361923141643) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 7822320307239519846454) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 936823494653018120) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 104464342908960) (lf 3227941) (lf 3227941))) (node (node (lf 120409073885339) (lf 954873077803057176) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362469408) (lf 1080976068271767616) (lf 4362469408) (lf 4362469408)) (node (lf 1876069) (lf 747674510937079820) (lf 1876069) (lf 1876069)) (node (lf 109960223064088) (lf 1071961176059789350) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 11611185315) (lf 8486457122796149047324) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013001) (lf 8634058123372137234508) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856929895) (lf 909823886718533652) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116987274916986924) (lf 118759604551748) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204357) (lf 1116991672963498036) (lf 1071978769453793374) (lf 1204357)) (node (lf 10847144912193109417990) (lf 810742496698466348) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 9150611997831264501844) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 1071967769371164692) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 95117487743109) (lf 1080976070084001868) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 7822320306140008218676) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 5903651732698609958920) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 909828290133966874) (lf 3195139) (lf 3195139))) (node (node (lf 5570256915) (lf 1053928081825431576) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091763) (lf 8634058111277509328950) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410684874907) (lf 738667307118788620) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227973) (lf 855775199671664676) (lf 3227973) (lf 3227973))) (node (node (lf 10537353356) (lf 126450683002904) (lf 10537353356) (lf 10537353356)) (node (lf 97926681079912863791333380) (lf 1117018059967332416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 4353927054535982596134) (lf 999903580276899852) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 774704907143184412) (lf 999900283755282474) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1409359877) (lf 981886982677020730) (lf 972888582937837642) (lf 1409359877)) (node (lf 11879620745) (lf 7822338316140471222316) (lf 11879620745) (lf 11879620745)) (node (lf 13960323274) (lf 1053968763756265558) (lf 13960323274) (lf 13960323274)) (node (lf 132507124760752) (lf 7453232285785140805654) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385041) (lf 119856096297046) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 8412670159695316156468) (lf 12819226791) (lf 12819226791)) (node (lf 48384216547348) (lf 747672309497905160) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293453) (lf 8781650062872800903194) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 1080962874132037656) (lf 30238247673875) (lf 30238247673875)) (node (lf 136901614297269) (lf 9150485882748046737466) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827034) (lf 6125012663782550487052) (lf 1827034) (lf 1827034)) (node (lf 3342673) (lf 999903581887512612) (lf 3342673) (lf 3342673))) (node (node (lf 2214797329) (lf 774704902110019612) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 8855392028460266979400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 999881586956746772) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026906486276390940) (lf 909820590197129258) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 319495) (lf 9328836672) (lf 108858631045188) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8486484153190006341676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 909809593067536406) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 1053962168632688730) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 8634103146174271488052) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 909828288926007304) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 101165807730720) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233365) (lf 1080966172666970136) (lf 48930482233365) (lf 48930482233365)) (node (lf 104466155389082) (lf 8634112156672061128762) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181492323) (lf 720652910756888588) (lf 7181492323) (lf 7181492323)) (node (lf 85763786211335) (lf 891813892429758502) (lf 85763786211335) (lf 85763786211335))) (node (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 9150639012831959007304) (lf 57729796874309) (lf 57729796874309)) (node (lf 60480320978986) (lf 909815090625380372) (lf 60480320978986) (lf 60480320978986)) (node (lf 918828887084204043) (lf 7969930285327948841008) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 106507) (lf 954873081225707592) (lf 1071967769371410506) (lf 106507)) (node (lf 1417261) (lf 8633895980591412068404) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 720650709317615624) (lf 7583965257) (lf 7583965257)) (node (lf 8121139304) (lf 855775199000576026) (lf 8121139304) (lf 8121139304))) (node (node (lf 10805715085) (lf 1117019160754192486) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 7822338321638029361206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426767385) (lf 7453376393276635529224) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 7453376406470775062560) (lf 3260711) (lf 3260711))) (node (node (lf 981886983818403978) (lf 1035937872303685656) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 6644342851) (lf 1026937269984591936) (lf 6644342851) (lf 6644342851)) (node (lf 57181383442500) (lf 7305676342096147333132) (lf 57181383442500) (lf 57181383442500)) (node (lf 116557561364504) (lf 8191246172719034187814) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 12148121765) (lf 1026906483659030556) (lf 12148121765) (lf 12148121765)) (node (lf 972891882211819656) (lf 8855473095452583051340) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856897071) (lf 108863999754260) (lf 62129856897071) (lf 62129856897071)) (node (lf 98965375156276) (lf 936857586492899398) (lf 98965375156276) (lf 98965375156276)))))) (node (node (node (node (node (lf 155653) (lf 954862086377865268) (lf 936859785516154954) (lf 155653)) (node (lf 15369281669) (lf 8634058096983858167836) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 1026937269984608340) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 12751241236) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 1053952273028038728) (lf 1071978764487688286) (lf 1269899)) (node (lf 26391299309604) (lf 900818886352961588) (lf 26391299309604) (lf 26391299309604)) (node (lf 132505178579145) (lf 999873890375335944) (lf 132505178579145) (lf 132505178579145)) (node (lf 16711884985) (lf 855777398023864346) (lf 16711884985) (lf 16711884985))) (node (node (lf 14026940553) (lf 1117024658312331376) (lf 14026940553) (lf 14026940553)) (node (lf 29140413874196) (lf 954863182332723254) (lf 29140413874196) (lf 29140413874196)) (node (lf 16644776136) (lf 8781541966586139164680) (lf 16644776136) (lf 16644776136)) (node (lf 3244331) (lf 909815092638990368) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 1026932871938015256) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 125351037157440) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 828759097855049740) (lf 15369781412) (lf 15369781412)) (node (lf 126452897726488) (lf 8781559997477323096102) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1335431) (lf 1035927979182309430) (lf 118760007204932) (lf 1335431)) (node (lf 15503581351) (lf 7527091331768779194412) (lf 15503581351) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 9150639019429028773972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856913457) (lf 1071978764487606292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293049477) (lf 981901276059746388) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 8855337974269622157364) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 720650711733633032) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 909831588668850202) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 94562295316504) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 8634112154473037873206) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 104463000043532) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260743) (lf 828759099465662500) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 1080983764853276696) (lf 2080595991) (lf 2080595991)) (node (lf 47834057990211) (lf 7822338331533634011208) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805726941351) (lf 891789699013197836) (lf 135805726941351) (lf 135805726941351)) (node (lf 837755301926486044) (lf 999903582290165802) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 4630618117) (lf 1053944576715079738) (lf 999913479236993104) (lf 4630618117)) (node (lf 101166211170440) (lf 9150503889449974857772) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 1117024657037197398) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 104465953898518) (lf 811059) (lf 811059))) (node (node (lf 385031) (lf 128651921014870) (lf 385031) (lf 385031)) (node (lf 35737416622125) (lf 981883680853770292) (lf 35737416622125) (lf 35737416622125)) (node (lf 14497259730) (lf 855777396815904776) (lf 14497259730) (lf 14497259730)) (node (lf 3260687) (lf 7969741125347505913888) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 918834384642424856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 8634031091878768312378) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376071201) (lf 693631312992616460) (lf 6376071201) (lf 6376071201)) (node (lf 3342697) (lf 909817291662245924) (lf 3342697) (lf 3342697))) (node (node (lf 10805805200) (lf 7822230220953321111580) (lf 10805805200) (lf 10805805200)) (node (lf 44535120453701) (lf 1053952271081717832) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 84666958954516) (lf 62129454227529) (lf 62129454227529)) (node (lf 1053928084040663068) (lf 936849889374634032) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1630343) (lf 125353654517824) (lf 909835983359918150) (lf 1630343)) (node (lf 129204361732267) (lf 8634103141776224976940) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 7969930271034297679894) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 1117012563415990362) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 9150639001836842729524) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 1071957875511640072) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 999900283084193824) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 5771886616) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819316918) (lf 954873077803057216) (lf 12819316918) (lf 12819316918)) (node (lf 15369789603) (lf 828752500785184780) (lf 15369789603) (lf 15369789603)) (node (lf 98965106622488) (lf 101166210678822) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 8338730055520019054755) (lf 1116978477548437532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 8634031101774372962380) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 909817289648668692) (lf 131407411765419) (lf 131407411765419)) (node (lf 1026915279751708683) (lf 118760007991384) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 286731) (lf 1026919680415924276) (lf 999913478834339920) (lf 286731)) (node (lf 8412526040113556504708) (lf 8634112140179386712092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 1117009263874195540) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090799) (lf 12751536148) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143965709) (lf 981896878281670732) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 981883680853590068) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360118984) (lf 855766401699463176) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 966766) (lf 8191120065332397817882) (lf 966766) (lf 966766))) (node (node (lf 7674638256168252833928) (lf 85766202163224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148162724) (lf 9150539923744552026166) (lf 12148162724) (lf 12148162724)) (node (lf 50033349713947) (lf 972852293282758664) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 8781587015776552484896) (lf 3211569) (lf 3211569))) (node (node (lf 17594132414476) (lf 981901273039798296) (lf 17594132414476) (lf 17594132414476)) (node (lf 55531042021443) (lf 136347495612480) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 101164465553420) (lf 1892455) (lf 1892455)) (node (lf 131948911722507) (lf 8781650069469870669862) (lf 131948911722507) (lf 131948911722507)))) (node (node (node (lf 1597579) (lf 102263910039610) (lf 909835989131280454) (lf 1597579)) (node (lf 11879637157) (lf 900814488306450476) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 1053962166686400598) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789796400) (lf 828750302432985110) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 6346382602072256233604) (lf 1053958870097805396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8043699249423435006004) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 8191075019440519381000) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7453376403172240179226) (lf 3227913) (lf 3227913))) (node (node (lf 46732801155093) (lf 1026915279751708696) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 954865381221597242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 936825693675880460) (lf 778331) (lf 778331)) (node (lf 3195211) (lf 909828290805055524) (lf 3195211) (lf 3195211))) (node (node (lf 35736342749213) (lf 1117018059967332376) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 8855355999663247949896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 1071933684510949388) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 918820095219302428) (lf 972870983906525226) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 9463472261) (lf 109960491499584) (lf 118760007336024) (lf 9463472261)) (node (lf 32438747504683) (lf 8634031084182186917932) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 8634112174264247173210) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 101165136936982) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 131950724382806) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 1080962874132316212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 8781415865796572561416) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 828759099197227040) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 1035927976698888216) (lf 18143619768341) (lf 18143619768341)) (node (lf 32438948806682) (lf 8412697184591615311930) (lf 32438948806682) (lf 32438948806682)) (node (lf 6308954144) (lf 7969687071156861091852) (lf 6308954144) (lf 6308954144)) (node (lf 3342703) (lf 8781415882289246978086) (lf 3342703) (lf 3342703))) (node (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8486529204579442917448) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196222757368004680) (lf 1071941381091704852) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1116978478555529244) (lf 999903582692818992) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9740205138888510980100) (lf 128651921014848) (lf 8781587036667273412678) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 9150620983040286703660) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 5534653800828964536328) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 720660607338283034) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 1117018061242564708) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 1080963973643763766) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 1071961174046523400) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 936853186835775520) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 131948912050200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532528) (lf 1117002666804314176) (lf 532528) (lf 532528)) (node (lf 15772442819) (lf 828753600296828940) (lf 15772442819) (lf 15772442819)) (node (lf 102263909990424) (lf 909831589474156582) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013063) (lf 1026932871938097228) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857655943338) (lf 936839987327189012) (lf 130857655943338) (lf 130857655943338)) (node (lf 1080958476085461003) (lf 108863999754308) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 548899) (lf 1080962875676033076) (lf 118759604682840) (lf 548899)) (node (lf 10846928735012479320070) (lf 810742495222071340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 8486529211176512684116) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080995317913796814) (lf 999907975236206612) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81000833945388945089052676) (lf 1053954470104891403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634470564) (lf 1080962874132135988) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080978823225868432) (lf 7969669054559328321544) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2031856) (lf 8191147086930162090010) (lf 2031856) (lf 2031856))) (node (node (lf 5570207763) (lf 981870486713761816) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 1080963973643943990) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033282596890) (lf 675616911396077580) (lf 50033282596890) (lf 50033282596890)) (node (lf 3350935) (lf 8781650066171335786528) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1117009263874179096) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042086981) (lf 1080983764853276736) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 104463000436748) (lf 57731273252903) (lf 57731273252903)) (node (lf 136347495104523) (lf 8781442906086034505770) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 7158066364012550996100) (lf 102260353220619) (lf 108864402686022) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 1116987273641459756) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 1053967664244621398) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175194289) (lf 8191075027137100775446) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046286980775231620) (lf 1117009265149542484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 9150503893848021368884) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 6272640657369000624136) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 8191291202118238208026) (lf 3178765) (lf 3178765))) (node (node (lf 83418980732527781374738436) (lf 1026919677798285336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 7527172404258653405242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778271) (lf 1071933684510261260) (lf 778271) (lf 778271)) (node (lf 3178833) (lf 104464611049508) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732817) (lf 1080992560946429976) (lf 35736342732817) (lf 35736342732817)) (node (lf 113812943986883) (lf 8412670170690432434248) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870067985174806694) (lf 104463671148564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 981870486713761803) (lf 7674755355251759988778) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1105927) (lf 116557561364544) (lf 130854635290728) (lf 1105927)) (node (lf 58827831877675) (lf 1053936877918928940) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 972881983183716374) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 1026940571136852058) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 8855419039062914973748) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 104465953783816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326229) (lf 792721502327144480) (lf 3326229) (lf 3326229))) (node (node (lf 48930482233367) (lf 102260353220632) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816351084699) (lf 8634103149472806371386) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 6272613637970259607564) (lf 1859683) (lf 1859683)) (node (lf 85771235328007) (lf 8781442903887011250214) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 8855473093253559795784) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 104464342319124) (lf 61030076604459) (lf 61030076604459)) (node (lf 837764092583575563) (lf 7674755358550294872112) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 13490069641) (lf 131950724382784) (lf 8781650087062056714310) (lf 13490069641)) (node (lf 8633913991695816810634) (lf 7527091336166825705524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436448841) (lf 7453115184498247565320) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 8191075029336124031002) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 1080990363735162982) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 900819986804178998) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 972852292208853000) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 909815090625675296) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 109956934729752) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1117004865827602496) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 8781397853597086302220) (lf 57731139264581) (lf 57731139264581)) (node (lf 109960491499544) (lf 909818389160558630) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 12148056227) (lf 8634031075386093895708) (lf 12148056227) (lf 12148056227)) (node (lf 118761216090310) (lf 8634103159368411021388) (lf 118761216090310) (lf 118761216090310)) (node (lf 7584211051) (lf 936845484885409812) (lf 7584211051) (lf 7584211051)) (node (lf 819754097556504628) (lf 122058139484228) (lf 819754097556504628) (lf 819754097556504628))))) (node (node (node (node (lf 1335429) (lf 100059853537291) (lf 130854232637544) (lf 1335429)) (node (lf 11745419427) (lf 8043591158634331406380) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 8634112170965712289876) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317645164718) (lf 972891874627551252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112709673787525) (lf 1117004865827602439) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634421388) (lf 900818887292551220) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704933443) (lf 855768600722751496) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 936849887898239002) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 1080949679992307736) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244874) (lf 747674506507747340) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342661) (lf 7453232293481722200100) (lf 3342661) (lf 3342661))) (node (node (lf 10738704524) (lf 128649974693912) (lf 10738704524) (lf 10738704524)) (node (lf 97926681115941660810297348) (lf 1080990361923141696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 104463000731660) (lf 131407143526599) (lf 131407143526599)) (node (lf 810733703893778460) (lf 104465013702698) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 2483101701) (lf 1026922978950807610) (lf 999910180702109770) (lf 2483101701)) (node (lf 12416491657) (lf 918828887755554860) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 1080990361923141718) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 7453250300183650320406) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 125351037157387) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 8486457135990288580660) (lf 16040452263) (lf 16040452263)) (node (lf 46734747664404) (lf 7305658325498614562824) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326221) (lf 828752502127362080) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 1116991671687872536) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 8412634134196832010298) (lf 16711622839) (lf 16711622839)) (node (lf 14967062734) (lf 6272586616372495335436) (lf 14967062734) (lf 14967062734)) (node (lf 3318163) (lf 104464611344420) (lf 3318163) (lf 3318163))) (node (node (lf 4362346521) (lf 8633850931400998748188) (lf 4362346521) (lf 4362346521)) (node (lf 1035937878814244998) (lf 9150539933640156676168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642343) (lf 720660604922314772) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035913683047514123) (lf 8781559999676346351658) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 581639) (lf 119852807749643) (lf 972888576092618820) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 8855491123045232099428) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 82470351962134) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 1053962166686400523) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 8855464075059188760628) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 936849886690279432) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 891813892027105312) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 1116994970222805016) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816283967642) (lf 8855473085556978401338) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913024067) (lf 7305631306099873546252) (lf 6913024067) (lf 6913024067)) (node (lf 85770966892568) (lf 909828290939273254) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 11476983971) (lf 85767678853148) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 9150666034429723279432) (lf 44535120437257) (lf 44535120437257)) (node (lf 60480320782378) (lf 972865486348091412) (lf 60480320782378) (lf 60480320782378)) (node (lf 94563771711499) (lf 8781650074967428808752) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 221195) (lf 109960223178824) (lf 972891875701358672) (lf 221195)) (node (lf 26941055131685) (lf 8855256909476329340980) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 101164196724744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121139288) (lf 7305658335394219212826) (lf 8121139288) (lf 8121139288))) (node (node (lf 11879456909) (lf 1080992560946429963) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 8412634131997808754742) (lf 1482805) (lf 1482805)) (node (lf 136903762026697) (lf 7674737322161552801800) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309863) (lf 7969885240535582031904) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 1053952271081603096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1035944469373550656) (lf 5033746499) (lf 5033746499)) (node (lf 57181383442468) (lf 7453250294686092181516) (lf 57181383442468) (lf 57181383442468)) (node (lf 9060401176) (lf 8781541983078813581350) (lf 9060401176) (lf 9060401176))) (node (node (lf 11611185285) (lf 1053928081825906716) (lf 11611185285) (lf 11611185285)) (node (lf 118761216090248) (lf 9150621000632472748108) (lf 118761216090248) (lf 118761216090248)) (node (lf 7449960551) (lf 111063023042580) (lf 7449960551) (lf 7449960551)) (node (lf 900818890580885556) (lf 972886383511928902) (lf 900818890580885556) (lf 900818890580885556)))))) (node (node (node (node (node (lf 286725) (lf 98965375336500) (lf 972888582535184458) (lf 286725)) (node (lf 125906229502117) (lf 8634103132980131954716) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 1035944469373567060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 111063425695764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 1117002667811340360) (lf 1400971) (lf 1400971)) (node (lf 26391299309580) (lf 918833285130879028) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912724066449) (lf 5682272789415183171592) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905708208312) (lf 7453250302382673575962) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879587985) (lf 774704900767711256) (lf 11879587985) (lf 11879587985)) (node (lf 3557064724) (lf 8486457137089800208438) (lf 3557064724) (lf 3557064724)) (node (lf 136354006204616) (lf 7674755336560062316552) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 8781559994178788212768) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 1080976068271767576) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 126450683002944) (lf 15235375299) (lf 15235375299)) (node (lf 15369781412) (lf 855780695619272716) (lf 15369781412) (lf 15369781412)) (node (lf 126450682494987) (lf 8781587019075087368230) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 1597575) (lf 1080963973643681803) (lf 122058542137412) (lf 1597575)) (node (lf 15503646887) (lf 7822239236948668891180) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 9150666041026793046100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 828747003898052630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479093893) (lf 1026937272333533268) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 9150485879449511854132) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 7305631303900850290696) (lf 14698586323) (lf 14698586323)) (node (lf 3326211) (lf 936853186433122330) (lf 3326211) (lf 3326211))) (node (node (lf 945853788618670227) (lf 918828887084204056) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 76970377510924) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 855780697229885476) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 1117012562409111576) (lf 6375596059) (lf 6375596059)) (node (lf 56630151012419) (lf 8043699260418551283784) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 8781541968785162420236) (lf 131407143297191) (lf 131407143297191)) (node (lf 85766202163211) (lf 104465013997610) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 2483200005) (lf 1080966172666970123) (lf 114361960824912) (lf 2483200005)) (node (lf 101166882275464) (lf 954857684774584364) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 8634103167064992415834) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 909828289865531414) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 128649974693899) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 1026919677798563892) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745106) (lf 7305676339897124077576) (lf 1745106) (lf 1745106)) (node (lf 3293455) (lf 747685506053357600) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 954863182198259736) (lf 100065692762246) (lf 100065692762246)) (node (lf 3959832618) (lf 9150539925943575281722) (lf 3959832618) (lf 3959832618)) (node (lf 6376005665) (lf 7305604284502109274124) (lf 6376005665) (lf 6376005665)) (node (lf 3162479) (lf 828755801064947750) (lf 3162479) (lf 3162479))) (node (node (lf 1319068) (lf 8412526031313100505116) (lf 1319068) (lf 1319068)) (node (lf 48933166964805) (lf 1080973869248593992) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 891797393312530452) (lf 66527500738633) (lf 66527500738633)) (node (lf 1080949681536499740) (lf 891817191635730480) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 1122313) (lf 126452897726528) (lf 8781560015069509140550) (lf 1122313)) (node (lf 102815948431523) (lf 8855464070661142249516) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 9150666050922397696102) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 6272613645666841002010) (lf 974903) (lf 974903))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 9150666023434607001652) (lf 3959873587) (lf 3959873587)) (node (lf 5973401625) (lf 891817188951375880) (lf 5973401625) (lf 5973401625)) (node (lf 3244315) (lf 101165808025632) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 125351036977176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819316910) (lf 109956934729792) (lf 12819316910) (lf 12819316910)) (node (lf 15772475619) (lf 855774098549407756) (lf 15772475619) (lf 15772475619)) (node (lf 98965375057944) (lf 1071957877524906022) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 1351717) (lf 8633977032190565351452) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 8855392030659290234956) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 936838887815544852) (lf 129207851638955) (lf 129207851638955)) (node (lf 1035922479140667403) (lf 122058542874718) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 548875) (lf 1035926879670681652) (lf 114361558171728) (lf 548875)) (node (lf 1368103) (lf 9150620974244193681436) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8412697198885266473044) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058031) (lf 114354578554900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143932933) (lf 1026932874555457612) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 1026919677798383668) (lf 97318390292621) (lf 97318390292621)) (node (lf 941365585509941392) (lf 675614715459846152) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 966750) (lf 855780696558796826) (lf 966750) (lf 966750))) (node (node (lf 1204243) (lf 900805692213133336) (lf 1204243) (lf 1204243)) (node (lf 12349513892) (lf 981884780365398070) (lf 12349513892) (lf 12349513892)) (node (lf 51683154083914) (lf 8781623031379431981064) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244337) (lf 972865487422292000) (lf 3244337) (lf 3244337))) (node (node (lf 15944663597068) (lf 1026937269984591896) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412161093) (lf 1026940568519524416) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273482311) (lf 909828289194442764) (lf 57731273482311) (lf 57731273482311)) (node (lf 131950724382744) (lf 828759099868315690) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 1335443) (lf 918836583665713163) (lf 936857586895552582) (lf 1335443)) (node (lf 12416508069) (lf 954857684640202796) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 1080983764853276758) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129789599792) (lf 7305631311597431685142) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 7526974222789667537028) (lf 1053958870366240852) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 8412634130898297126964) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 720650714149552136) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 8781541976481743814682) (lf 3260681) (lf 3260681))) (node (node (lf 46731190509573) (lf 1080958476085461016) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 1026922976333267002) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 972854491231715340) (lf 778327) (lf 778327)) (node (lf 3244363) (lf 936849888569327652) (lf 3244363) (lf 3244363))) (node (node (lf 4362346527) (lf 1053968763756265496) (lf 4362346527) (lf 4362346527)) (node (lf 98531217821732469624815622) (lf 9150503904843137646664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 693636807732150292) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 954848891969896476) (lf 7453376411968333201450) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074084997) (lf 112155286831115) (lf 1071975471321563224) (lf 11074084997)) (node (lf 58827026571307) (lf 9150539918246993887276) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 8855473103149164445786) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1071957876451164182) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 136348502523990) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 1116991671688151092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 855780695350837256) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 7453277327278972731424) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 1053942375476805656) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 8634058113476532584506) (lf 105015911276715) (lf 105015911276715)) (node (lf 6308888608) (lf 8191048000041778364428) (lf 6308888608) (lf 6308888608)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 9150395794262824747036) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 8855464086054305038408) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860044872) (lf 747685501624123412) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1116978478823964700) (lf 909823886718697520) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9740205143286557491204) (lf 128649974513675) (lf 8191327255104513048646) (lf 9740205143286557491204)) (node (lf 129205167022243) (lf 9150638997438796218412) (lf 129205167022243) (lf 129205167022243)) (node (lf 8781650092566125297862) (lf 5682227753418909384712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 7305631313796454940698) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 1053968765970890854) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1116992771199598646) (lf 12148170899) (lf 12148170899)) (node (lf 5973385241) (lf 891787497708224520) (lf 5973385241) (lf 5973385241)) (node (lf 3178789) (lf 972881983854805024) (lf 3178789) (lf 3178789))) (node (node (lf 102814874558611) (lf 136347495432216) (lf 102814874558611) (lf 102814874558611)) (node (lf 532512) (lf 954875276826345536) (lf 532512) (lf 532512)) (node (lf 15772442787) (lf 7305658327697637818380) (lf 15772442787) (lf 15772442787)) (node (lf 4295163915) (lf 999903582021730342) (lf 4295163915) (lf 4295163915))) (node (node (lf 10773132750418740527108) (lf 954848888681562140) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614601) (lf 1117004865827684428) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207784521898) (lf 909820588183601172) (lf 129207784521898) (lf 129207784521898)) (node (lf 1080958477897957420) (lf 111063023042628) (lf 1080958477897957420) (lf 1080958477897957420))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132037643) (lf 1071975470918910040) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7527082324569524437036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 8634103163766457532500) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317913796782) (lf 936859778536783892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017446539126980612) (lf 1053954472319729740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1116991671687970868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 8191029983444245594120) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 8781442897289941483546) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 1026906483658555416) (lf 1812127763) (lf 1812127763)) (node (lf 64874877435942) (lf 1116992771199778870) (lf 64874877435942) (lf 64874877435942)) (node (lf 122610245066955) (lf 693631310173995020) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178821) (lf 1071944679627227168) (lf 3178821) (lf 3178821))) (node (node (lf 10738704538) (lf 119852807929880) (lf 10738704538) (lf 10738704538)) (node (lf 46734412128261) (lf 1053967664244621376) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808365607) (lf 909831587729326092) (lf 61029808365607) (lf 61029808365607)) (node (lf 136348770959384) (lf 891813892698193962) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 1089541) (lf 102263910219834) (lf 1071965575716913222) (lf 1089541)) (node (lf 12416508041) (lf 7527172396562072010796) (lf 12416508041) (lf 12416508041)) (node (lf 42336164282380) (lf 1080989262411497558) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507191877809) (lf 7453223278585886048278) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 139275) (lf 119855827861590) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 954862082821095476) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 828753600028393480) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 936833391868379162) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840614172431630340) (lf 1035926877187244056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 8043681238323460374586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 7453160222693544607756) (lf 6376087639) (lf 6376087639)) (node (lf 3211601) (lf 891817190830424100) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 1117021358502264856) (lf 2214830097) (lf 2214830097)) (node (lf 127007083520195) (lf 8486457146985404858440) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 909809593067159572) (lf 62129454243941) (lf 62129454243941)) (node (lf 981870490002604060) (lf 7969903260431649685546) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 73735) (lf 9060401216) (lf 936857579513495620) (lf 73735)) (node (lf 58827831894059) (lf 1080958476085805100) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 8634112179761805312100) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 999903580947988502) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 1035947767908483083) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 9150566944242804670516) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 101164197117960) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 8781442900588476366880) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 1035930175722176536) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454634) (lf 8855464078357723643962) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913040483) (lf 828750301761896460) (lf 6913040483) (lf 6913040483)) (node (lf 126452897726475) (lf 104465954029606) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 11476967587) (lf 8412553052910864777244) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 9150620998433449492552) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830516477995) (lf 87965493886996) (lf 58830516477995) (lf 58830516477995)) (node (lf 837764098019508268) (lf 909823888732012592) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 900799099506311300) (lf 136347495432203) (lf 8191327257303536304202) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 7822239241346715402292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 675614712372822024) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528440295513) (lf 7453223280784909303834) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 8855337975369133785142) (lf 12550824099) (lf 12550824099)) (node (lf 5973286937) (lf 74773770567688) (lf 5973286937) (lf 5973286937)) (node (lf 3211559) (lf 972865486348386336) (lf 3211559) (lf 3211559))) (node (node (lf 837755303000948874) (lf 981894675969933336) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 116554004594752) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 828755799320117260) (lf 57731139264549) (lf 57731139264549)) (node (lf 112159514787864) (lf 7453376409769309945894) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 15369281699) (lf 8855392004271011168284) (lf 15369281699) (lf 15369281699)) (node (lf 114362699792520) (lf 9150611993433217990732) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129856929839) (lf 12752191508) (lf 62129856929839) (lf 62129856929839)) (node (lf 837768496066019380) (lf 12348883012) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1597573) (lf 954863185889493046) (lf 108864402407492) (lf 1597573)) (node (lf 12282290339) (lf 8412526040109193527340) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 8855473099850629562452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1076488969238724782) (lf 114356189265940) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95118293082253) (lf 1117004866834595916) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8043681235024925491252) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 7305604282303086018568) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 1116978477548142616) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8486529194683838267446) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244826) (lf 765688905285664780) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162439) (lf 828755800930730020) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 131948912230424) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 1117019159478976576) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 1071961174314958860) (lf 131407143526567) (lf 131407143526567)) (node (lf 810733704162213916) (lf 891817191233077290) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630585349) (lf 1035930175722176523) (lf 111063425941578) (lf 4630585349)) (node (lf 12416589961) (lf 8412634126500250615852) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 1117019159478976598) (lf 114362968260748) (lf 114362968260748)) (node (lf 974931) (lf 855780696290361366) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 125353654517846) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 8634031088580233429044) (lf 16040583343) (lf 16040583343)) (node (lf 48384216432660) (lf 7453232278088559411208) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162383) (lf 7453223284083444187168) (lf 3162383) (lf 3162383))) (node (node (lf 47832447000599) (lf 837769590141796376) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 8855355991966666555450) (lf 16711622837) (lf 16711622837)) (node (lf 1827022) (lf 6493947545257412608012) (lf 1827022) (lf 1827022)) (node (lf 3178857) (lf 1071961175925571620) (lf 3178857) (lf 3178857))) (node (node (lf 4362346513) (lf 9150359765465805717532) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177416278150) (lf 981894675970048072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129454243913) (lf 765696601867108372) (lf 62129454243913) (lf 62129454243913)) (node (lf 1035913685531148316) (lf 936842187961401386) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1122439) (lf 119856096297024) (lf 972891874627551300) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 8855419034664868462636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 9150639028225121796196) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 7453376400973216923670) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 9150611980239078457396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 972878683709308936) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 909828290536620064) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233353) (lf 109955995140120) (lf 48930482233353) (lf 48930482233353)) (node (lf 855786745484361882) (lf 9150620990736868098106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 7453205258689818394636) (lf 15504023779) (lf 15504023779)) (node (lf 85771235328024) (lf 936849888703545382) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 12013854883) (lf 1026906483658850332) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 8043735291414593568844) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830449360938) (lf 999887084514967572) (lf 58830449360938) (lf 58830449360938)) (node (lf 94567328825388) (lf 108864403341382) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 352267) (lf 109960491614280) (lf 999913473465630800) (lf 352267)) (node (lf 26941055131661) (lf 9150404814656219037748) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 909801896485748744) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121024600) (lf 7453232287984164061210) (lf 8121024600) (lf 8121024600))) (node (node (lf 14026940557) (lf 1080992562758418538) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 8486421108292781178934) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354006204616) (lf 7969885227341442498568) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326247) (lf 891800694129475616) (lf 3326247) (lf 3326247))) (node (node (lf 981886983751221386) (lf 1080973869248479256) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 1053958868151468096) (lf 13624729795) (lf 13624729795)) (node (lf 55531914428452) (lf 7969759128750899150860) (lf 55531914428452) (lf 55531914428452)) (node (lf 9328836632) (lf 7674755353052736733222) (lf 9328836632) (lf 9328836632))) (node (node (lf 15369347237) (lf 1080949679992782876) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 114361557975060) (lf 7449960527) (lf 7449960527)) (node (lf 918833285130780679) (lf 999907981276201030) (lf 918833285130780679) (lf 918833285130780679)))))) (node (node (node (node (node (lf 548869) (lf 981883684142137396) (lf 111063023288394) (lf 548869)) (node (lf 125905692565637) (lf 8855464061865049227292) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1053958868151484500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 114361960628244) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1663115) (lf 112155958018059) (lf 1663115) (lf 1663115)) (node (lf 24741830492172) (lf 954862082686713908) (lf 24741830492172) (lf 24741830492172)) (node (lf 132505178579089) (lf 5903633718300100444168) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986864223) (lf 7674611231267590848538) (lf 7986864223) (lf 7986864223))) (node (node (lf 14027071633) (lf 810733698323546136) (lf 14027071633) (lf 14027071633)) (node (lf 101167217918116) (lf 8634031089679745056822) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794139) (lf 7969930263337716285448) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 8191291205416773091360) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 1117004865827602456) (lf 18143888187405) (lf 18143888187405)) (node (lf 1017928978064261315) (lf 128649974693952) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15369781412) (lf 7453277316283856453644) (lf 15369781412) (lf 15369781412)) (node (lf 126453166161944) (lf 8191327237512327004198) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 12751536196) (lf 1204363)) (node (lf 127005875298467) (lf 819749695953223724) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1026940568519524438) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 855768601662275606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552835717) (lf 1026937272601968724) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 7822338320538517733428) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7453205256490795139080) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 999903581216423962) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 954857684640038936) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 8855491097756464660534) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087639) (lf 891789696731086860) (lf 6376087639) (lf 6376087639)) (node (lf 3342663) (lf 7453277329477995986980) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 1053967664244621336) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 8412634141893413404744) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 7674755338759085572108) (lf 135805189808295) (lf 135805189808295)) (node (lf 85771235622940) (lf 1071961176328224810) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 4630683653) (lf 1080966174479351866) (lf 1071971073275052112) (lf 4630683653)) (node (lf 101166882259080) (lf 8412670155297269645356) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 8855464095949909688410) (lf 5436465223) (lf 5436465223)) (node (lf 64877763379250) (lf 936849887629803542) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 647199) (lf 131950455947350) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 1035926877187522612) (lf 62126769446929) (lf 62126769446929)) (node (lf 1769685) (lf 7453250292487068925960) (lf 1769685) (lf 1769685)) (node (lf 3326223) (lf 7453250305681208459296) (lf 3326223) (lf 3326223))) (node (node (lf 10134634630) (lf 100061329932312) (lf 10134634630) (lf 10134634630)) (node (lf 3959832602) (lf 1053944574500323386) (lf 3959832602) (lf 3959832602)) (node (lf 5973352481) (lf 7453178237092054122508) (lf 5973352481) (lf 5973352481)) (node (lf 3285391) (lf 7305676356389798494246) (lf 3285391) (lf 3285391))) (node (node (lf 10805805200) (lf 8486313007608072929308) (lf 10805805200) (lf 10805805200)) (node (lf 57729259987013) (lf 1117002666804428872) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 909811792090447892) (lf 66528037642313) (lf 66528037642313)) (node (lf 1080949679992307723) (lf 909831590145245232) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 9739988966106397196292) (lf 126450682822667) (lf 7969930297422576746566) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 9150611975841031946284) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 9150666053121420951658) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 828750302701420570) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 1053967666459263076) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 100061330014262) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 909831587460890632) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 1071957877122252832) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 126450682822680) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819284142) (lf 981894675969933376) (lf 12819284142) (lf 12819284142)) (node (lf 15504007363) (lf 7453223273088327909388) (lf 15504007363) (lf 15504007363)) (node (lf 100064618266648) (lf 104464745267238) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 55528894275619) (lf 9150485866255372320796) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139978) (lf 101166210138132) (lf 130857656139978) (lf 130857656139978)) (node (lf 1035922481624170540) (lf 12752191592) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 286739) (lf 1053941277911760948) (lf 1071971072872398928) (lf 286739)) (node (lf 30239724199971) (lf 9150638988642703196188) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 8634058127770183745620) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 909835981346619412) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 42334217805837) (lf 1035940071326973963) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1035926877187342388) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 7453160220494521352200) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 901214) (lf 7453277323980437848090) (lf 901214) (lf 901214))) (node (node (lf 1543675923) (lf 954848888546885656) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1035927976699150390) (lf 1499191) (lf 1499191)) (node (lf 51683154083866) (lf 999873891047030792) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309873) (lf 8781623044573571514400) (lf 3309873) (lf 3309873))) (node (node (lf 17594132365324) (lf 1053958868151468056) (lf 17594132365324) (lf 17594132365324)) (node (lf 55530505183301) (lf 1035947767908483136) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 936849886958714892) (lf 61029942616135) (lf 61029942616135)) (node (lf 136347495104519) (lf 855780697632538666) (lf 136347495104519) (lf 136347495104519)))) (node (node (node (lf 1597587) (lf 918836587893719098) (lf 972886383914582086) (lf 1597587)) (node (lf 11208532105) (lf 94563771875372) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 1117012562409111638) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129386946608) (lf 7453205264187376533526) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 7527046280383705464964) (lf 1080980467862077524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 8633995059783214399540) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 855774098280972296) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 7674755346455666966554) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 1116987273641295896) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1053944574500143162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 999876089398591500) (lf 6376054815) (lf 6376054815)) (node (lf 3293515) (lf 999900283352629284) (lf 3293515) (lf 3293515))) (node (node (lf 35736342732825) (lf 1080990361923141656) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 954873077937373256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 720658405899026452) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 954848892238331932) (lf 7969885246033140170794) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074117765) (lf 112159514787904) (lf 122058542219358) (lf 11074117765)) (node (lf 32438613270563) (lf 981879282807259180) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 9150621008329054142554) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 891817189890899990) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 136348770959446) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 8412697181293080428596) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 792708305771692040) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277077) (lf 7674638256163890004000) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 1080963973643681816) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276699) (lf 9150566947541339553850) (lf 105015911276699) (lf 105015911276699)) (node (lf 51682952740896) (lf 693631315408535564) (lf 51682952740896) (lf 51682952740896)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 7822239228152575868956) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 765699900402040852) (lf 1925227) (lf 1925227)) (node (lf 810742494416699399) (lf 7453376415266868084784) (lf 810742494416699399) (lf 810742494416699399)))) (node (node (node (lf 9740205143287027277830) (lf 128652189450304) (lf 972886378143219782) (lf 9740205143287027277830)) (node (lf 6862972516324592599178) (lf 9150666019036560490540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 7453205266386399789082) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 1080990363466727526) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 7527172402059630149686) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 909801896486141960) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 999903581619077152) (lf 3195173) (lf 3195173))) (node (node (lf 120407060603027) (lf 918844280247222296) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362469408) (lf 112155958018112) (lf 4362469408) (lf 4362469408)) (node (lf 8634112179769926238370) (lf 7453232280287582666764) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9328656408) (lf 104464745562150) (lf 9328656408) (lf 9328656408))) (node (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125705) (lf 8486484170782192386124) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 936842186350477332) (lf 1957999) (lf 1957999)) (node (lf 1116987273641295879) (lf 114361557975108) (lf 1116987273641295879) (lf 1116987273641295879))))) (node (node (node (node (lf 1138821) (lf 1080962875944468532) (lf 122058139566174) (lf 1138821)) (node (lf 10847144912192639614982) (lf 7822230229749414133804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461699) (lf 8855464092651374805076) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 111057654333460) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136398098442) (lf 1080976068271767563) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634470540) (lf 7527172400960118521908) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 675614717875765256) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 101165405077530) (lf 3187075) (lf 3187075))) (node (node (lf 5570224147) (lf 1035913683047514136) (lf 5570224147) (lf 5570224147)) (node (lf 64874877435926) (lf 8486484158687564480566) (lf 64874877435926) (lf 64874877435926)) (node (lf 122610245001371) (lf 720652908340871180) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205))) (node (node (lf 87971467575436) (lf 125351037157400) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926090784102505085681668) (lf 1080989262411497536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 936853185493598220) (lf 61029808136231) (lf 61029808136231)) (node (lf 774704900767711243) (lf 909828291207708714) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 872488965) (lf 981886979388424203) (lf 936859785918808138) (lf 872488965)) (node (lf 12416589989) (lf 9150485875051465343020) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 1117018059967332438) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 828753600967917590) (lf 16174948529) (lf 16174948529))) (node (node (lf 253969) (lf 119852807929867) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8043735278220454035508) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547396) (lf 855775197792616456) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244301) (lf 8781587012478017601562) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 1053941275965161496) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8855337977568157040698) (lf 12416639157) (lf 12416639157)) (node (lf 14967062734) (lf 5903651734897633214476) (lf 14967062734) (lf 14967062734)) (node (lf 3244369) (lf 909831589339938852) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 6641602571436743295004) (lf 4362346525) (lf 4362346525)) (node (lf 927851487757353094) (lf 8634031099575349706824) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 972859988789870612) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026906486007955484) (lf 8191264189316566958122) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 188423) (lf 5771886603) (lf 972886377069330500) (lf 188423)) (node (lf 58827831861283) (lf 1116987273641639980) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 104463671820310) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1035947770391609434) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 8486529193584326639668) (lf 16174686381) (lf 16174686381)) (node (lf 4353854988144777773126) (lf 891813890416492552) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3211543) (lf 104465953980448) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 1053944574500093976) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454618) (lf 9150611983537613340730) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 855771899526119436) (lf 7181475939) (lf 7181475939)) (node (lf 136348770959367) (lf 101166210383910) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 12013838499) (lf 8633913981795782049820) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 8855491107652069310536) (lf 48933703852101) (lf 48933703852101)) (node (lf 60480320979018) (lf 891800691847462932) (lf 60480320979018) (lf 60480320979018)) (node (lf 94567328645164) (lf 8781560002974881234992) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 1138699) (lf 136348770959424) (lf 8781650089261079969866) (lf 1138699)) (node (lf 8633913991695749628042) (lf 819754093999734836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965261) (lf 693629111150739464) (lf 7583965261) (lf 7583965261)) (node (lf 66528373178456) (lf 828753601236353050) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 9731940489) (lf 1117019159478976523) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 9150485880549023481910) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 1071931485487398920) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 87967910101024) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 1026930672914726936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 981901273039798336) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 855777397084340236) (lf 57731139018789) (lf 57731139018789)) (node (lf 116557292929048) (lf 7674737338654227218470) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 125906229436579) (lf 9150539909450900865052) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760746303624) (lf 8634112166567665778764) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211047) (lf 12348588052) (lf 7584211047) (lf 7584211047)) (node (lf 98960341893131) (lf 909835988728627270) (lf 98960341893131) (lf 98960341893131))))) (node (node (node (node (lf 1138823) (lf 100064618528822) (lf 111063425695812) (lf 1138823)) (node (lf 15503515811) (lf 8633886968994110799916) (lf 15503515811) (lf 15503515811)) (node (lf 8634004080183119200394) (lf 9150621005030519259220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 1071971067906097172) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 116554004594699) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 8412616116499787612212) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 7453178234893030866952) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 999900282681540634) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 819749693805658136) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 8855464076158700388406) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489179290) (lf 792710503452540940) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211591) (lf 855777398694952996) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 136347495612440) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1080992560946430016) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 909804095509397516) (lf 127008828350631) (lf 127008828350631)) (node (lf 819740903416971292) (lf 909831589742592042) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1409392645) (lf 1035930178205564986) (lf 1071967774740168778) (lf 1409392645)) (node (lf 101166882275492) (lf 8486421102795223040044) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758972044) (lf 1080992560946430038) (lf 13758972044) (lf 13758972044)) (node (lf 974899) (lf 7453277321781414592534) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 126450683002891) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 8855392017465150701620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497259730) (lf 747672311913824264) (lf 14497259730) (lf 14497259730)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 100059853537304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858475188) (lf 9150503897146556252218) (lf 136351858475188) (lf 136351858475188)) (node (lf 14967062734) (lf 828747003226963980) (lf 14967062734) (lf 14967062734)) (node (lf 3228009) (lf 7453376408669798318116) (lf 3228009) (lf 3228009))) (node (node (lf 87045020344130017658339344) (lf 810733699129049116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 1026930672914841672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 101165404733460) (lf 66527500755017) (lf 66527500755017)) (node (lf 1053928083772227612) (lf 8191327239711350259754) (lf 1053928083772227612) (lf 1053928083772227612)))) (node (node (node (lf 1237127) (lf 125353386082368) (lf 114356189265988) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 9150666049822886068324) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 891795196571336726) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190414745734) (lf 1080983764853276683) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1466419) (lf 9150620987438333214772) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 999900281473581064) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 936849888300892192) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 112155286831128) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 9150639005135377612858) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 7969714092754625363980) (lf 15772459235) (lf 15772459235)) (node (lf 94560952975371) (lf 972878685722574886) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 12013887651) (lf 1035913683047809052) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 8412670172889455689804) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 87967909806100) (lf 131407411962059) (lf 131407411962059)) (node (lf 981879282806915083) (lf 111063426596938) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 614411) (lf 981894679258415176) (lf 999917871512141912) (lf 614411)) (node (lf 24741897609229) (lf 8412553066105004310580) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 936823494652624904) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130777) (lf 8781397861293667696666) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805715081) (lf 1117021359509012586) (lf 10805715081) (lf 10805715081)) (node (lf 3557179428) (lf 8855355989767643299894) (lf 3557179428) (lf 3557179428)) (node (lf 14564360392) (lf 8191246156226359771144) (lf 14564360392) (lf 14564360392)) (node (lf 3162411) (lf 7674755349754201849888) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 1117002666804314136) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1117009263874179136) (lf 14161600707) (lf 14161600707)) (node (lf 57181383196708) (lf 8191120057635816423436) (lf 57181383196708) (lf 57181383196708)) (node (lf 119856096296984) (lf 8191264187117543702566) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 12148056197) (lf 1116978477548617756) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960495) (lf 118759604551700) (lf 7449960495) (lf 7449960495)) (node (lf 918833289358835764) (lf 108864000032838) (lf 918833289358835764) (lf 918833289358835764)))))))
set_option maxRecDepth 524288 in
private def p29009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c7ef823b074a3cdc03a903d01ea09ec81b914507da0efe2c9902a874b012c07f81d10542017411d8f3700ea40f413d91450b26096c815870107da1d4481b870b0c4e0b2a1c4c23b1eb508561c48f6b1f8e3a8c7cf8ce71ca2472c3558e05022a03b40e8807b0542016401c914b0d4e1d3c34a86f32292005410a844306e60e948158063077d1aae07681d100f60a8402c91c91dd205448e7817f2272096c3558702a273020413c827b1e6e013c05580b301fa10e21dfc059239a0efc353858b0e9e44e28e7c151022a068c03d805902ce1b94355c74d0d564736033803d203d47268e491cb829a38128e4c115034603b40e8807b0542472412d87030e9a1aac8a58e04a39303e4076807b010209e413d8f371c0a013c8a580ab0d4e05fc3a786e102cd471e1b983a50b16110c7e791c580c60efa1c4cf6b1f8e3a8c7cf8ce71ca2365402c82a100f607440768115006e09f412d87030e0e1d3439d869b0d561ae400a806b012a0e2480f51c3839245b6069853c8dcf45b437351c18a5a293a398c7130e6146fe2418438a37b1d3c37046f78e9a1d4437886f70e1607bc10a91bb8b6a0b2a8dcc10f029604fa84fc085213d46de15b861ca36b198c345450b8a16191a8d9c05904291b0e36180caa36304248d7c45b01bd46b624f90a0a35704248d4c45d01bd447688e80948e8f0b4c06f46cf8e8e1b3a8d3c62508f5469638e86a6a3471b8c38f51a182fe0702890d1210195467e15290fea33b04248cc519b8e3e1cae3a8872aa333021415580de8843021c210519781f6037a35ec05501961af43a786a700d60014881519585b2037a891c0cb224605028c9c32506d110960438424a323018415680dea31f19a4323518d806e02528c5d1510e054626076844d22fd4616222805506f646128c3c055230b0f3c1d547338e6611ea363c6c70195460e06586bd0e9e1a9c03551818ba6101a8bfc3d50d3b015434e517d8d7a032a881d103042945ee02a917a80df0154037517b8076019a896c15101d60a84007510f80aa446237dc055007a0f84034400f80aa44b439d86fb0426003c002910ea25b015435786dd2259448689082188df3005406586f90d3145e639d8706a2ef0374248414780be051a38cc74d0e311c9e3898726a23b447406546eb8d7e032a0dfc6eb037d45d602a80e3012201a48b9d1510d6d45c624f85270a1d45be157836484b301f412c516d8e8e1c128b5c7390e261aea8b4c7070e761ae28a3c08101f60a448a3498f931e049c09589f2931f263c09789188d8b1b1406550cb82960c0237fc2e306010b2637f90cb0591459e33191658a5a1a328b1c5b70cf10d1e17283468d971b2c3a886a8a2c30b8c1a3515f88be037a8aec46b0a751a8e07b86a2a2b7017c18e8144a2b30b8c17f515784b6032c37c8700a2ab1d3c37f51538e9a1bda375c6eb22a31d34355514b80b2452a8a7c0570196448c0a1514d820e0722895c70122560b2a8a5c03900cd1ad63a886b4a1fb43f416551498d7a1bfc065816304bd451e02780aaa28b01f402c81d12266096c37a91438ea21c02890d1210ded450602c9132a27f06740c180cb0126447635e874f0d651c86073828105951a8e040804b01551a5e37986fb0d2e1a8c353872522391b0636080ca8d3b032c35e86c10d2e1a743538721223b4474035513d8e9a1c8289dc05f063a052289cc6f3226544de1ba9133075644d637d873b0e4944ce0e8821496b7094c5ad513186f6134c1d8512f81be009c0a3512d80ce000c09f512b8ea21c2a894c087224f116406f511fa23e032a892c74d0db1448e36c91218e9a1b0288fc6c3218604fa387c6a30e1d447600383aa8dab1d3c36a511b80ae00ec07581512233019c87dc0cb21f61a9a88bc7470dcd44561878362a217442c3795113834604fa888c74f0de51b8e3a886e28e3b1d3c38e46f98ea21afa0bcc08302f11b6e36d87470df1443e09f8067221b1b54885c74f0d4d44263a886caa203021488050bd810e42f2883c6a30df544162ab85d6a2071bec06586a30d89440615a827282fb020c0be50ff83a2084a0bec11b02f943f6065870921f71d3c35e50f98cb21a2a87bc6610d1543d62378438a1e7020c0be50f18cb219e2877c1b10a9543b604f8440a1d7196434650e985820daa873c2e70611439606e853ca1c7199434650e183760db286fc1b706d9437609e8316a1b7048c0908654a1b30ad41374493856609c2245c48b01a6124a86bc6650629435624b84b6a1a7075c0ea835aa1a30d5c1ad808503aa0ad413850ab86fa42aa867c08708c20df421250cd85961bcc865c74f0e1143260698536a18f034c0e143b780c60eda862c72321871d1c36d50c181ae036c01941d983ae076432a50bf80c611841db50bd88c6109285dc46b01bd42e622e85369c2738846dc84cd1c2542de3358684a16b14ac2a650b381fe070a858c0cf038d42be08282dca15b0ac430d50ab810e118420e50a984021622853c05d08b60fb41dc50a588b60fb41db50a3841207dc01950a187fe143284fc2b704e542760ed826ea137169484550998246065284bc65d09ce19ea84ac12302ed197e32f867aa127129c2548032a12319ec31f82fea11f0b941a2508da0a240c42cb8f6ca117076c1598228a113149c843c49f0a192d9627184f316c942165c584e116d5) (ReplayFast.packedGroup 6 0x1ae48e7803501221c2c6b351cfa39e01d235fc389053e0e9c65380f7009601d41e086bf017603d477f83ed1de63c0c77c83750b2644d48a046bf9dba03dc0e8823b1d7a3c0c13d874922561afc3138efea3d3401c2c98ff6a3cf44ec647470b86da1c2a8f2c37507551afe02586bf00e9478e22d91c4a3c303840e451df9aba477613e9174a39f07441df912b053e096c3a491cf237236a437b91db8092367a8ecc2bd23af11a406f42c983a20db403e870b059209f46b3512b853e44ac12d438b83a20a7c13d87490716096a8eac27923a7065435151d1857a0d921c5c1d1053e1c0c37886cd22f2016403e80450dee0e2a36dc02d023a0c2410546a1a2261b6c87f455b857a037a1c5c0450d4207bc099855b071615e28e7cf430c4e164c7a083ed1e7d126e0e8829f0e06454c10986670de21b348bc805900fa011435081ed0266156c17e849aa30f385c31385931c2a0fb4707452986820d821c4c3891d82461c2948cbca39b454403745298a5237a28e4c3e71f013dce01e8f72a317073c01d825b2316019a294c05501e2067414f807d0302055c088803900ce1a9c35491bd0e8a44240b38133093214a428651b98082073c8b4c09122d2096a385c07d04f6073c164438981961c2c1c451b1861e0c7471c814d21fd0e266b780e704fa46c478d8de9030a00fc04886b722a20e2465e8067029a3d6c89d8e38a363039c13e81a900fa073c8bac36d05911c2e38580cb1eb60c3c18e8e391bd245d465e80ed029a00e48cfc067221a43fa8c6c2bd06cd1c2e8c38cbd01da1c2c6f480f9038205fc8c681491c71463601c81110346053403386a70d521b54884813f0262462617082fe8e1703b414f803b04f6073c12d870322864544378870b00d607bc16585c31f01461e6f491751eb546060f6917d8de21c0a8bac29f04763c6c7c0827b039e011412d87030de207bc2bb8f7281973f1c0658f9e886343ec89c43a5820e1232199c4750861032e7b583a501960c3c0e882a10666096c13e8d94874b0e947e3470182a243fa1d2cf9f1ed60e941d38ce71d463ba42518e04874f03e40e443a59f8e0e947b580cb061e0e9c7638f9701ee012c03a8e8500f603c40ce82a100b208ec79081cd0426441c36284430e02452e29e8fb6874f074415091130dea450c1d3825a874b0e947e343338e06454c109432b8656193419943a5874a3e7a89ad13507550e967b5804b01ee01d403e83a485930a7c164511d80f24472881c0592205448602c9120a27f039489f514580fe462234bc05b0d2d446e0cf911aa26701fc8c05131889e44c2842c07922e92d965b29084a25b067c8dc475180c646c23a7c19f22591d3622391868e9701e48c64749854a4512035c05500d5019e02a806680db0154036406980aa01a20b2c07b02c9084e02c8212812b01e404a425b80fa096a0b3c07b02cd05ae03d816a875b016c1d643ab80b60eaa048c0790121100e03f84028753016c1d443b180b60ec21d7c05b075d05a603d8168842f016410b421980b208620a1c0570285050602b8140827f015c09f440180fe1002202c07f0809024e03c8092812f01e404b425f80fa097a203c07f080d097603e825c8d371d3434d473f8e9a1cfa378c74d0de11b363a686cc8e8b1d3c8be46958e9e1a523a1c74f0e891ca63a787288e271c4c3a547418e261d0a39cc7130e711c6e389871a8e771cec3a447178e761d0234cc7510d311bbe3a887168d4b1d4437740158d4a0052350c6a100291a7e34f80148d371a6c00a46998d32005234ac695002906fe0758055037d444e02c919ea1ff045402b9112a1b306748e44493810a124a85fc08521b1429603190a4883b021c20e40b3810202ca057c081015d426e030909a883f021c20f4423810e108a114c061045109de042827684df02141374271810a09c2139c08504e54276042909c84eb021413a43b980c60ee203ac05d00e902b604080ac8157020405540b1810202c284ac083212905de041817682eb020c0ba417b810605ea1ddc06307750ef603183bca1170df485f46f380c2422a370c2bd22bd032e0a480ca85930b2412d44a381e206740e8807b054201640888157030200e48a586a70e9e1a5437086f3002a128c8e443a7874e3f7a24dc49b0c8d128e0b3913321fe156c2518343226f199c32343a5874a0f041508059017603d481b83ed203e40f48158593226d0e961d28fde837f06fc03351cb98fa061463951c980f604440c08164a29315ac019513981da452a0a2c05f02891c0622484531f660fb47d646f780b21c0c37b87009eff09f46c647078e0e060c0c08d288e0f35740c28dd88db308ec6b346bf9e060fb42c98ef88d57096c383873b0d72468404843bf84fa09ec6b3414980be052210ac5451efd032e10a8f6b1f8e3a8c7cf8e51054201ec0e886ab1dd203c40658d9504fa060c12d87070e761ae404880412291032e7ef8ea30d563ba408a81a300f60e9c02580f701e20a8402e91450196054c03a903907de0efc81e43a784f608ec79b40cb83a20a8402c805d04b6451438187010b161d343a886d90d7e1c2c0a080cb05960e9c221902b077a0fb481e8627206d1aae03d86ab1b2a44e48a4cf3704763f7a89cc2a100f6074413e825b0e021d4438587030e9a1bc40738041228a0b2c0f785b520791aae07f82a100ba)) (q (ReplayFast.packedGroup 6 0x8ec8598e7502fe46e21d6c3890542016416480cb006a35ec76380e7075a331c714807b034645346bd80371f6638fc3a286a71b3e01aa71fc4430892452a714d13b1c750eb607382a1047642cc790817f039a0a0402080910d6e1ae437891530e1e07bc8d982cb0b6a3ee21c4ce7d07123d22164c0cb075a0b247a88e8f1f2233447148e3f1d993dfe22d83b69c7f3d04075819d054a074471f80670d4e44448aa91132282097c1728667062e01ec08a82a503a2016403386a722221d1434a91c722813d060ab8df09c7f00f47e64e299f2244ec71f8df1029a00e4714469f8282430c34f4e299faa03e415280811c5201b435391112316450406c91869c530f847e6438b81f21242164c3ad01960b247a48cc7071637b270bc5210a7d367e1f38fb887173a14088803907163b1c0c0815722721a9c35491bd22121c2e86c813108630b8c1a2438b87163ecc07e80391d0a0444076807b0542016489d8e3b034605348cf9139061e1a9c8de8745231a3eec22b8fb721723dfc0e3438b81da3a1403d82a100b202042188ec7033a055c89c86a7237a1d1486c838b06821afe0688364886303b4742807b0542016404080f9071644ec71d81a3029a10c21c5d1cf088e018c7d642c9859203f41c542c9871603e47e983ad1b3e1c2c1c580f91b3e3f4c06582c90d7e38a470b80e101a20a7c1f3806f1c6b462c3534d9f806a39ba35fc4a31c290e2e7e983ad0d7e0e2c385cc9f1b8e074414f815722721a9c888915504260d1c12f438b8d7e3f4c06582c91b3e0064027915b0716055c0a88db487171c2c1c581811bc5367e6cf8e178946385a6cfc1a91b3e38a60ab8151227636d26cfcd9f1e811afe7e981d1053e0eb40658035193e39bc0e0817f1b8e44ec01c8e29029a043c38586bf22710eb671a83ad1ea23e44152804b01ee01d411d83c107da3f347ea8f271f9e15dc024859306ea1d248a082790dea02bc377842707310eb671a804b01ee401c7a482a107593ea615085910c4643348d943ad80ea08ec1e083f107da3ea47dc8f211f6a3eb40248577039a164c1ba91b30dea1bf437787270e820e6c1d684dd0b95401e71a804b01ee3f4c803807504760fb47588e751d5609ec2c987489fa70e2473e4e35819638d47a88fd30102017407b91dd1d1e01ec7c882a503a23f548f38ecd033a03cc8c39102a3cf03dc0e451df89a6050a8eec4430896037c15e8fd6a30f16442c98fd723b23f3a71ac0cb1c6a3d247d980f51d0a01ec1508059009603dc02e808100ea08ec1e08fb91e42189c8c38279015e109c0e48ec7033a473c399c7450e65473e221844b01be0af47dd5187839a0a84165870d0de23ea4024857703dd38d68038e7d1d5e074407a823b1d6239d43138e34a00f01941644f43896a04ca238c389006a06a4025807508e20fb46cf900688e3012c01a80f1033a06a41c481d100b20a7c03e84710d8a45e46cf825a88e300d4025838903a206a42388d9f84f2367a238c0f1225611c480142c9806a0e2416480ca9e7f0af430d4e3584f644aa164c19d03a20a7c16480f718fa060408886e706823cfc0688da786c20c3c18e86a1191d0b260e8829f0592369c12d827b1c6a31f479fc14b23cd38d611d8de3029644ec71a4da783a20a7c381915304260c3c6d38c7d029605246474da783a20a7c381915304260c3c02580750476369c6f1814b029238d26d3c29f0e06454c8a081d10426199c382911701e209ec89591870296436424dc343062d0b260e8829f0592096c13d82790352126c658804f1b3f06540554d358bda157c2b6820a893706a48e942c983a20a7c381870522a6445c109830f059234d414f870322a64504025807504760fb424d8f430b263cfa24dc29f0e06454c8a080f103a209ec89591870302044424d42c983a20a7c381915304260c3c3829117059234d669a8c7c8593074414f870322a6084c1878705222e03c4025807504760b24895827b1bc634d686c834106c50b2614f870322a6450402c80f100fa06748a186eb230e060423882c8806b0e240e8807d006a03b46cf91df1b3e00d41c480cb039203440838d351b4d47361a083649a6b074414f8d351b1a09f48e6915504b534d60e8829f23164734694814d227634d28e6c6a70d6603b413e80370e960244895806b030a11d470a4da781da0a7c8c586a700ce01bc01b8da707ce36a28c5c1d122224554109825f22eb0c3c2944f4181da074414f874904b644ac38185bd23991aae076829f00fa09f401b86aa9b3f00d406583a71b3e3d046ec4f7f8a0e05fc0b34f41829a38bc89d8edc8dcf0594373825e9d7b0d040b24d9f874e00d43858ebd009e0e240e8829f01963764088913900721a9c354911122aa4424109825b04be0c3c13c83bf068205fc05580d106d1359e8a8806a8e1703b414f827b23150e2e0e8829f071609ec6f18111227200e435fc6a70d524554884825f077f4564098438b81da074414f918b04b6378c381915122710b2670a8f4102220e2a01ac38903a201f435f80351aba09f40739174806b00d40738c731b3e36340e8829f04760efc6b3825b00921c0c37881ef0aee36a201ac1d100fa00d48ee8c72806b03fc01a82c9009a01d4385900307da3dfc803d1e90e911c2e7bf81d12256189c803403581fe074414f823b21660efc0bf825b22f2) (ReplayFast.packedGroup 6 0x2e48c586a7007201b47fb83c91fd90c46157918b0d4e44ec188803900da0c4c8d082af01021d443508e5d07923962189d13b1e023982188cf011b6902d609b804501d63ba409b8045023200d47ef80ef206e381408880390746074405a80b900b240f4188801d203e0f8403686a722221a548a083750b16478c81543118172038418883130c6e0b7413c80a90e92123c2c9845b20550c4e05c80e1015609e471f8577203d0c4606e82b105a640fc2c891410716441c1e086af00d90bf622d83b8808b00d47c88137023200d475e804505fa472c350831285fb08f435581659b1a039476e404581c2011463e816502d2336407080b9016e0594653811103a21b9c1a0913b191e44547be416599b244ec7808c8e808b038405c81c9047a020415781d1008a3b7407990030dc21d448e9827904b61d24381870522a6445c889830f06c20d0486c8e190b2e383a022c0b501723b74079900304723cac72281d1022a37ec02281650e06475412d416583a201648a9869b22820dcc2c590a723d104de08c8035026e31cc6778f971bda3a1401c82fd1af6061489d8e3b233e0c440b242fd8072019c35491091d0a044411b8f211b4e04c417e8e2902cb00e403386a7237a04440d1834502c9369e07d817f030207047634cef826e3e7a639c137006a331c24dc23d1f2d04de01a8f27026e3a8a1bcc03707b610bc0348215a2e6024a09bc035023208541bc8fdf026e0e8c15281d122f61a9c88891552226450412f866709350de67288e7d1fbe04541bc83a3846e3cda1bcc2a503a201f402c803b22f61a9c36a91110e8a1a540a0914108860dcc1d1858b238a40aa10ac119006a3af47c882a503a2085408080fb020a31cc6538183033a0de4658cc8f19b23bfc63e834102221b9a1bcc19d055e0a940e88115239a1b9a10acef9042a0c4e647913b19b1085666c82a5042a31cc7808ca703061b6411b8cb0842b04540d182af054a074410a86e70682369a10acf01022a068c15281d100fa01640bf8215228e09e4658825b0e06449487f814106260c4467780490d3612841bc86469e0346843504ef99df23c14152823d1e923c027ddc55f0b013d260c18edc9e0b0a9411e90b302fe3c0636c82391e553bfe157831d06c13be60e48f4900ba0abc04080df08860a947dd819d034a3c042518e7508ce3c1477f8ef90b2e450437e87130c0a18847814fbb855e0a940e88059032a3ed27dbc11d06b51a8615782a503a2068c08a86e706820d8418786a09f6b017403e80810d46037c13c844322ad3e467b58c9e9efb016489686dd220e444a7b5c23d1d313d2611e8d8c9d7b3af46734f1b80be037a75ec035047a3f7a73ec1a31ca108560bf86a302d3329c0c08c7c823300d473e8f49019632f410a8d6f006e038c7b582af1d7a3dcc760819d1e363ed40848f7d239201a484286a7049646f40b2816902323e427dac2a71f060674071803700ce1a9c35491bd0d6a024413c824b05ba05940b4863502323df47c8c5450a193dce01a8f51820a072278dc0351e92032c10a8d6f1cfa3c6c65e4f418aaa15f278dcebd01c61b6478d82371eb53af60bf81831d8238e608281c08e030a9c3604215806a03ec04080cb197a39f47a48ebd1d823d047b582af1ee603ac0ce805500f6019c35391510daa46f410a8e39022a1c048ba8164842b017c06f84430d820a9c7c186e1094608547be4f41830237a275ecebd1eb53c9e1578ecc9d7b3c9c04080cb197a00d46f480391d7a1a9c033806d01de3df47b582af0ea23dd41ea8f809d7b39f408886d5237a3dac157913b236238e41b081a31d793c9e0bf803501f60702766c3651d1f0d9c177835a8197032c7ad4e75855e46aa71fc1cf04b645f40f74df18c3618646f1c5650bd936a61ba83a89b0f182406f40cb847a00d606580351f81334638986fc8dc3017c370474b828e00bc1db4035819600d47cb46f788d63cfa194c3290646195235cc2a10b22188c30244a3857a42ea238c46707790eb62af85ec87131b3435b42c98aca16ba01ac0cb1d320e240e882a10592032c01a874b00863fb2164c0cb1d32032c6c680350712032c16483ad19b10efe23383b6875b128c6fd42c981ee11c4065c0cb05920eb47a88e8f1f22361c35c8ecd0dee33441df8df09b4346f40b343bf9e820efa37bcd871ea20a947478ecd0306039436c823b1e4d1b6613f91b88d733e446c386ab19a2038c01b8fcd1faa0a941f0806b0d4e44448c5914101aa03640689186877f0614088803701c6074415280670d4e1aa48aa910904b6097c13f83be8d57066485943ad85920e2415083ad0d723a146a381d11b8e03c40c3803f0d551ae635c86d91af61bdc385c1571bd91bde01b818301e2019c35386a9237a44246f681110e151b6615081d10db200dc3a546d9894634a235cc0f10db235ec663818304761ae40208f208de310bc04946b9854208ec7dc8f21039a0a0404886b70d721bc48a9870f03de46ec8d946d981e206a437b86d918e600fc63e4d9f9b42164c6d446d985421c1c6cf86d9007e08ec6f14d9f84f646e48ed46f783a203c4150874b18e61b640e882a104f6096c37b8da88e9703c40c186ab84fa45a21d6c38905420b241d68e851a8e39bc0e8827d01ce096c381917922a21ae46cf8c9f006e01ac3a5912b08ea1aac0838eae9b3f))) (q (q (ReplayFast.packedGroup 6 0x1eb2400c129024e2002897c05f225d487e2e090f0a43b13ec25f521b871e17142bc5219a42219042eb46778cb219da259c641096615f290bc413087d48562ae8580a4270bb418552118a561432907c0a9052d378e04380851bc5483665a8f5707923d62102c081010a081414c520b83f20c32188c31100d54826279867aa40f021c04286490bd9481609491e0a407199c2ac8646a4030b948c351ff850235d223ac4750c5147f604380830a3d47ee09e8e48a3f311dc2a451f785820a228fac4f10f1147ce10085829b7f37446df81831a4122f684b88bca3e307f414a51eb85c247aa8f7c2e1060147b60408083033147ae0938300a3d307ac8ac4f2584fe09ec6c24d659aca09f479251e78aae15ea6e7c2531b7b02146de91e7030606146e751e79b7a02040428d1d0302354a8f1c4eb1d61473e0438083239d437686e91e30eca04bc3bc51e38252049c40150dd8eba1e7409587ae9b5b36b468981831b5d19a633490dca3c3125c26f84b8a3bb155c12991db87fe17728eac0810106065a8e9c1e522b1473e25285209b7b020404280831a7639940c38dbc994f113465351cd83f20a628e5c081010639a68cd8e68a33f126429590a0a337466c6e981851aad39a68cf8e68a393124421e51c78be63aa28ddc52b0a1d46e60138144a36313ac32f51a1893212e28cfcdc1030e35028cdc1810306348a6afc1851abd46562958838a31717ec87b518784a60d120efc1df03c219528bec44d06f60ec48cd8406a2eb0424247517380b2073434a516980fe113c3a2515b81ce03c4637515781f60a34057514b86a205d28a4c10501bd451e23483bca273013403a512b8b8a17045e951238b7616fc2db8bcca22b1264287510b8aae15f287fd0b301be020c1ad50d9885610a469250cd858a0daa85dcd2d02aa344a66cc10701f234aa63ec447079e31f41d741638ba60112004c4510ba60a9c074842b01261acc8aa872908061014004801319b2058c12f4091a2e602427a1c0471e8542ce04282b501bd429e2f490ce8d970f7c25a80690d9604ca842c12121e540ae02b9122a03f073c13f8258a00f159c33786549fef034c06886189fab028414b4fd3853e073c13d825a9f9f11542c783aa9f9b18941664fb788c23eda47bc351217d23c607d80ae91ab094c2f98fa6917f02a40cd488f88521522433c49709b612e23f2c5550af51eee0fc83068f0b1f943dd807b00f21e140c547e580fe01ec3f28edd11a920f615a83668fcb22fc47b88f100f601f43f2819902e20d2441e47e590ce1f94054888e90cf3d244334fc188d6186a447c07f00f237b44474fb981fa123a3c2c1b10f093ede1be83b89f6b02a414d48f18d2223c27d9c0fd015d3eb632885869f2314ac2a54f7d894a13027b9c2e906b53dae25284c49e9301e403e82849e6f08141854e7d815239f2795c0a91e4f05c40cc4f2189d619ea728c6591ca13c1617083169e07193c2c04f0184d20d6a77fc4dd09713be62f985da9de7104c28d4ee982e2147276ec52b0a213b0632c867a9d7b0ad41b24eb1897218f433d4eab83761542751c5630ac200ca45fc8bf0cbb1974742c4e30cf539f60cd8441035211bc2a84e61894a146a72ec2d12329396632e867a9ca3136433d4285858a0a12722c12f031938fe10083069c7709a42f44e358abe160a714c26906a93866171834a9c1f07541384e0580fe01e46f64dfb80fe01f46da4ded88ee10ca6f4c07b00f237660db818a9b6b155c2ee4da78932144a682c2b506a20da2677c0590e4a44f488386c1001646ca66cc07f08a21d12663c08101f2037a658c6b50e3d329e1bd83d5193f0eac63ed1a500d531ce08391a88e93015c2699131218a050a385c03d01da0f8403547058aca179a24dc03d07920eac8d280688747012c056438b82360512189c11b02e905a606980d11e7e05962b28618826f18842c78604823319540ec80330ac2082a065c17502f2048c28d404584f6073c8954035806a0114065849b198e3d443858ec68197011401a813701c2032c07581c91dba0e2c774915b1f6e3bfa065c0351f221c1409b80cb008a00d408c82a503a205a411e816507e20c4a0b2c0e100ea012c0b24119826e00d41d180f302310e8e01a83a30e0b478409b43a39dba08f465341379ee604dc1d180448593186c16486188dcf15b48a446d988ba14f2355c5070a711a86283853e87471a841c5913b07451a866fd81571db90e8e70281571dd10e2e1c58e2f02ae36d21c5c14d02a2376209bc0cb054a074402280351ee604dc64f8169994e067463e8169029632c467343139bf63b740ac9004826f00d40658f6b032a08e408082a5047a3f7c15783130e0e04da189c2a503a2016476e819d1f6904de6c686d91e550466682823d2005032e02280cb197a3dcc76081571bd102d61c0837f0ca9011601a8119026e02e402280b5198e03bc0718fb31af60c4c79082371f2d0c4e6f68039010207347cf82af0ea23eb47dc83d50b2601b4188d10b236502d601a849b008b04dc05c8119006a011407780e3016a3abc6a38dc7010200e475182af0ea2462c75586a700da0f5475840b5826e011407180eb01c202d40e48d5c816b04dc0228119006a02d407580b90622376401c82af1e060c4c1f08ef2862738d4036431181de02e407083111bf6400c15780810ea2) (ReplayFast.packedGroup 6 0xb40b98277056e18e40c5928d1bb23be44e5528d9df22a4a0c5c9c9152206dc0c589c895cb2b9432c928c902717743218557069629fa407c80f1df2204a948c4e909d62a92947c249010e0ff40ba826101be20264048db5101d4a3633d8ae595ca3be4571528b8cee2a52944c4eb09da24ea910c1b70aa13c962289220826b011c09a4d659e4a35927e6c0f51f9931f60778c7c8e93069c3a4413788aa04da92cc65106ad495623792589a23020492a478382221e0a3c8c3d51a210f4e1e98790a43317cc90c4933834a24ca895c5b722551bc607486f0a50f0abc8a4437981d20de2899c451226544c602d9130a49f11149274865807e2192942c11b028d456e076915aa50716d43f2512d80ae44b2940c2e906a94276159909ca4ff49a493c80aea4fb013c105527b847a18e293cc01b003a49de13880dd083d49d62cb8696a4e71904289527182e2147a937c17124db1474329835aa4d701ec03e8e18a4d3034406982710062107a933c46b056e037a46dc5590bb9231603f88c52112236a928c17124a119f62e0867c826b12d409a4c9f993e085a932c6510b5d498e1748356a4c303f4058525f88ca0adc2f186168d2f327c34b4e71859e082a6afc393221532b66568d5f1ce149763ca877909ba1df292dc9a9130a0e4c4c84bf78fca15ec2ab8bf68b8f170c2de85c718b149661e78c9897a317dc2f98bd0a4af0d6c14590d097f7307c1c98bfa97ab16d42e185c117a9448e5e791231795024601b8090a4ab017407b84a2a4a70fc491543a381ee0e8a928c4a50a39493e1bb8429080149361ad83688927076c249409181c60244033524b80920f642bb8398a493118c923c5170a7549162b584110bcd48ee26d84e316fd18560e982288c27184c06e8614a45b09a41494e5b80f604540d186f89b630b843234d5b8b2e48b26a5c191015933de24c84b6999f145c0bb4cbf833e03c48154cb9861e3412656c1870302352a652c1a709a60502651c1a7027d326664c83db07c241a264bc4b109fd21960c380e501251e0e01f818502651d5636686e4871300fc07283888a9f193c26241b99e061312029c3c101b6033c2a78d5b1b621244029805d00c648ec6528d0100c232ec3188d030b22018c030886480a70f0406d80cf0922018402f805d08a6014c65c8c8d19ea48ec0d384d3194606e466786351cb633da0dcc593054203c467783b1001a004c91a40538782114c06d80cf0922018402f805d06ea0f1c64b84d32476069c6568cbf0c62018c030805d0b5a33dc02982a90b2e1e0c3aa83b1227a06e43604db19ab6018c02e92451b6233b2922cd1119ea0f0c6844db199f60f646804d11879a34426adc3c11b62018c6ad86830a05490e35380669933326482a52418bee43da91fc49122831a442824db1a28236c291ec0ed05421d1481586a70006019a8a0c3d300c61e426d8c3c11b62018c02e8cfca27f0f441ee8cec8f231e4482b83e920b11e461ef879087a70f241ea83d320c139b60e891029a1f0a948a04d0d9a020f1467a4cfd99fa33cc1e38d0a99330f9c82c479187c241ba2d8c63f0601153e73687670f220f04031805d0a9e140c67e454f8ece32643c88d0f0a9e343472d913f0b2e16c272dc5ef00c601842c788658b5a1e0c0dd88649a1b0f0406d80cf00ba34342488e5a9a1b0f043b385031a1934461e38cf099ef34441e38cf69a1b017468386311a1944fe030805d197d16c62f7876700c601842d685b09cbf15742c14e5b99e20f1c68448f580f644fa3c8c8f50ece017c72f83c91cb648ec3c88ef69cbf1d9c031805f1cbe48ec77e879182a243c43c848f587821d9c1f483d50a06036c031853d20d916c633e88f48b5b16c432485aca477033c0e44e6d8ece32626adcd5b07c20f247ff4d5b9fd60f547fa4389830e0e226a2cd451cda06146ad4d45830e06046a252038cb21a22838c4130bcd326627984e1119931de054844098df073491a4c6d98da31e4634818318ed31b66368c6f030a3262636c187030231b21c4c093071204ca7c4c4d90a95327e0098005193d343e06d853d1a1d38ae17092029b73198c3464139827604e437c4d0f80c60174687907107ce33fa687c3cf079a343a19cc66d067248ea24dc375093536c66d884e509ea21ea6d8c77109c21dea0b2c5af02ca16c2655c6610bee1a22644c14b1911320e641815102ae36c2641cdd1029a38aa3b3c76701b6033c29e8c83039232aa641c0db0a7a017c02e8db9192a052c6414db980be3e240ab8db89957017c02e8cab1f1238ca841ccdf1c9205347004f89819e05340a881c91bb93de68418f891ef2163c7c55083a10641c42c89072a107164c2cb90828ecf48f43b380d900c2017c195866d06620bbc1b2523d86761d9e87187668f3705c40ca475b8f361d6a7d6cfad060d48ee030805f05ce0cc291cc55d0b5d48de0958866a46b0a8488146978d2e46ca919c2ef06ad48c61ba83c5075148be0e6922d855246ca6b3cd670e6d48ae02580f700e948a600e8025005600c4913d09309850ee623483b8a44b034c0e451938572464a911c0d301a21872910c4030c0a1cec39749338a1205aa400c3850ca91dde28b90aa8bbf11942ef8385083d1d8e3b18777122a04ac4f74777824e04bc4c64763926627140948ab88eb71d6c3bb812f0ec51e6e400879b0256)) (q (ReplayFast.packedGroup 6 0x14ac0db8f131e0e18847884ef7a53e275c501812f0b5a089477b52a38aaa16d42bc529fa532275c5c88a03188a312c0db85f70b6a3c5294cc9d718a1388e24c84ba9c2723bc4eb8ad09623486455f498fa5323082145c18b1c42433c12483fd084a4a341c292af086e0a2c2c08adb2552388a145c46f084a00bc1c28383251a099413090cf25624aa4709828b162212440818177253e0bbc11492ad0d06263a588d2a31622195434282ef07e208a41224e1385360b5424892a325662c4633f866d131f263c0a28e1316214ace32a868505de0fc41148242a5471a0c95183f6a5632a4456889c90a5606dc2a652af888202842128261010e009406f52ad848a0a2c12152a98cd616a2951c23b047a0a6a711cdb517b23be46238c57140e14ac2fd812f1c454a7e32a83570cda0d9a94cc5f718352f4e2f985fb17a54a4e2f985fb1839487e295852d1801480e276929e9c43452c71044d7896e135c1e18548a37714d4871514b88ca11fc795c2d70c712a7e6da8a9e9c430b5c0c58e21051e10940128261010e3cac06f508d8a564232795c487088138860c58425004a0a6c04382610142037a541c52b21c527e60db854a93af1264908487981ea1cca3fdc49710f11f1624c91ba8317062c05481991e56102c207816f01521f143fd829a8f8b021c3e247fb8ff60b548cc47fb8046036413b47c583aa07ec8a5418b84920ff40c5851d0c9e12b43e287fb13ae2a0c4fc840f0492021c1fe8e2117b12a0e55e8ef9157d275e2078249010e0ff44eb8a830d2238846da92030cba3062901cdb518052a0e12489f988622d0a4ebc249010e0ff471088ee8ff7062c3e292a50a3a12b4327864b092a102c207808707fa275c3fd89f9251a38845414ae58be6480a541c2491b6a16ac77c88db18ad27e620780871c4209241fe8db50d2227e23fdc40f0492021c1fe87fb1c422b6a3fdc40f04920ff45728a83101e1fea572cdb515c9275e0c587c513ae2752710ca83101e452a4ebc24913ad2f5e275867c97a32f445eb49d79c42275c8f1c12f10cd452e13b80d900653bfe09791e293af10c44eb4e2188622d1a407c1d50b051f1628e84ad0ca6193c325849506ae1f144074b2ba43e3052457c4dd1cb121e60978efe8f8b0994130840b049221e49468879081e021c1fe87c522962f6454180331df222ba3e2c8790816103c04383fd16563884541803300c2018c2d98ef90f8938866da8e2110ce04bc77c8a069c4336d477c8c3496572cac01980a71c4204bc87f9293097213a426d8bc2a52712142204ef790ce2c468f78b109c0704bc8f748798d22021c20783fd10f200cc5418ef71b6a27e48b38c0293f34884701916713f148868b38c369def3bdc8a5d167180d3bde5968e031c43459c4fd4e0389d62cbe09784b8965b459c620487980ba018c0298b2d13ca21e2596c85f1d8223368b388cc9657459c461480f8a3a0994256864f04922cac207808707fa203c0198a8313aa2b6e6da85db0be62b6a53ccabd15c629e4944865e9657147413284ad0c9e09244ea840f07fa36d43fd8a8315cb459c5624a83840e161a3fdc0870066017403187fb13cb120c1fa49d5a2ce2b221a5c641096d062e0c5834a9013136c62047b7825e0c121a5c8a50f6e021c20592a322961104237815f04920ff41a584910c6e1a440e3829b03ca20244778b2b13aa36d486f89ee93ab437c4f9480987fa4a844f288091b6a2a0c8ac89d49507488470c8b2c90132024572922115060e445ca4ae5a2b2275a541c12f1c05279654189e51b6a48844e249e595b22a8477b85c515c50d2e0af824909063884952831302be09241a58ae502be09246da92a9025e09240af886b13c92b960af9293025e057c949886b165d0d2e4098a8106960b7c1728a79066a19b49448ae48ff7014c3fd47b78f6e22960fe85888f6f09940b984410816103c124808707fa1edc45292ac97b336d477c8c168f6f09940b984410816103c04392af0f6e1244067929896d313a42758bd893cb36d477c8b96901327949108b688f6f110440483510816092404383fd090a1edc947485f89d6136c46647b7838e1edc42f812f036e374a957c46f0816092404383fd0906121c348928f25421edc910885e901309940b984410816103c124808707fa2024956d28f25334a640194ef793922a4456c8aa1036e0e4477b4e2191de38846da8e1916814aae0fe8582a55338644ea47bf836225923dbc7b71b6a1efa953c05310f122964558db511491d6e3ad88c690d706dc0c4485f90be36d44354b2b9c322caa945c4e909b62a6a483c1bb120d2a0e5418a8d152a17149454e138a5a384a952c1db056609da597ce19165d4a8e0688277005a05d2950c4e909d6136c5e3529f89d2136c4b9529d825e12f294dc4e313114a6608481fb0535062e20584370142062a947c26101bd062e1478089031616240af824907fa4a3c6da89ef1bb22de2947c9f31bb22df28a5c2b52296008406f4e219c322d0a477cab91b6a2af20c5c28f0b12062a463cddb1c36151471047c58f8a23bc463812f0bf614b4711418b81124a3c0c5529789724a563228300a52738644eb528f82be09241fe928f1c8a38644eb8db513a94a3e0af8249010e0ff413080df251e39146da87b6a51f39143df528d856e18620c5c28d0112057c12483fd251e) (ReplayFast.packedGroup 6 0x2b645578393011e10d2603d27914fe107c40790c093db3bfc27748a9809e02b2012c6910049204e2718c06804b42c440988a9004a22ae4fb86590cf6138c4f6402591520094543923b11562dfa91dc8ab0cb219ec91d8b74915722ac16f82ff03ca0a4c16081b706e12a1e86f8a86a59f0b5c14952cd85820a4a965c2250b5d22a60128fd511514b260f285889fab0b5c7ea48ab836e0d6c0af88ab1bb14ac60db854b0a5a2aa2803c393153f04bc31d48a9a162204c4548f1318ba2a7c57148a9804a42c440983fd1e26401c50488a913d5401e8038b9911522dca803c1b7200e04bc0c788ab811222ac14b500795ba2acc454c393086a22a488548ab85820dba454c1e501120a62012c265004a1a4480382491d62485445488ab256122a61fe88db11524ac2962d2091769401e0128265200e3c4c47f8eb12563021c2c08589070a081c019528f83ca0bfa56dcadb15c5478e53f841e9b97372c6f081831a65401e012824907fa17742a992aa9d6312b40b9851c981b116420f4ad795b2236c56b463ba52a12ea012c24921624b1c1fe80250c7636d4562cc07158a138c3fd4ac58cc619ec3fdc691184518ee60a8c0311b6198c60985dd0bb6154c2f792a91d0a3062012c691004a0924858881307fa18ec6da87fb09d62a7e5078bfd188204bc1c9849709751fee6da87fb025e3ac45fe839309791fee7608a0e8c770094858881307fa1fec31d84eb18191fee62e8c330ff6281231dc2490c762a7c8f18c36953f04bc75840258d220092277c4ef13922a4456481b714f3136c79544ef9b6a2a3456284db200d0d4e24b8393096d00961fe90b1049223bc14592c7010e0d4c22c841f004a4a3c081848909fa2a7c2778a790b8a0f4c556838d19e5401e6da89c5158a06dc795c52d0a9529e614584eb0ced0d4e95892c506a614641fe90b104923cac2f78465236e107c80385db14f14b1e1be8461083d4b1628e865306ad4ac685883510a3a0e0c20f914b88b24ac2409c1710a3a49b4256838304ca107c06990c10146204a858c18b24de075a7eac1fd05253a3e0bb8e8e90bf127c32347ada2ce2e020ebc18b03ae0d641ad82ef259646341b382d10c71075e0eb87ad02ed214690f90ea8f5b00bc8a584248eb7459c54441d7831649b40b9815f0816103c3ad81d710a21eb4964885e83af021c72e8fd5258e0a4c14b81d7086e0d5415e86388eb7062c34892c510be10dc3ad485f85ae0a5a3adc85f216214043ad52cb886e18dc14b52c5810e062c205926d02e6103c96252c981123762963ce5d0066029c14b52c59cba0a4c14b80a703e200ca7eace5d1faa037a961c459097e129c2528424a58319c432a52bf88b2124295ec4830a0514d633185350d194aee336833b0d094ae613280871ed62b3c939801d014e4ade212845908814ad60d88550a56714ac87552b188ca3caa3dfc7bf13b94abe279929f89ee25da94cc4650c7125ee27984f712f549ce84984c496a714b46134a9f953e2a825a6c52d1ddd2d2e02988849107014c44148c38a5a230a588c0dd0849281e0af8e189407314c8448c4085172c44571418b8516062c5a58a07169a02a412483fd14062d4c7834acf804a2b3a5a6c3fd169a39f62959211188f18f43464b5983520db25a6cc0f1cfa136c6154b4b83160a2c12483fd140e2d345ac8c471696388432c867b1e43138c6014e21849236d2623c69107fa2d2c6da8c18981b136c61b4b59940e09241fe8b591e2636d46064b598d220ff46da8c48969b062c14580a907fa2d3476e8b5382be06625a6c691181e2d1e7898c5296870b5c14d4b418cca1a2a588cdb515b92b3e06d8424940f31dc500c459150127ee1c28424902707240cb428b83160a2c12483fd102628044fd8b11159e36d477c8c17140e38845aa4b1184920ff45678a039b6a3be462349fb8516204c1fe8a03162227cc24c89fb0a192c4612483fd169a2d0c24c850d0a6a2d1a501c18b0516280c4094a0184920ff45678b111b6a28045a98b41169a27ba5a9cacf16220ff41248db514022d2e1fe89d6940330345008f2116952c461248a0316222d0c4f98b4d82c23862588cacf14062c4495290cf0d222d345028a0f21e216dc2d68a0a969b0ff471090cf16be2d4c87885b70b5a2d62501cb4d1406303c790c12f0dfd2c4623282b716213c1e93985dc9027062c1458813159f203c13b80dd1503109453fc3850b01203e0f0880e902709241fe88ef150236d44098a7f159e05844e24a8195022b444e48e2182c2369a588c2770062109233ecab716222af2145ce21051619f412483fd1e0e4a6494f8ef91e42485460d529f9df2308a94cc24907fa308446d921518393c1e710828b0cfa3c4c78349fb8a6a27ea790c5bb21e13c4e2758ec09e0f09241fe8f071df2490490a8c629e0f0ff463388db242a319256dcadb1d8131160f2858697b3041c248467d851638840c5824907fa19f25ebc4650c312cae26e89fa95b71374564467d95b62f6433e8c211656308a33ed2990cfa283c5eb8a048cfb04bc77b84eb234219f46224ef793ae314a56dcadb15c62b645708bd7157918ee6da85dd141218ec7904b7d82be21aa145ce2103160a2c069845908ca22945be4e138aba4aa25bec1c70492433c1fe8b7d17b32f6477c8db513ae311a5bece131dee308460789f316fa)))) (q (q (q (ReplayFast.packedGroup 6 0x9414580871d62046432c881324122eda409c087004a0a2c758811907fa19642ac85810aba4b123fed0e90c710a263488025051604b486f87fd145a21ac5bf83fd10263c840f591e70b8a0a245b1486b9d822dfa144c48316f207ac88285ef051218e23feca87025b1a4409644d78cc6135a181c66522c904b6012812d0ff60c0c78983fd141e156490a8a0c89af125c29684d68ff705c428e864f0ca643442c3411982321f462c0858902e21f3e32890d08f970bbc3a3c66f06610c0e012828b025a021c758817f02323c4c3a3812f0f960ff43488ba116d613a425c85590c8a2e743fe83028f971d1c096812f004a0a2c0438eb102fe046434892a1036e062447784b88e8f04b41fe87471522156490a8a8e8e8f00941458f13010e3ac4096817f02324a2c0db854b0a5a1a445664119890611042c086a30ca2279403181188bb71574277c66f2595046622085810b12193c324804f023104b6789812d0d222cb2144c44105820224144412d9e2604b4145802507fa176c2778747138207ac205808707fa1a443e58db5220a09242f791892216274c1c882ef13ce0d54241835f0c72465c22047478d2227322edc691244113be710926e86df027c0cc412d85160094096836f1dfe13bc2ed867783d61eda2edc69114d913be3488c5c86df0094145812d07fa0dbc27785db1b6a0924097869124da19dc0af81eb1c8a442c181808907220b84220848315ed176e277812f23de1a4459044ef8816021c1fe84ef1b6a0924177812f0d2249b433b835502be07ac1af8e45221602241c884410906121c44280de89df04bc3488867186d12ee18283010c8a18fc25d85770cf10dbe012828b1dfe04b6096869115b504b6096869106de29c48d88a94886b0b6c3a3436f87fa10d46da824924da057c277836f23622842096c691025a3c4c54a412d8d22102c1fe84351b6a4414124926d02be04b4277c36f144104b6177824906aa0d7c1538427025a0dbe0db8dd904fa0dba096c7d10f9e43fc2fe90eb1bb221ac0708533025a447221acf1315b90a2e145926f0bb610d44e189f3258e0ff42ac89f109de27bc53f841f08b211944f644ef87fa27cc2ac89f1258e44142f785ad041a08944f489ce886b176c963802507fa13bc5258be3011e1fec53f841f08b211944f686911836308c32d84350cf6236c87883dd176d1fee01285db09de292c5f1808f258e0ff460a843508660e3c2378bb70ff6236e32c867b09b20fca277c5db05164b1c01283fd11b629fc20f845908ca27b44db855917c2023c2778b7a936f156452448db8bb6009446d40b3809e02ca46dc3fd258e236c4db83fd140a28240f591050bde282c047843313760a22505c69117cd28263488c18940b1a4452649b78d222b0246dc8db0cb215645028a09011e10d4219846f141607ac88282890bde26da505c67b0cf213641ee83f3176528265ef8be103d6441417f85ef05c216b41128af8940b15645238a49220a17bc2d6820d044a28944f4c2e121ad271e2f789bb88de26de160863891b7285c5538ab9011e155c88285ef0bf62aec219921b08de2a64320c6390b5a08cc1fa45db851649bc96380250bb626dc46d89e9137619045028a7f083e116423289ed0d22282c507865b0d22283c595867a8c8307ac1c986410d22283a320c57d0c822cac25b48db851649bc2ed92c707fa236c53f841f08b211944f686911e26156450648db804a0a2c93785db1e2627041fe89c711b61a4450449c98bde2d024e3c69113d5270634889bc936f4b1c1fe89b71392270453f841f08b211944f68559138d27061fe89c91382271446dc3931b6a10d413f8d5e8bb70a2c01285db11b61a4477f8bfd142629b2400c3831001236e1fe8a1f15b21a4446d8ae29427023c722815f24d927b672f85ad045618e23fec1e51cbd176e2ed828b004a1ff2477c49502be14723feceff0ffa04bc348926d02be3914047886b16e51ff609786778d2249b45be8a328bb70a2c01286770ffa1a445598a210bb62a523fec7fd11b70ff446d808f086611bc2c085890bbe07948fb863891b72a1427592b08ffb1ff450945598ab217ec2eb47fd89d606dc2a5852d143119de33b802507fa1ff446d8393086a023c3488a2091b71a4455947fd8d222b7233bc28b004a0ff44f6834111b619dc1c99105054e10d46af808f011a073c8c0901e8cef236c1fe89ed00fa2854542824d220a17f43fe861f24da057c27581b70a9615442998dd90cee03a42e2873291b72a345568a1d0bb7023c277d26d02be3762145c0252162301c14584ef158a09241fe8db524fe27bc5bc817116b2065a277c28b004a42c4603824911b6176c2498249258e0ff427748db87fa009412490b1180e0a2c47745db94962f8c91d8c1489df36d446d85db182617bc2d6428b804a42c4603927f0926092496383fd0d220a2c78984ef1e4e283a277cdb50bba176c50485530ab217bc0b88c590b66192c28e428b804a1a448588c0704920ff4277828b174236d45cc428b804a13bc34890b1180e092496383fd05162b5c5368bfd2476317256bc1b707fa09246da812f02fe49fc93481c70d22345c533808f17e90a2e1458ad91b6a176c2ee8ad70bde154c954523b83d6023c14344ef804a42c46038eff049205fc1fe84ee93db05fc4f650b1805a00bc93b4ad9943e) (ReplayFast.packedGroup 6 0x285e3e28bf118a2312c5c88a5b08ee285a58cc2ef10f63084461c5810ac6230c3b34b07960e1f1458c830318552c1e6078a83160d20f61ad883d06ad2c8e3308bc0916b1d9c29688b491b72c6459388db16453116622918896f30bbc3368a1d00622de277bd0ef0b060b7c9474c4f8be619943444ae38be61a22505d16718852816231841e8ba31f44012c5d1004a2b540dc8ab7115e2b0a012c1b90ba24acc5608025156612645719077214117460128a050ba2314c8c59215189d087e10f85ae8ba3282c2e8880909b6467c5f645d19416223c3e2815f21de0bbc8cf85d0911f33dc5fe8ef70a56223a505c1b918462f9c1ff8a0a940b4acc50284eb0cf618fc96482fe971f462c5c74befa3162fba502c1b9140948ee0af87c4a43706ec1b845d197fa2c0473e86650a560b8428585d10d1143fe87f87c4a42304ac4bf5209832a066407c80ae8c5317cc31451f787fe3c1a8f1c2030b1137662c085638ac615846ec4c21803a02945f14a9989d22bda50aca1518411fee3fd8aa509d22b023fdd29109e62a62012c0250ff6472629e845d081610e28d8c081010e033406b91c8a32f020c00f8eea9e1b41ec786854520fd2de601684af16f1460617a8354a2974a84722899309ca302a407c80f1dff3bfc6ec487b810600a450e4025837214e443d8693004a46fa43dc53910f6036a89bc1470655036e06d910b8ac2160206dcbe30102029404f91370872124406d910aa26f2f8c0528081159e442e5168dd890f706e4012843f010202942c085630ac23764029916710f52a5e23b8479152d43fe0af90ef943a203c1ad50e995aa138c56150b18a4e152283bc527159941562d785a90446186280fc52d0a562b0a7eccab115a62dec5704eff81b209c2777c52b0bf60ffc83b4eeb86ae0d6404282f49d1f020c04283589d0b26942728c2e9c8b13dc27184f312e538860e491d49bb30bd4019816d1439312662490430a8e3bba624c5430a823baa609c5451fb1304677690410a8a412217ac2f505ee00ca1d3c195074e0662603c52721412f8e95b843e97bf03f42484bb3894a49440b88b8d8a422df6231853c96f70ffc73e4b7985ea158c32a4b6b87fe48625b2c4f51d552d8e6158b598a5a13842a44b53a52a143a5a3c5f30d1d2cb6330868c965713dc4ca4b1b8cde08942ae85aa962f14b45c04b118b021f3e3e7858895bb13642634adb88c614ea096cc4d162e30a42f9866502590a1e143808903312b660d4819495af193c2d54ab989b629262968548942f17dc316c2c50c59285660788db1835280e29690ee93df0a04182497b8cc217dc09648db8a5632aa3fec8db142a1ff246dc227004a285434883fd1406285c34883fd094e109423f8a03219e3b0446d897a910b11648f146418a0612fa2d9c61d0c71089e34882268a2714ac5a94227942a1ff4442822718ee009495e92c2844f22140128641142a2b3c04383fd098a194c253842501ba11fc54390930b66089c1b389ee844f129c21284650ca6125486783fd044e144c4f28db48b67285401284a7084a119432984950c82433c2d99215044e2b122d9ca150c820ff452485b306b6057c289c51315712b166248a8316412ae62ac8c4e9493156462c4885804a285452483fd1b6a09244424a49942a009452492b9110b22142624a498c8228541fe8a491892422461b4aad8a561a32548c4930315089e327864b044d2a1e0528440943b0d6c1ab82b504e1190650a86410ff9284623985489403191490847fd88460e0c26280248c8328040128a150ffa19642ab90cf07fa15642eb85ef1422120c3208e85170928465b2867a8ffb0ff488285ef098a129c212847f0ff9221632984a9110928060128a15140228449598b8c8bbb17741ac4a118cb22842500ca15004a280486784c5094e109423f8a869403280453f842508ca1ff2508cf03143916ce53f8b111421089e11385b28bbb09242ee4a878cb219ec26c84e309e60fcc5df4a8587c60f741e8905494db19441aa4a4b88821a8c1fa4a49940229fc220842501ba034c50880ab00320dba523c5c50cf128b62b181f50b0516c62d8867a944b422c2d64a21811e376250fc2ef06be0d5250bca171d81287633d8a1789b2130250acf6b004b1a440124a1385de19b432a4a11901e09c2428c64d0b5d062e1b38354804b062c01283fd10a23044505d08918152826177835c940b3b0427b898a93e7138c60249f1893e302a4f7ce2106a927b639d872483171a440c549b787260e445d4418b831600941fe89d7168d062e34880250316433c53f842508ca108c23f89ed07fa3c4c4db49e582be09241ad465b8cb619ea477c5fb10d719843444687871a13a467b418b831600941fe89e513de126478988ef0aae44146da82490a1a369c343815f10d6191a4f7d0cf07fa3c4c52f88ef03d644142f785fb189e46242d68225163527964eb8f1315a9075e0f59090831700940c581d6939f120c63b41d7a29610820c5c1d703160b5c90749c184e20d524dbc55913ae313a477c9d7189122160bb835a90d70b7c1ad48138c9a19442d4436f82ee3a3c1ac428b8e2e1c92096c52d0d1104661709136804b1a44012812d02320a2c2058087115605c4937851d0ca60d5c15a827100460dbc06f42898bde18e208cc691051204b41fe81191846156490a8c1e8233)) (q (ReplayFast.packedGroup 6 0x174c7924b0786622bf608f865495cb0f341f38cd695c317b4305826e95b30bac176803295a70bc4179803295a3016491e4acf9fc2151c76b4ac986ca0cb2461cb5f0bf62d7226ec4dd11852b0e054843c95332a645854433a40610ca55ecb45169e2cfc3438b389043196441044e988e613a2558c4ad0a392a8e5588473154513a61c684e920b92abe0fe829892c3157c95548c391862dfa26ec96109ba2584278896292c32dd4273896091872e2c26f896c844f230c1134a5b82e21482529c271056e0aac31c4a4581a20d9a4f8c245227208fa47fc5b918c923361ff8bec91630abc1b3462b872618aa410c6630cca2c52315c39117590a1e24c89f0841316d42f8862a804b0a1c47f80250412317445884e3186508264108bb304120a1c012865d184e14ac73e8b7b1d822b941fe8beb09e630d48df8bbe90f713ac79047d18a4e296c8b842878fa20a1c40fc65309891f4640f8209050e0bbc16f87d110f6233240fc209050e0ba447f881f1d8115a631390fc843f15a410f4a2782e20d5a143c20925660a1a322c2ff02be191428748cd9cb2197c51348b19d82082240fc4e325122ad2143c2871766082455b8ec0850f082432c881f050e19ec27184eb18010a1e104817106b609241438ec110f7138c2758a44850f05c4143481f8412207c47f887b21d23b0243dc209103e05c41ad824921d6149445889d4903f207c410c2091e26294a40fc309061643440af88cd104221ec19b81ff03e62af432f9171103e2aba55ec4d909c613dc260877b21252086466830b21a205c41848ab7066e0c2c868817110f6197c4108aae956f138c59548cd861623fc43d88cd155f07fc0f99272955707cc0ff8032954f19bc1128567076a16ba529c20914a63b02550c367057a0ae42d648b19162147a104c8ff22ce0824870899e953b459c58a4a8b8a5a30ba531c52b134918ae8f3862b04f6223a52ec5ef0bb1296e0af8ad90a95296616d84890c71294e27b929a949f0e4c1c88baa946302940cd4a1b85c2463a50bc3ff1b69268e26d8352932b459c87089948c7b18f428749a189ca15224c4c4ed02564a5a4bac52b0d1d24de19e868491ff0e9c0af86910ba224dc4ba88ff14aa45c452e48ff91fe26248b88b4714a5262647f89291316293a4baca2f22e228c249bc3a702be17443488975126e26044c489a3185a262e0dd84e50a952606295852d185924de4c089371313311c2874937858a486c4ca893713412606162921b11c525d6348897511b626048b8850f170e18f45714981970224dc5c84975971245c45c949378cc62b8a47fc52b23810a1e0f5828691c714ac296899491b714ac58b48d98be60b147ed48b187fa36d2451c40b0a792276274839119ed223e2ab85d8901f136c86a480980c6475a3e8c1eb05fd1f3e2dc87e48ecf04ac8f7467d94c60b145ca462d85c2127c8c74563816a4712219c80f175e13944b840258ba20092104d167171507de2a28432825b047c0a240db858a486a06cc3fd21e900960dc80d90ce6009410492b31e26228a06cc0db025a07dc61080d90cfa00920fbc0db03ee06e46118c531012223a0fbc12d03ee2b4446c820883ef1a440dc812d0f9e2abc55e8ae108ee24dc56484ed2161036e06d812d03ee308406c856283ef036c0fb85638fa200920fbc12d0f9e2aac0fb869115a507de2f98477143618b454540db81b604b40fb8c2101b20094349848308722b3c10440d9962216042c4808302da15842b180d9203e1d9a0fbc1b903ee009444e88b1041122760fb80250a56126410490a1113907de09681b90f9e236c34881f691b7126487f82ef11b61a447ec48db8a5642846278a728f9f0ba43e748c388c610823e7c33d1c7d0ce622c842081b70ce406d802503724a9c104467d91fe082219cc0db004a1f3c33e83388fa3238c104467d80a60826174820910f6376226bd1090e3d0ce67898bc883ef2a9c55b8abd07fe19f206dc3390d22036a06cc1f701b2428a19cc1b90672135c5ee8ba316da14ac40787c51301135e19c87d1174a13a426b8be88fa30ce409687cf0a56438c87f82ef14e51f3e17490fe8f8b06ec2a5433983721f3c3e287d108e6230a06cc33901b1230e407921f0a91203e27084f513111f465db83ff24321a445dc47c5837204b43e882e921de057c3e287ce81b30ba443d80331dfe03641b392808f9f06e440787cf16ed203e40788c28413082418548c392ea2d9c27681bb0a9622d62968bbc901f06e409687d1071a11cc2748b6305d221ec25b8495092e0c2c10480530ac61954335918b18511f463e8880f157a0ffc348867c901f1a1c5bd8aa08fa32adc54e84e909ae2b0a096c2fb02591f3e5d8898b08e62d92096c7d1025917460b883a6825b485446187cf0ba2203c45a88db231604b250ac5f31681236e73e852b07fe23bc8718afc916b06e45bc815f116a2fbc5c7918b189a29642f984770c5922d673e852b0f8a0ffc4778be0901f308445a8b110106442c2c0880f0ca2158c1aa80d906cd22d62e882ef21de057c43d8c2111b6160445a856291b70bbc43d852b0ece158c28784951425230e34885d08f9f17440dc87cf11861574583815f1ded230e2e8855d1e06284a3e7c6910372296c4618a15142e236c0af87cf1889230e6108b110106230a52dc69103722c645bc815f142a) (ReplayFast.packedGroup 6 0x3f6e566812b133d2b7e4d8812b15bd3f6607d819a988f011c6234fcd8aca17a2583c24925990cc61988b07028d3eb6132835a9eef0f047224f4f882649c2733c33f047d00267bb8f7b1e9e00246b64023854e0a9414f8f52803700c401480230036460207bc04b01ed2eb62b28bac9aab3eb47338d549f73181c3824fad830e35527c6cfdd0b263d527c3cc3d1362137c60f4f8388aa49d259ac25316660ffc59a4f8184fe10b44924f75856e09da31ec52b0c7a1a227b3c38f0af139ae6ac8f8120c6165c83c4d599ab23dd42c78f829ab3164c2c890649a87350c0c281811ab1350e6a181871cd537166e28d269b9334b46e481831bb537166eb81831b8935566aa81811a7d399e0c28e669e6b23ac3f881eb10313c9615e86189e43077c13740cb86a2032a78fccff0a1233e278cc50702ed3c4e01b80689e0b023c4974f0380fa01ec69d4c498296348235dc71b0d75277e62485931e6a15dc80e4917922e06ec4ef4c499e3215dc7b34c119892304277fc0ff03913a76230837d238939662c8922f0dfa1d042e44b4f801a29060099102947f14b4488ca3f037606dc4884a3f92c606c44ed49ed93da181251dc45708961522250d1250d3612845a74a2388261482492ca231486249472c8a3a924b28ec5118925148528e6222847a944728ec51c8303144528e619d8691148228e451a85c30b7a28f490a8a3e94731a4451d8e9d147213ec3428ef78c9612fa74ec52d0cc6290426d8cdc9cfb459c51d4e3f867a08047d6492589ce2492719c64f0a3a14841c28a049c63118c20e4dd9844a19bc2b285aa9b6f106c28d4cfd8de608fa67bc4371f7133762a486210d111cbe2cb85911ffd09761358261004909660418107224d025e1bd844d00b601fc0d186c70dd61cc48a186b5080209640b08096812b03d48d340098ba60a8c228842b001209f400380050806096c8bc872e801310ac13e85d3054603d42288009012a1acc8aa872904ba05842024cd780aa460a649c0f5059611ec39c87108c7f00e4088818101d6059c31f8068991310a49254c8188a648c263dc447099a48c2629c10300ba46a2628c44d06f60ea2626c111033a059a365c0390d95312e0d391de988f0dd41e284b5072d31162f1928c9867082c1204c2f81da01aa42ac5651c751dee8b3877b22ce438442a4c2d829a055c7194b1188aa07345884c2b87fa179a610c3c920bd304e32886490661303e71d826914d92fbe1518fcc9503052c5404b4b815210fa09cc05702712d0e02b911e9623165c89a8d5a9503067c5a749ef87b600f4034477193de0dc2279c1fd1cbd12e6083915e863b126409484b8819f15748f94053a15213cc02980a903fa2d0a029c1b900a5017e0408087087d014e282831d00ba017c06781c9254e2d2c02984eb0ee10c7627991e3145a16043278561063a220c01991c91561220e04180870a410c7627992150b0215846108a99145a157c13a86490ca2162428291e3084e187c2b88be3010200cc8a58c2b1502220c21c847f0a0a48ac8a58b8f185614e4086817f063a3fc466e8ffb2022401474e803d06ea14240d2816707321c6c374431d8a72452c2828b11063a2fbc8244b8f87a633f2588c22d0a72452c2828c0f168e304c58848838b02157c4fd8b8f01ba220a540ca9909e6141490a85890b021584610855f17c648ac8a58c2b0a7228b413a86490ca2109c30f811b0322303c5ae836523a203741108a8111c62c42615c33f184f0d8c7f14c219f6e0bf421c4c13a2962fba588cfbf1f0e0a945884c0f865e08b419a42d385a6183431c4b119f7e41b4840907f1f0e41d42c9837b16212fbe7608a8a97d7192c3268124972b0b4c30586389103020c04280d51d9a465a279c8a509e503de07b80ae89e7485451684f323da3eec44091e324e522060298880910716242c0822b046e2faa440c8832316220258bc23106692b263288649065d16ce10e81e289e73eec8f1921509e62b245f8819b01a216ca564c0af1f662e52279c5810c9219442c48a9905a608ac11b8ac90b0215842c481e5242a478c5168a991f763c0c279463f8dc61aa2279c4f30c7e2c6458b90c10a7918fe5f786590c7d30062d1865497e307240cd4bef8cf618fa3fdc66f0b5d13ce3fd918909e52a667dd802489e713cc54c4beb8ca219245644be981a207222d9d225074a16ca5f0c03302da3baa5eec29905360b4413b4bbd84a60a0a5d8cc831942322463d4baf894e13125d6c6070bd12eae84e8a24974b1afc0e44a37810602141ad463f8c7e28da5d1cf8d23fe3c725cad2230c712e4e6b28f8f1aee0a0478f4b91a1e6065a5c7ca7f08462e062128b7b88fe4a625bcc6d90a3d2ac60b78ab096ef0aac1394b6d8a7a147a5b3c2ab056217a25b2cc131da11bc602186f096c7075413a4b5f85d20c22466cc2f119a31023b8cb5d0ee1161621185610b092d7655e8ddb190205446db4b4f821e050255ec6871926055c718468782960534654463f8d0e14ac55e868d0c7e19848c38c6294bf0ad413b46879486297c3438a4c95e30e0c20e4ad5828e0cc2545c52b151528de56a9159169d13ce2798af08d0f1a1c51b4b47857a187259cc6651e092cae2078438964f0bf41dc8638963312b40b78b17140a148258bc51b0a3a107c0b790c095e32bc42758af695a719bc56986549623))) (q (q (ReplayFast.packedGroup 6 0x3340408085095d148e06a80cd0102021434884af955e0b7212acf450b263e5204bc08d0bb6007a046c01f011a025c12a82391cbd09562578e5f04560952257ce5f046e334a1aeccc50b2632ca04bc01f019a0354257808d05ba0d7404b869110d112be00f8081010a2aba1aec081010a2abc11c823d01aa033416e85830ca20d7434880d506c200a41148f8d11f10d7606a808501060d9c1ae42579a8a371212ac0d5010a020c291924c811b023404bc0d506cd023600f83ad010e020403b8085010612bc411875712023a3c8dc884919ca326c6618c7119ce3334645825504a6095c073844d06f6068c08a80970d861be41ff9117011a059a434c0d5005223e41148ce50b2632da411c01f095e0eb443488230d222262411c0d5003e0eb406b861d005208a44118cba9133035406b861d11e623b42f98cea90d30eb406b80d522e2384a411c59318d512be2578e8f1046226443448d5810202145c94899875a035c06a80870102021401480830d220a5c29e86190a3e384c1148899111a1f9c84687e09133021478f88f30e5a23f2446c085058a23547e5852b11b921a64118e8f075a035c06a80870102021404188430d220a5c29e8619108e1f5428f919511b1208e747882b0ade1f5c1d6886f01ae035404380850d2221cc6f888d4895f035401484af045208bc72f44af8ade1fc41d68901104e208c47c84af240221222b7c081010a47c201acf530b263f4200fc0d5005200d4434801f0ade23e4114888d1132208e04080851f1a08ec411489981aa0d840408017010a00a47b98899052e082a44ccf731ccd223600f88eb0ade23e42da890301aa00a4114823905ae08f47c683611ee63cd479485931e2d15be00f856f01aa02040428083249a0da42918f73046a08cc11782950fe23cd478e8f2304fa358a428c0d506c115be0428827010215bc119822f10470a545c987f08adf27242d645238c9a4992257c08501060d7492c8850803f1a4400f42f99a3215dc692401f810e020c00f864b05f2148467f42f9803e021c32580830a46481c335805f0c26226200fc0d701aa021c0428083003e37c42f5853d191a147c44c801701aa0be406b8087003e02146f885eb019a059482a822f0ca20c1c03a80d506ce13ec8f690dd1be90be600f80d701aa03340408017010a020c11e823b067a08d414a807502ca0b2427d83f11dfe064c86e82f9104647bc40642f9810e020421d80851cd6223486c8de51bde34ac7c08e0c803f03541b380d7003e033404380810056009c00b80850052020c342833d046a01d40b282c90a7a3bac2f5851f05f215bc32a84af21ea2262434c03510d21a4433680d701aa021c042808306761a146f8853d0bd6147c6428c8d1133224446b888d911a16d444c48d7810e235c47e8eef11c1235e2da88e716d6234a448c8f311da235c5b58890991b021c040843d07e246c2642c22502c928de440884890d321dc87087948e5b17ec7d3433585ae0a52045c0d502720d9201ac08b01ae03540438085006a21a447c836519ce1a4430d83350e5921a667c858f21ed00d601a813985de28da01ac08b19f203546358593006a21a4476813906ce3a3a09cc0d506d204e2434c087010a17aa01ac0d5005208a406b8087010201dc04280830c3a173c39180350ca21134926886906da31c464d8cc3033a03941528e6c98d70354014822901ae02140418c6b0c3a1c8c328924d196d31ae06a80290452021c65e808509aa33042c7872d8bd623b2391c087010a17b209cc0d501ae02142e7861d066a04e226accb30ba6330219accc30ba633aa09cc08719cd022e06a80850106022c09c864d0cde493209cc08b01aa0214041813902ca13542d486510669135609c80d701aa021c0428df082cb035c06a8164827304e467c8691119e1354269868c866b0894926413981ae14f409c8027028d04e62c58cf9010e020c6428c95191e1424229837b02721004396913d07560f1c6464139992a021c6478083190a14240408c6b0856324409c91fd11c904e606b80cd084e1a44247408b99f20cd465791b90b16021c0408077010a020c6388ce71936330c09c8c8b011633a209cc0d70a79022e0d1811506f6113426985090e9244c48be871f0e461b8c39590c31266059c200814104aa095c045808d0271359606a80cd01020214123829905b932be335833b231d0cd606b80d5019a32bc3378334995f334c2c58cf9067e021c673837b089a0214661808118e2209c17d91b90f2a322c09e83b10e3e1c9435291071a1e32dc1168231195e359402081cf03d9463e11285af0ca20cb219ac2250b5e194489783349ee702140418f72a30744c48d189329e3f1fb447e8253108d33fe06b853e99f3327406b853d19fe14b44674c9d810632740428cc5010e33e406b80d50d2237c429e851f1a0617ac78f85d311b932ee6818591197545c63488618a28713ec26351358482449e915829aa23f00bc255817582ea148287fc2af01bd43d690e84a717c50eb60428087075943be134922d053203ec05650e983f20a4a858c5c308e9428e14686a2a103103421c4643857a17a210bc1cd042d0bfe32182fea0ff073415091b2a0f31ad4432507781420a6a83ad1a500d941b638e8714a0cb041414d506381de27ba80fc7fd0a35401649d81eb135527364fb812b1399) (ReplayFast.packedGroup 6 0xc74173875d09e21eba18ed1f511590b9e14a8dbd075a035c06a80810106174c6e5830503ca397c30e424f8012025c1274295810e020404187071b8d093e17d80810106064c86e85b08387002412785bb03860a548f685b105ce049c90a878685cf48543de42958386002412785c1012e1e042d880810106049c0c987b8838700243398add03864972128c78109e2229a127c0090f1a094404b82950102020c0c9824e852b16c400442558012205c2e085bb10164854406425189ce232a127c78d024e1f22126c4f71d81022e00b80290115092e00488630b8221ca0e1c4e709e22282004c009038623941258795239e22cc27680cd10ee07240dd80810106064c6ed81290f99092e8e785008387002406681c31c421f320e1c50700121e5406b80cd0102020c0bf81b1038614ec2958d611ce606146ee408b85ae082a01bc0d7010e020c5b640098012035c01591c50012035c01583b7003e00dc04580870102035c0138147019a072427d84d90106066c19e853d0a3e439c125824d0eba1ec48fd879e849b03541b291ca849714b447188b90f620c74450408b8cd624da01bd143003e022c06681c90102020c0c990dd006e092c171879d036e36f41a18dba84971fd441a8831246e1daa045c7f910b212bc3b74037819a0724040808303264374180880510ce200a011c1bb14f1007e0158017110100260118009003e21dc0118f7301aa0d940118009003e035c0668795039206ec467853d1699007e173833701ae0354066866d011644bc1974009803e0354014822900463dcc004806501060d84125803704aa033404080830392064c8cd87cc806f03540148229019a00da125c0d50046007c01482290012019406688f9006f0cf4121824503f200d634882dc803f008c7b9800900ca035c06a80870106162c01a833d003e08941b386911bc614f46b286190a3e07e41158037108621bc3f4888d11f900de01b882b106a211c3ea852d11b100de06a8367006e094c3f085350fb900de04080851aee00dc0718087010a3e7c6538f9c806b00240328023006a3dcc0408085239a46e4413884900aa035406680870102021404187f110a221dc126890305ba0b147468f8f1f8a36147e38e3d049e092c226837b01c600dc72d424d810a2eb49008900806b3dcc424833705ce08943dd87fb048a090c3f88565058207945de890080470024011887706ba002401188190102021401a824d02720b5c2918848849b0d740048023103200ac00b824d0cde089491c8f3522b228da126c009004623e40048023010e02148c589010bd617bc87b403586ba0024011805500ca035c06a80cd010e0204042808312060a543f882dd058a15a447c85b511d60eb448086170be23f5c7e88f931d2a362401a844d06f6094c126825101c600dc72d88491c820c945044569802e00a43378225247230ca14ac00900460d7409c884910320204042836b22b20b040f282948a47474c14a44d59be217aa1aec00900462064413879523da47ac3e641659dae05447214023804605948f680d5019a07041b38027028a0d740418e27239605343ae435d8106370212acea10b2639e20b2c02301ae03540438085010619b419d86910116463c6f8853d0bd6147c12a8165238e23b212ac08311c214ac7534165810617dc7544023a3da008a04bc0cd039102361ea8c98804703340e080d701aa033404b90dd225e473c040808304aa13ec01181650eba02343b94165810e05340ab8c2d1c5e38b4284816484ab01941ae815b1579025e01380d504aa4aec0a28367012d0d7606a808101061d7495d83671cd1095604380810106095412b870707aa0d743b984fb0efa219c3bc435d8102009c041835d028e20146418dad067604f43f9435d87aa0d7442584fb10b212be91b885286bb03540408029035e345c6e880e3006e0cec653858b0b2608a46e642558f3a09543d1813923de1e7a12ac34101aa009c12a814506c2025a12ac33b011637d20b2c3d510fd025e040919b1ba636cc0a8875c811b0f5412b402381ae473c29b401f8cd61a440b2400984aa025c046801f075a035c0438083095e19b419d86910d0a14f428f813900be22441d6856f0106021c28f805f0046035c06a83650012185c2b484d50106021c28f83ad1e3e148c33085f706b915a62a9858d0b0608bc64e4523875a017c011435d8102020c285835d1aa209f474a450b9072094c46e435d81aa0d94043835d1056210c29588d886bb0d0c285903e80471fa43f687e116d62492004c083010e147c06b80d50c2e03340408077010a0914646848f112235641ae8023001200d4291805b0b26113473f8d731f163e14073827d034a15a2291c08100ee020c7bd8ead1b4a41cc835805901ce09f40d2844f0ad10026042835d010e356404080830b22163c0048e7a86bb0d742c8858f1e8d12be00f82550ade025c1d680d701aa240447c87f10a462124129861d095d148e09c808c89ab0214661822f11a912be06a808506ca1cb21aecfb10b263d2a12ac097003e0eb404280830a46240447c84af05ae1fc41ae85830ca20d6c424825309aa08cc11e825489ab035c06a8085198a163c30e8cca86bb007c0468523012e12bc16b87f111f20eb448080d7010e0214041822b04720d74129884914122d1c6ac85fb09aa164c68144af81aa)) (q (ReplayFast.packedGroup 6 0x189443c40c580fa1694693805b1a62038406980d1019a0314634810301fe1e7c6958d171a3e111c313829f04f61e0487e40c5839e07942d28d271a62038401d83d500d61a9c35480c50d4a347c13d82f903dd03160848d2b018a111c2258d270b4a34ca062c1051a2e042469580e10daa1c742c5807d0b92349c3a680110f8603141538d231a6616742d187cd1a26054409f830f23191f3619281450f93047457e47c380aa446c3a28d13033a34546918325071517260848d2b007634c41f3876b0b16079435386af22221c5c3e18d1b0b4a34cc69883e70c420be42e447c3839e0a948d947bd8a7a34ba3dcc44b1a461ed68c68d328f631c74384909b0de6349c2c583af07aa34c23d7c44b1a551eae2f18e168f4f34841168d188f47163468c479f80ba040406f479d85420a9468f919d1a391e6622f853c8f2b33643c6c4470892349c09b8d2e8f130df48524787807a3492190cd210642344a3c0c19f033a1dfe68992851a291df61d587798b2634c229dc1a7034a14ec689477581fe3364634875700761daa3b9c1451a25176e22985db1a5d1dae077806a8ecb347c11e8d208ec3164c8d9475d800e34c23abc3c31a491d0e15b84650bc61872165c27b05951cfe1908d208e5b163c69282f9078e3f3c14585c88e23158c693470986363482383c07d1cd91af668e8d051a29196e07a82a9079e3e0a30ac4a30be3002469845db889a111c6948d2b010e314a2ddc517219d0d36187836684e7188c2c882a1069a01f403d800b1a3a34547d491b306a20ad413c86fd04e61c4c2e78604869b0a8402c91030d8a43f40e581d10e7609e468e860511ee42fc2e7834d14390b9e2c8831105cd16c623080630b2242cc68e81d11a1e3ea4888827b0d4e3464692870b18d2163611d8d208623000400583108a5f01fc22286bc826f119c29e409599a246ca003c09517de163c1e682a30c4a03d4223805b000e0eac392913d0e2e1cec2e485cd026e37ec29786c0800f189415180f50b1e0f34223805b001a001c1d78725227a1c5c36085cd0a5f14cc8754007801a0a8c07a844700b6001c360852f1b71001e0098007001a189415180f5012a0b2c13c858f079a111c02d915122a61cfc03591b30b9a31a468d822f1a3209ec68e84930b9e04dc38986c7035a14bc271854a812b163c1e682a3088e1c343848711227a1d0c39c8fcf075e04dc04a837306f614b42e784271a52281469745699a3e0a8c07a83cf1f06346c2b4856f845a34822b4cd1f1a62163c1e7862501ea346401d806b18fa1abc38b865d0b9905a622384551a5634cc25185df090e05a229dc38b1a29148e00486210c4634ac68f82af0ea1142e04e819a89e30b5c87444e79aaa36fa25dc615048d12be0aa815b02ba36ba1d6cb7f13c604bc54a435d86ba38542168d2a86bb10bc2148d28868703bc6b3831c866b0dd47e7431d885228e2173c2a90d79022e0458298852b068c86191170282149c0b34255a2d611ea128c0110751093e0dd8944849714ec01b80de83af198c59141c3879e0f0c67a416187b2419a04bc225048900260e18097049605840048f73108e16ec067883e812f025c0e1c1610386095204bc0970682092c1d68161001208140eb85bb019e020404181930f7a23b46e787e684970584004824f0b8247b43e4878d049606be0d7836c849f002445e878083af020404181930f923c7c6de4161812e475404b81c300120584127879d239e200c0eb8764849f025c7b9824f04a20cdc87341d7a39e19cc040808303ad094606a83612395075e27881d6849f05848e787af001222bc3d8416180be0944127829502c20c747b987d710de2174427886323ba20aa0b0c09700be094412782951ee6021c041831d06ba058473e87e90fc21d8419a87d482c30584257834282c30214041888b105e1dd41738161035e3992257c0810106023c25d84af0f12210c0d781611a6d12ee04080850efe142c0d78d52895f023c043808123ba0ffc3b581af1ab90d763da87a30f721eac3e191dd0f310d0e043808311a620ec3c088e7066b05840d783ff1cdd0c76040808523990a560048087010a17ac2f790f8849f094402f81c3012e0024042880b049e16dc5d6880c84a3017c0e18097075a093c1d6805f012e021c0428f73040a094414a875d0f461eac3e1879904a60ffc76381bb0f4d0a567b98097010e020c14a8e7d0fd21d843ea83ff02c206c473742959ee6025c0438081052a0b9c047831d0ed6210c1ff81b11ab90c7604b8081010605841298d3703621e22173c82f04a6225214acf73010a020c14a882f0eea05840d88e64852b021c04080850106023c6bd8d3b07fe058442142519ee60204042877f0f6a222c3f0808f0a1606c46a9424f900e1e743ff881107fe09420ebc501195a37220e1c1c3012e093c8e781d704a20b9c02f829485cf075c0938009049e2b742d84295801202143bf877507fe1e241d6831c84a3021c04080830e0e0a5473781871a8d075e04b800903ae47543ae84e70f61075e04b80090102020c0eb81932122196c0f28e5f0f79075e0e180970102020c0c98009010202143dc81d721221e640f28334849f0bec17380970102020c0c990dd0012093c128830105c60b8425d88310272207218ec781175a16dc3c342e7849e002404b82fb075a0204041819321ba) (ReplayFast.packedGroup 6 0xabc15a8d1f1a3a1fc438341419a460d7417380bb0e7e344c77f8d17033e050430e8d2b0fda162c690823d0476347c68c8d3118de09cc03d8d331a2a16842cd90da8283162c1578223056a347c68d8d1d0fe2168a05dc1410176348a1aec5cd1a3502ee05d8c69088600bc010802706ba037c15e8d33214a1eba1aec07302060d7469584491a5d050605d8c691dfe345c173858b0e7e344c00c880502a6312403a8d2d047a08d411d81030fc2347c68d8d191a56203469940bb88861cfc6898021004e02ec85d81510fc2345c6998d23057a1e5406f40bb828202ec221802f0f550506000830f02821ee469547bda31a348a0a0c02f08860434063873f1a261a9c36a8141076e0fac69684cb0f791cc601080270e610b9e01782e723891cc673a8d228e1700f43f6834308f634a421387768dbb0d4468e42e780020c3c39f8d13018a0434017802d01ba110c233846108b611a41148d2f1a5234ac6998d1b034e01fc3f686dd20560eec68983c1100a0b9c63446dd88b634ac3f6873f1a26015c22184671a5e069c06284611a5201fc3a286a7000200bc09e84cb077634b41f7813f9a4a27bc63440018002119c697873f1a26110c0d3845b1a561fb408680c508c234a403f852d229d000601783b7027e430c356880318d21b7468d80011a3e1c2c692400180020ab440887308dbb200c634813f21861ab436e91070782031441a88311a3e02ec00048039dfe0fb41f78d17100634aa418c3c1018a20c40354835985e20c60028212827f1cfc689813f034e1ef2417c1d11a6504fe69183c10e7e344c062810d005e0084013813f100a4714634858b217605441f58d171a4234946958d31250e00f43f6878d1a3e20bc3138d1b19ae169418d8639104920be1889120900b3bfc1f788051a2d000640b873f1a2603140868021004e037c3a8879f01c204146958c691a2e05440cf813f1686430c00086ad101601a2415c2311a351cc63988d32904f119c2308d2f0a1234a2385c70b1a61208e699881d857a348a40bc2af1a451f5e15c8d228f471fc42cb8c6f0f450b9e1738d308f5701bc1e083b683a30744698477d9a52162c74e473f9a4644ec690469d8042009c07087ed01be117c695461794820ec22cfc4550eba31a41e7869d075f163c69842a58b3e169c32a40c5805a0a7415286171a661df411480c51a26047408f859c818b009c14e8021018a185c699802d054a1df4114860f01be34c4303858b0e7e349c064810d0f561f5c40b8c6907aa206409e8151075e348468b8727045a1ac43ba8d18903332943de48179dfe08d4119810300e6345c68f8d2b1892189c1e6897c8faf312c3de47ab804e0a7401080c50c2e34cc01682a50efa08a430780df1a62162c39f8d27019202e436f90c30e4e1ab43ce83cd0e261ef23cecd2b19b2040c68b8c6902a20f54037477d8fce0a9239fc2a50e62185c6994731805e1f5a30bc617054918760108027020646ba062c2a5018a34cc30bc2a30b61101669782db926634a20a1c61702850316152829d021a00b4062845f08d211ac2328d2b1a4e34bc69482db04520c3c3ab84051a26134c6258617a18a3142202c02d054a0a7416d873f04510b6e06284691a4e1194694837b08d634bc22f8d2b054a0324086802f00320084013858b1a620f341d5871f0dc60b6c1a082f5126616740918d1485b703142c584651a5211ac69784691a4e0a9414e810d1a460da48c9830f0e92344a062c2a5053a0084013802d01be101413b8d1d053e347c16d80c50f4d0b6e16d8616880b009c14e8021054a00bc00c82f5080a18742cec59d180110160178341054a0a74086811f095a048c68984251a2a34a430e858b0b4a349c8c1853f1a5d0a9614e8021004e00b468d82a905420a946998d1f1a3a1df406f840504e239747fb44059a360a9468e8d23102e0d443be82a91a66101469786e98f5612b429f44059a360a9468e82a91a66178c69485cf1a46205c1a88d15068200843ce8d2b0192043428489330dd21cc486c8404902f346c69182a51d7a34723becd1b1a460a741b282a91a66119469484691a4e0dec2358d2f00421e7469582a51a3a348c064810d06820d4468a89330dca44f43ab877c8f3b0aa4699845f0f391dfe0d381a50efd14be2c8852e9023112c22a84511a56349c69480870ea1203615081cd23661bd4377846921160edc6948d2506e63224698443b8562457a0aec0eb02ba01a21dfc07d04f643f21aecd31077e0df4692880d1a5610ec1ae83d912dd20361df801d020601d2405c3db1a49201e00e8074900b054c69647ed81de03cc3f648038a8e34b23ffc3c31b511fee1de8d268ff318d424842e785520b9a3fac5650bc616aa3f9c70d22a21fa23f8c0f101da1fb668b8eff18d11fa63858d248fcf1c2469147e188aa112c2288d271a5634a43eec3eb21151c4e26983ae8b93173463445b19a3e08c61188d208a671e1c88741d180c6002406f90b3053a0ae41578d1d1a36347c0e885c9236603b437e87130d72174c2d88d288a5f0aa4233845b08c234bc6958d2907ce03bc299852e8faf16943eac46923891f361ea8593193d1f0e0828f1a8f030aec23486168e5b34941ba872c8ebb08cc3ae8d1e8b9b08d4690428b851617323a6c3e11a49172600485930b22349c8ec8d328b4701f40e8923485f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34cc0a08c731a56196c68f92252291050606880dd0a6e05bc0e340c5821a346c0a0830f1a4600046938779021a346c05d8d15018a1c1c6828d1c82830004693810d1a3605040b48d3304e61de4062810d2242346a0b4c141021a346c0008d27018a165c890800d1a5e02ec68a8021004e01fc69484630a2e432406f4141801a34bc05d8d1501ba050403f92471a5105060868d1b0e7e344c02b80c50d82454c0a08d33056e444c68e41418002349c0628597043104363eb800d1a5e02ec68a8021004e0434699846b01be348c864817306c90436086814118d2000469382310ad10506000875d1a4d04360068d2f021a02ec68a80011a4e1cfc6898057018a00840138d2b18e6117468b80df033e14dc28b8d2900fe1d14353879d1a610436010802701c21fb406f845d1a5500360b48d1b001a1fc42d8400d81763454691800d061e00b40b48d1b057208a409181210b3a341468e807d1a66162c39f8d13034e000469384d300ae0314086802120561b1c2cf87271a561c4c89882a51a52312412c8d16801b05a468d8d2305721cfc68981a70002349c26980bb1a2a048c09080c5021a00b462586df0e4e05048a7807d00fe003468e8d2907620d442c592a504521794193865482830004693869d1a660ebc0a042a5846a34c41ea8c6882d30a9468b82db1a3e000469385291a66165c39f8d13018a34840b480eb0a4505a60d384d302d10a9616d8d1f0002349c2948d330b2e205c29f82a502820c3c1b08d228a7f02ec68a816d05b638e468f452985b6347c39f8d13034e000469384d301763454062810d05621a74139914f0a520c3c68b8d23020a0d840b681c084e702ec68a802f005a01f403f8d1d04e634a2294c2db1a3e0ac434e873f1a26069c0008d2709a60314086902b02a23124291c23d18d110162f18f7486d3165c0b442db8fe20a9639f8d13034e000469384d3018a1de40b4427388ca178c13b8173084905a66778b4f076102ee0008d270e7e344c02b80c500f6068c05d8d1b04e6347c16d87f10b1605a469784d308a61b1c393861682d3348c013827300420b6c05d873f02be2fac0008d27054a113469481690b5d0a96691802704e6347c15280210fe2101406f873f1a26068c03d8057018a043437586e30a460c3c1b4834102d6141c864452380f602ec68d873f1a26068c1398d1f0fe20b6c2c580c5224109ce1398d330e7e344c0d1807b0002349c062810d0042009c158869d080a037c3cf8105021231a468b8d2b02a2111c5a1830f0f7910161398d330e7e344c0d1807b0002349c02b80c508861194235845f0d8e34a46978d2b0e4e101216dc2731a661cfc68981a300f600046938057018a347c3f885290d8e1c9c16d846508d6117c6948d2f1a5610161bd84d30eae0ea216dc4051a460c3c152815f005e006401080270a461cfc689815f04e634cc68f82a5080a0c3c691853f1a5e009c01080df0fe2068c062807b00ae14a437586e3021a488c1b485e306820b6a29fc0270042037c017801924460da417a86e906b514a62028d23061e0a941398d3302be0004693802f003200840138443089a037c69492230bc6148e1b482f52499101668f82a50176346c0008d270e7e344c0108027080a110c22385db01be3364634874f1a2d101668f87f104e634cc39f8d13034601ec0008d27018a04348a782f389a634bc173c46b0a790a9641182738176346c39f8d130346000469380c50b2e115415282731a450a960008d270176346c2cb873f1a2604340108027054a0b9c07087ed01be34ac22e84591a4634bc694852923050b9e0008d2708aa02ec68d85970e7e344c0d1807b00ae031436286c7220e1c9c17382f31a3e1e8c6ad8c69002600141d8813d22310bce39f8d130176346c69080011a4e11540d180c500f6015c36291070b2e08dc9178d1885cf000469384550e7e344c0d180c500f602ec68d859722410a960008d2708aa02ec68d85970e7e344c0d1807b018a0c3c89081418002349c39f8d13021a008401380e10fda037c695845d08b234bc3a48d2881770004693873f1a2604340108027005a02ec0a080e10fda1fc46958d1f055a464421d91ab045211646998d2f061e34a4698858f0e9105060af80bb02821cfc68981a300f6000469380c5054a34cc69082351a6231a42c7917e854b01ec39f8d130346031402b815f0176050436190c30002349c086802d057608a418782f31896049469784ad22b905060008d270e7e0084013802d088611542298d331a5e0aec11480df05e6049425690c88177057c39f800101760a94695815f1a460ae40a0873f1a260004693810d0042009c22f84b91a62037c68b879d02061a9c63486d502a22062152c22502be348c15c81410e7e344c0d1807b0002349c062859f0f690506000873f0d3a02ee5f588130b52193c09240019a461cfc689805701760b9c0a08d1b0b3634540d180c500f61684362873b0dd61b8c69885a51a66088c2c58001061e043401780190042009c291836106820bd415284ad02d6181441385cf219e14fc20245a185ce050468d82230042009c07087ed01be116c695459b8242048c1524141828231a4173858b00020c3c39f8d13005e166c69180b7034e068c09d8d2f1a2a119c6828d1d1a1e444435387aa8b37000469180c505ce162c05d834d04e7) (ReplayFast.packedGroup 6 0x267a09dc4eb253503f63258653065d03861768f3681930b849478e34818f0ff45a540bd84d217b2035c4130bd9018e21c843f00c303f4055405d8ca21924196403b81e20502007c4371f660074606400da24644ac5ea8bda8007184c30d84650bd900066918001001a346a000cd210006348c1548d33231a000c698873f1a260174634800f1a2e054400080e1007634648bd86a72222348c06480d3061e0c7c18c82170f9a162c388403b80060a8411b8d1e801f000c00081051a3e348c14f8d1d054634cc1508d1b01921cfc689805d18d2003c693803b0d4e0bcc3d8403b8002041468f800f1a4e000c1508d1b0eea1e9a007c0031a460a7c68e82a31a660a8468d87092135000e0018001148a348a001c003061e1f9c68d878d0e7e344c000805d18d234ac66c81091a2e1d3c68f40038006346c691800d8002348418d8a44800b0ba418540038e7e344c000805d18d200140a88d1719b200343538002801b348c02e8c690e7e344c002800101c20154888800d0e8a01ac0d191131a2a34741a886be801b01f403d800b1a3a345465c8212800f01ec0c64005800e347c691873f1a260004068805d18d2003400281a3033e345468b8cd9001e1a9c35891110e7200ec693865b1a664634187836522261b7201dc0010e7e344c0cf8d1719b2069c69781a31a2a0174634803b1a4a05a4385403b80021cfc689819f1a2e336402e880b18d1003e000873f1a26067c68b8cd901c2017409f4005800e347c39f8d1300020384069805d18d201543a286c122322b443539153000a01bc8d983c10742162c3fd400d8e7e344c00080e100ba31a403e807b017a347468a8cb9001d001e691873f1a260004070805d18d2041468b819f001e0c3c003807d00f61af2003c73f1a2600040828d17033e038402e853318d1000e0308d24800300046938003000e119c3bf8d2e800f0004693805d18d2000c39f8d131a46001c0d18d150106018c0d38d2f094620ba001c00d1a56001c0008d270076000c68d82a100ba31a43f88d25007a0f6c66b831100fe1df2030c03d07b61daa006c00d0002349c031845b1a62002417c400d9a66348c0008d2708b6001c02e81d118d1001e0008d2700c600ec0018d1b00ba31a43f884430e7e001c85d8d23216634740068d331a4a00f403386a71a6244442c88d0e801b00346978d230002349c0318614801b348c0008d2700c6112422b844f1a5634cc69482bd2251001e22180011a4e018c3f08d33001a34bc224844f1a5634a41f591291f6e18342484001800201840638147000d01ae187800102761dca030c05d18d200ec3f880031a360a843bc83271a61001e01d80031a360a8402e8c690fe2001c2c58d31064e114c0068d2e800f344c01d80031a360a8402e8c690fe201540038d330b2e11541b48785220644843a28005027a490a003c0071a5600ec0018d1b054201746348d310b26451469480611a3a343c88886a70fd10186318925e800f00ec0018d1b0542017463487f1079e111c3bc86968007000c1598d1d057634cc01d87f100ba31a469886230ade34643f982ca800701840018d2b225234a403580071a4d01ae0018d2b00c2116c0354007800634ac03080071a5e1174035c5f101bd001e0018d2b00c234c401d805d18d2002406f845f1a66163c151877f2289000e030803b058201746348d3100120f9c06f821902c6349c0038d3303a611ac23282291a5e34a418782310642134c0a18c5100061c9c358806a843301746348d31007600041a18d270b4a119c2308d331a5e34a41128145054a08621a1c03b000e34cc2358d2f0a8a072468b42cb853e0b2a152c1a71a25043601e83db068500ee01d8d1e80d70f3c3b5403b9a6220ac01d80090b22164c6998d270562202201dc77b105600ec699805d054a466468e810d1a1e4444353805d18d21d3402e8c690f0e01aa152c2a900ba31a422182a5064e14bc693432787aa1a5a152c05d021900ee004805d18d200841588d2b01be1fb4221846908ca349c69491850e4a441c653803b1a3208ac68d805d18d21f341a68d2282830a8c360405d8eca163469883271a66002402e81411a56040c152845b01be34641ae8d310fe207347d4827b1a3a0ad469143279a62002402e81411a56040c152845b05f10a960a08d2b020634c4004805d054a34cc22f82f9903a037a152cd271a62188c2c6872c82830d7400081411dfe345c2a28d2f054a01fc03d8d2924923452152ceff1a2e067c2c68eff1a2e151c69685451a5e1fc46988d19039a0a94693846707de0edc27f82db86fe1312152c4470b2648d2139c447078647920e9cd3308ca34a42358d2f0eae0dec03f805b0fda110c10681d303b6346468e829f04e60efc36286c10c4e45e489e8fd307520eac2ea84d10b3109ce118853a82c7347c31387f108d211846998d2904e6074c0ed8d1902c63472139c4611a52119c69784691a6608a411885c904330f9c10c4231834e0c8210cc05500fe0a8c22190d905f105a63138d308283051c689410d98d203ac68b87ed229a34aa062c3d51f9d02ee0d091688043042421d400d888614f2000c0011a4e02ec68a800d08a6113469792491a5100360068d2f00421fb43f88d2b0e62347a010c0011a4e1cfc689810d1a36003469780bb1a2a008401380c5033e345c77f82e718d2)) (q (ReplayFast.packedGroup 6 0x22865728cdb07aa3fe244ccae921c2252244acab110f10ec61d880749123034411189f0911b48045aa488b81a60b72440c04f033521fe2f991b490f328b4101803290ef034406e848e901b00244064873836e245a437ca050ff921a64548296901b20342c04487890e11fc06f408f922a260c047892a90c703dc1fd485d9d3a292a21ac435048105ae088816a89130b5c134920e8903120424480de90b30994149485386be037a428c423109f029c5f1472f887a146c04d872e865f0bbc19783568ceb09344b1453f9d8219d4339813b0ce63dac556853e8cdf11ac15880de864f19bc15782b1064d212e24b8b2e909305c4174883c908f4844552483990722bdc3329165178d210e20d85e6907320e432d865e8d0f47b43434823a3da210a0cbc0a9032d170687888470b82208a423c977212e2efa421c687098120fe307861101bd20ee09e8e4a9073250484b8af2906b0b3c16a80de885720d441c842b0852362a41ccfed085e363241acd8f200610b47f74831853e3d12417d0f3033120ae28184c6904f4a7c5e748238cba2f123bdd285074d1c263bd87088ebb1dec3ae472f8ef61cba343c77b0d0d17563bd85d4840f1dec10344358ef610d2190c77b064105363bd814c83a31dec0e8481d8ef644a2010c77b0041156e3bd855a90331dec93948178ef643fa408c77b15a520363bd8ea284971dec125480b8ef6460225cc77b097109663bd825884271dec10948098ef62f82402c77b244d200e3bd8ad88fff1dec55542f58ef60bd23fdc77b21651fe63bd92868fe71dec72e47f18ef6331a251c77b09451fb63bd8e7481bf1dec06f40338ef600ca3f4c77b21251f9e1ff905a865f4a1419747e18ef602a445f8c77169609640cc47d783d60bfa3e6c0a905311f261c992a28f7b1dec51181731de6104c1a883210bd6128c24387b9813610f23dac26914da02f23d8c65314b51ebe5b386f781f60b72035c06b06a2288a035c41300d617ac2b286f681973bcc7a7864f082601ac065851e8f572eec3158bce8f4f1dec3978db700651b9e3bd86e68e0b422c382469d813a1c2a32dc69d0cb51e8e13280a90f460e0c21f47a38ef62f841a881988f3f1dec9378ee904ca1cba3cec77b0e1609a401085ea8f2b1dec05482991f6a0b4416c81990eba11fc561840d08c6102c3ca8bdd000a1ff23cac02d04ca43ca3c6c7c9028d1e1e0fc830a8f03080471a477fa0a63dc42c990348e771cec72a477d898a194c1844779a0e2193c77947758e76394a3b9c2691e020d6432882ef231a38ea3b5c4a52129070e0e18d09184241a215bc5e70bda0adc79041c3a4aa070c68047658eca2ccc23b8b368ecb11cc23c8b3c8ec3414c81e85d31f491d7604180de8eaf3c442a3907c8e9f023c000474d84f6358a0b0c3c702c11d26830906f078641ea39fcee50c4e3b2a28ac07900fe351a0a1c51508c62bc209dc14302751cee39d84d3099640ba39dd031099a4122398c3b510251cbe25684ab00651cb678a8efd0b2e3b12392c0bd08ca38ea389c5031ef91c462b682670bd11c2e1348296824b05cc25681248e1302149334707839a1d82374c7fd1cc11b8e3718f090a823c32371c5431e191b7680d872f1ec51b6e5af90e706c51b2e441864f0e451b1e0b4891b025e24e2362c51d0c9e17a235fc64f0bcd1af61b18fe080cf00e4075815700cd1aee28083f28d3b3914272897e8d2f01f403c8d788d0f194c25384a915560c2a32dce45133e13d45e3463f8992132c727461d8c9a19442d545b384ce15b42d946178cc22ab230ac6950dda07ba302c9e11526049c4b545f188ca10722edc15318e9081e2c08ea3040e1622006c00d202517560f881fb006504a62ea89cd0252049c56045d593262474097893a8b9b173476786231e15173631386211da917264e281b71519171e6fa8ed70296390a2dfc96b036e246a2d8c18106d9077e328864d0ca6077c9528f750b5505ee090817a84fb067413e41c3879a070a2d7c40f223d15a601685688a670fac29943bf82120efa2d2c4470ffd168e2d287808b43038c789459f88b233da2cec4651889166e2648c808b330604626458d80f23c0a2b7c66b0b5515a600c8b188a7f2adc742453b80321b6a0a7c14f0d0d14ce22d83a4897712ec122452f81f2352a294c2a10ec1148e28b90bc866b0f1c19a40d98a92036428644db83aa3dd2268c5b90aaa3d9a23dc3610de60d5221dc43b18ca17ec633443b8be617dc631416582ca334a1dfc45f0ff10ec600e8f7e875f17b42f382b70c350da65678fe286c30ae4114435d8a860db21a6c44708f5010e02183970d76024a17fc2ff0af50d0e035864f14450cb61fe8e60864f01742d543218dce17b218cc3d906310c7e5278bb9071e2f9213ec1570c7d0226044827d17450c6e06881c6863310bc2bb8ba6862310bc216903685f3116420e42f382221b2a165c04f03310aee8db8b4706a90ace05a83ba801b00342e382b30b8a16fc62b42b38b8e317c2b885c711fd0a96018826f04ea0adc92242318ada01aa10cc2690531085e1c28422842716048f18ea283a7181c42a41d18c16361a0b4c169025204ac4e5416993ea049c55f414389ee050a0b1c459086e10820a8c4eb13e50536043846301bd050e27284ed181505067238dfd029a336a09fc52d185104ee09d899309b6) (ReplayFast.packedGroup 6 0x22f430983b5070e0ada35dc29907021aec24ec3b509391aee3be86da897b021c1be88ac85330a6435d8803096f18c421c420996ae2c841048a66896712f425984b6900702cc14c86bb0d26200c309866b0c26017c21c88ad08be159c82a480380be2d2c456856b054a25da35dc29910061a4414c877d1006244c24186ba92270d8c282914b1072408c81783c3078e18c48224803810e22b4208840f0c261a4c3358802870f0b9c28d4299853202cc18486530ca20e1c479d1ed1159232e06880d30c35220e30986e70bc203544c148018ad62772202ca61104625721e2cfb3074a066a14cc3c503f202cc04388ad0062101423282990526027416780de878b021c45683c51002195c2f7868a878b11941e2888307e618c445ac48f00e60fda441c3c50efa27c21e2c0b3010e22b43be801d08ca0f147d985010d22123c083819a878b02cc04388ad0efa00bc23285df0bde13fc280869107ea01cc07b83c50c26106c3f7c1c917210f1604388ad0c9a1df41fe9055083646d45a08b0313ae2c320b0c161150a0f1482f83cb20b11d265e59241179905863a4816120ba0f3482b43c587ae0f1483446ed976a49045dc457582120b7224ec37d07660eba17dc37d10250bb61da83ae856f13f48a58539151641220f6c2b705da30620bdc8bd00f20d8c17d83071e660b7c2ba804104fe073c0bd87ef145207b433286ed0c8e127434a45af917a10ec87b85ae9007159c86788ca840b091c10282428b8f14e42bb8513204916be45e843b16822c92275ca8b134d0bb61c6839117e90ade1c7839117cd08269008c5c82f728245264175917a184c4f9415582aa3f8a059cb5f0b8e293c18681ff03f20c24348817b040207e40f9827505da1944326865306c607fc0e282b7110616bc0ba880301664b1c20a9055144613ac45a815f068e25644ab89210412255245ac51d1cd2149445a8918856f23cc537893c82f71944326865306c6071415b80871006272c20d80b302f639a44848a83122523ce1b1853911c623cc5378fa304a62532537c8e321c5171e5af81c506c60c2417681450b8d29b62bd85130d1a198c3328661161d293e5af8a4e82a3054433c4a699d82438c4a84a4f86c61df45308a4e94cb459c4a94a618efa1402527c13b1fc5292e32787230fd129060db896c947b438c5924a398786409a51bc3cd078e4082511c94f2482252a50ed0391f42174c8264a099846461c5a249f388763fa24aed14b184d23b60db895c91170374445410191da48ac080829a93970ba440182a5139527c62198c2693df2eb47dc860717551b6e8a585050db63f8a4f3d2af135527867be89cc93bb2b842f349cd82ee20f24e5c65112ee200a2d7c5af006e00ca2bfd1e70afe2fdc3f283931835144e2898980938b17dc34549a790421a324c2c1a71d3d250629c8940930715ac47b90c10c3525de20885ec92df118c2f54945971a14724a0ca8b2021169e12285a707ed144e09f85b50a2524ee137800292733a7420b848f07e50ce674e8338925329bc6338b6124022ca2479c91f150624a2476d1390619223659d8afb17e6480451e43e594ca0f9458f43e9982a0e345f943e5911a316a1edcaf508ee2bba1e9c3e507b60fa41ee83e319e1095e5c783d3227e23b20c1c25718da0f246a1800111e6060c6e149339d822472479cdd50792375a1f2c3db07ca0f7c1eb8d0887cb33d41f2905e813f122c845845b087e027c24843db91e624cc1ec83db1a1524ce68383e120f5241e4be847712dd0036006865b920e196a492cbd317a1245e23984791309241e72288ea920711e44c049018c960e1a47fc8ff0b22164c80048ff9eb2163c7b248fda1162282274c47917fe13a46124003800617a247cc8f7215a000c2b590c091ef17a42f580870dcd23ce830905d07ce33ca45ac909189e246a0e1c52b1169023604681c291e316f42e18b1d14c248045a848ed87a6343246cc8d911da0f9c1ec8cd491db33841ed8ff491d713d4270899e91cf19441c348e596b629a2470cbc713ce2eec902897e91bb094c52648dba18e2f62450c8a111a923668068cdb07c23fba1a5c34b0af11bfe23c92b48b6345842d886fe81170214040808b052d216601882d70baa2162275c4eb1351235e124908e902f37a43e347638ec63742363d0bd0ff90ab662d924118a905a636381691321081e18d87f0840b0ab411440e1840a038410346878d0e13123dfc1b7120d1e7e0dd89e08ad3235c0db87be864f0ab41934515a3fa1e7a250c02f0ad10a5603d8514822f045c2504115822a0a52179c081102d0226160808882b7056c17942a985523e0a405ce8f1015235e4ee81bb122923567fa8fff07864032469c16d0ffd213e00e884e84ef1f347da82cf04ed233e5bb823e900b07cc0ff88049197102482a48bd8a7e43c219cc33907e513ae50a89a685230a44478439b89d6138c5814015802a1c6c1cd41559c860554669478785d21e1a45cd28104ba037a459c6f3052504fe295813e915f120c21c8b2b219e0fd243dc87306d92176241885d237d05460a885b710f5049617b8124915b0c340ff88ac914f16b496388a6915b200c18448a78a36192c56b430b9efa236a175c2eb06151206240863890c74984431486989e207e416b86f322691e46434829286bb0d74871408d811a1e4467683d919f5))) (q (q (ReplayFast.packedGroup 6 0x7e4174833905da16b41da88bd00560c347b9833d000a08dc86887ff0c720494091846f098a04ec1c0437396420c0c61b42099ee600ac19e82090a062014015833d0a060ba490989e0841300ac0e2833d05d222f4186914b0a0a238400281e504762d744c9820104120ab219cc1f900562eb4303826b06720dcc0024381951615221b9cf73046e120219cc02b03f2181c7dc8a25045a001218fc20912fd0c4600282e91ee61ffc0b6883c835f2e740d78a0c861b0e2c41e43098fd24b02183c56906da2e6217dce0f03150bb61118a90857f27644ad81af16610ade053805083bf04240ef42ad896626aa152c9f716fe06bc4c9429981ba08a213bce0b1cae052c778425381ba02cc4e0420993560e444c94205948224720fcc02b067a1a4a086c56d0219077e5b382dc82f72d5c1298a6682eb1b6421c4155949613120a9d2bf087d04363738883010a23da05ac0b52182158a067d0131dca054c725402b96be00aa059c0dd06cd027e5a08b0a805702cc4798299016600ac067809f021a07e416b84f1254a08fa086c02b21521a44086413f872612ca086c0b3053200ac067809f117a1df41048363006209d40868a5907820dcc00e813f090622bc31c8439047208cc1be8339082a277c0ba88c2827f0d8c10480af02aa230c09f81750aaa077c1c985791f3615f46c981e502f5077e5808a4324022ff20aad02921ee2fea086c8bd0efa00bc1da873105da16b4183822f027605142808154813f296400e802f006249142b585e711ee106c04f87bb03f20b5c1318731045208fa067c02b053202cc067810d0f7613c40ef8868821b02cc0158299019e04320aac155143a26d2086c03104ea22f41b1877d21521a4441c8209229613f4811810d1f41033e2b580cf0bce1eec17d886882eb29ac6319201164904fe61185fb183d04361c88174819f00740178031248a200447b841b04de034404fc0af0fdd00ae14c802b248a02cc01880cf2216027c10282ad027e04341f2413f853200ac92280b30062033c8858363054a027c10282ad117a10ec09f84bd06fe0ecc15f81e506121d843f29167187104fe88582770a7204fc82790250aee15cc536413f9302490409f42ada2160d8c82982ad081e12ac13b851b076614f2156c5130a72414213bc40f061908161b1910b00624914067820507ca04347f442058efa00c492280cf054a0d8c102892502020e448138f9b0b72170c4728c60840b0d8c7f44175984623745a2410d8be60ab2080d293131d033e0fc8276813f0a642b3809f076a0e1495482ec813f0a6401580cf0166491445e8363013e20e408084bd16961df48a584fd125208242e1904a820316b44098307045623ac2818fc9209a412c3118a0a813f159c95484bd013e10e2015c03105320d8c15b84bd0702105c08085e7005607e415f8174805700c415b838123e6105c0808299097a0ecc2f3837f00560d8c13a820507ca223423b83db021a0c7c1f680f720420c446cb43db8ec219f4317420586c60adc1c091f30062105c0808299097a0ecc2f3837f040a16bc184c10d126e1934184431f87f621dc3a884ba821b0fbc1f5853d0a36144c81d904320a233a4812862102190afe15f8306840b22f43be84bd06c6409c81e90530876081449b864d060e07942bf420587de0fac102904503ca10a45fb42bf8c9a08141f789368203105c15b838123e61df425e837f00620a6423482bf03f2040215fc48b06c609d418f8925057e411c29083db02be0d1c3b2431f87d20c7c1f285bd11e2315218fc48b0b8616e45fc831f08e640821f4d02720a61d841f489b7131d11a615b8381097a0a642f34417856e1df41b183b5091622f42348839229613f420b4469876a1aea20bc4e920810ade15b830d861a0c22202c5910b1e3da21c3c57509750e162b389010b510c3632988e6857f0d8c2458925080a411c8148fa70dda1d244db8429166a28d215bc2b705320e141c392a9082e11a4039830d24160afa20ad0290aee3cf219cd05320663cec5888f6e861b0ce41f98415091d0afe14c8385070e4aa420b84691c7e0adc0188275005e051403980b300560d8c1f88619082a0c341178239057e037a234c3f508b245d443b84ba882f0a641c28387255238fc3be82b7082d04060808204882f122c1fe8363082e10161b189250dda1d24882902907262ea21c3c0b3056e0a6420285af05db1df41c285ad0e6216a41838501045e08ac2d342b7853215ac2f3856b05320bb49548387056e01cc49c80b3053215ac17692a9070e0adc20d853907821e0400e802f06c605fc0a283f10c3207e447b86f3047e0a3423485132086414479c8f6d0c42171c72c46198a720d8c0bf80f708d2144c8189043204a41446cc858f0c4210bc5fc44698a72414c8199045204e366c8278e5700b6115403c80e90de204fc4c081a70d6617e43a242b780620fd410281f9056d0e1e14c856b05da4aa4059841b070e11a40fc810088d300bc07b882e882f105c51b901d07b240b220bd033147241121c3c01d005e00c410281f921e64822176c4170166101453088b507e50ade2b5803110ee24ea14cc0b311e60a6425e82b70d2222f41bf838709d50ade14c8469056e0bb43098619076a0ac444842ed870212f423482ed08d20ef435dc77d09fe42da15bc2990efa0dfc25e83630d76) (ReplayFast.packedGroup 6 0x184c49281c32031126675e916f052d12162e68f091e2a189476941839236060c4be437f88e23a741dd837f0a3511d64978987025202c43a7891c88d324ec0928b670489036624c80d8887719b47b58373041649f41044435890e110220bcb6711f1031e06385d682a7054c245424d85de38a4780835f0216093416a869c821715ac0b686e70baa028c10c40a18142042a1e2c191052d0bc617883c4881f08942079285128a105633683318c9e194c19844118ef6103a1d9d2850765103e11287cb0e8e0cac8e8861c87d325cc4bd897c87cb0bbc71443dba11610fa014c02900650f160f885b2876712944a2439b91ee17b4232855a8717090c123822105ba42bc7ec43858c6e10f200dc26500350e060f2879486e700b4178821d15a90d7616b870a867b104421c433991fa10e219bc20b03aa34d2186c16d06b50b9e186864f05cd032e55880ca866712148764315862a01d2190c321130a3892190c1a3034a392218fc02117ae2b0a18ac10321d90c4692285e904da00ca186c41314b50b9e83882e71e9d0c2690b90f285d30ba440443079ae2165c6d142f3a066165c7b742e584d209dc17282ad05ee175213bc269245a086415680a7101602cc13b41198aaa0462176c26903150ba6136880a80d7104c05e87b50c9e01aa172c26910aa18440c542bf8aca204215dc625192500a60148858855b15ac4bb411780ae045a154c01d10a10336066872e854b02143d140cba3fa1e9a035c7bd00d6032a148c5250dc509de07d82f284af43bc00c801d1ed6094c32881771e01094e05e8725083909361348e3b107e000a116c475066617bc6154209803220ba100c4e5140507e64d283ff130d07ce7db83b90bd507b674e87d50bd506f61659208835f013c14841ad89f64aea0bdc4f50dfd054606680748277302c60f83a1177500ae0f687aa800b00140154125843a088449d402ba1ce00aa085c0730215048e0bd8c5c822b17a42f5856b083902d648b8906813f178c31c408f83a217a2030c03308360c82002c33721520012022c09f12d90016030802b067a22f40fc8005008a13c412490e1211e2542022c06121c200ac19e8045117a00144da892f24022542002c06100560cf400288bd01690186015833d000a011445e81f917422bb459880611466235c278406195da4804598404580560cf4002806103f201142788249011e045405a908f12a2139458a4115824605fc08a4123a1c2027e86f891c811f2bb48478b3080c33b0427b84e312c613dc26c90df06ba0e6c4118908808b0114015833d00c200ac19e808f000a01140bf809f022b2a7405a82e50cca0db4345868d06d606ec0de81ad14760a8c3c9878f0d860c5c08a8346816b43844ad409f95da19948b28b8a811f0114015833d1d82018626c8823027501162e7802b067a00141b181f90c3e01840478307057e2a74172834504922eb40a885550cce0c5404f836d06d603c4022868b0b2215ea04fc1c504121a2c2c88ef0811f027c05a865906c63b0426c8863011e19e42db887b049a259a047c1c50ad2355c27b808e816b3ee43038bad213a16b485587f50cae19ec26c8f7d0275027e41c89ef013e049418384d102a1027e32c8839148e07cc33d406180c207e442e8061000a0d8c015833d1072027c0d7841306e602d40e281230a0a05247308525147a29a42dc827683ff06ec10441af80560cf432d800500560cf441c809f158a01841b18503024505460d789b082470714776904b041216e443940b589b23df48a5409f80560cf441c809f1eee1714002802b067a0d8c281904a813f07cc32f889880c307e40028fb90c0e378c4f7840d090629645ca80de800b1e1c8548061004a0184343802b067a04ec0a8801d006200ac19e812305d2027c002823b016905461888060827f09ac06f409f9d8200ac19e8061027e048c0a885ef013e07fc315800503ca12ca0ffd0f718b104fe0ff813e816b00bc3388501016a0fda0ffc2e903f2182c0c585e3096d054603081f9005604fc00281ff046e0c4431c856b078a11642f3413f9ee6491400288d3074d0186091806102a21e0409f415185d20aec06e825305f60baa09fc06105d207e4305818b0bc2054409f41f3904e13e44f3415185d2062c13681231ee600ac19e800503fe0c2209fc0610bde048c015833d000a07940f9813f02a2027c7c38125060e15541c9857c82a319640a8413f800a07cc015833d03ca01842f78ec1013e049409f830683e707e400281ff00c20ba4305818b0bc6018a030d0a900c2048c0158f7303f20cf400281e503e607fc11b86390906206410082a5060e04941c984b31e823e1a100c65902a219ea092c9eb21be2dca030c12305d23dcc0fc802b024a01841008e35145a08b2030c02b067a22f409282e9061a3dcc03081e503e607fc40c81c5229614141528b5d063e0ab2030c02b00c207e4092812305d23dcc175822d88f6094c21a406180560184092c23b000901860fc812300560ba41868f73067a00140f981ff046e08b431c8061024a20640e2830d229614145ae8256824b07fc7b981250ffe1b9c42142578a0a452c0e28933139a00bc593825711da32a47688f0f1d863bec77a915b07920aa2104c96d0362278a091c02b067a22f4091884909d5048e3c381f906720ba4091860d0316383c00241238412)) (q (ReplayFast.packedGroup 6 0xbf61f4881d05fa3d341578f5485fb379c088819d0dca059c28383e9103a0af47b28f55056a142c7af84551eb20df41f590cf214e159417e4455833a01ec02d84550075142e22c85430a6e3d8215ec2bd1ea9135e2cd84d71e8514061f7874a89fb119c92344f987ba3d8a27bc03d02b913d69248e76842b1684071821489d33d6401380eb09361e6447f44db996a009c03644bd9d7e0fa40e444b99ebe12de2a08f5c8967454437d8f62895f0dd438f913d0dde1cdc9258f1704723d3407a862703790f662a18ebe87930f24415850487931a4405a41af835e090a013c3e9004e072475f42558ff20912049c0e904aa024a1cac3d91ec5060e2ad8f54804f009c71b814b1bcd00567b183e9084e02bc13c81830472455c00a8f171e8a0e4c1ca81cf0c29060e7b18f4d047e189c0c1828f1061005611c91571e2e3d140248577039e0052021c42f0085009e1e48cb507d2379c0ac8f5f1eae051c013801900ea0f041f883ef1eba3d8c7ac8375095a0a2e1f4853f0516128c7aa428b9eb23d9447f8fcf0c420a2a256c3e9028e006403a83f108eb114c7ae44698a8a3d7208ec11d028d114e2a28f608883151c7ae443b8a8e3afa1f4d16d07d23d747b085451d7e03fc082824488634a1473b441f8dd610560ce819f082339dc9428e36881f0f847b143e98206042412243c982ae379a063c557018d0ee60549216833306641248a06876705c43b943a18676103a1c5c2e7004907c60f880ca86ff1594277431f86fe0ac418f437f9f6a136c907425184a216fa1a7c771031d0d361b681a9117d0cfe04e90650a150cbe8ac81e506d62c1c2184325a2ce30f218cc261052d01860b980608627378c41f42f993a604bc58540fd81fa1dd216ec94308ee253a10dc5171c61077622e80de8317086c0ee818a856f2a3c0dd8934841b01f438041d7873e075c119823911fe3cc47b18b112035075e671858f19c105468b3800d801a2f040eb85fb178605447dd8bbe83af00340eb868a82a300340eb8bc102a2458c5e341518d222f140069241178100361068673242a21f40a88af3000a0cec006415193920542106d215056e1a44106415182a2083215bc5c1178d05460a885650e0a4aa20a8c151041b22f45e341519786001443e81510d222f141068a1515e5083619d805082a319ac0028a9b0aba2c6c2d58af3041a27a200bc01702a10a0e53f82831f76108a141c283056e18e42ef8580856f29fc15b92490b120b741158fbb083e119445342dd8b120adc9248a7f010e225416b8f6b0b120adc17c82dd06323eda16ec31314fe0a0c18c8fbb083e22f434890c705b90c6618980050d2218cc52c8239046e071c5d888bd08e90be62c482b7249229fc04382f88613043c65142f99d6221e216ec239046e2ec4450897e859719243288b1715910ade16582b70b050b2e2af8e32856f29fc04382b708c614742568878856f3eec20f42839f762212137c05b00fe1134360425183621e7a0eac005067d014e0688bf0809b07541598005009a09bc06880dd172a12347dd822124fa006418482ca809b1a4402981d50566001493e8f270442013400e869104ba0944042888103520adc141860707720234415914b1d823e445e44283844201341248639058208dc0f288d905060dac51542b7835211bc17c84b90bce193c262914b0aa10946042848704a10ace0128b6284a307545298a871f7608860ea8005041506f61e1834c830703d487e873304f2109c07b4153869e42120a7c6d50e3a134c2298251194904ee46581c8824b2d742578125029e05646434125895e176c63c40fd8c7e1cea07dccc91f5e0f247d540b5a44a2f62038c3bd0776034c403405180e200360068051216e196c4a08f7d1bfe10440944051801a4aec32d805112810036281800d082a03ea006c00d00e319cc2818e4509d1003600686910cb6140c4a082250cb6140c028c37f1ff6131c09d8dff108e2b7c1d08fda801b0144092822501fa01c4112800d257613fc3bd8f6b02a501c600692bb09fe13640e2848b00e20ecc1bf8bb1114202d4524897280e3122c46c807082a7122c29c84f50282420c48181c281fb03f4092c233045e449a07ec225001a4aec27f821d01fa07ec40c40fd844a087400692bb09fe03ec15b87e881f7131427f4071838a14e409281c319be38040ab815280a308940068051257603ec915807109fe0714915822f001a19b42458f6b098a14e409286530ad20acc07e81c3202e3cbc6c88ff30632402a07ec8d5096e16e42e188730c0903ee112800d257613fc0c1822504420e2c3bd843b098a06f407e80fb0049060e0e28225001a4aec27f866d091608747b588d9098a13d4259864f176211a4192832e82a70fa44bc40719dfe066a028c0512456089400692bb09fe087440c844100e2054a092cee50a263b8a028c225001a4aec27f80510cda0894110838b0876131401283a7065e03ee327835100050036281800c80a319b41128baf07760714110821d00a213147b5927d0c9e14e45f1812500060cbc1a884bd09ce2ec44718183122a24342e1901680a3088410e824705ba03ec02844f58a72122c05a88e3201513c622f861a89d72d8c467405180a22062274c53f2025138e802892e8663192c19844d19eb2114c7b044bd8a76051a25bcdfd1bee0f0c6fc44b38a72) (ReplayFast.packedGroup 6 0x5475f8019086e3d742138de71eae009c0558e7700f604440ce8181015e010c04383e9053a037a058c5e3213d02be1e1844706ea016c07980470e8a1b0439986f90d921c5489e81310732079c13940aba492006421b8f5d002a114c75f4043803210dc7ae80151d7e118c2294019815600647ae80151d7e004c6f38043015e3d64855908b0eee141c1f78e7704fa32d2057c0af196a0e8c055801524920652057c0191eba3d5c0558525002a3afc6f383fd004e418c353871d237a16949248e77022206740c0908702cd02ae00a8ebf003211d202bc4ad1c6d010e7ab83c10786422c7ac4019802a3afc00987dd057900566f38f57008e004c1f480571ad6005422c84370a660e942478f5907820fc47b186311eca0cd465a802720e900560438f5d002a00647ac846104a900660138f57002a32d483186b10e721a9c38e915101de015402b8d6b04e6010c71b8147250a006473b807b015606945be8f608157111c7ab808707d21b0414e80df08ca3d9410685f905463d140de8f4d084e455a021c4470086009c7ab8015196a418c35386d522a203bc02a83e9194a3d84924814d1cee0a7403d81a30d81005602b8d6b1eae004c04383e9009601d41e083ef1eb23d8c1ba8447002a12bc1d588ff08ca060a00ac01307d2015c6b5804b00ea0fbc7ac84471eae0dd402d8f630782021c6f384270a5e39dc03d8111002a06941458f6080af004c6f380571cee061400880ab015e0f04845920c815f004c6f380571cee061400880ab196a3d5c0238027042a109c06240ab87e20f2202bcf571bce009c9428e37021e49247b0805701563d642688ca509a61b7c3938da9015b0f1c7b140ab8fba004a02bc013250a38dc9248f61034e379c087805700f23d5c023802707d23d7407480ab08923d64230908b0eba0f041f7829d21f6136a055c3c3088e024e65284d30dbe1c9c6d440139eae02b40bf80b106fa11840098e7701563d840d28de70222024c6b58f5f004e3d0c36491bd02ce141c05b841c815b024c6b580af009602ac7b08f5f07d202b405bc437096d02c60498d6b015e012c0558f611ebe379c1f48f59099202c40568427086e3d747ab85a520da311a058c0ab1ec23d7c7ac8de7002639dc088802702fe135c7ab40af81563d841fe8378815702bc0498d6b015602a46f380131cee0fa4058818103823afa058c0931ad602bc05580a91eae0fa40bc8ebf06360532055cde71ebe024c6b580af1eae10dc7ae84c7084e004c73b8111004e0fa405880ab02fe3d0c0bc86d10d9e1c3c356814d20c60a7465a80b704723d347b180f50c4e0db416640b7812635ac05784c71eae0fa46f380131cee044421384371eba02c4055817f004e3d7c7a1804707ae12d4369871b073a3c5c2bb8f628163379c7af84b5008e0f5c013804b009e32d478b90630d521bbc884839d026a07ac49340af88c6379c0098e770222024c6b58f5f004e0fa47ab80ed016202bc07b817f003a32d47a1815b083a1b2405b85071b4103b66f38f57008e004c73b811100f6024c6b58f5f004e0fa413c8143003a012c0278a05196a3c5c2e7805507be053414e82631e8a073c12d870322a21a6c831806906ea3d740768f5882873d5c0a184631bce004c73b8111012635ac7af802707d202b40bf8f430d9246f40b18421094238cc2838167034638dc7aa8329028905e66f38f5f002639dc08880271e861b342a382fd1eb9058e0a18463010e0fa40a682631eaa128c4a281148027024c6b58f5f010e0fa40b18f5d04363d84231851701be0a747ab83d7002605fc6678179003200bc09080ad0156148c714842704f2128c1578f651e9a112c15d401382c63d747af80931ad6086c7b084630a2e3d5c1eb8de7096a011c1f4808701be009c1ca8e37021e3d0c36486d322aa1c7438d8c7b1eb242ac2dd8427072e004c12f8179032210ea12fc5cf053a0d04135825f1e890e5610d8f610a2e118c04383e9023605f40a28853226d086e25c816387d2024c6b581631ec210dc1fe821b07460de210dc3e9012635ac0b18f611ebe06441ec4163886e145c10d8163005e00742b590f3015e457471d409381263afc0d78f6109ea024c75f8de7030e004417e86cd0a15024e8a68f5f1bce3d7400881851cee492404941af8a863d7a076c43721160fb465a80ed035e3d321bccf5f1eb612dc22c8f5f07b2021c12ac2551ea9038e0888430812715047b040119eba3d5c1ca8f5d1eae1bc435b86cd004e0de465a8de7007e038c7af80110962010c09880931eb20fbc27f40938de21adc38c913d0d6610bc03c805b01260dd413983990d2a079e0f392828087379c08781110821004637886b70d9a03a401f8043002204ca071c6f10d6e1b3407484b51e8600440214093888e10bc1e18092818b379c73b8185196a038c01383e91eae0de40ad8f5d1ebe11643ee848f1eb248341ba85a11ec61a9c38e80c50c623d9229dcde715021b5c35a8865085a3d5a22ac43708aa35ac35b86b500f20394366855d1cee1e2429d455d9bce0fc40138c970f0514ee29d8517217114ee7ac805b07d23d8426881a10dd60a7440e42bd88b20fa415e853b19690af67ac80670d4e1c741f48f571ec60cd47b282bd1039019e0338de68a770fc4246450b9bce060408880271ebe3d0c7ab44559bce109c21b88651ad5)))) (q (q (q (ReplayFast.packedGroup 6 0x1341c58037117a018c0338439087e120c31b84870d46013c12084930572088c032835480cf00dc0318069000a102c3fe8691117a14940338b2d064901a6068809b0869019e03382d30495019e2418631144a088c0ee4063800a01341c5806900c5019632980650a4a019a040c8ff0db901a645187fc80c300dc20980610ef209b431880cd03a1019e779901e80c3104c3658343046217ac030860b03a2121c3dc4065864a23bc5078c2317422da44fc404d809a14f416b804d08d611fc31c405785360a4c0538265006501368fe804d1d6247f428d84ab00ae029c0144057887a0e1418c8486809b01ac00287fc80971ec41ad40478be6031a021c4e51e55009e41f88548043459c498401d815206643e64019806200741054015980613b44cb401385221d5c786400d801a12f2008c35114bd003600a8469002a06840088f5b1bce009c7ab8047001a006400983c107e20fac65a8f5901d601a48a8826e802700640068f57002a00447ad8de700ae004c6b580e5085a219435b86b30d6a149c89280bb00862a0402a8f591c6e32d422d8500802700640098f590042494c9064013802612c40268018804300346f38f57008e00540d080111eb6009c025826f227a45440104057802612c400c800d00223d6c7ab83771bce011c00a844f0342009c0268f59009609bc021913d22a21cac200838d004301a46288021196901361f4845b247d010e00680111eb6005422781a100fe016c02586ea8027379c7ab8047002a00447ad8027008639dc08881810a12004c099404b803203940758d6b24a632d2021c00d1eae00447ad8015089e068403f8027009601340da8043196a015425986c08087010c6b59253003101360258027009a243a021c00d1eae00447ad8015089e068403f8de701ca061c21680ab008501363b584c4809700640d4804b24a6066a025c00d1bce3d5c02380111eb6005422781a100fe009c65a80eb221d00667af85430029004e3aa8598801b004c65a8015001a00641f4802107623d62010c0150a4a132426980571ebd00661f683f11eb213247af401381720a746f38f57008e00447ad8015089e009c00983c100d21a9c00c8f590936053c71b804b1ec63d34004802111fd00661f4845b1ec6002406f40139eae103c03280671eae00541f480191eb2116c0094019804e379c02380b900d21a9c14e80111eb6113c1cf849b029e162c71b804b1e9a006431a84f0803323fc7b1400d81723d5c00c8cb5009a103c0064067996a3d5c6f380271ebe12d41ef84c712e101366f38f57008e00447ad8015089e009c1e080690d4e1c746d48f5907d606ba00cc01500320fc40d74019803238dc6f380e3003238dc0258f4d009a3d1415383bf1ec9013600c8e3700963d3414e8f57002a00447ad8de7004e02141df8f650ea23d6402684d71ebe494c6b5842d1ec621946588334809b379c0bf8187214635aa025c3e9053e0a8c7aa8f451eca0214370401981860a740088f5b1eae0ddc6f38047002a113c0d0807f004e043c540869f0dae1cac00c8cb50a7635ac040804b1e9a0a7c0338f45047e0a3c02686a28097012c0e580111eb608e478b81cf1e8a0a348ab8271084e173c20140819bce043c0088f5b089e009c1e083ed01263d62033c01507d20a8c7b2845f0a8612441f88f5e8033430c3568066802b3d5c00a80111eb600642288f6501063d7c6f380ad196a00e40ae86a90dde110c1f484b506ee0e5c2168d6b0102060a056cf61002a00447ad8019089a3d642228f5d01063d7c6f383ed1eae12d42388f7f216e48a47b1853f1775020e7af84f91ead006600c8f54808741e43754019802a3d7c7b080111eb6379c1f4801908ba1fec7a28f57008e12d41bb8043196a01541ef80eb09ee1a9c35491510e521bbc1cb842d1ad602042518f65041a44cc0ce819f0a0e39dc71b817d0236214c0a240439bce00547af8f57096a3d840088f5b004e0fa40218f651a22128c6b58083085a0e240888e768087379c7ab80471ec20fa400c845d0ff63d1400a81a900223d6c15380430fda020c0408e770326139c6b58753085a23d2021cf4d1e8a0a9c0088f5b0ba617bc6f38f5f1eae12d47b183dd0c46010c7ac83ed098e17ac5db4043866a163c4f64019802a11047af4015802a3d8409b8f59015a3d5a00acf61002a00447ad81371eb20dec2268f5700860eac057801901d603c47a683bf03ad006605780111eb604dc7ac844d06f600547ab801900b601fc1f484150dd60a7405b808103b902de1f480af08ba004400a843f091902be0088f5b026e3d64226837b002a3d5c00c873500860eac02d807f1eba03cc18e841f0c3e162c14e85f91f823d92021c01500223d6c09b8f5906f6113438f80198e5600447ad83e900323d7422e848d084e1aac20040198e561aac927401580223d6c09b8f59089a3d5c00a83f1196a13a47b14015826e3d5c0088f5b1eba10a40798f591ec600540de87370e6a44f43958273249e23fc283915c802b00241f486270c423d343378f64802712441db82db228100466f38013002a3afc00c8d6b030e00443ee80191ad6005475f8de7030e00447ab80470026009c15e842708aa32d490682148033006421b8f5d002a3afc22980431eb2005475f80131bce422c27e83c107de39dc65a86ab04f902ae01387588087) (ReplayFast.packedGroup 6 0xd634686630fb5006e0b1852d1065003e007801104ea0784159807f00fa1a440c28587030636d407d400f802202c484e85e5001e15bc3c28e9d1ef1003e008800f0bca02c484e856f213a3a74041400f8bca0044058800b0322025434887af001e064424280b8801f179405886910f5e42742a28543250a006c5b288c71cc6052c007401b8d0619fc3fa87851d3a0202007c75f0eda0b143c5400b8022003c0588011001e4274005827503c215bc3c28e9d0036440403d8ea88037440484e807b0036165c73c401ba20201ec750400b801e004403d80790bca002c6a68eb9012a3acc34887af1d26189434686631191002e0078011213a006c00582ab021200d205fc4371f65002e2e7800b012b1a442cf400b8016030405f807b00f234e46a88d4f1a7a1ae42c880948037003c2f2801100f601e400d8d491d6e1a4405c87af028a3a4200dc00f0bca0044348801b017314b4464401b88ee006c7a4884d0a5641c442d401b8fb241c429587de801f01ec03e858d1d16006c00780b9086e11643628114801f01ec03e858d0022003c05cce870a823a2403d807d0d063a0200dc07b00fa3a2c2c684650d22167c743858d00ee01ec03e85451cca03e42ad8e8280230044065815c8023032c06180e100222b6c06180cb01c2004403d807900fa006c69d819704d2098442782a501720d9c6a040b9942648944fd401b81c2030c03c807d00360d449078d7f1aea3d443418d530a8635f200dc01b0186032c0708011114a042c06880dd04ba02e43e6920f1ce20ac460782a882171f84070401180ee01fc03c807d087a35ec14a879d04ca00446ca40e1818601fc03c807d01c235ec14a83511b29038606580c301c2042c10b84230706284c06586910242068a085c07704d21c94085858c81c301dc21088350e15032e0618f27000a032c1dc80cb01f6030c07040fb80f601f44208e1913a9038603b8691063e229424c807f00f201f46ce85f31b6a23a2065c0c300f601e403e80cb1a763af46a040cb8d2203ec065916d02de038428d841b00ee175419f40e18186126403f80790a323652065cbf101871a44065815d0186032c070809d014602a403b814d1e0209a432882f707360d620a6c07f1c0a222490c889281c301ec03f8edd11bd032e06180a901c2032c44b815b02a211cc0a6415b81860384065807b00fa069406180a901c2032c051807700fe0ecc28a84a11c6623ec0ad855909561e14290866b076a118c82a414d81c20274051807b00fe01f47578e871d4a0ad40d4814d0a29032e054807b00fa032c0be8e871d7a3a920bec07b00fa11dc1a4882c828b188c75a40e18b3e2de2065c3b300fe01f4702819c81871a44070814502de030c0b880a90352068a061c09d0146030c2f385ed04ce1c24065416380f601f41a44145828a057603d807d02aa0d2441b415580f601fc76e414581c21a44051816d028a02f606180bc828b1a4405481a300f601fc03e8e0511f63c1c46f40e18d2202a407081a301f6085c211802f070643cc50981219c0a237c41291bb119103ee0d1807b00fa05c40d340e181c2492405181f101c2258405180a902c642ac14792490d22167c03b807d02421e143358fcd0c1e184440c8691059208bc1fa80fa82430554330916503250386348807701c2048404e80a301520ecc0b68269245a009c0b180c3082d048603b80e112c24924348859f0322028c054807d02fe0484149916f02ba032c855817d083a051406e84650aca0b2c3c282291ef2144c39685451f7905fe017841b21e5057604e80a902ba1c4420c8313215904860c880a304ce0a342f280332132048432a866d0cd61a0467e40e18d2202a403d807f00fa068c0bf8e0511f6211470c8db5102a0384474417f82e216140cc817f030223120d4c07b00fa069e70281a5869221120d1c07f00fa225c0cecef9112503ee219922b09fe03ec0e18fbe833313147b584a70845064e45d888711921f2444f418596c60bac13a418380f201f43f18861050a23a20c0cdfb11a105fe03d807f1b4e422444f40838f0a01e403e8083030235a46b687430b1e35ca041c78502fe01e403e8d810e86020a0c0c0790b22164c6d285e30d2d05fe03f80791b3e35ba0bcc07f00fa3be20bbc1bb1f2105d613487b5231a17aa06bc0051511035624984ea810f021404380d501ae13520b3c9eb036e2dca0b1c03102bb15b4133814482b700cc17a8fac829f3b6477285771d7505162f485f10bd9050e3df81b1137d04de0ff8204826b05dc8694133a2b22992098c0d122ed046e1dd83bd00620a62088c2db076d04361b889bb0a9903de07b8905036e248a07bc1bb036226e207ac12b0c75012e0b8804a81e7001455d406980d2064486340ef92b619744a940ed80ce140a071c1ad00a103361978020818f0dac1b682c7015d0196032886e811f1c8c04740c58ad61272061c565021902e67b988b8816f4b243db40af85c22d04871918921ae115c0d08c6e815b3d9c1c78553045902ae42983e481371a24292832d0bad024e168831881070c1c6d540698322081a031c5cf134a018c844406789f6019c728899f09b23dac3e889a480cf394427d899f0a5a394427d84d9123a27e44b64065806e1b1a031c1f91369018617c8a7c809b261c782891c806f00dc209817500c100de7b58691000a)) (q (ReplayFast.packedGroup 6 0x2dca0a2c8bd17fd04fe45e889a826f22f44f54133917a26f2094c8bd1529049e45e8ac0824722f46204121917a2bb208bc8bd1499045645e8a32822722f459f4111917a2d12085c8bd13c5042645e89d881f722f452b40f1917a27fa06bcab101b5035625280da819b3dac06d40ab8272074c13480ab01de0ab40f9840d0c1211fc23640cb84d202ac50f8609090102b628d80da814b1e6c06d409b9fe63fb42848e96811b02340a84065815209a410c870b049a0ab40fd82cf05ea0bb2029c05317121a440484053800a2a240528b8300ca05442e180530fae28ba029c06502a211e40528b830b860014544805316de18bc17f82c103ca3ed44ed817b12c501960298b6f003202240028a891312258a029c0d7014a2e0c0298b87015a05440328089072603d44b1406588ee024427d81ad00ca2b9c8f78f7d01b6258c0ac90b480a711dc04885570be62dac31490b101b616d40a880af00a62b9c4b186650ece026c04440a5a42a02bc7dd918b170d024633a8b8a803b45640f2801c80cb13ec18591f880a7001454481ad2576022426c8963074204ac8d080da80370d8c0484019a286006c7b580190a72017c1b1805280bf22f4545405383aa3f9200dcf6b00360ccc02f8019098a2ebc32784a900a6206403280a9004a0ba48c6831080cb017c5f182e904da0e6a029c333039228c200dcf6b0a72006445e8a8b03aa04dc0e28ee2803322f400c805f00ca3dac06581ad003610e4543833d103e014c19291c507ea14e4545854f098a192c3f4821d06e63de411d85e303c5014e1fe80db035a0afc54584950a19006e263801907d60dfc26383f10906001400c805f00ca032c19980cd1f76131432780a51032087417881df04820cdc110801b00a6000a052cf6b014a082200cc01900cb06b47b58a8b026e3e2426340199ed606b4078848318ee06e400291bf00ca14e454590cf07ea03ec06a8f99202e3fcc09185771e5e08e400c8b8081f72a2c241823d24f62dec2f78425154e21ac19240f1835a1a4a032c005035a2ebc3498065237d03be09c83e504d202ac251896e81db116c08840e587b6116c5ef40e386d609ec1a240e19142054206dc9950f5903460128a64819b0bbc429813f06a9032e23e9080815b170c05640c78722054203dc07b00fd030e0db89f907c61532060c3e504d2094c1af802f06dd011e0238024817f0f5c0a8407b8cc215546d88b4123de2ce4871836d06d6044c30186010296133c03d40a3813a028c1f282ef10a63c04392816d0dcd02e69208006807f2e8c01f874d1b05024607e80af01221dfa05bc03700ca1ff4204853681630b6483b40af816230c42c480b1186207f405740b1812a26640588c05000a262456340b1816200142b888c10676038a058cb85161e0014563807f86d60db4078807e815f02544cc8a510d2230ec06d8b84812b22f41924091880a0bca044d16716e9020e0418005158207940948304810707f40f280051582456454c8b44800f001c063407f800e02ba01dc007007501f6003811680f7001c65f4079800e45ca03bc0070d3101ae54b8aa280c702cc29e4045a2ce2fb201fcba3011209fc791401b809e02fa008c157000e06840c380e5012200fc0df8011058614c48874011807e061c0d0836b037d003e8e28080801725b4008800f003601141a6800a80372294007c011136a24bc0028021001e009453282e3230d003e0028021001e26ac48e80b70372264a007c011125e0014010801b004a247433b800f1325006e4978005004207ac099400f801e20aa008c01b0022299200dc005008a3eec031826909c6006c4d280050042298c32283a680c7006c03580630bd101ae4d2864f0ca213141ad899302be298c88a406380362694026c5ef12e900d630f869280371a4c00880ef000a00dc4c3801b006a24bc54c891d009a04dc510818f02be04a425282830a4100d6452801b802203bc01b8987000a00844d5801b125e00d448e90071ed6264a01ac0370766002a00dc9ab002203bc002802103d60c142e880051ed604a2008c011125e001401082e3230e26d48ac81e51c6a138a008c0050199003e03384c68017261c4d5800f0016264a007c9b5133e03b47be80628017268c4cf4007917a003c3b680050fee01e40058127000d003e6f4800b80161e940088797001e1a447a487c680230044005807b00fe006c76e87b2803737a4008807b00fe3b7442d40118022459c42b40119bd20044005807700fe01e400d806b0f5200d46f687c6806b1a44007401b801601ec03e83490f410046007807f00fa1a44008886d1df221c2008c00f00161a4400881791bd21f02008c8170017002c007c87521c21e4a005c00b02aa459c45b400b80160044012801b0676003a00dc00b00220094173801b0d2200d43ec8e050fd500d6348807f00f201f41428825112e199434681f706d9006e008800b004a055442d82e7109a1a447028870801f0bbc03d807f00f2289c0b8835f1d3234fc20c87f10329002e007800b067601fc03e8f971d7a3f7a007c00b002201fc03c807d06c6003c0b187d31f3e36543488845058a3f1c15586f6801f01ec41483471035002e00585250022001400d800f0069006e414926b0fed003e3488163108a0b1490d8768801701f4007801b001601e46bf81911d92058c41481bb0ed1) (ReplayFast.packedGroup 6 0x1a4c00c8099006a0354002802d0062011408580530402130426c80670096292200cc0610d26006404c802880c300d40aa923b011d0066349801900c20bbc1aa8249011e057c45281850132048c01a827923ee052c44785fd0bfe00140b18031027e04dc054815b1c4606240c68305009206ac0d9911c80c30014047815f114a061401a8163012601842958b528127058c45281850132048c2ab8693005a024c0188052811f02640918693003222940c2926324660d640b18249014200b404740a18d2600d445281850032498c919816306ae0b7c180806180c201ec0c140998d26006401a8c0f0c123a3c0e887f301321c2a013c087013209a41aa82f7181e1ed42328359004e3c6485680b10f210266134835505ee0d643da80991e32028417a40f5800a058a06fc0b1087102a60ad812f026d029e63f8e1d0272384204fd1e903090256084812f0221009607a800a803f007c29589a7006a009404a801f0a5637642f7868e812b025430b801f8122007c01a802501be027c05380a9016e11ac35f40df84ba0d6c1ac86510c85027e0ca8693013e14f4054409f81be04140838035004a048404f8ecc8243027c1ac4093893e301c50d8158811f155c6da83ff02b218b40a6404d86da022201ac8a5030a01340918557006a0244349801906ae194c05b83fd0bb9013601a809104d20d6400c8692806b024c01a8f010ca2013471d403582ee024c4528185024600d400c92632466058c04783ff0322052a047c5570bb900d60918177006a05141ff88a5030a155c500808e8127024c349408f811e05e2049c15f012605f4295817f024244540ad4121800a04820bfc01902fd05f600c817d024605fe60785ef0c7905f61ff8edc82ef024c34940a981220302049c0a90126007c2438c7681d3031c0c240e781d2039c6f94175948a02cc248415d82ba4032036c3c100d901be1e0806e82e70f040be417187820eaa0b7c3c1075105461e1815082cf0f340a84161879605420aec3cf02a1054e1f3815082730f540a8413387be054208ac3d102a103e61e3815081df0f840a840db88f20542065c5c302a1030e28e80da8183147c06d40b78a42036a058c41301b5029e20c80da8147146406d40a18836036a04ec17301b502460b880da811f198c42f408583b60212041c6910105009e6f1802681170ce40a84085843a062a02fc133036e045201bc3f302c20542015c3d302a100a6002802c803300dc00c80050062030c6dc8090803300ac5d68095011604e400c870b04320b643f9822b01de023c0e8856b0bd607b420c805f1ef1006601580370032022c177835b0272028c12b8085009e45b404e8e6102e6106c014409d806e00ac00c808b0272028c2a780c0811700ac01b8019016629141ae8085076605d45d7841c810b22a412b4019975a025400c8151010a079445287cf030900de0158037259d012e2398150806f001401580371f76022c5d680950cc21a3434585250bde185c71d80db0ad63ac42ea4037806e02548c58122806f00dc0f28123114a029c015809d02e2012c1ad92c705de2a8204ec0a102a60272050c02b01420d6a055c2f70619029e0c280f91abe0552050c2ef00be269a04ec0db00560d6c0af805f02fe143a01bc005005600dc9078637014d00de01b80ab0906027416b863922ba1ff421c409d815602747dd808b09060b5c050863901964632055c02b01563f540c240ab82a200dc0ae80da810b02c4055827680570b5c134812306a2092445281850056036c4478db50bde0ff45bc8638805709a40b38005114a061404281230492141c113816f024200ac005914b0a0a1f9c05b416f942e03e20b3c08502a209a41a8809d032e001401b80db114a00b40c2815d913a05560448135a1be22aa07cc16706da052a042c269024622940c28557056a02141248a5d0901027616b8ba5114a061404e870b052e048c12485570392041c09a409d81f202740e440f9838e041c07c82970e16092409188a5030a155c09ac2890bb102de0ad898902a9029e24480b71585015e5ac8150806322940918185024200b40618557014e054402b84e10061030e29286e900bd029e091802d008a029c7be80db2142125426140a789b21f140334057829a024407880c31ecd00c62a58a1102cd00b64528121006e022c29c87fd087e029c21c863702ba00b4018813500ad057600c87e90c810486090815d006e14e43fe8b4a82bb04840ae801902a205bc0b684e102ee1c4c06d417782ee002a0b7c01d02c7459c0b1415d825205741c09158824304840b78181a2ce014a0b7d16702c60cbc0b64121830222940c2812102de05540c8c07b02b105be0908181114a06140c8816300f605ba0c8c19124a214944c5800a8323048c06d805f235904860c08821024622940c285570252048402982e11766217c06d4181914a048c0c2855722ce048c0a6816301220cbc0b682ef1766036c02f818123b62794288418f8b120612091d1670245061e0db834e830b22f49104083917a020a022c8bd0089018645e8060801722f40054167917a059a015c8bd0055060e45e83ac830322f4466417f917a0a1a0bec8bd0b9505ee45e8c0a82f322f4621416f917a2c520b6c8bd1691058e45e8acc82bb22f4598415b917a2f9a0acc8bd1601055645e8ab2829b22f45f6414b917a))) (q (q (ReplayFast.packedGroup 6 0x6c1fb80730012001400880610a5602b4051859f00da02c40cd8613013202041178233015200fc07b8028802339247fe84cd002101e601c864b0016027c0028079097e028203cc00b00f2015404f8005010602140448b0501e602e460e4085811225ec5848abf00f6305a041cef7007100de00580130012027c0ba802d8026002436c801b1fc63b5c2a18fe48027027c005846f005a00dc00d8055002630440598f3f00de00342c880831dcd01be1b1808506c100de005846f00c6006c1b4402d813e002c02a806f029200b403180671fce18847f4402d813e015401b800b00de02bc048808f005a463407e40918036015404f80910c42033a048c46f135e1884009406d8de616740404067a1ca3f0201bc01b00aa00dc7f88ee102a23fec2388545202100de02a80bf02c23fac1de81611fd6119c2a08ff2805729140e4401ba29a489402a801b077a00da00dc0550072192c912853d00562fa40058149013e04ec04e864d0122024c32483fb01fe1d7405383af0152006c036809b1fd204040338fe2815308bc11988b2814f3a7401b402b97d202b406182591dfe0fec01540a390ee1b6440e80ac813b002c01c864d0122024c02a83550de63bfc956409386c6291405987fb116220f41e281c6812301545f4800b013e42bc77f84ba80f300e4324858080ef164403040358b1e00d2037c093135d0106020821e80db48a48e24069837613b4044400ba576002a02dd2a90015015685b800a809319b400540418cd6002a01ec4fb001500e6342800a802b1a0c00540019c3a002401c8e11007a08ec0008de507de131c70685890aee386c00a84e510ce263201ecc7f007a03bc706403d8016002434183fa80730e7c01e8039014d00f601e8df3001208d411d80011bd6379415085930e0e1bf43a081730aee3832000c009046a37ac11d8de5039a00f46f982a11c3a48ac00080e705023ea470f804120fe14a42c591471c21010602082810dea454c352870d03de032c390403d8016002419d88b11c0d00e600583f90d060022019c0a913e900c604485510172093a017c0a9121d009605489c28023267465580ae8013004477f800b002200c40128005005e008480680090072402c01e804914ca1af495d83ef00663fbc7fc80d70426015494284d31c8d01564cb857722b1012601e8039201600940488032807b00e48058195006500e676f853d004a00f47238147023e4a1401c80c2807b002c0088031007a4aec1f78ff900b63fbc1ba8691061e37f422180dd033e043c89680490dbe44947e18727007605bc0b8900f09a6162c7e0900a807b02cc7f0403988c602da008c03d00620094805803301ae00441878cdb005e051c7238dfd00720c24886806c807b00f48e18ede807b149401e80310022336c01780eb00de1a9c36a830f1bfa1dec8968e46807b002c018869107f613ec26c8005201a071404c8edf1222198c66e4011806200441fa4033838a28fc76f40118022018c7f04011801600c401283fb0cfe00bc66d8fef007a01b435787170d4e46f40028021201a002480580551d3a0df42c581730aee3cb48ac8a6500d2030c0ec809d012200cc0e2804f1bfa3b7c0088d8e80d3009409680a31d360c840b58dfc80ab002c8058691006200bc66d802507f63fbc01e806d0d4e1ca436a86a909f601548018439018202b41bb844f250a193c20084071c8e160421585cf24b601a46fe8edf021e0c2407580bb00ee17d4107900f0b460032018c031201201e47fc8115201901e603c80cd00e2336a066c031201204cc7f74079801642dc018c4ff019a00962958024805f00bc0728140805f035476f80e519b601e40a3802f244a0edc01840d581ca035466d407981ca4034004807901c605040058be9244a05243e1866d012e04742b1407981ca0fd2024c375201a08e41198f2d001a15dc024859300f21cf40b940e59dfe038e76f81bb030103560ab8dfc818b0cec00540a9a1be022204cc169013102860448c09160602e455a409f8d22002a02fc6610cc602ba018c03100be3ffa04cc1c504a2374204acacb060629ea049d0e11735023e726901909964052041d0150a864062033c4b51be9018629680ae80bf054c7fc402d8c2603143ea401992ce01fc4a5400b8016438400c84c50032014c29a80d4804b1aac805401f818e019a00cc693000a058c030801f0032017c1719159004a038c08b4025a2b20b8c40780e301f5007e012801f011d0096030805f004a22ac0bd81b70cc614b4344854d138e0dc2012ca9f0059006602f802500320184197811080c300140948089004a017e002805f02520224030805280bf001402f801f01260444093832f022e044404f80830b11024e07a805f003e024c04c8095072622940c24099914a273c0744095865e044a049c05f0126459c07d4093803e024c0f281eb031d024e8ac808fa2ce05b202fc093026a023c02f8a7901f5023e0028163011e00b2049c0050032058c04981110b6222aa049c019000a058c049809510ce05b2049c005065e058a047c12f030d019e065834a80c348dc005404581ca122a01ac527015d00c6018813902ce336a018c15d19c100a67728ee70c463b2a00cc0050d26006401a8029005b459c078402982c600a486f8052805314b48da85ef005213740db810c805327e442580888033) (ReplayFast.packedGroup 6 0x52005c003000213cc4b089ad1336005c8da4007800600044b5800712c225a443f8052800f000400280030042006400f89230112380c8c4890b03ca38d44b4920101a1000e0008005004200344b28003124607ac8c48018800700040058003000a0084003801d14c9001e0038001001a259400580030ede01940238968801b0034001834d001500360038001000a0084866892b00f6002448f400b800a000401080070016002405c801a8017007c044896512be0e4c4078052800f00040028021000e00244a74007935201ec4b5400380020014001800900460084097800723de2522003c023025e2a7c0e287b723de15dc49f81b71bbd000e000891b1216001401080b900122422000c005003e000c000812b21c20222001d0e10eb500060148005000600040038009016600ac1b180a50d4214ac6ee4001803e001c0048149000202cc792802b0052001401284ed0286377c6f08daf012a00b43108eaa800300240008363000f001c0078e08800f007c27680690099000e0dd875a8003007c0058005001209a400682cf000e0b5417682770ca21c94001858b091e004c000400d801648b4008870b009e09a40438009005e009c05585d5017a0df42cf800c804f1c2c13480870012009c52280b30f220b9479f402f981e0524015800f024900b6002800914e204f4029400b800a007c005808923c2014a005c01f005200240058a7723c229d2005c02d00520c0c005402d800a00a48708a928053438400f80530112137c94b4023805e007e00784c6802f027c00b80090bee459c5894019801224fa00bc0170bee001404f830f0129005e00c82e10cc20c5c0298017099e1a3200bc119002d006603d80178bee005c00c80170bee17ec04f80c9173d005e1b580170cc218044f4918903d201642ca821116720b8432391ef06da067c865807d0075006604f8b96802f17dc2fd801705c217ec2fb809f0032007c4b086691259007e33489a8803319a44d94017813e30fc52a89611869005602f8688800f08dc00340118476001a007c015000d00361fa808c8017433450c4009818a001e004800f000e089404b832700160cac3e583648017001c0078225001600241218097001a45bc19483230aca4a1492b400d800e0124195805d0f19002e19880068013003c0048011000e002c1f7822509de1dec6094009801e027c0058005002e485401e83f1038a0264004800d0032459c48840198e7e08e40a7400d800a07140064017801e00460038005002e4854028400fa2ce017c057809f001e27144ce400f80a606ec1b68052800f0524003400d8ad21d8a003c007003e07f490a81f503ca027c0028fbb0c26008c3288561001a00848ac8a6508f60bec06e800f003100360028007013e004400f800b001a00f410192151f7600a40189237005a0adc0214031813e184c005803d09b204043e281bb20363b9c2928527101a035c0e2402d8022001404f923712f60252014c089092e00a491b809512f62a3a014c021127e259c715896880471604003400d800e4854003801f03fa027c006802301c204c41c34023800e007c0fe809f02360ef44458244801b002c27f801f00e244e40818a45001200347ee401f8b12001a008c053000e4854057809f248243844ce4007800e43840c04007800e004400dd167128d004604f8011003e006c1818996803f0c0c4ce401b800a00842da85f70172406c02980670a5a405a008c005004201fc4b3400d801600f40b381511fe9001e00390e1000e002c008803d013e001402980890a5a46d400d800d246e29c2006c00d0c42268200dc053246e0252003c01b0016004401e809f0b16136400f846f000e014c044896b0cc614b457180d901be25a2003c0050042459c003401f801600241f580050042027c2c5800b09b2007c5248007933a001c4a3401f80a625ac43f91b512d217bc2b2805a8037004400580050b16027c01e801300120fac550914d07e2006c0b289911572267200dc011001600142c5809f007a004c00483eb154245341f88165000a002c26c80210062006c0038ab9128d006e029896506a6257a009c01308ee006c4af8021000e0b7200dc4770036007c4c48af8803f001c02992370111006e554830314e5004e04a801315d62c4c16e80231611004e03f8053011248dc4b54011813e162c009848b0022002402580db16e201fc57f40138036007c63b801b0026007e04f8005003e04c402280b50aea0104518820b062a091a00fca8721da01d4045401b813e002c26c8005005200b400f801b0066031c86a8acb253a27f200fc005013e00b42c5800b09b2007c01b8551006a172201bc05700a500d60db800713a100b600488db01da1b6401a80370ad200b201bc0cb1dca28fc80b403591b60944016cee51db603e476c402981b607141288ee502ce054c76d8ca124560f6a00fc00b09b2001400f85490a5a028200dcb1f060630d2009c09f016a22fa008c005091601ac004400d9076014a005c09f00aa004c00480370072192c00890130036404400580d308fa117c22d80a3202a00d47fd400b8022006c80890130016015404f802d1e7e01bc00680772029006e008800b00c63f8a008c01300121b6402a80790072192c0088e9d015a14ac7f984b51c01004601b800b0072192c04f805500f213b40a484b10026)) (q (ReplayFast.packedGroup 1 0x1c00180050042253c06489b3231601fa005c00700020014010800b001202e4866891e801700140008021000e000c00585f30172002427989470a5a) (ReplayFast.packedGroup 0 0x27c00480010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29009 : (runProg 6 (evenMask 217) (s29009,get4 s29009 0) p29009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h74 h76 h79 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4274,(R Z7753 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),Z5030,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R Z5753 u107 107),Z1893,Z1893⟩,⟨(R u63 Z2842 63),(R (R Z7134 u28 28) u74 74),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,Z7850,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5336,Z1088,Z1088⟩,⟨Z2062,(R Z6744 u74 74),Z2062,Z2062⟩,⟨(R u128 Z3104 128),(R Z7333 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5462,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6867 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩,⟨⟨Z653,(R Z4849 u76 76),Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5617 u96 96) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z6980 u116 116),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R Z4028 u76 76),(R Z7621 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4338,(R (R Z7771 u31 31) u98 98),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z5206,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1921,Z5783,Z1921,Z1921⟩,⟨Z2884,(R Z7167 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z289,(R Z4556 u107 107),Z289,Z289⟩,⟨(R u7 Z1135 7),Z5359,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R Z6783 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3325,(R Z7363 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4770 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6891 u28 28) u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3645,Z7506,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),(R Z4879 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5648 u96 96),Z1773,Z1773⟩,⟨Z2656,Z7016,Z2656,Z2656⟩,⟨Z4067,(R Z7656 u31 31),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4407,(R Z7787 u31 31),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5265,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5812 u107 107),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7247,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4604 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,Z5380,Z1182,Z1182⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6817,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨Z3385,Z7417,Z3385,Z3385⟩⟩,⟨⟨Z515,(R Z4801 u76 76),Z515,Z515⟩,⟨Z1447,Z5545,Z1447,Z1447⟩,⟨(R u48 Z2459 48),(R Z6923 u31 31),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3799,Z7552,Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4941,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1818,(R Z5675 u107 107),Z1818,Z1818⟩,⟨Z2677,(R (R Z7059 u31 31) u74 74),Z2677,Z2677⟩,⟨Z4107,(R Z7691 u28 28),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4447 u96 96),(R (R Z7813 u98 98) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5298,Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5863,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7278,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z334,Z4640,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5412,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2247 48),(R (R Z6846 u28 28) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3441,(R Z7449 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R Z4828 u76 76) u96 96),Z609,Z609⟩,⟨(R (R Z1600 u79 79) u96 96),Z5584,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2541 121),Z6943,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z3984 u76 76),(R Z7594 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4988 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨Z2758,(R Z7081 u74 74),Z2758,Z2758⟩,⟨Z4224,(R (R Z7736 u28 28) u31 31),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4290,(R Z7759 u28 28),(R u1 Z11 1)⟩,⟨Z910,Z5045,Z910,Z910⟩,⟨Z1898,(R Z5758 u107 107),Z1898,Z1898⟩,⟨Z2854,(R (R Z7141 u31 31) u74 74),Z2854,Z2854⟩⟩,⟨⟨Z247,Z4523,Z247,Z247⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5343 u96 96) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2075,(R Z6754 u28 28),Z2075,Z2075⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7339,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4736 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5470,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2310,(R Z6876 u116 116),Z2310,Z2310⟩,⟨Z3545,(R Z7481 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4859 u76 76) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1713,(R (R Z5622 u96 96) u107 107),Z1713,Z1713⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z6991,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R Z4036 u76 76),(R Z7630 u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4371 u96 96),(R (R Z7775 u31 31) u98 98),(R u65 Z29 65)⟩,⟨Z969,Z5220,Z969,Z969⟩,⟨Z1925,(R Z5791 u107 107),Z1925,Z1925⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7182,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z293,Z4570,Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5364 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z7369 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z453,(R Z4776 u76 76),Z453,Z453⟩,⟨Z1386,Z5506,Z1386,Z1386⟩,⟨(R u48 Z2403 48),(R Z6895 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3661,(R Z7524 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z4891 u76 76),Z758,Z758⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨(R Z2660 u116 116),(R Z7025 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4079,(R Z7661 u98 98),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4416,(R Z7791 u31 31),(R u1 Z45 1)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5826,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7254 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4611 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5386 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,Z6825,Z2194,Z2194⟩,⟨Z3412,Z7431,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4807 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5557 u107 107),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6927,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3824,Z7572,Z3824,Z3824⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z4948,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R Z2689 u20 20),(R Z7064 u74 74),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4112,(R Z7701 u31 31),Z4112,Z4112⟩⟩⟩,⟨⟨⟨Z163,(R Z4452 u96 96),(R Z7825 u116 116),Z163⟩,⟨Z1058,Z5304,Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R Z6713 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R Z7298 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R Z5437 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2253 48),(R Z6853 u31 31),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3449,(R Z7455 u31 31),Z3449,Z3449⟩⟩,⟨⟨Z623,(R (R Z4834 u76 76) u96 96),Z623,Z623⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5594 u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z6959,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3995 u76 76),(R Z7598 u31 31),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z881,Z5008,Z881,Z881⟩,⟨Z1838,(R Z5717 u107 107),Z1838,Z1838⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7101 u74 74),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4240,(R (R Z7740 u28 28) u31 31),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4300,(R Z7763 u28 28),(R u1 Z16 1)⟩,⟨Z932,Z5193,Z932,Z932⟩,⟨Z1903,Z5766,Z1903,Z1903⟩,⟨Z2864,(R Z7153 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z268,Z4536,Z268,Z268⟩,⟨Z1114,(R Z5348 u96 96),Z1114,Z1114⟩,⟨(R Z2081 u112 112),Z6759,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7348,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4742 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R Z5477 u107 107),Z1355,Z1355⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6883 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3551,(R Z7486 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z680,(R Z4865 u76 76),Z680,Z680⟩,⟨Z1726,(R Z5628 u96 96),Z1726,Z1726⟩,⟨Z2620,(R Z6998 u28 28),Z2620,Z2620⟩,⟨(R Z4042 u76 76),Z7637,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4384,(R Z7779 u31 31),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R Z5239 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5802 u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u128 Z2912 128),Z7198,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z297,Z4582,Z297,Z297⟩,⟨(R u71 Z1165 71),Z5370,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨Z3359,(R Z7386 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z461,(R (R Z4790 u76 76) u107 107),Z461,Z461⟩,⟨Z1391,(R Z5519 u96 96),Z1391,Z1391⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z6899 u74 74) u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3670,(R (R Z7529 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u48 Z771 48),(R Z4896 u76 76),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1791,Z5664,Z1791,Z1791⟩,⟨(R Z2664 u116 116),(R (R Z7043 u28 28) u74 74),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4088 u107 107),Z7672,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4430 u96 96),(R Z7795 u31 31),(R (R Z87 u74 74) u98 98)⟩,⟨Z1030,(R Z5280 u107 107),Z1030,Z1030⟩,⟨(R u7 Z1993 7),Z5832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7259 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4627,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5393,Z1212,Z1212⟩,⟨Z2206,Z6833,Z2206,Z2206⟩,⟨Z3418,Z7440,Z3418,Z3418⟩⟩,⟨⟨Z551,(R Z4811 u76 76),Z551,Z551⟩,⟨Z1487,Z5572,Z1487,Z1487⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z6931,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨Z3868,Z7582,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z823 1),Z4960,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5698,Z1826,Z1826⟩,⟨Z2731,(R (R Z7072 u28 28) u74 74),Z2731,Z2731⟩,⟨Z4190,Z7717,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4459 u96 96),(R Z7830 u116 116),(R u84 Z179 84)⟩,⟨Z1072,(R Z5314 u96 96),Z1072,Z1072⟩,⟨(R u48 Z2038 48),(R Z6722 u31 31),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7303,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4699,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),Z5444,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z6858 u98 98),Z2258,Z2258⟩,⟨Z3491,(R (R Z7459 u31 31) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z635,(R Z4839 u76 76),Z635,Z635⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5605 u96 96),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z6969 u116 116),Z2560,Z2560⟩,⟨(R Z4002 u76 76),(R Z7604 u31 31),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R u84 Z891 84),Z5016,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1862,Z5728,Z1862,Z1862⟩,⟨Z2826,(R Z7122 u74 74),Z2826,Z2826⟩,⟨Z4248,(R (R Z7744 u28 28) u98 98),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4308,(R Z7767 u28 28),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5199 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,Z5777,Z1911,Z1911⟩,⟨(R Z2875 u127 127),(R Z7162 u74 74),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z285,Z4544,Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),Z5353,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7356 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z405 1),(R Z4747 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1368,Z5484,Z1368,Z1368⟩,⟨Z2339,(R Z6887 u74 74),Z2339,Z2339⟩,⟨Z3635,(R Z7492 u31 31),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z4871 u76 76) u107 107),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1735,(R Z5641 u96 96),Z1735,Z1735⟩,⟨(R Z2635 u179 179),(R Z7006 u31 31),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4056,(R Z7649 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4392,(R Z7783 u31 31),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5258,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5807 u107 107),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7221,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4592 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5376,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6810 u98 98),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3378,Z7396,Z3378,Z3378⟩⟩,⟨⟨Z496,(R Z4796 u76 76),Z496,Z496⟩,⟨Z1424,Z5530,Z1424,Z1424⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),Z6919,(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127)⟩,⟨Z3696,(R Z7536 u31 31),Z3696,Z3696⟩⟩,⟨⟨(R u48 Z776 48),(R Z4924 u96 96),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1814,Z5669,Z1814,Z1814⟩,⟨Z2669,(R Z7050 u74 74),Z2669,Z2669⟩,⟨Z4100,(R Z7676 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4436 u96 96) u107 107),(R (R Z7801 u98 98) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5287,Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7266 u98 98),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4634,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,Z5404,Z1224,Z1224⟩,⟨Z2242,(R Z6842 u28 28),Z2242,Z2242⟩,⟨Z3425,(R (R Z7445 u28 28) u98 98),Z3425,Z3425⟩⟩,⟨⟨Z559,(R Z4823 u76 76),Z559,Z559⟩,⟨(R (R Z1497 u94 94) u125 125),Z5577,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6938 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z3973 u76 76),(R Z7590 u28 28),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),Z4977,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5703,Z1830,Z1830⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7076 u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4211,Z7723,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4474,(R Z7842 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5323,Z1076,Z1076⟩,⟨(R u48 Z2047 48),(R Z6733 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7323 u31 31),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z362 71),Z4704,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1282,Z5454,Z1282,Z1282⟩,⟨Z2262,Z6863,Z2262,Z2262⟩,⟨Z3503,Z7468,Z3503,Z3503⟩⟩,⟨⟨(R Z649 u79 79),(R Z4844 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1669 1),(R Z5611 u96 96),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6975,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4012 u76 76),Z7615,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5023 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1869 u116 116),Z5744,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2832,(R (R Z7130 u28 28) u74 74),Z2832,Z2832⟩,⟨(R Z4264 u96 96),(R Z7749 u28 28),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4276,(R Z7754 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5032,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,(R Z5755 u107 107),Z1894,Z1894⟩,⟨(R u63 Z2843 63),(R (R (R Z7137 u31 31) u74 74) u98 98),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4498,(R Z7852 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5340 u96 96),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2068,(R Z6745 u74 74),Z2068,Z2068⟩,⟨(R u128 Z3116 128),(R Z7334 u31 31),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4724,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5464 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6868,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3521,(R Z7477 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z654,(R Z4853 u76 76),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5619 u96 96) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6982 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4030 u76 76),Z7622,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4352,(R (R Z7772 u31 31) u98 98),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),Z5211,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1922,Z5784,Z1922,Z1922⟩,⟨Z2885,(R Z7171 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z290,Z4558,Z290,Z290⟩,⟨(R u7 Z1139 7),Z5360,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R Z6785 u98 98),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,(R Z7364 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4771 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5499,Z1379,Z1379⟩,⟨(R Z2347 u125 125),(R (R Z6892 u31 31) u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3647,(R Z7512 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),(R Z4880 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1776,Z5653,Z1776,Z1776⟩,⟨Z2657,(R Z7020 u116 116),Z2657,Z2657⟩,⟨Z4068,(R Z7657 u31 31),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4408,(R Z7788 u31 31),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5266,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,(R Z5814 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R (R Z7248 u28 28) u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4606 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1184,(R Z5382 u107 107),Z1184,Z1184⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),(R Z6820 u31 31),(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,⟨Z3386,Z7419,Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z4802 u76 76),Z519,Z519⟩,⟨Z1464,Z5547,Z1464,Z1464⟩,⟨(R u48 Z2461 48),(R Z6924 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3800,(R Z7555 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z4942,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1819,(R Z5676 u107 107),Z1819,Z1819⟩,⟨Z2678,(R (R Z7060 u74 74) u98 98),Z2678,Z2678⟩,⟨Z4108,(R Z7692 u28 28),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4448 u96 96),(R Z7821 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,Z5299,Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7283,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4642,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5413,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2248 48),(R Z6847 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3443,(R Z7450 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z615,(R (R (R Z4829 u76 76) u96 96) u107 107),Z615,Z615⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5588 u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6949 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3986 u76 76),(R (R Z7595 u28 28) u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨Z859,(R Z4989 u96 96),Z859,Z859⟩,⟨Z1835,Z5713,Z1835,Z1835⟩,⟨Z2761,(R Z7089 u74 74),Z2761,Z2761⟩,⟨Z4231,(R (R Z7737 u28 28) u31 31),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4292,(R Z7760 u28 28),(R u1 Z13 1)⟩,⟨Z915,Z5047,Z915,Z915⟩,⟨Z1899,(R Z5759 u107 107),Z1899,Z1899⟩,⟨Z2855,(R (R (R Z7143 u31 31) u74 74) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z262,Z4524,Z262,Z262⟩,⟨Z1103,(R Z5344 u96 96),Z1103,Z1103⟩,⟨(R Z2077 u112 112),(R Z6755 u31 31),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),Z7340,(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z386,(R (R Z4738 u76 76) u96 96),Z386,Z386⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5471,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2313,(R Z6879 u116 116),Z2313,Z2313⟩,⟨Z3546,Z7482,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4860 u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1720,(R (R Z5623 u96 96) u107 107),Z1720,Z1720⟩,⟨Z2613,(R (R Z6993 u28 28) u98 98),Z2613,Z2613⟩,⟨(R Z4039 u76 76),Z7631,(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4372 u96 96),(R Z7776 u31 31),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R Z5235 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z5792 u107 107),Z1928,Z1928⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7192 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z294,Z4574,Z294,Z294⟩,⟨(R u71 Z1158 71),Z5365,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z6790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7377,Z3353,Z3353⟩⟩,⟨⟨Z456,(R Z4778 u76 76),Z456,Z456⟩,⟨Z1388,(R Z5511 u96 96),Z1388,Z1388⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6896 u74 74),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3663,(R Z7525 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z761,(R Z4892 u76 76),Z761,Z761⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨(R Z2661 u116 116),(R Z7036 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4080,(R Z7663 u98 98),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4424 u96 96),(R (R Z7792 u31 31) u116 116),(R u65 Z62 65)⟩,⟨Z1025,Z5273,Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z5828,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4612 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R Z5387 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,Z6828,Z2196,Z2196⟩,⟨Z3413,(R Z7434 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4808 u76 76),Z547,Z547⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5560,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6928,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨Z3825,Z7577,Z3825,Z3825⟩⟩,⟨⟨Z811,Z4949,Z811,Z811⟩,⟨Z1823,Z5693,Z1823,Z1823⟩,⟨(R Z2690 u20 20),(R Z7067 u74 74),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4114,(R Z7702 u31 31),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4454 u96 96),Z7826,(R Z164 u20 20)⟩,⟨Z1064,Z5305,Z1064,Z1064⟩,⟨(R u71 Z2023 71),Z6714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z7299 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4688,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z5440 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2254 48),(R Z6855 u31 31),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3471,(R Z7456 u31 31),Z3471,Z3471⟩⟩,⟨⟨Z625,(R (R Z4835 u76 76) u96 96),Z625,Z625⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5596 u96 96),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),(R Z6961 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z3996 u76 76),(R Z7599 u31 31),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z882,Z5010,Z882,Z882⟩,⟨Z1849,(R Z5719 u107 107),Z1849,Z1849⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7102 u74 74),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4243,(R (R Z7741 u28 28) u98 98),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4302,(R (R Z7764 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z5195 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,Z5774,Z1905,Z1905⟩,⟨(R Z2872 u127 127),(R Z7155 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z269,Z4539,Z269,Z269⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5349 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2082 u112 112),Z6760,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),Z7350,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4743 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1361,(R Z5478 u107 107),Z1361,Z1361⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6884 u74 74),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7487,Z3613,Z3613⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4866 u76 76),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1729,(R Z5629 u96 96),Z1729,Z1729⟩,⟨Z2623,(R (R Z7001 u31 31) u98 98),Z2623,Z2623⟩,⟨(R Z4043 u76 76),Z7642,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4387 u107 107),(R (R Z7780 u31 31) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),(R Z5245 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5803 u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u128 Z2913 128),Z7199,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z298,Z4584,Z298,Z298⟩,⟨(R u71 Z1167 71),Z5371,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z6806,Z2145,Z2145⟩,⟨Z3372,Z7389,Z3372,Z3372⟩⟩,⟨⟨Z462,(R Z4793 u76 76),Z462,Z462⟩,⟨Z1392,Z5521,Z1392,Z1392⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6900 u74 74),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3689,(R (R Z7531 u31 31) u98 98),Z3689,Z3689⟩⟩,⟨⟨Z772,(R Z4898 u76 76),Z772,Z772⟩,⟨Z1792,Z5666,Z1792,Z1792⟩,⟨Z2665,(R (R Z7044 u31 31) u74 74),Z2665,Z2665⟩,⟨Z4091,Z7673,Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z88,(R Z4432 u96 96),(R (R Z7796 u31 31) u116 116),Z88⟩,⟨Z1032,(R Z5281 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7261 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4628,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),Z5394,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,(R (R Z6839 u28 28) u31 31),Z2207,Z2207⟩,⟨Z3420,(R Z7442 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z553,(R (R Z4817 u76 76) u107 107),Z553,Z553⟩,⟨Z1490,Z5573,Z1490,Z1490⟩,⟨Z2507,Z6934,Z2507,Z2507⟩,⟨Z3898,Z7587,Z3898,Z3898⟩⟩,⟨⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5699,Z1827,Z1827⟩,⟨Z2735,(R (R Z7073 u31 31) u74 74),Z2735,Z2735⟩,⟨Z4199,Z7718,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4460 u96 96),Z7831,(R u84 Z186 84)⟩,⟨Z1073,Z5316,Z1073,Z1073⟩,⟨(R u48 Z2041 48),Z6725,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3071,Z7304,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4700,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5445 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2259 48),(R Z6859 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,(R Z7462 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z644,(R (R Z4840 u76 76) u107 107),Z644,Z644⟩,⟨Z1659,(R Z5606 u96 96),Z1659,Z1659⟩,⟨Z2563,Z6970,Z2563,Z2563⟩,⟨(R Z4004 u76 76),(R Z7606 u98 98),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R u84 Z892 84),Z5017,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5739,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u63 Z2827 63),(R Z7123 u74 74),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4256,(R (R Z7745 u28 28) u98 98),Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4319 u96 96),(R (R Z7768 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),Z5200,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,Z5779,Z1914,Z1914⟩,⟨(R Z2876 u127 127),(R Z7163 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z286,Z4545,Z286,Z286⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5354 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R Z6770 u31 31),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R Z7357 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),(R Z4748 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6888 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3641,Z7495,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z4872 u76 76) u107 107),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1736,(R Z5644 u96 96),Z1736,Z1736⟩,⟨Z2651,(R (R Z7007 u31 31) u116 116),Z2651,Z2651⟩,⟨Z4058,(R (R Z7652 u31 31) u98 98),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R Z7784 u31 31),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R Z5259 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5808 u107 107),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z2939 57),Z7232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4599 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5377,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R Z7401 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z499,(R Z4797 u76 76),Z499,Z499⟩,⟨(R u84 Z1429 84),Z5536,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6920,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3756,(R (R Z7537 u31 31) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u48 Z777 48),Z4933,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1815 u107 107),Z5670,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2671,(R Z7053 u74 74),Z2671,Z2671⟩,⟨Z4103,Z7677,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4439 u96 96),(R Z7804 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z5857,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R (R Z7270 u98 98) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4635,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),Z5405,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2243 48),(R Z6843 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3427,(R Z7446 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z561,(R Z4824 u76 76),Z561,Z561⟩,⟨(R (R Z1498 u94 94) u125 125),Z5578,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z6939,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z3974 u76 76),(R Z7591 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4982 u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5705,Z1831,Z1831⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7078 u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4219 u107 107),Z7731,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4478 u107 107),(R Z7844 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5324,Z1077,Z1077⟩,⟨Z2053,(R (R Z6738 u28 28) u74 74),Z2053,Z2053⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7325,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z363 71),Z4711,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,Z5458,Z1288,Z1288⟩,⟨Z2282,Z6864,Z2282,Z2282⟩,⟨Z3505,Z7470,Z3505,Z3505⟩⟩,⟨⟨Z650,(R Z4845 u76 76),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5612 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6976,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7617,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u84 Z902 84),(R Z5025 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5745,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u63 Z2836 63),(R (R Z7131 u28 28) u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4266,(R Z7750 u28 28),Z4266,Z4266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4280 u107 107),(R Z7755 u28 28),(R u1 Z6 1)⟩,⟨Z908,Z5043,Z908,Z908⟩,⟨Z1895,(R Z5756 u107 107),Z1895,Z1895⟩,⟨Z2848,(R (R Z7139 u31 31) u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4506,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5341 u96 96),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2069,Z6748,Z2069,Z2069⟩,⟨(R (R Z3121 u116 116) u122 122),Z7337,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4734 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5468,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6869,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3522,Z7478,Z3522,Z3522⟩⟩,⟨⟨Z657,(R Z4856 u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5620 u96 96) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z6983 u31 31),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨(R Z4031 u76 76),Z7626,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4359,(R (R Z7773 u31 31) u98 98),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),Z5212,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z5786,Z1923,Z1923⟩,⟨Z2888,(R Z7178 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z291,Z4566,Z291,Z291⟩,⟨(R u7 Z1141 7),Z5361,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3327,(R Z7365 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R Z436 u74 74),(R Z4773 u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨Z2401,(R (R Z6893 u74 74) u98 98),Z2401,Z2401⟩,⟨Z3649,(R Z7513 u31 31),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),(R Z4881 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1777,Z5655,Z1777,Z1777⟩,⟨Z2658,Z7021,Z2658,Z2658⟩,⟨(R Z4071 u96 96),(R (R Z7658 u31 31) u116 116),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4411,(R (R Z7789 u31 31) u116 116),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5268 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),Z5824,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7251 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4607 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R Z5384 u107 107),Z1197,Z1197⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z6822,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩,⟨Z3388,(R Z7421 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4803 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5549,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u48 Z2463 48),Z6925,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3818,(R Z7568 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z4946,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1820,(R Z5677 u107 107),Z1820,Z1820⟩,⟨Z2680,(R Z7061 u74 74),Z2680,Z2680⟩,⟨Z4110,(R Z7698 u31 31),Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z141,(R Z4450 u96 96),Z7822,Z141⟩,⟨Z1054,Z5300,Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z5866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7295,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5415,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2249 48),(R Z6849 u31 31),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3445,(R (R Z7451 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z620,(R (R Z4832 u76 76) u96 96),Z620,Z620⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5589 u96 96) u107 107),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2544 121),(R Z6950 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z3988 u76 76),(R Z7596 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z864,Z4998,Z864,Z864⟩,⟨Z1836,Z5714,Z1836,Z1836⟩,⟨Z2764,(R Z7090 u74 74),Z2764,Z2764⟩,⟨Z4235,(R (R Z7738 u28 28) u31 31),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4296,(R (R Z7761 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z917,Z5049,Z917,Z917⟩,⟨Z1900,Z5762,Z1900,Z1900⟩,⟨Z2858,(R (R Z7147 u74 74) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z265,Z4532,Z265,Z265⟩,⟨Z1105,(R Z5346 u96 96),Z1105,Z1105⟩,⟨(R Z2078 u112 112),(R Z6756 u98 98),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z7344 u31 31),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z387,(R Z4739 u76 76),Z387,Z387⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5473 u107 107),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6880,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R Z7484 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4862 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1723,(R Z5626 u96 96),Z1723,Z1723⟩,⟨Z2616,(R Z6995 u28 28),Z2616,Z2616⟩,⟨(R Z4040 u76 76),(R Z7633 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4379,(R Z7777 u31 31),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R Z5237 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z5793 u107 107),Z1931,Z1931⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7195,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z295,Z4576,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5367,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z6791 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7382,Z3355,Z3355⟩⟩,⟨⟨Z458,(R Z4781 u76 76),Z458,Z458⟩,⟨Z1389,(R Z5515 u96 96),Z1389,Z1389⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6897 u74 74),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3665,(R Z7526 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u48 Z768 48),(R Z4894 u76 76),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R Z2662 u116 116),(R Z7037 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4082,Z7667,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4427 u96 96),(R Z7793 u31 31),(R u65 Z64 65)⟩,⟨Z1027,Z5275,Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z5829,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7256 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5388 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,(R Z6830 u31 31),Z2198,Z2198⟩,⟨Z3415,Z7438,Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z4809 u76 76),Z548,Z548⟩,⟨Z1484,Z5562,Z1484,Z1484⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z6929,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨Z3854,(R Z7578 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z814 1),Z4950,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,Z5695,Z1824,Z1824⟩,⟨(R Z2691 u20 20),(R Z7069 u74 74),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4116,(R Z7706 u98 98),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4455 u96 96),Z7827,(R Z165 u20 20)⟩,⟨Z1067,Z5308,Z1067,Z1067⟩,⟨Z2024,Z6715,Z2024,Z2024⟩,⟨(R u121 Z3048 121),Z7300,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4696,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5441 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2255 48),(R Z6856 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3488,(R Z7457 u31 31),Z3488,Z3488⟩⟩,⟨⟨Z631,(R (R Z4836 u76 76) u96 96),Z631,Z631⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5598 u96 96),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),Z6964,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R (R Z3999 u76 76) u96 96),(R Z7602 u31 31),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5012 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1851,(R Z5723 u107 107),Z1851,Z1851⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7112 u74 74),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4244,(R (R Z7742 u28 28) u98 98),Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4303,(R Z7765 u28 28),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z5197,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z5775,Z1908,Z1908⟩,⟨(R Z2873 u127 127),(R Z7158 u74 74),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z270,Z4540,Z270,Z270⟩,⟨(R Z1125 u118 118),(R Z5350 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,Z6761,Z2083,Z2083⟩,⟨Z3317,Z7352,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4745 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5479 u107 107),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2332,(R Z6885 u74 74),Z2332,Z2332⟩,⟨Z3632,(R Z7488 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4868 u76 76) u107 107),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1730,(R Z5639 u96 96),Z1730,Z1730⟩,⟨Z2626,(R Z7003 u31 31),Z2626,Z2626⟩,⟨(R Z4044 u76 76),(R Z7645 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4388 u107 107),(R Z7781 u31 31),Z35⟩,⟨(R u84 Z1004 84),Z5247,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5804 u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2914,Z7209,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z302 7),(R Z4590 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z5373 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z6808 u28 28),Z2151,Z2151⟩,⟨Z3373,(R Z7390 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z464,(R Z4794 u76 76),Z464,Z464⟩,⟨Z1393,Z5524,Z1393,Z1393⟩,⟨(R u63 Z2413 63),Z6911,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3690,(R Z7532 u31 31),Z3690,Z3690⟩⟩,⟨⟨(R u48 Z773 48),(R Z4899 u76 76),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1794,Z5667,Z1794,Z1794⟩,⟨Z2667,(R Z7047 u74 74),Z2667,Z2667⟩,⟨Z4092,Z7674,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4434 u96 96) u107 107),(R Z7798 u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z5282 u107 107),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z5853,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7262 u31 31),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4631,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),Z5395,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,(R (R Z6840 u28 28) u98 98),Z2209,Z2209⟩,⟨Z3422,Z7443,Z3422,Z3422⟩⟩,⟨⟨Z555,(R Z4821 u76 76),Z555,Z555⟩,⟨(R (R Z1495 u94 94) u125 125),Z5574,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z6936 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3955,(R (R Z7588 u28 28) u31 31),Z3955,Z3955⟩⟩,⟨⟨(R u65 Z843 65),Z4973,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨Z2738,(R (R Z7074 u74 74) u98 98),Z2738,Z2738⟩,⟨Z4200,(R Z7721 u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4463 u96 96),Z7837,(R Z189 u76 76)⟩,⟨Z1074,Z5317,Z1074,Z1074⟩,⟨Z2042,(R Z6731 u74 74),Z2042,Z2042⟩,⟨Z3079,Z7314,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5451,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2260 48),(R (R Z6861 u98 98) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3500,(R Z7464 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z646 u79 79),(R Z4841 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5608 u96 96) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,(R Z6972 u28 28),Z2564,Z2564⟩,⟨(R Z4008 u76 76),Z7612,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R u84 Z894 84),Z5018,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5741,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2829,(R (R (R Z7128 u28 28) u31 31) u74 74),Z2829,Z2829⟩,⟨Z4260,(R (R (R Z7746 u28 28) u98 98) u116 116),Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R (R Z7769 u31 31) u98 98),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5202,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z5780,Z1919,Z1919⟩,⟨(R Z2877 u127 127),(R (R Z7165 u74 74) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z287,Z4546,Z287,Z287⟩,⟨Z1129,Z5355,Z1129,Z1129⟩,⟨(R u57 Z2093 57),Z6772,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,(R Z7358 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R Z4749 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5494,Z1373,Z1373⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6889 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3642,(R Z7502 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4873 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,(R Z5645 u96 96),Z1738,Z1738⟩,⟨Z2652,(R Z7008 u31 31),Z2652,Z2652⟩,⟨Z4060,(R Z7653 u31 31),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4403,(R (R Z7785 u31 31) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5262,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5809 u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7239 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4600 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5378,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6812,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3382,Z7405,Z3382,Z3382⟩⟩,⟨⟨Z503,(R Z4799 u76 76),Z503,Z503⟩,⟨(R u84 Z1435 84),Z5539,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),Z6921,(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127)⟩,⟨Z3793,(R Z7538 u31 31),Z3793,Z3793⟩⟩,⟨⟨(R u48 Z778 48),Z4935,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1816 u107 107),(R Z5672 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2672,(R Z7056 u74 74),Z2672,Z2672⟩,⟨Z4104,(R Z7680 u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4440 u96 96),(R Z7808 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5289,Z1047,Z1047⟩,⟨(R u71 Z2012 71),Z5858,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z7272,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u96 96),Z5406,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2245,(R Z6844 u28 28),Z2245,Z2245⟩,⟨Z3428,(R Z7447 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z564,(R (R Z4826 u76 76) u96 96),Z564,Z564⟩,⟨(R Z1499 u125 125),Z5579,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z6940,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z3976 u76 76),(R Z7592 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4985 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,Z5709,Z1832,Z1832⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7079 u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4220 u107 107),(R (R Z7734 u28 28) u31 31),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4480 u107 107),(R Z7846 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5325,Z1079,Z1079⟩,⟨Z2057,(R Z6742 u74 74),Z2057,Z2057⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7326,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z364 71),Z4712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1296,Z5459,Z1296,Z1296⟩,⟨(R (R Z2289 u107 107) u112 112),Z6865,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3506,(R Z7472 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z651 u79 79),(R Z4846 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5613 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6978,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7618,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5026 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u63 Z2839 63),(R (R Z7132 u28 28) u74 74),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4269,(R Z7751 u28 28),Z4269,Z4269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4284,(R (R Z7757 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z909,Z5044,Z909,Z909⟩,⟨Z1897,(R Z5757 u107 107),Z1897,Z1897⟩,⟨Z2852,(R (R Z7140 u31 31) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5342 u96 96),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2072,Z6749,Z2072,Z2072⟩,⟨(R u63 Z3228 63),Z7338,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4735 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5469,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2295,Z6874,Z2295,Z2295⟩,⟨Z3524,Z7480,Z3524,Z3524⟩⟩,⟨⟨Z663,(R Z4857 u76 76),Z663,Z663⟩,⟨(R Z1706 u98 98),(R (R Z5621 u96 96) u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6986,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨(R Z4032 u76 76),Z7627,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R (R (R Z7774 u31 31) u98 98) u116 116),(R u65 Z28 65)⟩,⟨Z958,(R Z5213 u107 107),Z958,Z958⟩,⟨Z1924,(R Z5790 u107 107),Z1924,Z1924⟩,⟨Z2897,(R Z7179 u31 31),Z2897,Z2897⟩⟩,⟨⟨Z292,Z4568,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5363,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6787,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z7367 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z452,(R Z4774 u76 76),Z452,Z452⟩,⟨Z1385,Z5503,Z1385,Z1385⟩,⟨(R u48 Z2402 48),(R Z6894 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3651,Z7516,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z4890 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨Z2659,Z7022,Z2659,Z2659⟩,⟨(R Z4072 u96 96),(R Z7659 u31 31),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4412,(R Z7790 u31 31),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5271,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),Z5825,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7252 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4610 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R Z5385 u107 107),Z1202,Z1202⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z6823,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122)⟩,⟨Z3390,Z7428,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4804 u76 76) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5555 u107 107),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u48 Z2472 48),Z6926,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3823,Z7571,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z4947,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1821,(R Z5678 u107 107),Z1821,Z1821⟩,⟨Z2683,(R Z7062 u74 74),Z2683,Z2683⟩,⟨Z4111,(R Z7699 u31 31),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4451 u96 96),Z7823,(R Z162 u20 20)⟩,⟨Z1056,Z5301,Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z5869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z7297 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4680,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R (R Z5434 u96 96) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R Z6850 u31 31),Z2252,Z2252⟩,⟨Z3446,(R Z7452 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R Z4833 u76 76) u96 96),Z621,Z621⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5590 u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6953,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3990 u76 76),(R (R Z7597 u31 31) u98 98),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z873,Z5000,Z873,Z873⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7097 u28 28) u74 74),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4236,(R (R (R Z7739 u28 28) u31 31) u116 116),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4298,(R Z7762 u28 28),(R u1 Z15 1)⟩,⟨Z928,Z5052,Z928,Z928⟩,⟨Z1902,Z5764,Z1902,Z1902⟩,⟨Z2863,(R Z7152 u74 74),Z2863,Z2863⟩⟩,⟨⟨Z267,Z4535,Z267,Z267⟩,⟨Z1108,(R Z5347 u96 96),Z1108,Z1108⟩,⟨(R Z2080 u112 112),Z6758,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),Z7347,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4741 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5476 u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6881 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3550,Z7485,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4864 u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1724,(R Z5627 u96 96),Z1724,Z1724⟩,⟨Z2619,(R Z6996 u28 28),Z2619,Z2619⟩,⟨(R Z4041 u76 76),(R Z7634 u31 31),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,(R Z7778 u31 31),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R (R Z5238 u96 96) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R Z5794 u107 107),Z1937,Z1937⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7196,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z296,Z4578,Z296,Z296⟩,⟨(R u71 Z1163 71),Z5369,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R Z6797 u31 31),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,Z7383,Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4782 u76 76),Z459,Z459⟩,⟨Z1390,(R Z5517 u96 96),Z1390,Z1390⟩,⟨(R u48 Z2408 48),(R Z6898 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3668,(R Z7528 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z770,(R Z4895 u76 76),Z770,Z770⟩,⟨Z1790,(R Z5663 u107 107),Z1790,Z1790⟩,⟨(R Z2663 u116 116),(R Z7038 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4084,Z7669,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4428 u96 96),(R (R Z7794 u31 31) u116 116),(R u65 Z67 65)⟩,⟨Z1028,(R Z5277 u107 107),Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z5830,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7258 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4616 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),Z5391,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2202,(R Z6831 u98 98),Z2202,Z2202⟩,⟨Z3417,Z7439,Z3417,Z3417⟩⟩,⟨⟨Z550,(R Z4810 u76 76),Z550,Z550⟩,⟨Z1485,Z5564,Z1485,Z1485⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z6930 u116 116),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨Z3866,Z7581,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z817 1),Z4956,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨Z2719,(R Z7070 u74 74),Z2719,Z2719⟩,⟨Z4189,Z7712,Z4189,Z4189⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4456 u96 96),(R Z7828 u116 116),(R Z166 u20 20)⟩,⟨Z1070,Z5310,Z1070,Z1070⟩,⟨Z2030,Z6716,Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z7301,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4698,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z5443,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,(R Z6857 u98 98),Z2256,Z2256⟩,⟨Z3489,(R Z7458 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z632,(R Z4838 u76 76),Z632,Z632⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z5599 u96 96) u107 107),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2556,Z6965,Z2556,Z2556⟩,⟨(R (R Z4000 u76 76) u96 96),(R (R Z7603 u31 31) u116 116),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1853,Z5727,Z1853,Z1853⟩,⟨Z2825,(R Z7113 u74 74),Z2825,Z2825⟩,⟨Z4245,(R (R Z7743 u28 28) u98 98),Z4245,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4304,(R (R Z7766 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5198,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1909,Z5776,Z1909,Z1909⟩,⟨Z2874,(R (R Z7161 u74 74) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z271,Z4543,Z271,Z271⟩,⟨(R (R Z1126 u94 94) u118 118),Z5352,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6762 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R (R Z7354 u28 28) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z402 1),(R Z4746 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5483,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2336,(R Z6886 u74 74),Z2336,Z2336⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4870 u76 76) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1734,(R Z5640 u96 96),Z1734,Z1734⟩,⟨Z2632,(R Z7004 u31 31),Z2632,Z2632⟩,⟨Z4055,(R Z7646 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4391,(R Z7782 u31 31),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5256,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,(R Z5805 u107 107),Z1954,Z1954⟩,⟨(R u128 Z2924 128),(R Z7217 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4591 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5374,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6809 u31 31),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3375,Z7391,Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4795 u76 76),Z493,Z493⟩,⟨(R u84 Z1422 84),Z5529,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6917,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3691,(R Z7533 u31 31),Z3691,Z3691⟩⟩,⟨⟨(R u48 Z774 48),Z4921,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1813 u107 107),Z5668,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,(R Z7049 u74 74),Z2668,Z2668⟩,⟨Z4098,Z7675,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4435 u96 96) u107 107),(R Z7799 u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z5283 u107 107),Z1041,Z1041⟩,⟨(R u7 Z1997 7),Z5854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R (R Z7263 u31 31) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4632,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),Z5403,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2210 u171 171),(R Z6841 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3424,(R (R Z7444 u28 28) u31 31),Z3424,Z3424⟩⟩,⟨⟨Z557,(R Z4822 u76 76),Z557,Z557⟩,⟨(R (R Z1496 u94 94) u125 125),Z5575,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z6937 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3966,(R (R Z7589 u28 28) u98 98),Z3966,Z3966⟩⟩,⟨⟨(R u65 Z845 65),Z4975,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5702,Z1829,Z1829⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7075 u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4204 u96 96),Z7722,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨Z194,(R Z4464 u96 96),Z7841,Z194⟩,⟨Z1075,(R Z5318 u107 107),Z1075,Z1075⟩,⟨(R u48 Z2044 48),(R Z6732 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7322 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z361 71),Z4703,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2261 48),(R Z6862 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3501,(R (R Z7466 u98 98) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u79 79),(R Z4843 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1666 1),(R Z5609 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R Z6973 u31 31),Z2576,Z2576⟩,⟨(R Z4010 u76 76),Z7613,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z899,Z5019,Z899,Z899⟩,⟨(R (R Z1868 u98 98) u116 116),Z5743,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u63 Z2830 63),(R (R (R Z7129 u28 28) u74 74) u98 98),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4263 u96 96),(R Z7748 u28 28),(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4334 u107 107),(R (R Z7770 u31 31) u98 98),(R u65 Z24 65)⟩,⟨(R u84 Z947 84),Z5204,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1920,Z5781,Z1920,Z1920⟩,⟨Z2878,(R Z7166 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z288,(R Z4555 u107 107),Z288,Z288⟩,⟨(R u7 Z1132 7),Z5357,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6773,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z7359 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),(R Z4769 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,Z5496,Z1374,Z1374⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6890 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3644,(R Z7503 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4874 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5647 u96 96),Z1765,Z1765⟩,⟨Z2655,(R Z7010 u98 98),Z2655,Z2655⟩,⟨Z4064,(R Z7654 u31 31),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4404,(R Z7786 u31 31),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5263,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5811 u107 107),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7242,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4603 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,Z5379,Z1177,Z1177⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6816 u116 116),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z514,(R (R Z4800 u76 76) u96 96),Z514,Z514⟩,⟨(R (R Z1443 u76 76) u96 96),Z5540,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6922 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3795,Z7546,Z3795,Z3795⟩⟩,⟨⟨Z779,(R Z4939 u96 96),Z779,Z779⟩,⟨(R Z1817 u107 107),(R Z5674 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2674,(R (R Z7058 u28 28) u74 74),Z2674,Z2674⟩,⟨Z4106,Z7682,Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4446 u96 96),(R (R Z7810 u98 98) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5860,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7276 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4639,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨Z2246,(R Z6845 u28 28),Z2246,Z2246⟩,⟨Z3430,(R Z7448 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z4827 u76 76) u96 96),Z599,Z599⟩,⟨Z1590,Z5582,Z1590,Z1590⟩,⟨(R u121 Z2538 121),Z6942,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z3983 u76 76),(R Z7593 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4986 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨Z2757,(R (R Z7080 u74 74) u116 116),Z2757,Z2757⟩,⟨Z4223,(R (R Z7735 u28 28) u31 31),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4484,(R Z7849 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5334,Z1082,Z1082⟩,⟨Z2059,(R Z6743 u74 74),Z2059,Z2059⟩,⟨(R u128 Z3103 128),Z7331,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4714,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5461,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6866,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3517,Z7474,Z3517,Z3517⟩⟩,⟨⟨Z652,(R Z4847 u76 76),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5615 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6979,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4020 u76 76),Z7620,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R u84 Z904 84),(R Z5027 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨(R u63 Z2840 63),(R (R Z7133 u28 28) u74 74),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4272,(R (R Z7752 u28 28) u116 116),Z4272,Z4272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29009 ok29009)
