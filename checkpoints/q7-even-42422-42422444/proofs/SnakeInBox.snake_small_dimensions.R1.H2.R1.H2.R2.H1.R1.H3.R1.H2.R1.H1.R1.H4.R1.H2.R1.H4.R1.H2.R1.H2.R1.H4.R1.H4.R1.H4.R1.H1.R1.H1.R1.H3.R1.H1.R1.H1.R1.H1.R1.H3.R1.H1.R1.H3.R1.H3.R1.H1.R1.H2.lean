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
private def s30630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035940071326973963) (lf 8191327260602071187536) (lf 155653)) (node (lf 10847144912192639614982) (lf 954862082686713908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768067) (lf 8855491123045232099428) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194321) (lf 8191120068630932701216) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269899) (lf 1116987273641295896) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 9150503894947532996662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 104462732001288) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 909831589339938852) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 1080992560946429976) (lf 1204243) (lf 1204243)) (node (lf 64874877435926) (lf 112155958018112) (lf 64874877435926) (lf 64874877435926)) (node (lf 999919527894007962) (lf 828755799320117260) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309935) (lf 104465013997610) (lf 3309935) (lf 3309935))) (node (node (lf 10537361549) (lf 7822239236948668891180) (lf 10537361549) (lf 10537361549)) (node (lf 56630687899719) (lf 9150539935839179931724) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 999903580947988502) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 900818886352863239) (lf 118759604682840) (lf 900818886352863239) (lf 900818886352863239)))) (node (node (node (lf 1138823) (lf 126450683002891) (lf 1138823) (lf 1138823)) (node (lf 11879620745) (lf 918833285802065972) (lf 11879620745) (lf 11879620745)) (node (lf 114362968260748) (lf 7453160220494521352200) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859763) (lf 891817190561988640) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 1116992771199516696) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 8855419040162426601526) (lf 12819226795) (lf 12819226795)) (node (lf 5906276420) (lf 7969885227341442498568) (lf 5906276420) (lf 5906276420)) (node (lf 3195163) (lf 7453250308979743342630) (lf 3195163) (lf 3195163))) (node (node (lf 14295474309) (lf 9150395794262824747036) (lf 14295474309) (lf 14295474309)) (node (lf 16711622837) (lf 1026940568519524416) (lf 16711622837) (lf 16711622837)) (node (lf 5973352481) (lf 1071957875780075532) (lf 5973352481) (lf 5973352481)) (node (lf 119856096296984) (lf 1071957878195994672) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 2214797329) (lf 7527172396562072010796) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177416278150) (lf 9150666036628746534988) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196222757368004680) (lf 7453223280784909303834) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1035927978913873974) (lf 108864402686022) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 4630618117) (lf 1080989262411497483) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1080962874132316212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8191075019440519381000) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 8191264183819008819232) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 981894675969933336) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 8855337977568157040698) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 1071931485487693832) (lf 8120901719) (lf 8120901719)) (node (lf 3244331) (lf 891817190964641830) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546408279781031942) (lf 8633977032190565351452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309487) (lf 9150503904843137646664) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 1071933684510949388) (lf 15504007331) (lf 15504007331)) (node (lf 918820095219302428) (lf 999895881279586352) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 9150621005030519259220) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207784521898) (lf 8781442897289941483546) (lf 129207784521898) (lf 129207784521898)) (node (lf 1053944576715079738) (lf 130854635290728) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 1630343) (lf 1026906483658555416) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 100061330014262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965261) (lf 7305676339897124077576) (lf 7583965261) (lf 7583965261)) (node (lf 901214) (lf 7453250307880231714852) (lf 901214) (lf 901214))) (node (node (lf 3288473609) (lf 1117009263874179096) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8486529196882861523002) (lf 12550824099) (lf 12550824099)) (node (lf 16644776136) (lf 828750301761896460) (lf 16644776136) (lf 16644776136)) (node (lf 3293511) (lf 8781587019075087368230) (lf 3293511) (lf 3293511))) (node (node (lf 102814874558611) (lf 8634103132980131954716) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 1876132) (lf 8191102048734865047574) (lf 1876132) (lf 1876132)) (node (lf 918828887084204043) (lf 909835988728627270) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 99517413499043) (lf 9150611975841031946284) (lf 99517413499043) (lf 99517413499043)) (node (lf 118761216090248) (lf 1080992560946430038) (lf 118761216090248) (lf 118761216090248)) (node (lf 131407411994799) (lf 8781587012478017601562) (lf 131407411994799) (lf 131407411994799)) (node (lf 126453166161984) (lf 8781560015069509140550) (lf 126453166161984) (lf 126453166161984))))) (node (node (node (node (lf 155659) (lf 1080976068271767563) (lf 999917871512141912) (lf 155659)) (node (lf 12282355879) (lf 1035926877187342388) (lf 12282355879) (lf 12282355879)) (node (lf 8634058123378647646346) (lf 9150666050922397696102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507124760752) (lf 7674638256163890004000) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 42333143965709) (lf 1053941275965161496) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 8486457137089800208438) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 999903580008464392) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 104464611344420) (lf 3162383) (lf 3162383))) (node (node (lf 1269907) (lf 7379472334386467536924) (lf 1269907) (lf 1269907)) (node (lf 105015642841239) (lf 116554004594752) (lf 105015642841239) (lf 105015642841239)) (node (lf 778331) (lf 7969759128750899150860) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 8781541985277836836906) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 837764092986343468) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 1053954470104973388) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 7453376400973216923670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1026919680147488820) (lf 130854232637544) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 1204363) (lf 136348502523990) (lf 1204363) (lf 1204363)) (node (lf 101166882275492) (lf 9150503893848021368884) (lf 101166882275492) (lf 101166882275492)) (node (lf 13960323212) (lf 855768600722751496) (lf 13960323212) (lf 13960323212)) (node (lf 991351) (lf 999903581619077152) (lf 991351) (lf 991351))) (node (node (lf 6346382602072256233604) (lf 1116994970222805016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 7674755336560062316552) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244321) (lf 7453277330577507614758) (lf 3244321) (lf 3244321))) (node (node (lf 116558702723204) (lf 837755298369716252) (lf 116558702723204) (lf 116558702723204)) (node (lf 3959832618) (lf 1053967664244621376) (lf 3959832618) (lf 3959832618)) (node (lf 51682952740896) (lf 936853185493598220) (lf 51682952740896) (lf 51682952740896)) (node (lf 128652189450264) (lf 999903582692818992) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 10805805200) (lf 8486403088396713525292) (lf 10805805200) (lf 10805805200)) (node (lf 48933166964805) (lf 1053958868151484500) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 7453232287984164061210) (lf 61030076604459) (lf 61030076604459)) (node (lf 102263910039610) (lf 999910180702109770) (lf 102263910039610) (lf 102263910039610)))) (node (node (node (lf 11074084997) (lf 1080990361923141643) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 8855419039062914973748) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 7453223270889304653832) (lf 13893198023) (lf 13893198023)) (node (lf 66528373178456) (lf 936836690403262496) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1433739) (lf 1080973869248479256) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 9150503897146556252218) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120901717) (lf 6125012663782550487052) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 104464745562150) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768329) (lf 954848888681562140) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819284142) (lf 8486457146985404858440) (lf 12819284142) (lf 12819284142)) (node (lf 1876069) (lf 855771900197208086) (lf 1876069) (lf 1876069)) (node (lf 1026906486276390940) (lf 114361961480272) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 12013854883) (lf 981879282807259180) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 1026940568519524438) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211051) (lf 909831588668850202) (lf 7584211051) (lf 7584211051)) (node (lf 1116994971498381370) (lf 108858631045188) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548142616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1080963973643763766) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 792708305771692040) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195139) (lf 7453277329477995986980) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 128649974693912) (lf 5436219409) (lf 5436219409)) (node (lf 3557179428) (lf 8634112156672061128762) (lf 3557179428) (lf 3557179428)) (node (lf 50033349713947) (lf 8191075021639542636556) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244363) (lf 855780697632538666) (lf 3244363) (lf 3244363))) (node (node (lf 837755303000948874) (lf 8855473069064303984668) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1017928978064261315) (lf 8634112164368642523208) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61029942616103) (lf 7969786155846221561878) (lf 61029942616103) (lf 61029942616103)) (node (lf 981879286095626284) (lf 108864000032838) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 15369347237) (lf 9150666019036560490540) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 8634103167064992415834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 7453223284083444187168) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 131948912050187) (lf 8781587036667273412678) (lf 131948912050187) (lf 131948912050187))))) (node (node (node (node (lf 548883) (lf 1026937272333533268) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 7527172400960118521908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 7453115184498247565320) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 101165807730720) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 900819985864507416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 981884780365398070) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 909801896486141960) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 7674755351953225105444) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 7379508363183486566428) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1053958868151468096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967062734) (lf 7453277316283856453644) (lf 14967062734) (lf 14967062734)) (node (lf 94567328481304) (lf 909820590197129258) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 6375596055) (lf 954857684640202796) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 8634058123372137234508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 7969903249436533407766) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080962874132037639) (lf 118760007204932) (lf 1080962874132037639) (lf 1080962874132037639)))) (node (node (node (lf 1597587) (lf 1035947770391609434) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 8486457135990288580660) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 7674539163777948139528) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 999887084515262496) (lf 974951) (lf 974951))) (node (node (lf 7527046286980775231620) (lf 125351036977176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 8855491097756464660534) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 8781559980984648679432) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 116560313417860) (lf 8855274910680699322396) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015911276699) (lf 1080992560946430016) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 909804095509397516) (lf 7181475939) (lf 7181475939)) (node (lf 136348770959384) (lf 8781541988576371720240) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 1319056) (lf 918828887755554860) (lf 1319056) (lf 1319056)) (node (lf 57729796874311) (lf 8634058127770183745620) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830449360938) (lf 7453250302382673575962) (lf 58830449360938) (lf 58830449360938)) (node (lf 102263910219834) (lf 999913479236993104) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 1105927) (lf 1117019160754192486) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 8855491096656953032756) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 855775197792616456) (lf 16040714439) (lf 16040714439)) (node (lf 16712130777) (lf 999887085186564128) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695919) (lf 1026932871938015256) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8634031091878768312378) (lf 3959873587) (lf 3959873587)) (node (lf 5973286937) (lf 855768600991186956) (lf 5973286937) (lf 5973286937)) (node (lf 3178821) (lf 7674737338654227218470) (lf 3178821) (lf 3178821))) (node (node (lf 48380659310600) (lf 9150539909450900865052) (lf 48380659310600) (lf 48380659310600)) (node (lf 4362469408) (lf 981894675970048072) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442500) (lf 720658410730946582) (lf 57181383442500) (lf 57181383442500)) (node (lf 1053928084040663068) (lf 130854635896942) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 8338730055520019054755) (lf 1116987273641639980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 1117012562409111638) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960551) (lf 936833390257668122) (lf 7449960551) (lf 7449960551)) (node (lf 9060401216) (lf 972891874627551300) (lf 9060401216) (lf 9060401216)))) (node (node (node (lf 13490069641) (lf 900814488306286616) (lf 13490069641) (lf 13490069641)) (node (lf 26391299309580) (lf 8043681236124437119030) (lf 26391299309580) (lf 26391299309580)) (node (lf 132505178579089) (lf 101164197117960) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 909828290805055524) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 1080983764853276696) (lf 14026940557) (lf 14026940557)) (node (lf 12148170917) (lf 9150666026733141884986) (lf 12148170917) (lf 12148170917)) (node (lf 50033282596890) (lf 7969732107153134878732) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211601) (lf 909828291207708714) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 9150639012831959007304) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 936849887629803542) (lf 131407143526599) (lf 131407143526599)) (node (lf 1053936880133685292) (lf 999910180299456586) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 125906229502117) (lf 819754093999734836) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 8855473103149164445786) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 855775199403229216) (lf 62129856913489) (lf 62129856913489)) (node (lf 136348770959424) (lf 8781650087062056714310) (lf 136348770959424) (lf 136348770959424))))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 8633977045384704884788) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099788) (lf 6493929528659879837704) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023651) (lf 972878685319921696) (lf 2023651) (lf 2023651))) (node (node (lf 112709673787525) (lf 1026920777309929496) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702695) (lf 1080963973643943990) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 74773770567688) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 8191291207615796346916) (lf 3227927) (lf 3227927))) (node (node (lf 12147990675) (lf 8412526031313100505116) (lf 12147990675) (lf 12147990675)) (node (lf 9076653868811560468630) (lf 126450683002944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062734) (lf 936849886958714892) (lf 14967062734) (lf 14967062734)) (node (lf 102263909990424) (lf 936849889374634032) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 35736342732825) (lf 1035922479140831276) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007486173379) (lf 8634112166567665778764) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 972859989864153110) (lf 62129454227529) (lf 62129454227529)) (node (lf 100064618348598) (lf 909835989131280454) (lf 100064618348598) (lf 100064618348598)))) (node (node (node (lf 872488965) (lf 1080983766665396314) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 981883680853770292) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 855771899257683976) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 891800694129475616) (lf 7986798647) (lf 7986798647))) (node (node (lf 253963) (lf 136347495432216) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 1080966172667019322) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973401685) (lf 8191327221019652587528) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 999900283486847014) (lf 3309863) (lf 3309863))) (node (node (lf 47832447000599) (lf 1035913683047809052) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155454618) (lf 8043699260418551283784) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789635) (lf 8781541968785162420236) (lf 15369789635) (lf 15369789635)) (node (lf 837755301926486044) (lf 7969930285327948841008) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 3422855203) (lf 8855355984270085161004) (lf 3422855203) (lf 3422855203)) (node (lf 57729259986953) (lf 8855464092651374805076) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 855780696558796826) (lf 129207851638955) (lf 129207851638955)) (node (lf 1026922978950807610) (lf 118760007336024) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 581639) (lf 1117021359777448042) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 837769592020877366) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843434569) (lf 8191102041038283653128) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986864223) (lf 855775199671664676) (lf 7986864223) (lf 7986864223))) (node (node (lf 2214731789) (lf 1117004865827602456) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 1053944574500323386) (lf 12148170899) (lf 12148170899)) (node (lf 136354006204616) (lf 693631315408535564) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162439) (lf 8191264187117543702566) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 1116978477548617756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1080973869248593992) (lf 5033730115) (lf 5033730115)) (node (lf 1876194) (lf 8191093041535610290198) (lf 1876194) (lf 1876194)) (node (lf 810742494416699403) (lf 118759604551748) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 10773348923200854310916) (lf 9150566939844758159404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211819656) (lf 1117018059967332438) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192090799) (lf 7674755346455666966554) (lf 132507192090799) (lf 132507192090799)) (node (lf 125353386082368) (lf 122052770775108) (lf 125353386082368) (lf 125353386082368)))) (node (node (node (lf 221195) (lf 981879282806915096) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 918834385313693750) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855378520966094717072) (lf 972878683709308936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293449) (lf 101166076461092) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 1117018059967332376) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 981894675969933376) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489244874) (lf 7305658327697637818380) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309929) (lf 891817191233077290) (lf 3309929) (lf 3309929))) (node (node (lf 1946370060) (lf 8043591158634331406380) (lf 1946370060) (lf 1946370060)) (node (lf 97926681079912863791333380) (lf 8412670172889455689804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 1071957876451164182) (lf 135805726941351) (lf 135805726941351)) (node (lf 1116987273641295879) (lf 999913478834339920) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 1368103) (lf 8412553066105004310580) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 9150666044325327929434) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129789796432) (lf 747685506053357600) (lf 62129789796432) (lf 62129789796432)) (node (lf 1117002667811340360) (lf 8781587038866296668234) (lf 1117002667811340360) (lf 1117002667811340360)))))) (node (node (node (node (node (lf 286725) (lf 1035940073810214988) (lf 972891875701358672) (lf 286725)) (node (lf 11745419427) (lf 98961818386484) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 9150639028225121796196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194289) (lf 828759099197227040) (lf 16175194289) (lf 16175194289))) (node (node (lf 1400971) (lf 98961818288152) (lf 1400971) (lf 1400971)) (node (lf 96768634470540) (lf 954863182332723254) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 891817188951375880) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 936853187104210980) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1117021358502264856) (lf 1812127763) (lf 1812127763)) (node (lf 64874877337622) (lf 1053954470104891456) (lf 64874877337622) (lf 64874877337622)) (node (lf 1826911) (lf 855777397084340236) (lf 1826911) (lf 1826911)) (node (lf 3342703) (lf 1071961176328224810) (lf 3342703) (lf 3342703))) (node (node (lf 10805813389) (lf 819749695953223724) (lf 10805813389) (lf 10805813389)) (node (lf 47834057990211) (lf 981896874993303628) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071983720075411622) (lf 104463671820310) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 900818886352863243) (lf 1071975470918910040) (lf 900818886352863243) (lf 900818886352863243)))) (node (node (node (lf 1204359) (lf 126453166162006) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 8043699249423435006004) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 7674521149379438624776) (lf 114362968260748) (lf 114362968260748)) (node (lf 1728691) (lf 909831589071503392) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 102258876825624) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 9150566945342316298294) (lf 16040452267) (lf 16040452267)) (node (lf 14564368595) (lf 8191246156226359771144) (lf 14564368595) (lf 14564368595)) (node (lf 3244315) (lf 8781415882289246978086) (lf 3244315) (lf 3244315))) (node (node (lf 14295670941) (lf 7822239228152575868956) (lf 14295670941) (lf 14295670941)) (node (lf 136351858475188) (lf 1035947767908483136) (lf 136351858475188) (lf 136351858475188)) (node (lf 6308954192) (lf 104463000436748) (lf 6308954192) (lf 6308954192)) (node (lf 125353654517784) (lf 891817191635730480) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 4362346521) (lf 7822320301741961707564) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 981901273039814740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044872) (lf 828753601236353050) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1080963973643681803) (lf 1071965575716913222) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 4630814725) (lf 1117018061242564708) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 1116991671688151092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 720650714149552136) (lf 14027448519) (lf 14027448519)) (node (lf 136356019617974) (lf 909815092638990368) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1187975) (lf 1026930672914726936) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 9150485882748046737466) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 7453160222693544607756) (lf 5973401625) (lf 5973401625)) (node (lf 3260715) (lf 909831589474156582) (lf 3260715) (lf 3260715))) (node (node (lf 100065692762246) (lf 9150485866255372320796) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015844192430) (lf 954873077937373256) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442819) (lf 7453178242589612261398) (lf 15772442819) (lf 15772442819)) (node (lf 981870486713761803) (lf 8781650074967428808752) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 12013838499) (lf 8634031084182186917932) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 8855491114249139077204) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 909828290133966874) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1080966172666970119) (lf 909835981346619460) (lf 1080966172666970119) (lf 1080966172666970119)))) (node (node (node (lf 1122313) (lf 1035913683047514136) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 981884780365217846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965257) (lf 7453250292487068925960) (lf 7583965257) (lf 7583965257)) (node (lf 2040049) (lf 7969759141945038684196) (lf 2040049) (lf 2040049))) (node (node (lf 5435957257) (lf 119852807929880) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 8634103149472806371386) (lf 12550824083) (lf 12550824083)) (node (lf 136354006204616) (lf 855771899526119436) (lf 136354006204616) (lf 136354006204616)) (node (lf 3342663) (lf 999890383721447462) (lf 3342663) (lf 3342663))) (node (node (lf 120407060603027) (lf 8855464061865049227292) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7453250300183650320406) (lf 1892455) (lf 1892455)) (node (lf 94563771711499) (lf 936857586492899398) (lf 94563771711499) (lf 94563771711499))) (node (node (lf 125906229436579) (lf 8855473077860397006892) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1117021358502264918) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 8781650062872800903194) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 128651921014848) (lf 7969930297422576746566) (lf 128651921014848) (lf 128651921014848))))) (node (node (node (node (lf 286731) (lf 1080976070084001868) (lf 1071975465952804952) (lf 286731)) (node (lf 15503581351) (lf 1053941275965259828) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 9150666053121420951658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7969786161343779700768) (lf 974947) (lf 974947))) (node (node (lf 42333143932933) (lf 1080962874132037656) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719403) (lf 8634031089679745056822) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 104462732296200) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 1071961175925571620) (lf 3211535) (lf 3211535))) (node (node (lf 1466515) (lf 8633850931400998748188) (lf 1466515) (lf 1466515)) (node (lf 100617327796375) (lf 981901273039798336) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 8191120057635816423436) (lf 778327) (lf 778327)) (node (lf 126452897726475) (lf 7674755355251759988778) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 6375612447) (lf 7379535393577343860780) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1080976068271849548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 8191246163922941165590) (lf 62129454243941) (lf 62129454243941)) (node (lf 1026919677798285323) (lf 108864402407492) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1335435) (lf 136348770959446) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 954862082821095476) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 693629113969360904) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 104464342908960) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 112155286831128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 8634112154473037873206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 7969903241739952013320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178789) (lf 8781442903887011250214) (lf 3178789) (lf 3178789))) (node (node (lf 116560313417874) (lf 8043618171436002656284) (lf 116560313417874) (lf 116560313417874)) (node (lf 3959832602) (lf 1117018059967332416) (lf 3959832602) (lf 3959832602)) (node (lf 5906235424) (lf 999903580276899852) (lf 5906235424) (lf 5906235424)) (node (lf 136347495104519) (lf 909823886718697520) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 10805805200) (lf 8855337969871575646252) (lf 10805805200) (lf 10805805200)) (node (lf 57729259987013) (lf 1080980466318360660) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320979018) (lf 8781397861293667696666) (lf 60480320979018) (lf 60480320979018)) (node (lf 918836583665713163) (lf 111063425941578) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 1155205) (lf 1080990363735162982) (lf 1155205) (lf 1155205)) (node (lf 102816082665643) (lf 9150566944242804670516) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 7969732104954111623176) (lf 14966972619) (lf 14966972619)) (node (lf 8121139304) (lf 8781587015776552484896) (lf 8121139304) (lf 8121139304))) (node (node (lf 1695883) (lf 1117002666804314136) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 954865381355978810) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 6272586616372495335436) (lf 5973385241) (lf 5973385241)) (node (lf 3244337) (lf 1071961176059789350) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233367) (lf 8412670146501176623132) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015844192430) (lf 8634031099575349706824) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731139264581) (lf 7453205264187376533526) (lf 57731139264581) (lf 57731139264581)) (node (lf 1035913683047514123) (lf 118760007991384) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 15235080355) (lf 1035922479141011500) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 1035947767908483158) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211047) (lf 936853186433122330) (lf 7584211047) (lf 7584211047)) (node (lf 109960223064128) (lf 936859778536783940) (lf 109960223064128) (lf 109960223064128)))) (node (node (node (lf 9740205143286557491204) (lf 819749693805658136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 1116992771199598646) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 7453277314084833198088) (lf 132505178595529) (lf 132505178595529)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 131948912230424) (lf 9731940489) (lf 9731940489)) (node (lf 434226) (lf 8855473085556978401338) (lf 434226) (lf 434226)) (node (lf 51683154083914) (lf 828752500785184780) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293515) (lf 7453277332776530870314) (lf 3293515) (lf 3293515))) (node (node (lf 981870491076804746) (lf 9150620974244193681436) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 42336097181763) (lf 8855473093253559795784) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 104465953898518) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026915279751708683) (lf 1071965575314260038) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 12148056197) (lf 7379517383576880857140) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918090) (lf 8855464095949909688410) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 7969732118148251156512) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 131950724382784) (lf 8191327255104513048646) (lf 131950724382784) (lf 131950724382784))))) (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 7822320306140008218676) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 7969624018563054534664) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 891813892027105312) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 918834384642424856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1026920777310191670) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 936823494653018120) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 7969903257133114802212) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1117009263874179136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827034) (lf 7969786150348663422988) (lf 1827034) (lf 1827034)) (node (lf 100064618266648) (lf 8781559999676346351658) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 1318945) (lf 94563771875372) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 9150566957436944203852) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454243913) (lf 8191264178321450680342) (lf 62129454243913) (lf 62129454243913)) (node (lf 1080962874132037643) (lf 122058542137412) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 1597603) (lf 1053962168632688730) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8634031088580233429044) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 693629116385280008) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 87967910101024) (lf 974935) (lf 974935))) (node (node (lf 253969) (lf 126450682822680) (lf 253969) (lf 253969)) (node (lf 62126769446929) (lf 9150639002936354357302) (lf 62126769446929) (lf 62126769446929)) (node (lf 4353854988144777773126) (lf 7969930263337716285448) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1117021358502264896) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 972854491232108556) (lf 7181492323) (lf 7181492323)) (node (lf 774704900767711243) (lf 7674755358550294872112) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 1335331) (lf 8412634126500250615852) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 9150566961834990714964) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 7674611231267590848538) (lf 131407411962059) (lf 131407411962059)) (node (lf 981886979388424203) (lf 114361960824912) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 73735) (lf 1080992560946429963) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 9150639001836842729524) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 747672309497905160) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 8781650066171335786528) (lf 16712130745) (lf 16712130745))) (node (node (lf 927837190414745734) (lf 1035940071326973976) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12282405043) (lf 8855392020763685584954) (lf 12282405043) (lf 12282405043)) (node (lf 8120901657) (lf 7453178237092054122508) (lf 8120901657) (lf 8120901657)) (node (lf 3195205) (lf 8191246172719034187814) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 1026906483659030556) (lf 1269787) (lf 1269787)) (node (lf 4362469408) (lf 1026930672914841672) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442468) (lf 828752501456273430) (lf 57181383442468) (lf 57181383442468)) (node (lf 1080949679992307723) (lf 108863999754308) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1035953265466703958) (lf 119310502125705) (lf 119310502125705)) (node (lf 110620845065368920025317422) (lf 84669375217690) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 5771886603) (lf 999913472794427460) (lf 5771886603) (lf 5771886603)))) (node (node (node (lf 900799099506311300) (lf 918828887084204056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741830492172) (lf 8855337975369133785142) (lf 24741830492172) (lf 24741830492172)) (node (lf 132505178546321) (lf 891813890416492552) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211529) (lf 936849888569327652) (lf 3211529) (lf 3211529))) (node (node (lf 10805715081) (lf 1117012562409111576) (lf 10805715081) (lf 10805715081)) (node (lf 12416622757) (lf 918844280247222336) (lf 12416622757) (lf 12416622757)) (node (lf 122610245066907) (lf 6272640659568023879692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244369) (lf 999900283755282474) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236557) (lf 7379508371979579588652) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 9150666034429723279432) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 972878684648833046) (lf 131407143526567) (lf 131407143526567)) (node (lf 1080958476085460999) (lf 111063023288394) (lf 1080958476085460999) (lf 1080958476085460999))) (node (node (lf 125905692565637) (lf 8412535051706494795828) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 9150621008329054142554) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913457) (lf 7453232291282698944544) (lf 62129856913457) (lf 62129856913457)) (node (lf 954873081225707592) (lf 7969930299621600002122) (lf 954873081225707592) (lf 954873081225707592))))) (node (node (node (node (lf 1204357) (lf 119855827861590) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 8855337974269622157364) (lf 11879637129) (lf 11879637129)) (node (lf 42336164282380) (lf 828744803935240200) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023635) (lf 999900283084193824) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 1035927976698888216) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 1116992771199778870) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547396) (lf 1071931485487398920) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277079) (lf 828755801064947750) (lf 3277079) (lf 3277079))) (node (node (lf 14295474323) (lf 8486313007608072929308) (lf 14295474323) (lf 14295474323)) (node (lf 12416639157) (lf 128649974693952) (lf 12416639157) (lf 12416639157)) (node (lf 6376071249) (lf 972878683977744396) (lf 6376071249) (lf 6376071249)) (node (lf 109960223064088) (lf 972878686393663536) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 2214830105) (lf 1053936877918748716) (lf 2214830105) (lf 2214830105)) (node (lf 927851487757353094) (lf 8855473095452583051340) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 6272613645666841002010) (lf 66527500738633) (lf 66527500738633)) (node (lf 100059853537291) (lf 936857586895552582) (lf 100059853537291) (lf 100059853537291)))) (node (node (node (lf 2483101701) (lf 1117012563415990362) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 1026919677798563892) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 720650711733633032) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 8781541979780278698016) (lf 7986667575) (lf 7986667575))) (node (node (lf 385035) (lf 918844280247222296) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 1116994970222854202) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 972852293282758664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326247) (lf 101166210678822) (lf 3326247) (lf 3326247))) (node (node (lf 84022336846697872777953286) (lf 1053928081825726492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155389082) (lf 8412634141893413404744) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789603) (lf 7674755338759085572108) (lf 15369789603) (lf 15369789603)) (node (lf 85766202163211) (lf 8191291214212866113584) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 6644080675) (lf 9150503889449974857772) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852101) (lf 9150611997831264501844) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139978) (lf 7453277323980437848090) (lf 130857656139978) (lf 130857656139978)) (node (lf 1035930175722176523) (lf 1071975471321563224) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 1122439) (lf 1117024658312331376) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 8855274924974350483510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965263) (lf 747672311913824264) (lf 7583965263) (lf 7583965263)) (node (lf 7919747166) (lf 7453232293481722200100) (lf 7919747166) (lf 7919747166))) (node (node (lf 3288473613) (lf 116554004594712) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 1116994970223034426) (lf 12550856883) (lf 12550856883)) (node (lf 14564360392) (lf 8781343810401557757964) (lf 14564360392) (lf 14564360392)) (node (lf 3211591) (lf 909818391173873702) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 8486484144393913319452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644342851) (lf 1117002666804428872) (lf 6644342851) (lf 6644342851)) (node (lf 15369781412) (lf 828753600967917590) (lf 15369781412) (lf 15369781412)) (node (lf 837764092583575563) (lf 122058139484228) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 11611185315) (lf 8486529189186280128556) (lf 11611185315) (lf 11611185315)) (node (lf 114362699792520) (lf 1053968763756265558) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192058063) (lf 909811794104107034) (lf 132507192058063) (lf 132507192058063)) (node (lf 125353654517824) (lf 7674755370644922777670) (lf 125353654517824) (lf 125353654517824)))) (node (node (node (lf 352267) (lf 1026915279751708696) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8412634131997808754742) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 999900281473581064) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326217) (lf 1071957877390688292) (lf 3326217) (lf 3326217))) (node (node (lf 14027071633) (lf 1053968763756265496) (lf 14027071633) (lf 14027071633)) (node (lf 65424633159703) (lf 1035937872303685696) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 7453232280287582666764) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342697) (lf 909831589742592042) (lf 3342697) (lf 3342697))) (node (node (lf 2147721228) (lf 9150395803058917769260) (lf 2147721228) (lf 2147721228)) (node (lf 97926681115941660810297348) (lf 8486457149184428113996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 891817189890899990) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116987274916986924) (lf 114361558171728) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 56628540203047) (lf 8633913994989921583156) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439491) (lf 8634112179761805312100) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129789796400) (lf 8781397864592202580000) (lf 62129789796400) (lf 62129789796400)) (node (lf 981896874993221643) (lf 972888577166475338) (lf 981896874993221643) (lf 981896874993221643)))))) (node (node (node (node (node (lf 548869) (lf 1053954470104891403) (lf 8781623070961850581072) (lf 548869)) (node (lf 12282290339) (lf 981883680853590068) (lf 12282290339) (lf 12282290339)) (node (lf 8634004080183119200394) (lf 9150666049822886068324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191877809) (lf 855780696961450016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1663115) (lf 1026919677798285336) (lf 1663115) (lf 1663115)) (node (lf 95119165653132) (lf 8043735279319965663286) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 909831587460890632) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 972881984123240484) (lf 3293453) (lf 3293453))) (node (node (lf 5570256915) (lf 1117024657037197336) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091763) (lf 1080976068271767616) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087639) (lf 7305676342096147333132) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 909820588183814186) (lf 3252619) (lf 3252619))) (node (node (lf 87971467575436) (lf 8855256905078282829868) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630151012419) (lf 1026932871938097228) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108012517094375590) (lf 909809593067536406) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 918833289090400308) (lf 122058139566174) (lf 918833289090400308) (lf 918833289090400308)))) (node (node (node (lf 1335431) (lf 128651921014870) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 8633995059783214399540) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 8191029983444245594120) (lf 114362968260748) (lf 114362968260748)) (node (lf 135255098540210) (lf 936853186835775520) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112711552835717) (lf 102260353220632) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 14497259730) (lf 891787499989942280) (lf 14497259730) (lf 14497259730)) (node (lf 3277083) (lf 828759099599880230) (lf 3277083) (lf 3277083))) (node (node (lf 14295670917) (lf 8412535038512355262492) (lf 14295670917) (lf 14295670917)) (node (lf 1531963) (lf 1053962166686400576) (lf 1531963) (lf 1531963)) (node (lf 6308954144) (lf 891817189219811340) (lf 6308954144) (lf 6308954144)) (node (lf 126452897726488) (lf 909831590145245232) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 4362346513) (lf 900814489246040108) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 1026937269984608340) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 855775199000576026) (lf 1925227) (lf 1925227)) (node (lf 1116992772475125814) (lf 936859785918808138) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 9463472261) (lf 1053968763756265483) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 8412697181293080428596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14966989007) (lf 828752500516749320) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8781559994178788212768) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 1035937872303685656) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 8412634134196832010298) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882073) (lf 7969669056758351577100) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 972881984257458214) (lf 3309867) (lf 3309867))) (node (node (lf 10134634630) (lf 8633995046589074866204) (lf 10134634630) (lf 10134634630)) (node (lf 12819316918) (lf 8043735289215570313288) (lf 12819316918) (lf 12819316918)) (node (lf 15772442787) (lf 6051252714582900473878) (lf 15772442787) (lf 15772442787)) (node (lf 981870490002604060) (lf 108864403341382) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 15235063971) (lf 8855392013067104190508) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 9150639019429028773972) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 936849887898239002) (lf 1957999) (lf 1957999)) (node (lf 1080966172666970123) (lf 936857579513495620) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 9739988966106397196292) (lf 1053928081825431576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 1026920777310011446) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 8781415865796572561416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2031856) (lf 828759099465662500) (lf 2031856) (lf 2031856))) (node (node (lf 3288604689) (lf 125351037157400) (lf 3288604689) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 8855464078357723643962) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 7453205258689818394636) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 8781650069469870669862) (lf 3162443) (lf 3162443))) (node (node (lf 120409073885339) (lf 9150611967044938924060) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 8855464086054305038408) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 855780696290361366) (lf 57731273482311) (lf 57731273482311)) (node (lf 94567328825388) (lf 972886383511928902) (lf 94567328825388) (lf 94567328825388))) (node (node (lf 12148121765) (lf 9150620983040286703660) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1117024657037197398) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796782) (lf 828752502127362080) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 128649974513675) (lf 8191291226307494019142) (lf 128649974513675) (lf 128649974513675))))) (node (node (node (node (lf 548875) (lf 1117004866834595916) (lf 1071978764487688286) (lf 548875)) (node (lf 15503646887) (lf 1080962874132135988) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 5534653800828964536328) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8781442900588476366880) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 1116991671687872536) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 8855392018564662329398) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1071961174046523400) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 972867685371641892) (lf 3244303) (lf 3244303))) (node (node (lf 1728659) (lf 8855211860285916020764) (lf 1728659) (lf 1728659)) (node (lf 135802505322647) (lf 1026937269984591936) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909938767) (lf 765688909446594572) (lf 52232909938767) (lf 52232909938767)) (node (lf 136348770959367) (lf 7969903260431649685546) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 2080595991) (lf 837764094462738476) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1117004865827684428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 891795196571336726) (lf 66527500755045) (lf 66527500755045)) (node (lf 1035926879402246196) (lf 111063425695812) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1597579) (lf 1026940571136852058) (lf 1597579) (lf 1597579)) (node (lf 101166211170440) (lf 8043735278220454035508) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 7305604282303086018568) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 1071961175657136160) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 116553870213144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8855473083357955145782) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 8191264170624869285896) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195173) (lf 104465954029606) (lf 3195173) (lf 3195173))) (node (node (lf 116560313335940) (lf 8412553052910864777244) (lf 116560313335940) (lf 116560313335940)) (node (lf 3959767066) (lf 1080990361923141696) (lf 3959767066) (lf 3959767066)) (node (lf 1859683) (lf 104463000731660) (lf 1859683) (lf 1859683)) (node (lf 136348502523928) (lf 972874282441408560) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 1319068) (lf 9150485875051465343020) (lf 1319068) (lf 1319068)) (node (lf 40136939708425) (lf 1117009263874195540) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320978986) (lf 828755800259641370) (lf 60480320978986) (lf 60480320978986)) (node (lf 918836587893719098) (lf 1071967774740168778) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 11074117765) (lf 1117019160485757030) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 9150611980239078457396) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 6272640657369000624136) (lf 16040714443) (lf 16040714443)) (node (lf 8121139288) (lf 8191327234213792120864) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433735) (lf 954875276826345496) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 8412670162993851039802) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 6493947545257412608012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 909818389160558630) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346057) (lf 8486457122796149047324) (lf 48929945346057) (lf 48929945346057)) (node (lf 532528) (lf 8855392028460266979400) (lf 532528) (lf 532528)) (node (lf 57731139264549) (lf 7969714098252183502870) (lf 57731139264549) (lf 57731139264549)) (node (lf 1053928083772227612) (lf 122058542874718) (lf 1053928083772227612) (lf 1053928083772227612))) (node (node (lf 12013887651) (lf 1053936877918928940) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 1053962166686400598) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856897103) (lf 1071961175254482970) (lf 62129856897103) (lf 62129856897103)) (node (lf 112155286831115) (lf 972888576092618820) (lf 112155286831115) (lf 112155286831115)))) (node (node (node (lf 9740205143287027277830) (lf 837764092583575576) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 7527172402059630149686) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579145) (lf 7969786148149640167432) (lf 132505178579145) (lf 132505178579145)) (node (lf 3318163) (lf 104465954013220) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 136347495612440) (lf 10805715085) (lf 10805715085)) (node (lf 3557179428) (lf 9150620990736868098106) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083866) (lf 855774098549407756) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342667) (lf 7969786166841337839658) (lf 3342667) (lf 3342667))) (node (node (lf 981886983818403978) (lf 8855491083462813499420) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412161093) (lf 9150620998433449492552) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 101165136642070) (lf 61029808136231) (lf 61029808136231)) (node (lf 1035922479140667403) (lf 936859785516154954) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 15369412773) (lf 7527091336166825705524) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 9150612001129799385178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 8191093047033168429088) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 136348502523968) (lf 972886378143219782) (lf 136348502523968) (lf 136348502523968))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958870097805396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 900818887292551220) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 5682272789415183171592) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 909828290536620064) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136398098442) (lf 954863182198259736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 1035927976699150390) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 972852292208853000) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 909817291662245924) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 119852807929920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062734) (lf 101164465553420) (lf 14967062734) (lf 14967062734)) (node (lf 100064886702104) (lf 104465954111536) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 35736342749213) (lf 981879282807078956) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007083520195) (lf 8634103159368411021388) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755017) (lf 909809595080851478) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116991672695062580) (lf 12751536196) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 7158066364012550996100) (lf 1053962168901124186) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 8855392017465150701620) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 6051252706886319079432) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 7453376406470775062560) (lf 974903) (lf 974903))) (node (node (lf 385041) (lf 128649974513688) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 9150666024534118629430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 4353854988144777773078) (lf 8191291192222633558024) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 30238247673875) (lf 85767678853148) (lf 30238247673875) (lf 30238247673875)) (node (lf 102816351084699) (lf 1117024657037197376) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 7453376395475658784780) (lf 15504023779) (lf 15504023779)) (node (lf 774704907143184412) (lf 909823888732012592) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 8486529211176512684116) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 7969759136447480545306) (lf 131407411962027) (lf 131407411962027)) (node (lf 981886982677020730) (lf 1071971073275052112) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 188423) (lf 1080992562758418538) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 9150666023434607001652) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 7305658325498614562824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16711884985) (lf 1071944679627227168) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187857) (lf 1053954470104891416) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 9150539925943575281722) (lf 12550840499) (lf 12550840499)) (node (lf 66526426767385) (lf 7674539165976971395084) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227973) (lf 8781541983078813581350) (lf 3227973) (lf 3227973))) (node (node (lf 50031738724379) (lf 1053928081825906716) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1035937872303800392) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 7453223278585886048278) (lf 55531914428452) (lf 55531914428452)) (node (lf 1116978478555529244) (lf 111063023042628) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 1053967664244621398) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090855) (lf 7453376403172240179226) (lf 132507192090855) (lf 132507192090855)) (node (lf 119852807749643) (lf 114356189265988) (lf 119852807749643) (lf 119852807749643)))) (node (node (node (lf 1138699) (lf 954857684640038936) (lf 1138699) (lf 1138699)) (node (lf 26391299260428) (lf 9150485880549023481910) (lf 26391299260428) (lf 26391299260428)) (node (lf 1080978823360118984) (lf 909828288926007304) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 1035953265466703896) (lf 11879456905) (lf 11879456905)) (node (lf 101167217918116) (lf 954873077803057216) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342673) (lf 1071957877793341482) (lf 3342673) (lf 3342673))) (node (node (lf 2147721242) (lf 7822230229749414133804) (lf 2147721242) (lf 2147721242)) (node (lf 46734412128261) (lf 954875276960628812) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008828350631) (lf 999900282413105174) (lf 127008828350631) (lf 127008828350631)) (node (lf 1080958476085461003) (lf 1071967774337515594) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 125906229436549) (lf 8486322028001467220020) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 8855491117547673960538) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 7969741125347505913888) (lf 62129856716849) (lf 62129856716849)) (node (lf 109960223178824) (lf 8191291228506517274698) (lf 109960223178824) (lf 109960223178824))))) (node (node (node (node (lf 1335429) (lf 119852807929867) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 9150485879449511854132) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 855766401699463176) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 101165808025632) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 1053942375476805656) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 8486484158687564480566) (lf 16040468655) (lf 16040468655)) (node (lf 5906276434) (lf 7453376393276635529224) (lf 5906276434) (lf 5906276434)) (node (lf 3293463) (lf 855777398829170726) (lf 3293463) (lf 3293463))) (node (node (lf 14295670931) (lf 8633886960198017777692) (lf 14295670931) (lf 14295670931)) (node (lf 136901614297269) (lf 131948912230464) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376071201) (lf 999900281742016524) (lf 6376071201) (lf 6376071201)) (node (lf 112159514787864) (lf 999900284157935664) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 35736342732817) (lf 1080958476085624876) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486430125394151096454) (lf 9150621000632472748108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 7453205266386399789082) (lf 66528037642313) (lf 66528037642313)) (node (lf 900819990092513334) (lf 972886383914582086) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 4630585349) (lf 1117012563684425818) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 1035926877187522612) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7674755349754201849888) (lf 16712130791) (lf 16712130791))) (node (node (lf 647179) (lf 954873077803057176) (lf 647179) (lf 647179)) (node (lf 132503030849709) (lf 7527172404258653405242) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 8781623031379431981064) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411))) (node (node (lf 84023517438318590189256710) (lf 1080949679992602652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816283967642) (lf 8633995070778330677320) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772475619) (lf 8191264172823892541452) (lf 15772475619) (lf 15772475619)) (node (lf 85771235622940) (lf 972874283515314224) (lf 85771235622940) (lf 85771235622940))) (node (node (lf 2886000675) (lf 954857684774584364) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 8634112170965712289876) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857656139946) (lf 7674638252865355120666) (lf 130857656139946) (lf 130857656139946)) (node (lf 1035930178205564986) (lf 122058542219358) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1237127) (lf 819740897712504856) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 900819985864589366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448841) (lf 8781397851398063046664) (lf 5436448841) (lf 5436448841)) (node (lf 966766) (lf 828755800930730020) (lf 966766) (lf 966766))) (node (node (lf 5435957261) (lf 981901273039798296) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8412697184591615311930) (lf 12282388643) (lf 12282388643)) (node (lf 16644776148) (lf 6051252709085342334988) (lf 16644776148) (lf 16644776148)) (node (lf 3227975) (lf 8781559997477323096102) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897477251082) (lf 8634058096983858167836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 8412697192288196706376) (lf 5033746499) (lf 5033746499)) (node (lf 15369781412) (lf 855775198732140566) (lf 15369781412) (lf 15369781412)) (node (lf 837764098019508268) (lf 12348883012) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 12148056227) (lf 8634103141776224976940) (lf 12148056227) (lf 12148056227)) (node (lf 118760746303624) (lf 1080990361923141718) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192058031) (lf 8191291202118238208026) (lf 132507192058031) (lf 132507192058031)) (node (lf 126452897726528) (lf 7969903275824812474438) (lf 126452897726528) (lf 126452897726528)))) (node (node (node (lf 614411) (lf 1035922479140667416) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8486421108292781178934) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360086160) (lf 101164197412872) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178765) (lf 104464611049508) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 1080990361923141656) (lf 14027202705) (lf 14027202705)) (node (lf 30239925518358) (lf 1117002666804314176) (lf 30239925518358) (lf 30239925518358)) (node (lf 122060489179290) (lf 747674510937079820) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244399) (lf 972881984525893674) (lf 3244399) (lf 3244399))) (node (node (lf 10805813403) (lf 7379517379178834346028) (lf 10805813403) (lf 10805813403)) (node (lf 97926681115943860034904068) (lf 8634031101774372962380) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 909831588400414742) (lf 135805189808295) (lf 135805189808295)) (node (lf 98965106720820) (lf 1071971072872398928) (lf 98965106720820) (lf 98965106720820))) (node (node (lf 10846928735012479320070) (lf 8855274923874838855732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509461699) (lf 8855473108646722584676) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129789599792) (lf 855777398426517536) (lf 62129789599792) (lf 62129789599792)) (node (lf 981896878281670732) (lf 8781623067663315697738) (lf 981896878281670732) (lf 981896878281670732)))))) (node (node (node (node (node (lf 548871) (lf 1053954472319729740) (lf 999913473465630800) (lf 548871)) (node (lf 15503515811) (lf 1026919677798383668) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226456714) (lf 9150639029324633423974) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16174948529) (lf 7453277327278972731424) (lf 16174948529) (lf 16174948529))) (node (node (lf 1155085) (lf 1035926877187244056) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 8412670160794827784246) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704933395) (lf 972881982244192264) (lf 5704933395) (lf 5704933395)) (node (lf 3326221) (lf 999903581887512612) (lf 3326221) (lf 3326221))) (node (node (lf 1237139) (lf 6641602571436743295004) (lf 1237139) (lf 1237139)) (node (lf 105015777091735) (lf 1117004865827602496) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087631) (lf 7453250294686092181516) (lf 6376087631) (lf 6376087631)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 9150404810258172526636) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 1035940071327055948) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720617126) (lf 82470351962134) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 981883683873701940) (lf 1071978769453793374) (lf 981883683873701940) (lf 981883683873701940)))) (node (node (node (lf 1597575) (lf 131948912230411) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 8855355988668131672116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758972044) (lf 675614717875765256) (lf 13758972044) (lf 13758972044)) (node (lf 2023543) (lf 972881983854805024) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 1026922976333217816) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 8781541966586139164680) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178785) (lf 7305703377987562766374) (lf 3178785) (lf 3178785))) (node (node (lf 98966516678788) (lf 9150404801462079504412) (lf 98966516678788) (lf 98966516678788)) (node (lf 32439015923739) (lf 1080983764853276736) (lf 32439015923739) (lf 32439015923739)) (node (lf 6308888608) (lf 909831587729326092) (lf 6308888608) (lf 6308888608)) (node (lf 126450682494987) (lf 972881984928546864) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 87045020344130017658339344) (lf 8043681230626878980140) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453701) (lf 1035944469373567060) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801099) (lf 7305658335394219212826) (lf 61030076801099) (lf 61030076801099)) (node (lf 102258876825611) (lf 972888582937837642) (lf 102258876825611) (lf 102258876825611)))) (node (node (node (lf 1122437) (lf 1053968765970890854) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 8634058110177997701172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 855774098280972296) (lf 16040730831) (lf 16040730831)) (node (lf 66528440295513) (lf 8191291205416773091360) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695889) (lf 1053952271081603096) (lf 1695889) (lf 1695889)) (node (lf 16174686353) (lf 8855355991966666555450) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 5903651734897633214476) (lf 5973385289) (lf 5973385289)) (node (lf 3178801) (lf 999903582021730342) (lf 3178801) (lf 3178801))) (node (node (lf 12215050374) (lf 9150503880653881835548) (lf 12215050374) (lf 12215050374)) (node (lf 12819316910) (lf 8412670170690432434248) (lf 12819316910) (lf 12819316910)) (node (lf 8634112179769926238370) (lf 828750302432985110) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1026906486007955484) (lf 111063426596938) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 9150666041026793046100) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856929895) (lf 891817190159335450) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080966174479351866) (lf 972886377069330500) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 79791760533807327459983364) (lf 1080949679992307736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1035927976698970166) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858317001) (lf 855780695350837256) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 855780697229885476) (lf 3162371) (lf 3162371))) (node (node (lf 5436088337) (lf 126450683002904) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 9150611983537613340730) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 7969714092754625363980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 828759099868315690) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 8634112140179386712092) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7453277321781414592534) (lf 61029942616135) (lf 61029942616135)) (node (lf 981879282806915083) (lf 999907981276201030) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 11611185285) (lf 9150638997438796218412) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 855774099891585056) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 128652189450304) (lf 936857581124190278) (lf 128652189450304) (lf 128652189450304))))) (node (node (node (node (lf 286739) (lf 981901276059746388) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 1116991671687970868) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 855760904141242376) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 104465953980448) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 100059853537304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 9150539923744552026166) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 891787497708224520) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 7453376408669798318116) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1035944469373550656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087639) (lf 855780695619272716) (lf 6376087639) (lf 6376087639)) (node (lf 85771235328024) (lf 8191264189316566958122) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 6375596059) (lf 900814488306450476) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 8486484170782192386124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 7674755344256643710998) (lf 57731273498697) (lf 57731273498697)) (node (lf 1053941277911760948) (lf 114361960628292) (lf 1053941277911760948) (lf 1053941277911760948)))) (node (node (node (lf 1335443) (lf 1035947767908483083) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 8412670159695316156468) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 7453178234893030866952) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 909815090625675296) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 5771886616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446959) (lf 9150620988537844842550) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 909801898499457032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227941) (lf 101166210383910) (lf 3227941) (lf 3227941))) (node (node (lf 954862087519223940) (lf 8633913981795782049820) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 32438948806682) (lf 1117019159478976576) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913040483) (lf 1071961174314958860) (lf 6913040483) (lf 6913040483)) (node (lf 136347495104523) (lf 7453376415266868084784) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 10805805200) (lf 7822338316140471222316) (lf 10805805200) (lf 10805805200)) (node (lf 48933703852103) (lf 8486484175180238897236) (lf 48933703852103) (lf 48933703852103)) (node (lf 60480320782378) (lf 855777398023864346) (lf 60480320782378) (lf 60480320782378)) (node (lf 102260353220619) (lf 972891881472720976) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 1351813) (lf 1117019159478976523) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 8855473082258443518004) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 828753600028393480) (lf 14966972615) (lf 14966972615)) (node (lf 8121024600) (lf 972865487422292000) (lf 8121024600) (lf 8121024600))) (node (node (lf 1695879) (lf 112155958018072) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 8486457139288823463994) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 828747003226963980) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 8634031075386093895708) (lf 48930482233353) (lf 48930482233353)) (node (lf 532512) (lf 9150539933640156676168) (lf 532512) (lf 532512)) (node (lf 57731139018789) (lf 8191075027137100775446) (lf 57731139018789) (lf 57731139018789)) (node (lf 1053928081825431563) (lf 12752191592) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 15235113123) (lf 1080958476085805100) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 1080983764853276758) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856897071) (lf 909811792090791962) (lf 62129856897071) (lf 62129856897071)) (node (lf 112159514787904) (lf 111057654333508) (lf 112159514787904) (lf 112159514787904)))) (node (node (node (lf 13490004101) (lf 94562295316504) (lf 13490004101) (lf 13490004101)) (node (lf 26391299309604) (lf 900819986804178998) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912724066449) (lf 104465953783816) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326211) (lf 891813892295540772) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 1053962166686400536) (lf 11879456909) (lf 11879456909)) (node (lf 434212) (lf 9150639005135377612858) (lf 434212) (lf 434212)) (node (lf 51683154018330) (lf 7453223273088327909388) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178833) (lf 891813892698193962) (lf 3178833) (lf 3178833))) (node (node (lf 981886983751221386) (lf 9150638988642703196188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505183301) (lf 8855491107652069310536) (lf 55530505183301) (lf 55530505183301)) (node (lf 4353927054535982596166) (lf 909828289865531414) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 1035922481624170540) (lf 972888582535184458) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 15369281669) (lf 7822239241346715402292) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 8634112174264247173210) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 828753601639006240) (lf 1974385) (lf 1974385)) (node (lf 136347495432203) (lf 999907975907491910) (lf 136347495432203) (lf 136347495432203))))) (node (node (node (node (lf 1106053) (lf 1080980467862077524) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 8043681235024925491252) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099844) (lf 6051207670890045292552) (lf 43985633099844) (lf 43985633099844)) (node (lf 64877763379250) (lf 936849888300892192) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 95117487743109) (lf 100061329932312) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1053942375477067830) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 999873890375729160) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 8781559996377811468324) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 810733700605444124) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 125351037157440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827022) (lf 909828289194442764) (lf 1827022) (lf 1827022)) (node (lf 102258473893899) (lf 909828291610361904) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 4362346527) (lf 1026915279751872556) (lf 4362346527) (lf 4362346527)) (node (lf 127007486189767) (lf 9150611993433217990732) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 8781559988681230073878) (lf 66528037642341) (lf 66528037642341)) (node (lf 1116991672963498036) (lf 130854635290692) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1089541) (lf 1080983764853276683) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 9150539922645040398388) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 828750301493461000) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 131948912050200) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 1035930175722225722) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 936823496263729160) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))) (node (node (lf 30238650343447) (lf 1026906483658850332) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454634) (lf 7822338331533634011208) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772459235) (lf 891789699013197836) (lf 15772459235) (lf 15772459235)) (node (lf 837755296490422283) (lf 8781560002974881234992) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 2885984291) (lf 8633995055385167888428) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 8634103163766457532500) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 8191120065332397817882) (lf 131407411765419) (lf 131407411765419)) (node (lf 1026922976333217803) (lf 999917877283504216) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 319495) (lf 1117021359509012586) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 837769590544482358) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 7453232278088559411208) (lf 1712209) (lf 1712209)) (node (lf 136905708208312) (lf 828753601907441700) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1140957193) (lf 1080976068271767576) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 1026922976333447226) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026697) (lf 8191048000041778364428) (lf 136903762026697) (lf 136903762026697)) (node (lf 3342661) (lf 7674755353052736733222) (lf 3342661) (lf 3342661))) (node (node (lf 50031738740763) (lf 1080949679992782876) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1053952271081717832) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 7969732112650693017622) (lf 57181383196708) (lf 57181383196708)) (node (lf 1116978478823964700) (lf 114361557975108) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 10773132750418740527108) (lf 8855419034664868462636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118761216090310) (lf 1080989262411497558) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507192090831) (lf 8781541976481743814682) (lf 132507192090831) (lf 132507192090831)) (node (lf 119856096297024) (lf 118754235842628) (lf 119856096297024) (lf 119856096297024)))) (node (node (node (lf 106507) (lf 94563771711512) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 7822338321638029361206) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 936849886690279432) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 999900283352629284) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 1080989262411497496) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 109956934729792) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 855775198061051916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 104465013702698) (lf 3318163) (lf 3318163))) (node (node (lf 17594132414476) (lf 810742496698466348) (lf 17594132414476) (lf 17594132414476)) (node (lf 97926090784102505085681668) (lf 8043735291414593568844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 101165136936982) (lf 135805726941383) (lf 135805726941383)) (node (lf 1080958477897957420) (lf 972891881070067792) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 8412526040113556504708) (lf 8855256909476329340980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206375243971) (lf 9150639022727563657306) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454063665) (lf 8191102054232423186464) (lf 62129454063665) (lf 62129454063665)) (node (lf 109960491614280) (lf 936859780147445834) (lf 109960491614280) (lf 109960491614280))))) (node (node (node (node (lf 1597573) (lf 126452897726550) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 7822338320538517733428) (lf 12416589989) (lf 12416589989)) (node (lf 13960323274) (lf 675614715459846152) (lf 13960323274) (lf 13960323274)) (node (lf 1859795) (lf 1071957877122252832) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 1080963973643681816) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8634058111277509328950) (lf 11745452199) (lf 11745452199)) (node (lf 5704925252) (lf 7674737322161552801800) (lf 5704925252) (lf 5704925252)) (node (lf 3162395) (lf 7305676356389798494246) (lf 3162395) (lf 3162395))) (node (node (lf 12147990661) (lf 8855247889082935050268) (lf 12147990661) (lf 12147990661)) (node (lf 16711622839) (lf 136347495612480) (lf 16711622839) (lf 16711622839)) (node (lf 6376005665) (lf 101164465848332) (lf 6376005665) (lf 6376005665)) (node (lf 9060401176) (lf 101166881767472) (lf 9060401176) (lf 9060401176))) (node (node (lf 4362346525) (lf 1116987273641459756) (lf 4362346525) (lf 4362346525)) (node (lf 1035937878814244998) (lf 9150639015030982262860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040712) (lf 8191075029336124031002) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 100061329932299) (lf 999907981678854214) (lf 100061329932299) (lf 100061329932299)))) (node (node (node (lf 2483134469) (lf 1053967666459263076) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1053941275965440052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 7453205256490795139080) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7969903254934091546656) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 109956934729752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 8043681238323460374586) (lf 16174686383) (lf 16174686383)) (node (lf 5973401673) (lf 999873891047030792) (lf 5973401673) (lf 5973401673)) (node (lf 3195179) (lf 104464745267238) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279848181766) (lf 1116978477548437532) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855786745484361882) (lf 8855355999663247949896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007363) (lf 909804097522712588) (lf 15504007363) (lf 15504007363)) (node (lf 918820090991050763) (lf 8781623053369664536624) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8855473099850629562452) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857655943338) (lf 8191147086930162090010) (lf 130857655943338) (lf 130857655943338)) (node (lf 1053944574500093963) (lf 1071978769856446558) (lf 1053944574500093963) (lf 1053944574500093963)))) (node (node (node (lf 1368199) (lf 85767678558232) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 954863182198341686) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843418185) (lf 855777396815904776) (lf 62127843418185) (lf 62127843418185)) (node (lf 966750) (lf 855777398694952996) (lf 966750) (lf 966750))) (node (node (lf 2214731785) (lf 1080980466318344216) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8634058113476532584506) (lf 12282388627) (lf 12282388627)) (node (lf 136354006204616) (lf 6272613637970259607564) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260743) (lf 8191291208715307974694) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897410068490) (lf 8855419025868775440412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8634058121173113978952) (lf 13624729795) (lf 13624729795)) (node (lf 15369781412) (lf 7453232285785140805654) (lf 15369781412) (lf 15369781412)) (node (lf 94567328645164) (lf 130854232637508) (lf 94567328645164) (lf 94567328645164))) (node (node (lf 15369281699) (lf 8855464070661142249516) (lf 15369281699) (lf 15369281699)) (node (lf 972891882211819656) (lf 1117019159478976598) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411994831) (lf 936833391868379162) (lf 131407411994831) (lf 131407411994831)) (node (lf 126450682822667) (lf 909835983359918150) (lf 126450682822667) (lf 126450682822667)))) (node (node (node (lf 1155211) (lf 1053936877918584856) (lf 1155211) (lf 1155211)) (node (lf 96768634470564) (lf 8855355989767643299894) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080978823225868432) (lf 1071957875511640072) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3195149) (lf 891817190830424100) (lf 3195149) (lf 3195149))) (node (node (lf 7674638256168252833928) (lf 1117019159478976536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64874877435942) (lf 954875276826345536) (lf 64874877435942) (lf 64874877435942)) (node (lf 120410617757850) (lf 8781397853597086302220) (lf 120410617757850) (lf 120410617757850)) (node (lf 3285391) (lf 999903582290165802) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 7527091331768779194412) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 8855392030659290234956) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846534) (lf 972881983183716374) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 98960341893131) (lf 999917876880851032) (lf 98960341893131) (lf 98960341893131))) (node (node (lf 10847144907794593103878) (lf 900818886352961588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 9150621013826612281444) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129386946608) (lf 7453250305681208459296) (lf 62129386946608) (lf 62129386946608)) (node (lf 1026932874555457612) (lf 8781650089261079969866) (lf 1026932874555457612) (lf 1026932874555457612)))))))
set_option maxRecDepth 524288 in
private def p30630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1740a150c3886210ec78583d11e0d1afe075827f218507fe02b86c103fe1afa896c2691a2d3b661118cee8d93390c1e8856b1c691b1612086c50dee1a14883808e8d3309a41338cee828f01740a3436b8a3e3b6205fc36b1d863c946e48efb1afa0a3403c81bd225e388c07280bf1a4e09a40b982410d8a1bdc342808f007e44ca05fcf471b9244bc7118103031a01e4345804501d60394146805b217602fc0a580731f4e0f4c8968faa8d17099c1118e80817f06f4146805700b6090485d86c10d7e158c38287090d321a2c364813d017e0adc1c4842b1f320e841e88fab0bee3e92897c079225e349c89891339d02088c7a35131851a01e40de826904821afc38486c90d821c1435780db007e42ec15b81d90b163eaa897c0f3051a016c0228f47044644ac74080731f5603a41338fa521760f44896c56b1f3144ae02280f3037a0a3402d82231d0201cc7d58267217615ac1208f990d7e0f443848fa50d9217dc15b51299dae0f4476751258ad6362233ace5b04463aca1b5c36b1d863c946e48efb190a35f433a81490d47448471146758d4603840de8079051a015c33a80570306388c89286958206063433887070d2a4044859512581c24492351c0e1037a01e414680572242388c0a486a302e219d689482410cea1b02894c07f04ca099c740804d015202c4893c0f1083d1a8e0a48103031a01e402b815b0d4619d63828675224b019401e8f8ca23f01e488f512382e206b2890c18303590e161aa83850ac610ac79783a380c20e8a1b5cec31e4a372477d8c851afa349c02b828d00f206f40708103007209a412086c10d8a1c1437b866b0cea1a1400a806901260dac7c6511f82be1a94123511d83621bfe06385168d4b1bfc352511b8a162722376c6cf0dd91ad6236841e8d3f1c1c34f41ff8e0a1c2435786b50d9207640ff91198b160ada813c083204d445e15185eca22b18cc32e44e989d2185a889c05703fd1a3e34780bea22303f422180d2a21f1224814510d81fa1114069510b857e034a884c6d90ce1441e0b881a8a20b142c5e650938522424a881c6db0dcf1c24373510181060a5c0694407810a101a87fc0ef01a543f616280d28817021420550fb8072024a87cd0cd0d8143de37784648d271a4c05f50b380a6052409e46898d1202fa84bd09703fd428602990a080db014c03650a180760192007c14901be0a3400746b980a600f41e28066801f014c34e86f70d7207f4007800321411a7602986790d3a42ca851c015017e428c33450f58dee1b12879c107028943c6068847c828b01740a246d58e0a1b52877c1c105051b8e36786e2a1db1a2c05f50eb80a6035c047806721d3433434050e78912141427650e585360d1a11fc07b047d1bfe37f86c2a1c71bd43678686a1931b1437b8684a0a701fc077827d21911a4634880be8d7b0b3c17542b58d7a414c15a50e18c66437e285865ea1bb163432550db85a20caa845d08b13b1436622380d2a1af114c28a50d581d6430a869c2cf05d1434638386bca19f1c1435a46a98d5243363828674a19703ec0d850b18d7e42c415b504d808e413233fc7090cfd424684882b6a193013405450bb80f6015c0de90bb04821acc863c7090d7d431602b90baa18701fc02280a88d1b1a3405f46dd8e0a1b72860c05d060e051a85fc35721760e3485ec6b90dee1b8285dc1bd03fd42e60c181a8a16f0d742578390a16b034c0148144a1670194000813aa1631c2436450af810a110406946cd8e0a1a62336c66d0d9942b63838694a157015401d80df0292423e03280bf211e19c2854c6ff0d49427617b83448d63427435850a7831a04ea852c7070d611a8638486a08db31c1c36c50a38e121a2a0b6c08102d91a6e34d86ff0d6d428609d8065213f1a5484ec7070ce142560419094a0830214820509b8cda1ae284cc5310b55425e35c80bf0cda1a4284ac2a104bd424e0de81fca12302fc363908f8e0e1a22846c6290cb9422e28789d0a11318c432e508788ae107a0b7c08102dd4216314864a839707240e58624a107066c2925081813a10a283fc15502e941f6314865ea0f70ab41a65079834621ea83bc34720eb034428b5073838a00d2838c6350cbd41be0d1834ea0db067c1a7506b82720c02834c33906760b8412e50678c4a419601780310a8d418e0e782a304b912d631d84c3027212d2830c2a104b5417e14f825c88ff0fe420f447588ea031c23f4f2d8c6a0bfa699cd3304da3cb20e1c1c303820cf282ec339067a020c0e082a104b9416e178810b024d40c61af9030a0b30214224835f0815415e0838126a0ab415465983b1194141568278cb7076a327a829c7070d8d414606381aaa09f0f1c1d78ca4873701841cd504d80b603cc039504b8dbe412637f869aa08f0b5417a50458196033c01a41c583860714312504380c211241cd50418896102a81fc45301a540f62228510a07718f432b503981e606aa81bc107025140d607c82c8a0670a742f55031810a1124201502f83da15820fac1f503c600d2816c62f2057134c326502987ca13aa813c2a304bd40960e3825aa04718b4262864ca043045c0b5501f8c5e193280ec48f092200d280dc64d0c1e0ba280cc2b10bfd405e1688328a02b3efc7cf856d1d8d404e0e3829f04214046282848909d52bde26084cf15ed403e58f84bf15f9) (ReplayFast.packedGroup 6 0x1ec13480390d8944d615a80e10cea06f402b828b00f602fc8908e15218244d46a580c5018e03c40c681031c7a0d2417b90930d66426c35090c70d22090421882651c82146485584e5226d44d689080bf0cea0ad48ab90c11a96053489a8e3ea26f05c40ad5135a182352c081818d009603840de8057051601ec89a82f721261acc35b909b0d42431c8248691048205042158265015205c40ad84e50a1a14447205135a182352c03f80e1226a05c489b82671bd20bcc8acc655064544de081818d037a015c145807b0e02090485886c3218e42a48768159226e0c940668342a26b012c07081bd051602a489682651bd2090401d9134a2af448415a8675017e38540de90c11a961a6c17b86c91bd243046a58103031a0a2c896915582e245461a283250d4b05643528246a2730c940ac512da0b644e2888c2f700d21ac484950eba19a01a2364c0e10516099c85f42b58cea06f403d86c9056a339413480db21d50ad615a80db182234c468b81bd0516088c34c8cef0482010c36086af03b2153c69f42b5837a01ec15a913f18210ad60799111056a012403991511eda0f448969153a29a1c028a8d12d037a42c48a7c5f71ee5444607981bd0516088c81c869902e2090487a868521f600dc047911119dd43ee87d80729ff734ec8958e908d9319d41459121187e03ac0228073074a1b2405b80e91c7a0f447178e431c6a0d5c2b590b321891b2670a80eb037a088c6f48e4304ce1c0485886c90bee38f27eecffb0ad63f728a6cf730ad63d82892d1251b293fe67fb856b0ad23f6c89e8ff8a2230d3c888514b885e425a8a4c35707191b2602286c900e5451e22183a2a28b3dcc2b490bd1ee9450e06a81b0a283339489fc26921d543ee0de869921620a2c120870121f644ac69f81ff008634c289ec2a908a2034a15ac1bd069e01ec88882b504d233ba89dc1bd0516099c120887f0d82433c2e081fd0c420bdc89cc33d068942c614590b1048144de21585cd01a60aa4722513583fe390a899c2a9068d1a6e849869b214d44c615480d2a1f73a542fb856b1d220f44747469d864a0d0a33ad0fb1be6039405f867518ae1a7467d826902e600e404786811d66433403281492182357a34ec69d1d6543e6866806c8d3b43046af814901ca1a7413290ab02e21a5487c4edb87963b6a34ac103030e19c434f869502b542ae02590ab01511a7607281490d3a43e60328ecd807a3b3234ec28b030e03940a4869d020619c485690d10e0a090c31d832705fd42fe0db803b048243e40324675a1f637cc072828b017e42fc67d826902e619d4895c03f036e432604790c9048142fe6f9804501d603940c38073217e3aca893c17121a9444603d8267036e0ad285fc0eb00fe0a2c03d82232182396c6af8267036e015412090c7217e43b287dc0bf22423acc67d90fb1cb6036c134828b00f643041118d5f18ae01540c68039036203ec76b81ad02e2023c340867d0d0a4334344866d00d2116415b50fb81b609a40c9807b036e43ae1a782b48d3b1a7485390f52092090433b800300c9430e032909f214d42f615483488d170b3417444178d5e1b0205fcf25017e3bea18bc45f082d02fe761868b017e0bdc18b50bb84821b048679092862f06f41468317048209a4693468b8d163c927c6c149214d1a2e761868b017e0bdc8908c851c46003c8798d7c8d173c947c68ec3017e0bdc3458dff1de203ac02280731b6201e40728187051a015c1118e61036a07f484d86910856430c85bc5171e1d1a2e0de828d21261acc863868b04813e367c68f24862f1b0486781fc861f0c3c30e83169f1b3e3477d50b3a17a0e327c6cec3008a03ac039807b1f1942ae89380b0856b0a2c15a509780ae425a827c1892155403e21b90b695ef01dc875470995ee403a383c06122211c160c490b2801f0624007470380ee43ea380c29121751bee1e4904e80d3014c034406580a60192035c05300d5019e029806682b301e40ac41fd80ae07f2049c0770125091603d8244848301ec120415b80f2056a0afc07902bd0e3e02c838e871b01641c6408f80ee023a1f4c07d07d10e2e02c838a872301641c8415d80f20572100c0570401050602a8140827b015409e413f80aa04fa09dc05502750f9e03e83e687d701f41f5409180ee024204ac0770129091e03d824687db01f41f6424380f6090a335c7050cd51abe38286ae8d131c1c34446678e0e199a372c7070dc91b3e36787028df31b3c37d46f58d9e1bd236bc6cf0dad1bde37b87008da71bdc37c46698e1219a2356c7090da519be38486ac802b19bc00a466b8cd60052334c6690029199e3338014a127015c84950a78206015485350638106418a82fc08320bd41860419060a0b7013c82d4403810a100a058c07f016102b603f80ac880b02142024409810a1022108c05f0421098e041826284b7020c12d425d8106097212fc08304bd4096041902484c3020c130439d80c20e72039c05b00e502ae03f80aa815301fc05440af80fe02ba810c081204105ae040816a82d302040b4439f80c20e7a1d0c0610741410e1af9042a027017c80951298552436285fc05b0856034c1548edd086610f489440bf828e02fa15ac2b504811a2e3458f469f1b44ac1d2828d00ae02dc0748fa507a23e347d58f990ad642fa895d12b1e8d44be2a180348287)) (q (ReplayFast.packedGroup 6 0x3141a342b99d2610bc0308f0683fb3cdc0de828b071e02fc35f80e503fa30bc8608d430292003c17c8dcf007a019433890d10656091a0fec4590d7e039479b80bf057243040fe814f029236446ca90c10a0e099c6aa82f31b0a456401e83c52221141e0de828b04821c0485886c10b264334034803d1b090dfe07281bd00ae0a2c03d82410e021b048638563219a43b4032806d085600f41d2837f07423f0a0fed0c101ca03c42838d851b2a07f435c4507a182141c145804b04ca02a40b88187037a040c3528325213a003a283c18701ca06f402b828b00f6090487c87010d82431c6ca8563219a1b3487681030e0a01b42158389074a0e847ef44598a0e03b479b838f017e1b1c22c8c2f1bb243046a181490dc6376a22cc50701da1b1c79b80bf0572430422c81491b1e361401e8d9501aa031414583cb0d9201a222cd0c101aa11646ea86e31d1e05c46ca869500ca00f47e74e8f84ca42aa6ead0c108b209940c381bd0516363c081800f21560bdc8aa46e381aa031414583cb00da1b268ae86708d8f0ad46ce4459830e03940de8057051601ec120870108b21b048638563219a43b4036842b06fe0e941d08fda8a0f3cdc1c780bf0d7e141c61790c11a8605243648da10d8e376a283c6bf1e6e02fc15c804b0a0d1166145807b048242c436090c7219a43b422c806c8a0f061c0de828b2182141c6ca81490206003c36482f71d2a45547474507a182061c07281bd00ae0a2c03d807f0dc605246c783cb0bee42c413280ad081a3a5c215842f086636242838d968dc7430407286c921f2099405481710d8e3a446aa83cb0d2a01b2363d0c101ca0bcc0fe806d07960f346c78ff3001e0bdc8ac41fd837a0a2c33890a521a207f235fc2b5224236721c7c6c7071e3aa47758291008a03ac0398223074a0f447958f351cd23cbc2a780430ad60d5c38090c504ca1acc05686ad081a0de21c7c6c7008a03ac35f8ea1051a01cc11183a507aa0f447828f111cc23c3478380430a9e06d42b5835722261acc35d86ad0dc61be41bd838f0976168235fc6c7008a03ac79b86bf00e6088c1e88ddb1b4237541338ff98ad61c0279bc6751b511b1e05f86c71d523ccc03f805b01d63cdc6dd80791dd60a440de8f351ff2381c0c380e70d96425a7fcc0eb03613f7625781409e6f10ac21980d305523cda365c5690ad63cdc89e8f2e8d8f02fc3638ea11e1603a46d88079051a015c02280eb00b601fc0398223074a3c4473085f70d960994056840d036237fc0c38e931d2f1a2487b4e93885610cc06982a91e251b2e0da828d056e1b2c3578f050086153c0ec46c78d7e36a46ec81bd01d2088c6ed8da10bee45a235fc06305711436022807300b601fc0de86bf07a208a48a98265015202b4236850d228217042a186c68d7f011435f8265083e02b2363c11903ba00d235fc0e52162453c7b6450d916a0ac448042b9856a19d405f82b9018a031c07580f11952012c0728187037a015c145807b0a1a1ade348909b21ea456a286d0c11842040c0c381bd051610c4656850d05ee0c1c849814b0d6632ac35090c70482146413384e509fe31240ad810d09460bcc2e6c171025d14361a58325067a1a9416a82e302e2049a15cc0bf0cea0ad486082b9184203940c381bd00ae0a2c03d86bf029632ac36390c11842040c14585cd18920bcc747817122b20bdc84986b30d6e1a84824815b02821394286851319593a3e02581bd015244b413282f72175173621581bd04ce1c0485885630bde173465886ef855217aa363c691213643d40fec1fd048e1b0e17b91228d7f02fc33a82b521820ae46108103030e06f4145830722aa02fc33a82b505720c1c896822a8d4f10ac2178433193a32c4283c06122610ae6860804b01ca061c0de828b00e6088c35f81710d861a94192850705720f441ea86a70e02099c6aa814b1d251a9e7ee814b22490ae60de86a701ca0a2c35990a5218e1b1c12082671d2a3a442fb81a305711a9e0de828b213a07f2283c171044601cc0728187037a015c145807b0a0e0f443538691212e43d4120826722691a9e14581bd08561a9c12082671aaa3a3c34d843d05ee42f474b46a781ca0a2c36090cf218a44d40de8267216217bc23d80a72275141e07286c3074a01fc0c381bd00ae141c35346c3837a0a2c00081031aaa365413381ff04811a9e072828b00f61a4434490f50d4e1bbc12081a704ca099c15880ad1d221034232450780b606f4145842b0a0e09041338e91086644c474b450780b603940c381bd05161b0436190cf215243140ad84e50a0e3ff41e98ff9085e116c747916984ce42c28b3c3cf0a220e6c1b084fea2cb061c36190c7215243b40ad842b09ca141c2888cac9ffb10ac06982a922ca10cc2908ffca2cb14447fa516386860c1e17b83070d3630828b0c327060145062e085370a8a07da89fccb10ad232ba89ace950ad63a3a891c32506890ad633a81bd00f60ad40709135228244d415a8675017e06c406280fb01c206f414591231eda345c1348039048242c436090f5219a1a14034845f0e05448e07081bd051601ec860913f037a330c0c681032246457e1928346a247091c36190a9224605628aec1bd214a43448adc1fd048e455e17b869ca1f303840de828b0e02090485886c10b2643e289bc563074634d2362c0e10516) (ReplayFast.packedGroup 6 0x396c6774e8f8a6e156272dc1731c2936a61488225207205c4677c38f044239c2367c1b11cb606c46d4805b053601fc069842b05223a3c0c3818f1c820ae4677844f1c8a38f471a856d218a1aec36785d30be2390a747c05b053601fc069842b052201ec02b868d219e424c17b81469cb736a403f8e0700b60a6c72d4e698c0a0b2272dc0d308561ada703c187031a352a35bc291037a01ec02b86b69bb70a6c14881bd031a040c352832506860bdc34d4dd5985e08946e14dbb8c0a1b2a6d4c2251a2d34d669a8c849b4301740694d35817e2bde1128f468ceb06346be424582e2057602580a8820b02fc6d48ea10366315c1228cfb0072035c761829b0cea359c6f981871a6a36ec07e8ed71db6019c57b8671046a1a7c0ac815d020a36826ddc2931dba061c06b803900ca19c4339869f0cfe023c1328235059205640ae8605020a3b5c6d0c51f09d5359e05f8d5581f206c269ac0bf1d4206cc1228cfb1b52315c33a80d7071e396c10f8eb28ceb05c40b98df306d703e40d44245817e03bc03f81b318ae36a47508d351be60914761829b1d9a037c0c3805300f2019433890cd215a1a7c1b58d5f02063e348ab815886d70174069842b0d1a0a4c76e867505720dac76b424581be03bc0b890531cb6012c0db803b015201941328671217e434414982451d863b7419291329a7f0a6c6984d35830602fc07781a89a630d1c688c34905b60cf20d9c1b31d6533be14d910c882f06dc120841703b131ae0b8819d18d616fc45a4c6b808a03d4039829b21aa02ac161841f08ce1b2a371c1290262042c17a46cb8bd617a4362c53d0b811afe1ab838a8d73175c06941b3844a02fe0d980bf1e2d1a6621d90968d2b1b3c35d467580ba44a205fc1b3017e3bc2336c4530ddd0c3618683090c49143622783a2870b0a342b485f30ba50ae6154903e856b113c1d041ff8a6e17020fec53d0b0902fe0d98dc303fa06f414680bf03660ad433a80411ea902fe0d98dc30366345c15a81fd036602fc0ff8c75057205241c242b985720e168798d6e86ff424c86282f722890ae615c80f11eda1b8c7b942b98096061c072837f04ca02a40b8869500ca00f47aa41ff80fe0ad40c380e503fa0a340d980bf01d601140ff8073056f0adc02d807b00ae35bc083814305ee424c84d86910856034c1548f75086610f47b683d11ec10ade0de807b02963dbc1e983d5229a3d848a58f6c83ff06cc0fe82b501d614320d9c0bf036607fc7548dbb1dd6344403c82b71c0e061c06c866d18d60ae401c90c1070a359a336cd111d520a446dd8e0702e603641c782231cd10e3e135912a856f3bac68882b718d6035c01c8f2b1e6a0a441e280690ce242948ae90c50192033406286ca856f3bac1488d11044640e4734817104d644ac06e8f33209a0f4479a87010ad63cba0ffc1b3017e07f414682b701ca0e3c6d88cd3037a09a412086c1219a43046a181ff185e00e40a4806483ff03946d881bd051a334c13482410446368401f81ff1bb50e3e33686991a0e1ae40a4838e8d7300e40b9818701ca0194338869f2182358c081800f202e056234cc28d037a1a6401c86748d33430414680e500f2061c66181030d3200f46984699829206f402b80650ce242b485286890cce1c14862842b06aa0e2489b466d81ca1a646838c6302e6088c336803f1cc11a1620a80908cdb0a341118f111cc206d4136808f0d021a1435790cf0cda076488c91128d330a3434c86b92182308235cc0e52182330c13481732256088c6aa4699837a039414680570d7200dc36286bf01ee088c039869921f60f4438081730d8f34d42b58d3e8d8b040c03c80e5182209a40b9916504811afe0de80e5051a088c34c90b10d7e05cc8958ffb0bee3a5235fcd3b19de099c85885f71a7d1ae60de80e5051a19d46088ed9037a0a34133824103fe34fa33ac0e502e609a486442b783fa0a340d982b71b62334c6ce81bd04d2036c12086c121ea43343428675185e00e403487032162117c36280fb1bb119d611190391b4205c489542b783fa0a3402b81b3017e0ad46838dff01b60adc631838f00f206348658d0700723c2c33a86890ce21afc0344675885610c485b438fa182358a15bc0db051a088c81c8e6102e206d4136803f011e1a0434286af219e19b40ec9113056e162c78841fd9b5219d475041b3817e0e3c0d98ea91b763bac635912103fa381a1c3c443073507f615c80df030e0a440de81fd00ca19c485290d12126431412382d10c720c0403c838582060a440de805700ca19c485286890cce0e1486242b9829243046b341fd807a3caa0d9c38f017e07f47508db118c6015c146807901c243046b1818d020644846ff8149001e0bdc15c8f0b070e398478882f3009643046b180e1051a015c35c86710ce619e485686890d5a19b409e842b0d8e06cc00980031d1e375478384ab22b23c32747c0f1015a07dc20685491e0a0f141bc4dd584ca0adc2f785f31e260aa437785e90ae21702363c42b214a015c889856307123c1c1d183551e0a00f433346b98d723c121c3c14900ae06d4850803b209e19c43398669085642b48528355027a444c1c3856307463c1a15cd0c11ac636c40c6807900fe1b1c21582b908620314787834b067a188c6e7c4ff0a311b1e0a486890ce201b435fc3cb1e21141e167832888b3))) (q (q (ReplayFast.packedGroup 6 0x363c4224db185420d22427c48d09491eee19687ba900301f403d8181100221144108d8f109120864108663109d2006410884f0cc601e403e807b10020fe427f84fd1b62187c2dd82a31c5f114c2f54801909201f403b86c91001388e078847a8e4f066c3934e1586be0e72703c0a7050d37ce13d85609bd303c40564ddb8c42157a6eac5090a49372616a833c9b7701dc03d82709b2f18a46354d958c3e15626c9c2530679364628184fa9b1f17242d74d898a6e16ea6c2c3f909f135f60b284fa9adf14242774d678c5219326b1c2a1068d357e24e860d0c99352e0d1852a9a8714ec29c80349043208469ac62d19df13043264cb188ae148a656c48d09f132ae15e90fc98eb18b43264c6b896e19323b6c76d04e30ac41384c6383da0bd2624c2530b7930fe29b855a985f094c19b4af7859e0cba381c1c104b91b3e03e80770d93118420c46c380f201dc360c19f02ed1ade29885b08d4f121427846a580ae1b8436e909b0d1a002c88946a380fa10e4344467580fe03b406944798cfe1b6a218c35d07720e34884806888570154257900f2096050220bc53d0b750c968848066860f339420a8e2e85f3011405542b7821e050a0d9c53d0bd105b608a82d502d104ce31281c5006a14e40fb410581ba010420a809281ab05a40b6811709f102fe13381b7216102ce05f80b301aa19d46318d551bfe05247788d6321823bea06ac0b3017e041406a813301be038c0d88e3d1c2a06cc6a590c11c4506ce0a68e3f0c0e1954332413385f2041405980bf03660adc63a810501aa04cc05f8221008e01cc1e88f47064a33bc1834325820a0354023807307a202fc099829b229a1c0413280ad08da0b2215bc225034230fa0d9c105017e0adc07381b2856f02fc15b82f9a286041215bce15044a30fa082c0b3056e359c0828d9d0292370c6a190c11b9104166b382b7026602cc05f8325082e0dac8798e07053603f41488105029e05246c88d9322ba1adc33e842b087e10ec6cb8d890c0a1c1c1e782c908f201fc132840d0e06330a082ce07053603f414881bd00f6352c720814d1c7e1adc17c842b087e1c1c1e78e45005a18141ce81050591105e05982b71ace10c20fec5eb03fa17a21c7c545225d0dae222851686b71394289432588620c94879829b1c0e0dac0a4835b0d6d0dae14d838f0d6d0c968798431052206f4703836b05360c940a48d6f06920d1c182833c864b10ac703829b1a96040c1a38519064a105a34dc031021604341d185718ae215dc3124431a1e610c234cc4e50a3110c671181491af9105e272911e871f38f42188e4086d70a6c35b435b9b1e10c46c942b7826602cc05f8d67056e30fc63a8c2f06b6061c64290c11842052c655829b0d6e10ac1b58cb1087e10f4656916719390dae14d8dba86b731d46548c8505220dac077835a86ff0e8c1ed436b8522061c1b5835b86b630421b5c291037a015c03d807f0d4e43b434890c721360904132848b227e444a183cce51bd2390c71a826b1ff10be67218e351c8215ac0c78698856f02fc1128dc3017e04cc112822105f202fc059813301ea089403f8af7008e01cc1488e15030e0ada17cc2911a2e38547388173071d091614d82c8836732a41128f6c826702cc0d98c571ace37cc0a48eb31abe430476140b586c60d8431240b38266035405980b518c6037c06b8dff2172341a05ac0bf0cea02ce09980b301ae037c06a80b503623392082c2650ac61c0205ac1330166037c05a80d5020a02fc17c90b91c2a087c6f4803b04890be609980b301be1a8a122c29b1c8609141e28e2e848b1b2403541a988860e72059c0bf1baa04cc06a8105017e34d405981a91822036461f8c7521820dfa0d4c2250d9e089406a8221035205c46ed90f3016a345c7388d95007e09ac20b854f1b0902ce1b58c75009643046108103043e31240de80b3016a0354183869b05f2454412282650482324436080430d5e3a021b5d0f3016a02cc1b58225037a35bc081869b0d861a921b5c225016a0dac6358e1486d7060c1b54cef81b2345a367cd1701b238521bfccef18410dae11281bd21aa099412086c1219e0dfa099c105017e04cc3678e5b06d63bc234ec48509d50dae14d8db12182358c0c681031cc2341c01c8065218619c417b869f0d3a05c40b9836b1bfd39868608d630206063414d80ef043e012c73081b50076428486186710ce60bdc17c869f0cde3a0434ec69d02b13a060b880a904ca0bac0eb4e5b82663bea6d4c2d305e934fe1e980728d9f04cc05f8c630ceb08947784133817e34fc0998dc88cd700e41df84150707019c17dd0e9012104ce05f810505f60e0c0998f4689170a7430182c8826704cc2458291037a428433890a521a2424c86282470c7245821c1cd7d0cea3d1c08183830917087c7404383852206f403d80570076428433890ad214a1a24333813d218a10ac1aa83830ac60e8c7cc42fb820a02fc69a8dd505f603d407780f9182230fc0b9848b030e0a6c14881bd0206457c35242fb8d9e0bec245cc21218231d217dcc7505220bec6088cef187e0d6e0b9838f043e312217dc103031a0a6c14881bd05f61a94192916285f7040c0c68291037a01ec02b8171048a414c1328c4904821b0436690a7027a0bec17c8c91008619ac245835b0c2d33be8838dda8d9f1b3c6d48291044a) (ReplayFast.packedGroup 6 0x3f8c1e68fe68a533f94011872d074a018402d852909c23282294c0230f321cb43ce8529109a32f46c6856d0b0d32f62e2806100be159c3eec5830e4a068c3ee484d874a033c061805b197a11f44264cbd874a008c2708cbc99830eac6494c9b99820eac64d4cbd80b632cc3008cbc9b1b017c02d8c5a8b0f1714011806100be160c2c34d878a6a156a426cc93075632da396c84d004601746c683ad1b0e3fbc3968e329b1b008c030805d1b1a3fbc71c872d82924214396484d874a008c1e683b909c2033c03085171fd5161e327884c8b07161c30c85829fdf030c0d84fe580461e6276fcedf078a0eb47b44edf9ea60ee47ae4d618c0e08ba3e5c6290cb51e861fc85ba8f33133c25f88288e37029c2144713836a44aa011c0230e261e640a4871b096e14923cccd61018606c43d0845700c2016c3cc83db0f951e66067805d0a2e353a011c0cf00ba016c01185171849008e389802302721f4476f8fe48047030c0d880cf00b6008c28b8c4080473584389871b0046005c3e5879909ae40340964d618f421e7606785170f3935361bc8cb98d5a19ca09bc6330cbd04d609b813521451e76030805b0f3a3fbc1e58ca28f3b0ecc1d88cbe8e3744b43d0871b1dbe018402d8cb907663faa38dc7a108ae40fc89680c300ba1c6c6b0831f03621f2c3ce8d4d02721fd2896c7a108ae207c81fc06100b60f7a806c63f063a44b23d0cedf0f4139366ab8c4b029237aa40fc81f098613443fa481f8e3612fc38f47a18f42393440f80cd063e0d247db4e4d8f42393481f900d00ba01846c583b7018606c46a787cb00c2016c1ee503f9c9a12ac40f831f00c203341a48f9ea01b018402e805b197230942558ca29c9b39343e8871f1fcb030c02d81a3036231020d9c5850366161a726c7d11c9a1c7c061805d034606c46a74e4d8f421f4406181b10e3e068c0a68e4c903f1e8476f881e9dc718c42e5865a903f0174030805f1efe3d9c6ba8eb90956195c31e881f0ad63e1276fc0cf0a2d3586061805d1ac23b7c0a6814f0362351a76fcd61018601746b98149036238626b0c0c30362358402e805b183731e40a58c1a8f43033c28b87a09ac3016c61b47a18caa1e8406780c31ef2198c23e4c598292386a3d0c4d71ac23b8c38980cf0a2e3164030805f00b644d489787a11dbe3f94302822e8f43033c28b805d0f413b8e38980cf0a2e01747718655226a44bc3d0c7a1207e207a6b0c023002e0c840964c598186017c02e805b18b235840a481b11bed3b8e06780cd00c2017c2b185eb1da73f947718ed30ace3b927f2cfe51fde15a47f84fe58ad615b48064edf80c2017c8038fe50ad63b7a897c0cf019a018402f863d0b0a161c33181b28e2744bc3899135819a017c02e830f0c7e0c5416d8346a25f0c7c389d0710e251e660d187988f971c6c0d187ca9bb7376c17a512d80be017416983148cef19dc36f83b307160014033512b851a425a894c61f0c460742892c2db0671448e1ab83a9071544860da911f852a444a875d0eb0de5446602280eb00e54446228839ca21b031c0d85107818e03142f6415f89ce057a0a0c18d02060502881c3670c491a4634885d2a1fb013c2af45b3889a16cc1b38404a1f7051418c50b580ba42d287cc89b0b1a226287bc08d02f543a63158648a19b165c84250c987ba451c1f050c389ae1292860c61305d942fe306849ca1770dbc2cd8550a173165c2a9860b0c9542de85286110b5542c63148648a1570fe421350a78a6a1562852c50909d542862e385330b55427605382828d8b021404186c483e301fc04181f10509424e267864ca0d7021404186190b81414e1688ed8a09f09b4680445f88be17e2825c085010213f281fc1391ae940e623085229ffb165c3254ffb86e615427fcc3e520213fce0f6855a9fbf01fc04182829fb718bc3254fc383d20a0237bc2cd05d51a4637b86909f3307548694f8d9a5a09ac7444e6784d6099c6874ced99da09a47334f758a62154a7b9c4c91abd3dbe2658f049e5702140408f2a9ec318ec8354f37890612f424e4f358a6208e4799c3e50b613cbe03f808103093cae24684fe9e2f087c1414431886a10c2789c1e505093c46242850920513c3e23e84249e1b14242764f0b85a20baa783c02902853c16242849c9dd714243da4edb8ba2422276cc239065107360e681cf0c490fb621a835d0722440c1f64ed781fa11ea766c1b503ad3aa620784151a4d3a86077827901593a5607c80d29d2711441d04e91852e09dc740c1c104b5012602480729ce3166c2cb8b6a9cc316442ca858d16c9396e24284ec9c8b14c42aa4e439c7e034c040833c864b0ac41a64303864a0e2a17ec2fd0c1e0c0a351c4e707cd1a0e027812c848f15ec1084159a1521a0c0484157831a040c0ac4007887216a414980dd0822024433e90d10dca0fa41f5800700261a8c0ab82469c7f020c15080d2822b04540b746698cd219ca71ec53f1c6b19043124e15818e03142f44849887a159c1c6484588923852417c2390b923c0a410c40f0a45200624184b909391f7e29785528edb079417a4131821205a2095c131003604aa3a5c5c90cb91c9e3b6874b00f201dc39381768edb01f403c876d1ade20ba3ddcd9509491db63ef8821109201dc03d876d00f201ec3dd81651042212403c807d00ee01ec4008ccb04a6)) (q (ReplayFast.packedGroup 6 0x67c292515d890a4292786ca47202228fa3ecca45202228ea3c4c4851e1905de0bb808507ea029c3c487d909f612548ae82870382013c8c4515d852e098c880c01d02591f663c483f107ea058c05387d922020a1a3ecc0850fb1440641482c1220120a601280cd04c51f660e081e723111e2605383f107ea02140b2824f030a13ec086862306721e2400b812c8f1300d48a9915c82ef08cc1f1817709f6187c24a87d90f1220a48c5918107ea08cc04283e322fe45da8c5ca331b1e28d2414c3f5046602141f188292316198c8bf86b7231a34d45dd518d8d6e2e928c5c2332303141c5684829846602141f1917f12591e260bb87d9053e13ec24a861f0c3612041f883f5010a0f8c8c088290f1245fc8c547cb8b921f2a8c5c2330d6e16046c7912d17f920a61fa808522fe08cc1f186b70cc620a28c0c1770fb246048bd517fa2fe390c8c45181846646025b4cb6916dd46064009180a313098c0668034a303141c56c4e438382156a3ecc4fb092a188c30f84810fb20ce240bc4bb18e91f66127824b04661f641fa808507c6390c8c2917722fe00d46c788169c871f641f883f5010a0f8c721918122fe04ba8c0c8010d6e363c5eb4e43a30200d40528e432306127426384b916ad460e2378428952f200437b8a968fb3198c04283f507c61f6401a917f23061adc41490e1174920a64149187a1c22f628c1d183230b43845d451838fe620a6264849c8fe743845f147d980b6018400687d922fa1fca3ecc7d91ace43844145181a1c220928bfc1f30abd45f623683daa2f7438451f51798c260baa3a3c1d305dd05de0bb8746a2d312e45f147478e8e45ac8b447478e8e20460f485608e8f093c0b3842907e20fd4119808507c61d1c4089178a2ef1adc6c78bb88e8f093c0b3842907e20fd4042874722f611f4061917696e3131c2648b70a2f710a41f8808508de4564733c01722d11f6626484b910511d1e22b83f1046602141f1846d08e2198c8ac91650e8e399c3ec5179a2b245de8af8034a2eb07a42ad5173833622c23a6c19b11691d1e3a386b70e9945c600687f29023205435b88108fc7067c0ba47d98fb21adc3f1516f898e12e450a429f838e0a7c131516d879e160a8b5c01b02d145a6084812ea2cf067c59a5165898e132425c8b5aa2c7131c25c88bea2c3130446d515f81fa45760f38286a2b70b04143417787e2107404f8176a2b3092c069492d945e1adc519417784f61584043892d02ed455e24e892f8c2a0baa496c15304660f8c8ab817915ee24bc35b892ca2af054c119808507c6092c069915702f21adc3a3515782f21d323c4c2a30bd105de13c808702a608cc1f18789005e059c13182a30c1205dc8ab86c11b1e247a8abcd8f141905de48e8a0b033e05dc48e432f8b62184c298832f13f11e26119808507c605a412580d30f121adc3c751558992132c4464e67833e14aa294c58d0a5115be318856e8cef038c33b4ced9cce33b2215c19108551a6e228869a9fcb188419c4cbd88ae32f2660c3b919811e667f28798a16f172485b415f831e057a766c03b1d9939c62c68e708d0b0374342515385363a52335c0dd0cd5403e02c900e821f043c0a251518b161f7a123c2a7048d453e16a8336a0c716d48315025853e40928a6c04b015544de89b914701591ede89d87b6a29708943045147803a007c8a2c25d01a210128a1c16509f945060b2913f89f6188c19e513d809602b405880c72256101a89dc07900f62bda89bc0c5018e09740198404a26b114c15180d2a25f0a5c115512d8a6616c2895c1651879447e2cb864ea0bf18842c2505585aa0ce2057c0f1015d3fbe15d81f69dbf0dcc7224e618fbe154c2988b988b3b16642c9859d17fd38ce077827d059132f61d9805096d3172c2e48b688b0f161c82a4c9b867a09dc82e46fb8b0e32dc37d8cba8b0f38cc2c34c6997820dcc5ce4b6d8b1616642cb8b6c98b72d9c7308b6285f303ac17c4c5384a20a1261ec48d09f530ee2a08034903f0cf41a547dd838e417a3cec043077a153c1bc4725889613d428a470b8a860fdc2dd45e58972130458941bf837e08422f1c5e301a21792352c25304fd1a3603c8103031a428a294c62b0c950a562b6911e851b121424d41a18baa160a02fc191095e04f202ec2b106a501463ce83bf078a3f9a009c413012100361d280cf018614a440f8edf08fa003402d80611fde30f4652805f18aa1804653856900c2017c3ee400d874a033c061847d00be017402d843b00a2314c60f8c991fde06442578c3b001a31a43028cbd193500362b5828d01ca1a941c8800d002644aa028c3a50876033c061847d00be017402d83570756309c2578fef0322310c62d860100c2017c02d85831936014414a856d0e4a1c2c1c886dd03421a3276fc81f00c2016c8968edf191d44b66608c99074e32da76fcc9f077a3292660c3b11981207e1d2881f00c23b7c32a84e08f3b1e747e2456f8b9615ba862c5cb2111425e84b8c7307863d4a84bc3b7075231c240fc81f1fca01843cc481f874a207c030805b109940fe1da83c1191d1e663cc8fc7079a3f223ccc3c30f313f961d683b9076e3f5a0dec1bd212d38ce1db83b90766400a6c6c2912189328665283a9193121366508c95075632ea3cec3cb1f911e661e28fec8e5b183c17545878b0e0f241e58fec8b0f) (q (ReplayFast.packedGroup 6 0x9fa4f9c9f313ea1634874521b841a16125d2c81323e22e9290cc0c501a20af42028283003e02aa90bc1d30ac147c616191f0a42717445044351833e0cf40a983510d81481e1b9892e974b47cc5d28f73240e300a5d2c81323e6258c1f18f73242625945d28946a427484c5958ba5160d484e0cf817b06a3021c1a88282974b0dcc20d8ba51c89483607880aa86a30ab41a84ba583a6021c14248158586074c13f4813849e2e94331920d0466482c8538813102a484a409c3e3225a204c9095215a1262d22906cba5049e48347b988572416484e04285590ac20d9c0f98034a423074c17451a1a342294a907c23105f30be4143520d974a08cc1f185b10a5a45d2905c49502ce13ea6afc441080924be497849e974b08cc8f991f507c6357c5d286b724132ea490484c123614826319864d2363198c5e24ba5976e2e948968633176a16c42d7852d0b8a46546778bba9abf198c11991f307c646c435b8d5f0992481e5cf8be3240b0dcc901c483093d357e35b8d5f24032e7c1b984a0a363480426491b0a403357c8ffc80117b147f625c91f6a3f7120c1b9849a9c7b0b6c71e51f9833e47de2858524a3eb0d7c22484048df7110437d496382ca13ec89f849506ca093c20280c7208a02844b151f382ee450473351f183d209fa688c16b1a2147be2448616a31b438458a4e6782ee399c19d833d05b647ac85e8349057a1822733ce67231a05aa8f6d19120f94636018918d0815479e8708a029ccf05dc89f8e6723cd47ae20e86070505479e042817707e244fc0b383f523cd47a66558035014a0a0a8f3ccab04fe0a0c05281db0069045e1b28117208a102a8f2c441094a123c246840aa3c7190c31251d5888211f200bc017049246dc8ea81268493005c124802723aa093c05391dd0e3611042058367010a40748f086652186194423e862501f60cd40c251e18cc6477e23684e0a3bb02148ec4df3823600d2124c017049247540938031081611046f98428a3b7067c8d351c78c662b8e287865e8493471c33291db238e09241278085002e009c8ea901d0496416432891a5024e0b8c19c862520ca2b8c1a451db849e021400b802723aa476680e84a4a3af18fc18f8656a38f093c0428017004e475480e91c6a3ab007c05291d38816110421451d1833614aa8e7c50920f91bee22686faa2e745cc49b51cd899e472e26988c2a38f005c2528663238e13828e4c01f014a102c2348428a38f11b42148279014a049c018840b238b113430451c3833e21928c4c4cf09a6231a8afc16b018e00c420548298a162f22124c01702d6006c8b54017810a12341fa83f109f6005c414915f014e058c09091890382092414380d301fa1c6a8e0c50b1c5145ae0848126a2bf123427d8109091a13ec00b916b024d4566260901e802f0fc41fa808502ca059c8ac8017024d20962858824a2b3059c1279159006a027c8af8428a36f00bc018826322f303442054be787c624b65fb901117c50cbe2e88be682ef0cbc0bb91b7125a08cc1f191790b6146fe30a84f095bb11bc0694027804e2b728dbc92d07c646dc8dec509214a46ee306865ea373064c1a751b79762455c25c8bcca36b13045d251b384661ada8d8c4b917b146be35b8beca35b24bc852519b9ee62fda721c2c3050d2fae8cd8a54977318d432e4ae3841a160a56cc031003e04b2496cad912592b76067840a95b31c6c568c4411c852a5e1b3840a92c706c40c2492d84660f8c49683e30466457452386b714890cbe0bb8a9704660f8c1978add15a22b648d986b71b1e2ee44b191b115c92b6611983e323662b6256fc483179d2b6635b8d8f17d52b4654b832f07c62b7c568894f090a46b42754ad184660f8c8d78ad1090a13ac2878ad895bf05dc54b8adf065d2b7611983e323662b8c35b8add236a2b348d7894aa36b46cc57183e304661adc56e83e322b92b7635e8adc95c708cc56f8ae315a2253c8d7c15515ed2b8e8d98adf235e0a7c82c866315c625844b790850b1a160c4b34ae387c646c482c8aef15c642142c6858315d12b7e35e8adea35f113415191ae865f05dc54b832f236727e413180d11c87102c4fdc3670ab127e60e78e42865f08cc1f1892d13f61adc19789f9148a055448c49fb93f6291c48e91b182aa1a9a8d7c2630066102a8ccca2d233228ca8d6c50f12a946868d08d66a357074c2af51a981f611f28d3c5050a49469622685e8a34712ec4aa51a1897628fa8cfd15d17ed466e85b8a4aa32f1cb4325518b82a61f8a786c3e31e192a5e8c58177232e031c220844d10222a5a8bbc53523292a5e0d78233152d2c460cf817a952f41641f18a9722ee363c35b915d17d52a5e8cd8a9717862ec44a78b110a12067c7298e470be2394254bd19f0b06083454b519fa33a4574592895d17d22fbc0cf85cb0b1639528ced15d17e9466e496915d148d466685b8a349e333c645e1519782ee102c018801f025d09de11782770459465631e857e9e33172c5de4e039e32380c28f8f1c96d717242e88b6aa32717242e88bbea32314242858ba2a2c7132c8b1518ba31a462a259c49b09660e9c291518f8a1e41c28c6c44d08d21bee16186088b0f161c37d518b858605dc8c5827b0816009c1258085231a034a80ac509202946362388428a31705dc2058027050e0214125809f01a546062849070a2ff) (ReplayFast.packedGroup 6 0x12142418bd0a37338f41a48337236318742bf41778cc605da8cdc37306e22cf20bbc17700c20f8c8ae919a82ef198c0bb5147921e44dc4b2417780c205dc82c89fb08161134204846924120f8c7b99146a27f054c119833ca127088430446fb8ba21a9e318865a8cb30db4263828c82ef05dc03083e30df646c42428f73227e14c484c86b7046613ac353865902a6424c30b51b1a0b20f8c7b989d9227e075484c85c50ba22fcc3458583041a2a8a37dd15d1ee6292a0bbc06102ee1bea733c46d0e351bee37d840682ef399c0bb91a1858642728bed15d13a945be12e8336a28f1b048ae8bf2a27f45745f6513783aa3dd2885c2db21ff05ac19e509385960cf2729c61d0c4215fa5d4c16b175134462848e529753344419d4af584ea106485d85aa93e7115c20d49158da61b82315c50b0cb5179680f89f280c3198c2f2862b00c2482c4098165228213ec31183390542440412e441b8b8a1822030c663122a18ac1f18061178a1b048538bc080c3179420d8085241601843148af521262d2a586c50b17512bd604285e50836482c03083e30c521b042ac85352429280617486130b5617144c8d07b0c1125263149092922b198c2f2841b0c5641b45008991161a2c4c1f18949236a07547ba859b122a2bd2586cd67162524562368b0d03aa42642e289150c112806500862b8cc618aa259c63309651fce31a90de8c5717943158b790fe63dcc1f1896f0d82429c4b544b38906142c2594b7982ca13ec30f862320ba157a030c061168f15642b08165161f188482e4a4d85b6253632083148fe7179420d862b010a482c0b880611ee61fcc4a683e30cc62ccc57e84c7093a1b0430a8b2f141746e4176494d8c56179420d8085241605c4030866322ca067c0ba914709391fce31583e30fe6282c36090a714111fce2f2841b1ee60214905862b02e201848b7819f0a4a142c3318a4280c311b4214855921aa18848be80610fe5248e29a891d8c82486a3f9c4290ab2158430f8619009a04ca315cf730c56198c3f9491588520ab404382748c573dcc315841b0bca0f8c4918915129a24740ea83f1010a0f8c33187550d6e426411985c50d163914493837105b6250c19b846d0682182487f8428929b198c49049238cc6461a48ad1b322811fe607786088c57179431587f91ee62454491894b83aa0bba491c66313cd24563318c028ff3179420d862b07c63dcc3fc89150d6e08cc331913f226e054c0ea81791c8a0bb40438371059a10a42368a74922b1fe437b866315511fe61f8808507c6245435b823305b6198c89f9137066e054c0ea834102f239140438371085211b423887f901a5245633191fe8c5718ac33191a0920f0b1c885462b8cc618ac7b98a0e8c57198c1f1862b0d6e08cc8c5913e8c573dcc52645cd8c7243722d7c1d51305106e2d79141120e106c48a894f23ea0f8c360894d0b9a252c4fd84050882113490445cd87c6253c360894d23ea42642e2858303f208348d189228837241c8fa85e507c617344e18b7d011a2c3c4fd8405088211349048663177a2f14315841b0c9a25d484283c116952c3e2f289070b9a270c5be808d23ea0f8c5db841b08320dbc22b8b4b236225d6314864d096e0f5a2e6c9070b5e47d42f283e312ea27ec2028441089a48245a386c116f602342e68b0e968f1b044e04975920e17944ba4981809a02c24bac3e323ea25d44c083e3168e2de40ea90990b8a48940468419145e09d2912c66317012de63318bba968f198c4e349818cc628da4bac9750c521b044c08b79011a106c20c8457168e075484c8275142717145094b478c9a192c25b83c107ae2d1a5bccb7916f6075484c82e90b8a0b342c1820d14ed260636089bf138242642e2858303f208344c091a3859a3cb285dc5c5145f115c509c2ad0c1125d64ba8a1f145e023429890990b8a174451884192176115c50991458c12160c10d83da920f16bc8a091f50bca45144839225128a242c915896113f61014220844d2412198c4b3896f0c56198c4b791a30c9948ae0ea83732456198c4b7522b8aaa18448d1849aa44b16bc8a0914523ea0f8c91289fb080a110422692090cc63dcc913c6c112d548962f285af228245147b9891d07c6489c912866312c948a62e28bb8a44f198c4a3491d8cc6243a489c1d50d15241e8fa83e3120e247448989fb080a110422692090d82246a489c3e3123a244c48c922586e61adc20d826b1dbd440e1b29102a4331b044f252099b0e160c1098608a373074c6c351458b5e17948a251478902054c27d51459ee644dc331913f02a605e404687e3160d44de331913f2316267a360c5330ba216aa2e6d13f02a61b022d7c5e5228a48642d785cd241208cc1f186b7226e252c5868165237206122d7c5e5228a48643ee823323ea0f8c33185cd1ee616bc4b78b9f180605941b984fb0902127a2d7c6b70b6216bc4b2852d0a6617140b28bff0b12186c27d45cd8bca45148a385cca4470754139c08d04e545160178031228948668a389fb080a27e482251f3809a02aa2f2c6630bc92e9690c834892c70b34908494989822ea22f2d1f312c62e942f2881392a218a432684c1129117965d28813140217949108b128bcb4884314864d0bca2c22910c35105960ba40e9827f243f0ab490ec19f06a528068368a00a1d30b0c13f49f5855a))))) (q (q (q (ReplayFast.packedGroup 6 0x28a4284910f148514ce00b85e5049210241b3801f0066101c2268441004e416403083e30fb21fb48ee855913d608cc4ec86b70b6214cc5ff49eb8586034414189eb030234c24f5c28303020cea3f6c0170492101c204803101a217941f18ba904661fb435b91af172e44f42848cdc8fdb005c1248407081200c4068836707c6157c0e990c122791f6600b82490bca10241b2803313f6101c068825d06ce1134220905907c61fb43ec49d9a28a13823f6d1b90fda48640ea8a008fb32e5c5f68509205212245ec42498bca092400b87d88ff3120485247d994960f8c8088a42849309243ec871b00c2477c8f247d9849201842f28017004e02141f187d90c46123c20580d108d247ac80e87f913b20d2490a49d9891e102c2268623090241641f1918b13b244fc35b47f9802e0184247840b089a188c24085e520b227ac853918b0ff127ae00b85e507c629148bc833d02a627662788b208fb30f8c4f587d90ff227645d282ed03aa46044c349d99546244c4ec47f997da460455447d995a21fe417087d893d70f8c16d91ed13d61f6448d8a450d6e08cc90c833d03aa054c17691bf16431b045f94a458d822ffa48dc6410a8218923ecd1790852060419e424980c2179400b83e30fb2246c124910b237a291248dc3e30d6e08cc590891b010a129452291470852012c05480c522be41a61a49068a28f12dc22b85090a45291637b8aa292370f8c35b82332215221602580ef01511f6600b85e500c21f64124910b23e21bdc55447d98bca005c1f1888517da40445ec45e5802e1794204801f0066009c0308d9723b9179600b85e5005e00cc20580d10fb2093c8d08ba88fb3005c2f28033081611a448d87d9148a10a417083e30302451a522c6290efa29148e4c5090cbd46c63ee8176a317187c30d918a8bcb018400b80270bca47248d880a723ba478421451b180c2005c01385e523920924885922d081600c4093510b85b6442c084833c8bcb018448d8017004e1f643fc91ed242648848f591dd096e14c43fc91b10bc948868e78a44a427110423684710c0e102c00f81f7064601cc11851b18242009c82c808507c610a408d8181006a0d9c8d885c50b5546c68d890fea3db0b6c4f591b321fd47ae0518428a367060421450ff867a0ce4150825c93d747848f247f9804e2b444fd91790ff210a420582db014648b23fccad113f645e4214840b067a028c0b090448fb3246c00b83e3110a1f6484c85c521fe0f8c03088850fb21fe48f2846d096e42c42cd901f13d543fe1f180611236005c44287d90d6e08cc71a84912215246e00b891b132133be22e8522974b1854852499188120d9439680609237246c0308017132218a4298905907c61b042d585c5174a11b48a28cef16312e96384864c93230f8c84c85c50e5a123c205846913212c86311849121fd246e0308017174a246c8e78b20a26f44dc19d491b8c52246a5d2c01700c246cc82c872d091e102c2348ba4a3672b444fd840b089a264248dcd95123545e64fd917923d9462e1078588a28f46cc19e513d975244de11985b08ff310a402587f901511cb625284b70e593f1686a842899bb18448144ba58c52193425b84c1099e0f5c5a94af5878e0f041da8fc49477188419b4943885243541ed488595a227ec214840b01a2031c8f680a900362ea240ac59b0c95005e0308ba5002e429c89583e3110a20549134885a14e1fb63608b2e8efb14ec0ef855a8e5b1cb43264133809e04ca00bc0612256005c24684fb174a1fb41f1888514761df457a890f128607548a390990b1e17144b5868b124e083457ed0430b052bd640a899f15fa075489b8e4507820ef4291850b163d28ee442853100c244ac00b848d09f62e943f683e31476251c49f890f03aa2bd47228415094a12dc29581a310d128ee030848d2256482c27d8885002e2e943f6906d160e267c04681d5227a06b445c81270336013c66e488580c22e94595912b12ca2056246918b09f51fb60a989210fc6283a3cac641041a0c623bed16b08da012c2144755910a408c51d4351811a05e200bcba50efa0fc41fa8061241644ac04283e3002e47ac1a8875516561fb440a4755810a0f8c91089650eaa20521a8c795141e0d4449051e985b60d0419b4e359232359a40accab083642621a8d1e905c20d423bec061241644ac1f1877d174a38d459585310b62426411985d1102a2cbc909868b14d538d671a906d0dee249a71ac48d07c60b6c71a823324260d44913521385b612343208e3d0c4a10142a080c7246e411271ac6b7225a16c45ff852d1c692e960308a078c52123448dc64d123312dc252477d80c244ac3be8919140e47d41f190990d6e17149098233174a394c19b4919923247d41f190990d6e17142e88233174a0cdc30e86210afe41b448d4919a0da24623bed23505b60184895920b091a02141f1877d0d8248e45045237a29a013c142523580c2123427d815322560f8c91b9234a473190471e8625080a15040638035229a390e0278e42a46f0b6c89586b704660d448708916a46b1f8c48c40618cc60182919c2db0c7e18928f6c9f904b92ece30e858482ef0d2419b406182ee01841f191ed176648c68088baca45f0b6c19f522d810a03441f7803506920b8c19b522b9ace134c46e522589822e9a90dc489175948568d98336a413) (ReplayFast.packedGroup 6 0x4026166862f05fd3ffe5e28edb178101860308b791ff3145c22283f1083d3c3e03f80850182032c7874ff58102008471a4f0da006393c28f9008938700bc24b89c295432c8419b4255804a074412a80d2949f45945f388e109862eb24fcc9f91117222c5be47f5810200ac87f40618186144c3fa866500c21ad23fac5130fea033a508c145061d033e06789758a721562067cb0300fe028c04e8a11083e11f4067897494232c0c051807f004e25d63be8b7c8feb030c030842700fe028c2ac853b0a722df400690e10fe9253e230846314211e1e0a98785a1fe27e419e462b8a0a148a2d5c5051485030e52280c28abf16142bf820b0bd1030e091862b0f0a030c2aec4d70f75030e3c280c30cc6157c432851308ea16ac2ae878708c6148a2aec865144a157429145ab90ca253c4ba863d20b216aa4baca271492294450d83e512e9253e5138a4914a2258452748658a16142451c4787942228547fc8a168abf198c432841f084e04842af809d218611f4067894f0ab11e1606181230f0a2a843c38e998f1e359a5f5ca2714922764528492d8f1e42c2445c0cd04b91e3e26984c111051e36520902311151e1e5298a4b14520f945f5455f8c3e188c247855f20ba060458147858a26030c853892d0ab21584310853b0a724174204811b0242048c0408035208a03343c387850f1e1e342f68e3d8a1217441f28ffe925b24b409187d89c6b0ce419d8083164138a644084c313a1356604080830675337647984c317a12f9e26984c1099e22fa5d4c0c1171306c47974b7d964200d45b7c16121fd2d7e5af8fb10a4238a25afc51d0a363892598ce271f5e147c7db4b2185c20b8c01a4b0f8c9a2c36317862d14c1253e29c894f00fe2c0e8e9842695a303c423e4aa386d200d2550c8651259030e0618a45891a44ac0b28a0b89fe281e225851693b30f948de49c385c214ec312495d87ca42da2fec4d11a951576230845d16dd030e4e1855d140e030c4ae89d90b9244544ec85c91706272423085fd05622c524aed0e1179d030e061842700fe028c5058a4500462572522c07f10762572505c0c3084e01fc051850b0ab2206c4a74a07a14e198c5f98edb17ed279e2e4866093871424175860f0cbd266e318865e9323134c471497588ba3fd24b6c641041a14d42c049678a162c524b0c3e50d8125762ac894f8a7614e46f9492d884e060446ac5590e5b2c3c2b0455d8e5a187c3a3855c8c5712dc3dd46138b0a1604228839a8187030c305c44b0a29030e17380c28b5714d446a41c597e22a745e585c90c6a18aa061c7d90186071489583e30d8246f449685c90b5614b4309860a925b2a845f882cd1415182e8d582e8838b44ac82c83e30cca182c1a091a522ee1b0487081c517b923568bb8585089a0a9c2f4460b8c7e0b6c19b83390fba058487d41c58b9216ac305865c81870714061895d11aa1f6406181c5129e25744b08325125925864b68b31033e47f45f0495d9386252c5db494f8186253c0b2920b09f6188c4aad10121fd253e1f187d9018646144a2917d22ba2c948ae82b106a6068c4774945a1c22f82496c8011635235640089cc8b630234588456f856248720e2c1c501861f641f1856f125a16c47b988d4928312e4485c50b0a4523568fa83e3121620044a0899b11aa2c0a4a0c19f02f627340468b889217242c49d896f128a0ac423085fd0b8a172c8bb89668b6316c4496cbc313862df44a788d588c2023420c456f8fb2030c0e2856f0b62429c40089551636067c0bd808708522f6c4e684570fdb172c3a6c2b10bf916c64008be08adf2f0c8538351977a2c3477141c596f21f6406183e3214e0714176915d13210bb65d889eb177907168ce8bc28187071424684fb02a61d340e280c3241644ac485896103aa1fb2061c7d9038a44ac24684fb02a6129406185b105da05d40cd88d506a221fa176c4b7128a1184291850b12a9030e0e283f1091a1f6489584fb05da482c04280c28267142c84140c3891a129425b81530b6215bc0bc80870852115c291850b0186430c5f140c3891a11f406185590ac2188430c81328ff309b4177456f92de430c8b590a7128243f44b389550a5a164c1c0856e8b6325b40ba819b12010bb60e2848d0e5907163ec892d12ea1fe425284b705da2fd45fb89d517d2430c0ea8bcd16be23bc285863308c6196c2e58bef0c7a0714841895c838b23bc5e68121023607140198e3d03ee050c2d88a9e838b009c042840b006a11040e28e9885db12dc1f182ed218614241f190a50912148c5f0846316ad0bb64f38c0303aa2e9417647f98fb20f8c247840b01a2031c220844d0ff22fd44ea8bcd0a160b2459282b11e763d0c2f88f40940318c42e5862a93d71424771497592ea2fd44ecd0a713232fbc31885cb220a196a4bac3e3235924b63ec86450cc921962ac86210a760d9c87f840b021211048d9816a9053075485c47d99052005c3ec8f0c90531f6400b88290cc62f9a414c8290fb22642414c01700c21f6433183e3125a38d433183e3091e102c234892d20b2359c4ba91888fb3198c3ec47ed927625540d688650a16068c6f6804f024d1d363f1874d02e91f6600b80612256123427d8153140e25bc3f18b328bcb138425240178cc6005a2d8c1391ab114ce0ea82ec849314244144017802e09242f285331496)) (q (ReplayFast.packedGroup 6 0xa942c140c38cb24384061906f11d923c68708a9a91df142c5e848e38a1223ca46ec6e50cf910860c084208bf73dd42fd82670f0d236e2e285ac917b0b1c23986089113134c8b0483386e60dc459f4821805e2dba3c2c3e50d6d19663c288210cb220cc4ec90e1117920ce444883313b2438458d48338a1204dc58046599042196441988d5a1c241bc47148bd8cc62f82444c509111204dc46748898a12068c29284c30cc62e2a43fc505117920ee28288c09067198c59348218f0a196441088328c1b18342764833901a20cc46a81371635208632c88210a120c9441d89b7139a21fc23088da9077142485b83e510e623044d84821911220ec41048db8986148a46ac50913cd215e2659156904b1424330481b8642195a3c2c78502a6198c32c882510ae206c4e790e713ad206e40d888921ce279c4e64889903621e446089c890af264c8738994904b1e140a986590cc62094444888b10ae23c45e788c1834622f62618524911714242858bce911320ec4108857a37613b2410c2b12202238c41088ee90770ac4880880e904b198c412880d1066439c2768b1b0c1a205a419cb1510422c92412cb1d21ce2c9a410c633102d206e284911a901f142428588e2901b14244b347858cb2203416a82e30c461e1425290a502591e1632c880d05aa0b8c16d8ba905c200343c284db024207dc40748198b920ac47a1480fa0d20314039880f06761f74897480f854a0a6c115478589ae1e12406d0ff067a073c40692331b61203687f802f0c360cf43ee8db1028a0c7c18a46598fea188c24686588feb05945058d7c8cb3059482e8659208e0c746d8478987e2145a146c4c706e20a323c3c5310b591e160f181b1219604b40c180c7003e102c2104659956243fa259c46715b90bb62c787de85d327741588b2883eb02d41d141e3830a0716025812c819b1e245a184c311790036066800d02ca2de41748db10c46282a066c00d02ca0b543c240c3a1c22c7a030c51f0831009e158910080470f8c843400d81860034322806105da473c7b9880e801b00340e28027214a008c0fa8060804f003401380c3178a2fdc8b48820804f07140138a4710660bb2013c6630186071432c8a25146629442308889147e132c315400d801a071401390a500460332013c00d004e03362598060804f071432c8a23004e198c52440278b9211844bc874d1409003600681c503c6429401180610cca11b420f802705d9008e46a85590ac202040b0853916fa0334432802283c7030c0f180610f0e2064176478783c60184284848505da40a440641e3838a030c32c87870cc6078a3c3c4850f0e0b6c3fa866317d51fd62849029149627b232cc2d50cb11fb622584068cb30c8463140cf8882101a006c00d019e0184061917105d907d642b82ec801b033c0308659001a07d2259c83b05d9003600682ed85aa047c3fa90b883eb3dcc5b041e3943e28b451983e52331033e1768663019d03360f180cd03e90bb606182ed09662ddc59b8aff0a121e242fe88cc89670bb43f68b39098e12cc5c147ed85da071432c850920e21e1c16d89ec8cb30b543c345fd83461492176c0c305da17f432c845d0fd9033680680cc8fdb1e248c885228f1312fc26888da8cb32d2c1f290b70cc62d322fec0c3038a17f416a878502a61e2417640cd85aa1fd401a888b019a0d248a742ed818619641768b0a8cb319644608af90996068c292872d8a162d4232cc36d098e12822fec5fd0cb228cc1f286632331196632c89d9143117f65168a17098e12cc51c41c585ce071225ac4890a0a12d2176cb4511ba11742fe41c5968e0712174c16505d2030c39682db22be48ca0e2d0a70fda0bb4174881b104a270c76d81c493a717245dc49c3a37a14241f286fb20e229f2412c0c31386054c4128b8f228a3b6c5f889d30b9211843a64825a37a14243c483e50df62dea40dd0a51036235404089750ab227e43108b7d066e03341a4481b85d20b6c3c281530fea4294412855910362df2412c2db0fea14240118b7d09da120491947ed8cc60ba2176c2e901860bb43f685351516054c52947ed85d214d46ca923285db198c06189d5104a0bb43f689eb02a61cb489e4825a14a2354040882493ab198c0618a9f1386054c17687ed8f122e445fa8bef164a275423087ec953f0b6c3fa90a5104b15645be882500452a2e5458789153e1fcc5e64a8b976246045454db1867a36c419c517d8c622d5240dc0230a16206a8bcc5c722cb0ac42fd4ab1803a00bc09649eb953e2ac44f58aaaa2bf12544aa51478c3613fa89ed1ab0d15270e16d863f21fe00cc4e14a538f0a156c16592109497172431a865a902f172432d45aba1c22f922d3c44b08090ba65a3806185d2018452580c3145a205c51c406181860ba48e78a3700c228a42428a530b5640a2174c06105d2169c5fb8edb214e2fca788c2070b09169e89e85a722d212e47888b8c8b4f44f4410878902a61e1416d8f110b4d20861468b9f233e1424410513d81862f145c083e524610ba68e7913d09921934307921705d1451676d8b22971f3b6c5c7513d818648aa882c4c116e944060d183528b4f2e7c54091bd0c6a142416684e90b4e196a3c3c7870f1117e62e485f889371324326860d093543ee0f78560a17315645bec53b0a722df2852c01f01462c0a176c2ed1785) (ReplayFast.packedGroup 6 0x13fa8a1c24f06793b4602580b09d2b114c74a4ea787f2450a149c3230451000e7688ed51d4e000c67c40eb85260a441458eaa804b00cc0158025003a2a82022c04501d52fae29e8beaa35f10740258de8944f042451351ad863636a27f0c5d5082d3b767a2856b1d593b3e5ef88ff097a2f026a6c03d06b2104c6a68d72957f08e455e83e5157d35ce06b80689ad30a8c131460d8a12183432d4d5786de1542636cc6d1d9e159c76e4c6d8ad615a47f0479790861dec0ea879698970aa42f44c1b9836053c0a48d72983330640a781491ad130666258c18982f305c0a78d569897052c6364c179896052c60b519f805e049a8cec1030279466651c8126a317040c0ad5189839a096a06ac33301a9461665184e7193945d6272816aa2e30d7421a838ca24300e403350f5895622fa75fc3e309f12d7e0468880966301ec03c8cca93731b5c3434939937215ac73f854f1f15218e43181a3127126e672c854f1d7d26d65af8b309363011c82b46f9808e04b235dc0f303611126224835f0745167e2b491210d761be42cf49af8a1626bc0d1819f10bd26be457819b126925fe21f84330a4521ce1fc84fe812b02544dd887318ea26c2439c9b1012a21cc4dd442d885a119204ac9b1012a1fcc4bf4095863e198c4dc8095134216642c989b3214e26d204ac663136202544d790ed89ae195c868c61b094902562858633137212e404a50c7a1c226c26edc32103da376a711c2d50c4921ce26288728ddb187c27d84ff06ce169a375c20d0c821a4e29e8580887308cc28343eb8bae16f2121c40109f109068098228847f107471140958a4617c432d40938ada15a47b4400784ae092c006400586ba10d402c807d031a1a4c87686ed218e19fc1f3823f02aa0252001c5a9051e10e4208800704d2001400183e9048243d43754007882209a42d4828f01d210e400380930cfa4344372824302aa0faa8b4c18102d5458e21a835d07150e0e1e184130705097e12f825b039e16ea7eec1911fb9457e29b85bc9aaf05246ab47d18a7a312238fd0e10e3e438483787d0a2ab0b6c18a4c599aea316463d4295887a06d414a46a987c616ea0d3c0df034e1aa403351458c4e197a89ec3ad1fa944be3108619062919a63348068800312bc000511b85a20bfa85cc6411cc6188418c50b39892094c51d4677814e109a09ac05502690a562b690b305290c0e1df803d00cd00060a4867707664124382801100020c0a3fcc7f906a5429616181e50461421e0f48d86a0d3011c0394e95853a3a52827c5351fe516262de90250b11403603f8085084d3fd6040808509fd21363cc884c9e870d147a54f1d8c9a23ba78dc21706293c4615f85dd0c113bb615f85d90c113b9e0408083019234c47fa40eb81d602b274cc6210c320c4a746c20503a128663148a189cd715e43124e638c82161272fce8f001936565f38d669a671234248816e9a2717542ee826299e303140d84c73830a04243414c3b85be05ba5fbc03502c238d25fac45d12152fbe76c8be297c3061408c8be084df08e41374beb8baa16f25f0c08100692f5e8128afc97a311640d84bcf8102020c19e4bcd9dce413c72e4bc999da3ba4681826d1cbd2ec60b781849747102c5c8c46923892e3e5c78eed1a2609ac7354b8f971e099c1368d08971f33c41348e62970b0dac27e4b8382c6289a5bec29704bd2dee28b84fc96f30a5c14e85bc96df0a5c12d4b519cea346c1368f1a8d0b01043424b4b838209824f3cbd113ce2f8a5a3c0d104b52d16150826296870d942014b39828a0c52477c50911dd28663198a18966f0aa42f64b2587ea107a585c49502c62c2c2d384fe961713e427d840502c6411257fc64114a6189257cc50b15b52bb618a81138226189256fc3b1079631ca56ec5c10bb2096a54fc55b0a7214ec545c119006929f616b82d90069294e16e82df0069003e75c8c7b1e3a35d40078e1a94a33d242908e0e94972bbc2e88aec899b12ec2664a47814e109251fc631155d03368b180cc946718fc5194a398216043431246598c521962519c2df0621131e22e84c6944f125427d4a1b944e117450d44c786da131c7e84a2d83d20a12512c53722e913365128b12897728b425d8a2d099a22ba516cb09098a22b2512cb1f097a22e2511c6230949005e3f68016943f059427f4a198c622f7a50bc25d05460a5c3044a05818a0d224fcc22f009208a24f5c58f1811279e1f28b8c93b3121456f49c385360d22444c9b705e917ee1b985fa8f9734cc74646598c6618d454d45fb86e22d022e3c37306e22ce2299c4852435030e2c585c70bf500362998659001a030c60189c309822f52267c4c113cd030e4448a45018614cc0068d35179214248de89d91ace1f2c1f18b85099e2f5c35a8b5293cf134c47249c9899246d2410cd35152640b447245339392030c41082db059614ca4e4c82105aa3a6406145338a6627344e4495592aa359a4eec5f72121275e29f8c3a93ab150478849cf82ca0ce2410c0c3239e20824e6c4d3098221da4e4cc75203e260a4e1cd67018525562609155145520864108a45018626446b34821818618a4410864d098213245d14821938620840b289549387048c444c0c31ee622224c8c4c1132126de0ee81eb00692656320820d0a7e0e542c24889818622246b3497987c613aa4b3c3490552))) (q (q (ReplayFast.packedGroup 6 0x214419f82c30ef608f42ad8621067a1f2411c838d0436089411d438d819603240418c610ace17b4632423d811200141a5808b067e0b0c3bd885103fe21640658085010602041098221047a08e43e4922f166e31b42e8838d0ad6329a19fc0c9018201fc041833e86970324060807f0106198c19fca2d059108ee74d856b1ddd022e0028923011100160448005011608ec1108d8684770cfc6c3821304750cfe6c3821f18dd08f6630856b1899022e04480c101920cfc00282c9047a022c33184b0867f022403f8083145908f603f8083145a088411280c901820b242ad8621047a198c06483430056084476e8850847b0324041808106920cfa11dc0c901060204280881e800b0014045c0c90691001604481ff010a01fc03a808301020d2c24b870d10b2356478387c9190630a462f8c0f190a319c60e823b047208f406d843506ba063408180050d1e428c1f290a90116056a258c0c9005621441088c830ad6314224bc089069607fc25884970cc6146224bc0c9011207fc06585ed0056084424b8c548a33032406585ed1096211c2e48c8c896307fc06580c9244e45da24bc56b09610d2e1a58d59092e1ba428c476f80fe020c5e446e983fe032c064808500fe020c01580810cc60a0c28b85e909fa45dc10886e90dc21dbc80a87688dd3020c8c2884b02be2152370c083056220bc79485091069146624b8d5903fe032c064808500fe020c04087c10cc60a0c28b85e90f8e1d7427e8eeb1031125e6ac87a905221d7c0ff87e70196032404280830cc61fac365882e86970324015834b0422085c6c3434b85221dec0ff88590f4a1b84428849720a61f22148c07f01063f0a0deceab0ad63cc2044c0c9005602240de82910696214410885190dd21b8603f80831dba088c37046e981920d0c03f8019010600ac6e486e9050607da374cdc9052514661488843069621442c5885b019200ac10882210586089476e83431b921e5c737856b1cad0d2e1488519019201fc0418081103e0d2c2808dc9043a086c10b82810ef61e5c72e8e6504d233aa373c0c90685146604187a500fe146410d82170dc30a045e4877a8a3348a42c145018c3a417a24bc08301020cfc7f28bb28523198c04280810522186c24b84ff0a31125e14880850c360204280906b0c7a40342f186e08523032c06480850106020414886cb0b7e145c21584fd0dc2006406486e70196021414880830d9616fc06081b30abe085c31082f500e600a424b46e7852203040148019064201cc24bc4d70df10a46064834901960084060808500fe00b40148019010600ac04086570642087403981b303fa145c71a85bf09fa0b942a38625092e484c37041bd811206f4331863f01960324042808301020c7c32b86cb0a2e16fc27e829108561b8633786e10ffe162c40546e1810a1b8442a8e3d10711b862c5883f12ba20b2337c84b108e20c44ae88028857021403f842507aa3c3a148c20d036506f63f8906f0e61057e2e88f028167032409a83468113022406580c9010a020c05981bd10a20d1c64286630bd6057c21541bd993a159c84440b3816604d616d8bce8167022464e80c9096215ac05981bd108e04d41a48d58826b03241a58134837b021404185be8167032401582110196021403f8075010602042f685a507da02cc3108435103e1f841a78c0f1852317c0c380d9052206f2258c0c9005608440658083010212c42f683ed0c42207c62844b1819200ac108808518ae020c1c68c5d0ace10ae2df884687db021404185c0826b032406580830b4a17b40af8134871b31342d48c5c82bf317c2d48c8c826b021464240898192020c0408089026a1874320881e826b02240648083010204d40d9838d0afe18840af438d826a032c064808501061b2a0d9c0cb019206ca09ac135193a198c41584b1095e197a0afc20d103d04d60658517026a00a40a241358ac632740428081182a309461084e708760d7409a83e70dd21b741c683ab183d04d661280851842020460a84e700fe30342088c23026a412c41e413581960304206866308f5022664e866f0dc23c1c2b1808500fe01d40418081181e32146148c5f026a30740448c88826b032c28b4089831a040c1ae8435095e139c215900f07da1b6c36f86a10dce41240af815b07ce04f411d823d0112022c09a4c478192030403f808304620a1416446e18c7a0c7c916466f81960324060866f0c8248aa337cc6f0ac632741918085190a0d7421a808318be01fc60787a505ce3c1c3988c1d02720e4436d86e10cde426c6c68c51042a08646238ced007e06dc0eb522d841a16143108310a45708342c28621216a0c626e4c083010237228c2c77710aa08e43e345198196146264ecc2d0196145c651850b105530b60408c2d010631840428c9d0196032433186cb0a2e13f465385bf230a16a441a4c55994e15a462a52278cc617a2910c03300620b9290ec22b2437446414352198062124c0b4c16909fd485614d80d2a427430c2478b0283ff020c04281fea3db094c352828501de02aa8f0c1e504fd477e2cc845ea3a70fcc20f51c5855216f2100c46111b106d60da8200a37f027c1435109a21201aa8dec449083d46ee33f80908607038c18151b98fb213e247bc59111ed223644681d511f127d611989f4a36b28e401a4aed862a2bb40a251b38262) (ReplayFast.packedGroup 6 0x17c42fa8f408ee3142c5e547698ed2238425c88ec8edf0b6c61d47698992458224bcc1b092d1d961669211187d1d7e12985c08ebb0fe42e04757883e109c3a8c0f101510c46310861906211d2608491688e8b011c69f4741853a39a239ec41d1bd2007c6af473998b639c45b68b728e6b178c2f5844d0b81000606f800082f301e40bc4431807a0efc218468d836a00ec3464729885e0e9c8a4472387722122386c0fd0e191c762db8d688e33114c28b47118672098a2bac5750afa1892387c5731cd51c3614e90d88dd3037c0a780668dcf007c03946e1874e1afa302c60508f91b2e29e85b70b011ac622883a28d2b03e46d046938bee0e322d1c9150b45044e08881128d1b1ac4034466f80b603d40694669888e145a2f6c66309c1159607180688ab70a8c22685b70bd9146634a911289d30bd4027812889630b0c8f041bf837e08c224bce19186e05346a3443181c643ac1c6442d86ae2122215cc6917fd04be025812e871b103c216418f831e0a121c5c18d209242a409e850502b50d76871846486971754349434380220e2a19fc2c3064f074c352429183462252137c51501b6034a11ec0f720d108ee319917c83e30ecc1d38c9881d70ef47f1408b841a08ba044c199069d000e0458f2f0116008480681f10112000c075823b1b921d7c3f387d70f9e1f6c79a87a881d7022c80681f10112000c6e48085010208ec19380eb218e1dc43b48711047a1d72075c26f01d60a42137c08301021ff43d6871d04de05540cc8d9a81d701fc040808d01d60cfc39487c10332055466340eb80fe020c39080eb0332337a19fc08d010a01fc79a83e50e32066467243278e8a1ce43a487410ea23cd439a4291810a020441687b90e4620fc11ec15503320f946ce423b80fe020c78940038006021404185bf03ff171484641f18052006409381ff201a022c04280831b9207c411d823d0e1e1ce43a087510e6a08e41f28dff03461cf211ecdc901160214040823d218e1dc4388875d07ca05540cd8d9c847b3724045808500fe08f4137808d05221c643e083e503363392148c08b00fe02040aa8239198e066c394426f8f5a08e4403423d9b92020c040823d0f5a1c740aa819b1b3508f6042807f010602040468d0719960f940aa87c08477372403f80830e421d143fe8769011a03ac0cd8cde846f0e8c1eb41ab89a6359a0c7c0190056063a001c0030356036c41e40219e56008403f802d00520064015812917c204b20d5c003018206ac5c48756835713940018731019603040148019010205c40cd81ab0a2a14246cf81550f923724093418f858607da06dc0cb010a02045bd40038006032c01683a30006032c016839b01b6063c03f8029018206c426b8021005a00640158be10251063e31e881a82bf2ea40934057834647f2002c02d00323b9a001c0db000600143f880db1b9203241a3805681670c6c1698c6280af036c00180050196030439881b1034620ac28b91c0800b0b4c18d80cb0192030431f80b3216a0c4a001c00501b63724064802b04220d0c00187c90f7a0c8476e4003800a0324015821101b63724783800300c602041a1823b046e1e94168815f047a1cc413780570ad6063c6bd426f85e6036a11ec7a50c72032406d8dc90686001401582110006018c0428081045a3d1c0f688430a5e13a441e8617090213fa11bc0c90056084406082368477032406d80050056084400180630182214411bc321045a08bc0f282358cc60b22002c0db1b92000c03180cb019202140408563046a0c84002820d0692198c3628517188e17a427e81e5042608dc3e087e70ee21b8442a4237846e1ea43d887c70eba142c40c423781920d2411b82390ed2471c3b2423780fe020c681803901ae02140418efb08623be211ac00300c6036c11d8dc900fe020c7898f070f4a1f2402980c90182021403f808301021dec37387f1047a216c16482b11b723ba47918d0f1e4a359411b8235086a0d7406b80390d1908f60418beb20a6216211dcdc90f920c6c169820d0eda398c117822d0ef614f415681d304de21620dec6cb0b7d06ce70781491ad5063e09c882a82bf371c2b58da481b72ea4044408b818206c2028c3b900a1022600c8029024d015e029808500fe01d404180811d3a369467b8ec31aba3b0472c81b701ae00e408183b906ba19a2002c63d0cc606ca001c23b0116001404481ff01960214040815f0c7e0c7c33186570a2e13f409a900d0cde07fc1488081010a13f48068057019603241a380030bce06f419f8081010a13f40ff9185031e18c42e580da837b14b42b2855b042e30b20c7c1ff201a015a06dc07f010203ac06d8cdb04d23702075c7b5047220d206dc0c9068e021406d87a90f82142440c40db864e13a47d640578ee21ddc3b4895d0129000e040808509fa032c06485e7018201fc03a8083045e10ac23d866f18da08f40758003037a015c02c856b086a36ac67f8ee51dc2036c134818f13b9015e03f807501023b546eb8d391fe23fa402b80db04d2063c21b89dc8007020c11e808518da01fc04085690ace000c6d3423d847a15a42b38e9e82bf022411d8291011607fc06580c910b221443bd834b0f9208e42f6815e869704d4002433f8106317c10b876e82bf0324041834702bd08f6784856b1d4508ee045808903fe020c040834b10b2)) (q (ReplayFast.packedGroup 6 0x1c32734c71f2261399638f921495ff1c7c57f4d438e3e350a137c71f04dd397638f91d895431c7c5504e598e3e3a523e0c71f0f812fde38f8bf6953f1c7c54f4df38e3e37ca53ec71f14f9294e38f8a5289671c7c25949b78e3e26da590c71f1641395638f91dc9c7f1c7c71f4e4b8e3e454a655c71f195519d638f867485731c7c15c40d38e3e034a01ac71f0069392638f901c96e70f947e64b4196e62d046fc84611fa1162629e85889c7b07544214dd3814e0a126b4cfd91f9e139c6e9447f8e3e36141fc847f08e235a435c82570b7d38e638f887302ce36141fc8333107216fc15c84711c6b02642124a3b84a628ec3af4e0d8c46287a704cb791bff03bc1644d7d9afa0ccc4394d7d87f21d742df853d0cd903566c28ea70c3e03526b6c71f02ca35f408f8d6c81ab0fe43ae80d509f937e65a785fb16cd090e38f8cdd048600d26f4c625071f1c7c1c748898e3e22226ebc71f03ba26dc2a18cea98ab410c20b4c4798aa311a6e0c24f014e37041b284269b831c7c08680349b731c7c8a08d7d049e3372097c71f00fe47640974105895e0412545c71f023e2a2a6d5c71f0d26094c38685be8227044c0a24da986ae0dda241c4830939369e6f28e770a3e39ca6d0c1ed187d36067e08ecb0ad63e8a681cd031b01367684f818c9b230b544e74d8d896e407a6bdc7a10c3e36126b9cd031afd35b63118cdd197b096419e4ca584a6364c19d862105b642f46244ac7891a40820f8c1f1196e44f47f342a38b761704151918895830f8c80841f1997a07c46524abd958e2af42308ac0958f11742318ac69ad311a4238826e9acb3f047d585a91e0100067c28f6908763da470e8f7b1aee000463e4d5d8be217dc79f4d53853e09fa69fce510a42401a075c3ab01d5343e7eb8fed074e400a669c07700fa334a682cdc9068d1da63cb87689a07340c25784a91f39340e7cf84ab1f6d33b61ca8e5299d7189466ec495092600d2663ce551c7215b46fc4cb98ebe11346244327855a0c9a653c4e1109d32762a282510b791a4e129828288f303a41de8692820b1b8423c8104991b020c89a4c858fb232b2636cc6d1c92146c786405b80b6011c8da4c6d8a3a3c32049cf8901263aea633c5430802170a632cff50c3e0fb2631c4fb0c3e16f2630d0050be63ce262fc61f0b7531761a28f488d7f0eb435f4c5b89ba0f5a62bc0fd08f931565f384c311951afe35f803d2211314603d80771a093136129915e988f2f9c47684d116b5129e25384a91af530ee30e86210b0130b60538b02985309442a28e8c984b12440934c238c6247220ecc6670d560762610c44d0805307e0aa90da83e715646a181f30ac1306e2ca8f80982b076c0f3803498270e94034432b8cbe183c1954c0f9aee354c2a78d6c981b303470485f31c9530362fb85f11c1930267a48f150bea3d42433c8b7033e219a5fed16712e12fa60a98d9097c3188430e8623039a0a7c6b4858083e30ec40f84bcf87ea4862070c0e100d92c2e0178b0a827f03f409f46e1885e1b823a0c0fd0e812f2606b9120976700e46b9423f888208fa3edc1830fb52e261ea823c96ff05f43f04b3180ee2cc212ac2e104a92dee31e85809617006c58549919322337248dc2dd1235045e27b811696db02648c141bf837e08ba59dc04f20e52cde427812a831b06348ce4aa38062050a216c3ab08591ce630c86210e712946090811b13ad24ee528819b034624ea528d1c31169008e291802309d528b64ba85590a7604846f949eb838235a24eec4d7109d26e61688f609357082410685e6935331cc14349a78b1e14bc6ab4701a2361c0480b49a3854e08ba302c85b20260cda134cef51a4209a47904391872230242e88c0a872317242e58c06836706cc63741fb9c3e35e40a48c7e827f111c302406581ae00e40328671215a1b6403b8053032210ec02f84af211e004409f81fb0721262e046827492fb0fe48d984950252012c85549738b8216ec4aec2a30bd5248e5288f4a9213488405a417582ea25cc48486f712f9245612c81d0921318fc438831f131e195c25b81a323ee269244acdef1ab60524627485b854a08420bac17510e10c7618e8da882eb05d44d189a5097a120c24e89a282eb198c4d588710246242419090471316066c83f89a702ea054c61e85030a4a3b8c25b903b135121662978ffa90ab41f46b388518a3a0d3a425c42f08c9211e020837713720242421d0c10aa520fe3ae861f10e520f6188858090730e3c2e041cb841a15e438781cb05c920661de8818906720cc5a6836f16fd20d60908aa2906305240a58c12905f18842ac482d8f62151c832801d024d20ae05a839a903f00740178128903310542a78b3a901710542098fa4900f153c0358cb906f5200e22084028d4710dc35147ff809606123fed117166e0cda3f5c3210ed91f9e025920c8fc304240b547db81da453239cc0b5073d167653e86248b2b1ce42ce87db0b3616545fe47db8b3a30142a4859d13d51f5e019825b04c20a8c38547cf8a8a1d720acc04101b205cc0ac815a8f93094c14247c786ce1022197c32f17d11f062ac90fb1a851ef62ea87d08d73176435c47b988da10a23dac1e523591ec6018801f024d1eb64f4846113751e5e26987968f53132491247a5810a112c06947978986132c5d647778eee401c2f98f3a8eef) (q (ReplayFast.packedGroup 6 0x33e06783d6905f02ac325462d9aba3182055c647105e02ac262c37b1acd02ae05585910c8e18b464790a7098918b656684c58c8e02ac2cb882f152618b4262864c905f18bc32680ab1292429c5698d8d105d2b4e05585910f52407a4e2cbc3138a414c56940ab8156191c5928b298356227a592c62f01563f8a239c4731c910dee264837a959b12dc417437b89822a0a00ac0150dae0dea44cc647154e163455644c59526131444c49498b2e133a25dc4c1153111ce1278e7083ff35ac0a68c6e83cf111c2f440ab9fb2079c0918647129212ec05581e7058612c417c846d0d6a18245c8911683cf12ec16186450c8e02ac7b081db00063f640f381fe88d7190c51c40ab929202ac7ec862918d633020ffc62908e502ae25d82c3015607fc30440ab897625240558b250976191405582c31fb2191c001846b1aa62ca431481db08e731ac72e446b8c8e02ac25d894908e63f64322800308d6079c8f981db1c9211cc1618acd15ae0a7c8b684a488d70b0c59440ab8976252423982c31fb211ac0f28125050e048c055446b8976252423584731bfa000c4a484bb08e60b0c56b824b1e61408e8a7800701a52c9616181e509622c9414f83d10c02160a7b0c2931c87404c13f4dfd8586191c322800301a61774105824b1bfa30ec1498395067a058460a4d538142390a17cc2c305f212c2594cd5305250be680981e505f12c966a9822a959b0b0c143828303b6344a543c3cf06d126fe2c688e492871da4326478f959a2a1c5db9053137d1dc6001877089771e3c25d8d951fb121f608f877183da2a7a3aac5090ee112ee3c78b250976359c4a181230eaa163459484d310f92ca64898886964b12ec4368d66939311b420f8b2520b20f6a3c7cfd91ace12dc4178d670976250c32389c90b1a1e3c2e88bb89393263426988b2931b218c1a747558dee1d524a1c64709a643e2492d107117921ee23689430d6921b63d4858d13911e3e4928851165112ee25d8fd90246359c25d90a7001a191c3c786bd10f6408448982cd10da3d844c6502189822962437c86f111d3dce7b981dd1515403e32287689ee70bd408f8a7c9bfb000c2c1860904163cc225dc6450976191c6b384b70ed22034838884f201d20360d5885c897741b432384bb14be18bc3269071096e213c4064a5f8356223a25dca5f0c5e12ec3264a5f9ee6297a451c2391bf921be45a886f20a6228a80ec349202b0b548238703066d403e816880ea00b18bc3268d3510a2280a7e6cd3513e13f0e69a89829a2f3cc43044cc188da1ad44278fcc815f02bc7e14c9f8962079416190132439323e326862d0c5e2a5256fc8511acd2b5e56b827e9293323c317894915be1932647c9490c8e345a428c85120e12b7e3228c4680a301446608c8f077a327a532cadf18ee0ee47b1492594ca41b44924ffb818a082c4fc4ae5a0a62b927fac9d70b013fc606382c885f30be41154fed947204a27f4cd97105f000c2b0882f09493f962e491149fc73be43264d958ac2046c6ca482f891e12444174ebf8d82140c75f4fcda0b20f5a78dc0c501a211ea6cac975000620be2ac861f0c322cea323c64700061f047ec811b0c8e20bc8178fcc905f36543238003105e1f0401890a71b2e158486482230ab2158486486191e353f6632287691acd3f3e00188d090c7067c4314fcd820e43ec0934d438b4e1f6256bd1f3050523466a1855888e311c423480d2914f419451c487b95ae1314453408d90c22344046887a9f8701141f049438892250a443c887204628f27d6c9070455191e3238ee89f4b0b0c35246478b1a191c6b384d30982239a7d1c2c304a642725dacbd310022ed27aacc3d08963d02416c82d2331097e12f85be9e8312348d94f3f8df20f8279dc48d0c493ce67248afe9e6b011c1f04f3188d611cc0694f2f849e09fa794c34101a53c8e2048ef5814a2c0a495c1251de924a6494850f12553c566b8814918ed264621284f90132337248dc6030455191e3238d3510bf06ac45746479b2a000c4ca8d670c8e34d426986450ed2246c836885e9237191448d91c913213c4e221882a9e1304845294ef989a613044754ef5823a00d2777d0f3062920f6320829b053a20f248dc48d1236398e0908df2841f083c7314eeb9bd20032774c4cf1acd3b9e69a8b169dcb041c18a4ee183d6417476ec10902513b561fb87569d97140c8384ec382ca0b546d84a759d4629d431a90df16b53aae20085ba9d47345c623901e9d3f029c0c24e9da0e2140c86d815318793a368428e9d0b2e3a3274ec8c320462d4a6f5c5df0bc2034a6a2cd7f190e052471341cd839a098268bc891204629ba68ac113061d30d615d82c101a504167b48d1f1f0a3dec6bb81051eb9305e60b8c351bd605346a24c35982e30d2208ce9d1a2e10442078d149a2f3d5420a8d169d3b34647b684131ead3a561458e9a9c17472c5b34c199832382a746cd3516b12b0e5298314943b2b0c35e8a1c9ce3081c8944b5d96ba2872737c22d045203d403949a3853a268a5aec1d51359171e2e38b5c991b02a4211471f8e3e3232675c71f19d5337638f8cdc96771c7c59d4c158e3e30520f9c71f03e5294638f8a50945b1c7c51649078e3e241a41cc71f107120d638f88348f4b1c7c3d249d78e3e275a2cec71f0b391ae638f86b89cd71c7c857470d8e3e) (ReplayFast.packedGroup 6 0x42c0f581dd1c9224ac2a188cd0cc61624834822101ee281430485d5188e3a0a7bad1cd11f13a0e2a18add14ea0d7c7a78f4507623d222c4c8cd0cc6042c0ee892b0062162416a84e11c4b213c2ba4589919a198c08581dd03d624ac0188e49035a388c0a1858895bb2b742dd48cd821607740f5892b1c92233416a80310a86389420082430a2e114c2dd4e25806215d2466c54303da07741a288cd20d2085c0628e251d0618f42c2904305453a0e2a18aa69cff445c7d84e2596d613847a54e2380623f5a466c0310286150c0d682f12212189431385890cde203c32f466f8c7a144c62c90f9180116261a28b6b09c2125c28a457582d636c2085c2f5208e188c30e8621068a042c37180470aea0a8c3318a7509c6293c8218f91190e0eb47ce4575821630fc3718047208e0d140d6814709b6033424b8f911c4e35fc430851512fa11d446685c31f5d1456289880f1f6d042e61f82f5208e0b5c4959109024a188430e862302160a8c1fe83f7206216244838515018a176480585bd204a089a28ac2111cdd042e17a810b208e0b5c4959109024a0d143118e23018a031c12d81430a2a3dd40588575101e21e46958eff04d63a1a2bad047024a11d41a281ad1256442428a85750bd60e84898866f1813302489a457588ea411c1a281ad1cde15d482191310436389473b81f11d063a241d88e7e9c4b11d41a281ad227a3d3c70288610b32153c0f88f929c0b38142fb8e24a27b0d1489ac88b1e9944c662c8a6503e1388e17a904705ae24ac88483451c464486289880f1e99388e80582f5208e0b5c4959109035a051c2898c591116431c5fccbf918012d1e1d08b471c45431e6f590c71875446e904849ca21310047a04bf397e627a27bac621195e29f25e7cbcf01b600d25decf750aae39843ef8373177943e65fc888aa07f37ac2c150038b9619727ebc40102d12fce5d090f712e11ea63d48bf299cf196432f4cc58ed232ee26e8bc78a262f1a633c209142119b6633866d048532de2a18e4f208a17aa657c3f70b81328622585be9933060c2134a0b941613ea5e3c8ef1efd15f6117857d07b92ebe1b98bc6950b2a148c08bae992b43545c48428992743844734c0b980243e25f9cbf31e0a2f02600cc7d1c3a05246bb4bf98eaa162c1244bb7911631645cad0e111d52bc65e38bf91ede2412562c39506c6478a55ac3ef06d12a9e12d873494f711241fe847b07ad033e22480ce94e727a46058af120a62ad243cc86b230221e2134c1e1151505d65b4826902e926ce5628a7b172a414c4d949df93be29cc5534ae5976e0db45ca4a7395ca3002536ca7308c229b2426cfaf077e3e421e4c4e7195d0f061e48c95079a0f041e38c928f3321343cc903f19410f2664a83c907860eec65b43c999320f247ea4831998a20c46734cb388ea410c2218427013a11f25a0c4751681325664a8cb3077a0efc65d4cb399660f1480148bb8c0e08c22c4c5d50b11170e4648461117515ee247892a8aeb14f41b485750afa15ec16a91890b853a467488fd69d27043c1874e23a0863a4a1f5c3eb0805311e3218e22918f2dac60d40c38186231a5b5d109188d2da65b58b68a22f117423188d6a2132f9c79e50f9901e3e12875c61b06d1425e84b8870882f04fc7358416a1c7438c2b4856b1ed5438e75885671d79430646488c50b96430286cd04314c9431e6f5820b082e0ff40694e939d26170a263c4631742131c5e350c19772224239ac7350b793f5e72790330e6a150c8224e4f8b7a16fc042838e9b33393c65d81491b3132567eb8fd1079632522bdc57b1d252b86018801f02512a966e482d519d51cb62218c5683e3142439640c381862322028c05103e1276e2c98599154a276c8298ae099431e6465050a9a15243041e583bd18e1430663e83bf1eb9402e09280729e7b134425f88ec8c5b18b48058f3d0bea400a851cdc905aa230c85150af8c420da2461c53f0a8224aa438d0af1eb1030e46288710186230a85acb5b169e3cdc465503791da066c4ac4bdb8472271a555c2f5009e40da09cc8fb155604e45ed44b986a212e48628bdaa15f31e41d68f649ddf41448d44a6594ca3bba854cf7b18ee0f147ab50a3894618925bbc46323a12dd65ba850f16ed427e16d8bcf14a5063e041807f031e0a0a5f4d17f17d21f8a84dc7e106793cbe01982c3182a3cba847c233202d41ce3618752a08341043ec5065951a43145444a859512308c542505f980243145fd4acf914e04a24e0c9c120a62b3a7b0c29904212a7e08f8a9e95d33924127912893732f6c47d89b915d124f60d1893c90c321840cf91729eab2774909438381ae0e0a77ac64721f120f614c883c9d4719147514db9a09636e26b6d04b1ad92c2e0188b0a99a701e46694835894620d2403c03b100d13a616984e88717040c1c54e6580fe39921c1c0410705095601582548f531ea47674aa1a01a28b249bcd591541218649b81a310c13bbe7ae8f69074e3dea770c09f22b539c600f8ef49bfb0da430d8584919b0dc41b78a77119a04e45ba4c8b9f42322c1d68f949ad70a1c6b582849b1b374c7038d6b8576098a6aecf41080a04c47aa4b25964a193a5becb7d045127164e28a8c9a0b03246824c8f841a3bba637c44707b531867709046964b3f6c1bd4ad387de157a566d1ad023a26da4a4c0ab2109)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c33185a911863b2c51348c3901e41c23f1c63d0fc5008608581eb02d21944010486d9f0243e47bf45ed8aa643e42f6402180420a6408581690cc607ac094810d1dba07b41a28a0b0a2629f22f6c65f0c6618d43188a9480430a64010810b03d607940b4863d2076198c3f182f11dba41740f2834503da12dc0f581d3035a04a457081471dba3fb4086852d141606cc86a8221042e0f541e98c950bda3d242c184090b8a1554754865d0cc242fc5ba47e38a7a3fb214cc10b03d605a432882988dc721b432542d9a1c221da14cc34502d20a6416c416d8b162412085c16900420bd482386e30596012c037816d028e0a14119810b0652105e87088a4853305a426e416d809618847f99047068a18740d6814702da206c3b48e851f22389c7dc854f10c105b60378231045a0a6482386211fe60d1431181ad09ba198c164816d0dfe2db45058417101e21347c98e870a9e3ef216cc7691e950aa630f83ed1c9105a63f181eb03ba05a45b787e302d207740f58e5d00060d147a7416980422ad43f181eb03ca077426b81691b920b54724811d05b20f5411086091186407450b82a9066d230e1c785d523c50b660b487e303d607746e48e4912560b540a3802109ae12dc55a81e5158a0f6c22b8607045e181485188c30416189c1b4901d0802182c16c880f0a4521360d68861011a33a216cc1ad1e3a31620b4c7e3068a008426b84b7156a07b40ee82f109460b6403883d507a6088410b86090b8a213408e892b154605a488483e312922aca551c3450a262bbc4a488ef1e990b66010814709461f8c178811d09ae2ad40ee82d9125600840f581e5158a0f6c303822f204a2a8c3008e4e95470d140d681b315452ad63f181eb03ba2ad45b787e303d607741a28c57109a392262bcab509492dbe6e48e5c95df24ac2a1903f23c5288e0cf88b88fc70bd43f18a22909b000c7a742d9868a3cac16c47e385ea0b5c31090470042135c7f987e30cca0b0c2588fdf0452483c495829f07ee1ad23f1c021109a0f5445d823101fa1f8a426d0470042135c25b834505ea0b5c3108623024a047442690d507a62ad42148b6f204a086c30485c5054e08445f585db12923d3c001892b06d20f8c2038ab3981242645778e9d1565302643091f717b12dbe17a82d7208e14041148b6f0c06393c1a289491e9e438c6048c478a162f7a604d071155d2ad601084d70cc9213601082f505ae213406080c512560f6c1168395042121360109047068a0bd416b812501521f8c21483db045a08c481282bf04220e545f5892b1aba0b623f1c22d04620a641644721874e3e5238ac3b107563e3a328c2d50c933b746d8462d896e19222d4c89f218a226a2c4cfa71dfa16a47dd4515978a3b6456a40f587223d42010c1ad01ea0304682906900420b6678381ad03661c548c0872081eb03d43b6861d05aa0b6431684db05b303d43b682d71256079416a88cd068a0b640a1884d0a2a29941af8f410a2616244078fb11f260efc64445898eda0b5416c8143021514563b681e50c46233485286210b1208c2085c1ad082d03d6085851501ea0b5463040f58a2a042c3f180f48c5b195c44840f5868a19448348047047a03d43718129026207b4086862d0cc6293c7a5462d92923854316903b181118b6527862d14e5194632886631123293c7a14651868a25240d68147092e194481d85e3019a389c7dd893b0b92219a3f1c51509b517b61a281ad10c2277c7028e2a8a2b042c4a481ad0a2a17b416a904720ba40740a38153018a402c4488663092e21a43f188b891230b5480e9047018a402c15f81dd1122181411745ed824a14542f68ab5188e077472e4c47847a22ea55ac125023a14542f68663068a042c0d68ab503ba0bc47248a751546050c24b8f4920d208843048f4f220e0f1c1d885711f392ad62f68a2305e92a8e4a48651915222841688949110222a476c89028bdb17b428ac10b0a2a0b54823901d03ba047449580d10aea213c55191030ca21992551c5171959224655a90a28a2b14540ee81eb1c9212944489069026214540ee81eb1256042c10b8e4903da385406382f115462ad4604c6ff14160d1453e4aa380620d148818ff51e82145c53ecf4f21f23d32448c515112207740f58e5c912314540f681dd14fa042c5518ab50ca2224255ac63d09c12a8e28a82f103ba29f4426892b068a06b40d980b5220629947a0836b101e32247c983ad1f3d22460d688910b2a300253ecaa3125522464a4888110d224142b788b88a2b0bd4085851520d238540b6834501ea03dc31186ff1416302228ac2f505ae24ac0a3884d0a2a2214118484d868a06b40d988bf0fe6224228ac2f50462188c0a386210b12299428a83a10e5b03447f8458988ea1cb455a8c568a2b0d140d68a6506be0e647a084270a2e105c4078e7e882f0d140d9410b835a042c3b681e505aa233485285890dc6007c0258285050e093416084db028e125c20b8a752076430220bc1ad092e0d1420b839f14ca033428a897d08e9105e81d8417149e213464348cda0d2446407a82868b13042c3b682d7024a24ac0f28e6f0b12486c118458985ae0aec16090c70421042e2c4810b03d6077462388cd14fa00d40848db11d0703347a14c478b12136a12fc39d22222114068825e97af2fac7f085d517ad233601881288b13) (ReplayFast.packedGroup 6 0x1c744ef903913651c762a983450aaa3d4438e87218ad2159c760471d8e3a0dcc2418b868e3b2a244e083508b8f0f6c78d859f8a2a06fa2bec033003e00b42408cdd093a2a143c791511389153629f90eb0afd0906067824703fe008409182ab05ea07b4120836709b6195c21ec61b0c320da2120c53f232a09021b3c94907220d141558f970eda10ac8628a728557188c857426b868a11d45b4857d1f6a3e5c781854d130e466c2078abf1341033e0108247006607fc1a2836706ca10f46ed91950b3e171c03880cf04d607941558d6b0302282a38acf970a9e3a2a14acfc11f423a2414a8ec885571fb453e40cf819e0f5c1fd847a84d707fc1b3843d232a167c2e38ddb048e00cc1308031028601c4010802d068a0f542e783fb04d6085c11082ab01a509ae1a2843d1bb600cc12382610042048c1f181ff06ce46542cf84b70b8e0f54022871d0e2a3e5c7c58d231f1e3e5477b8e7d0be2159c13589e28e3b277c3c78bb52142120c5ea4715868a3d3c2a78e6c8b8f0f6c2208ed71e3606fa2cfc1ff06ce10f48ca8ddb0042048c123859e8b67233444e459f88ea0f8c1a285c70afb0d145b4854d130e42647cb8373167910f6010824703fe2ad443782d782460d9c2c18ced0afe0bd426e8217042615f2123c1ff0a8616ec2a181ff05ae46542d9824700e229ec01081ff0a860b5c8ca85b3048e100428983a51b42007c018834502e2050c1ea85cf03ca393c809822904f210f487c8fb11f7e3a1c76385f110f2167a2e7c513068a05c4022843d21f23e7c7d88f931f7e34ac2b385f1082a2e6a21ec5131f823e847d98f951a5a3ef46c18059087a01dc06e86850eaa222c0c8867d0b9e1a22123c03307b622740f282468b67008409180cd03fe150c16b91950042048c23a8da1068a16cc2e3c5c70e2a3e2c1de8f9a8b8f3e843908fb28b67171c2a642d787fa008455a871d15460f5a165c0f708f5091e2a180331e362a9a120c4d905ad07fe0108741004209042ab803306c6091c0ff82cb0cc625241b085b30ca10b2e56e81e5058608a20ffc241004211440ff82cb0bc617a41ca829d1ff50b2e1b1855708a20b2c22883a10ae3048c178c4db207507fe010824102460d842ab834505e225242f183950b6607fa178cda104820d8c178836d872a0db2178c0210482048c019824706c2007c2718a4f1cde306c17885708aaf02141af8f72848309042ab88911187180420f42d995ce2aa416c89e09123008412085570cca22442f1863d0bc6403420f8f73088e14fc2af4891a01a19dc3ebcf730a86179e3eb8cae8aaf09042ab86630042090409185570bce11b462d45e7868a138c5278a751f223e741d383ab0c023eca2abc021010a3dcc1fb83f50bc6199431e88c28483090433185568b671c6427c4557848216cc010855711220bd40ee81eb0232285c2f3861b0eda0a9e15385850bc625cc0688aa6854f409415382170b82079c1ed4a1787be2ea44eb45e785ea07ac0ee83690c4a3dcc822863d019241ac2f348918c4618841b4874197523dca2abc2410b6600845d48f73006600c400f85572076195c1ef90ea8b6b031406385ea8aaf048c26d43df8bc60e3c2da80c9196d0b5e23a8a168547155c4dc424185461db40f282d70cca0b0c2588d1304810a8e1ef804500421c7455985b31122048c1eb87410546077410b8769205e048c5628f7300063e02562c345158a2bbc4a48f9d1f223ee4762856b08552bbe2a18adc958b14fc6fe42a382460bd411486230c3a188481282a306d21da44a48f73171e1dea1efc0210e3a2acc448860107bd2ace38e8ab315892b4e14e82c895672acc1eb4ac580422ad638e889182462242559c4471545268e4d185eb1fe206fa38ec021024613722d9c5b303ca00840428f7300661c74226828504fe026c15d80d28b6700840428f730b66440c556c6270b8a197250bc3d701d629d22d9c44d0b66285c1eb8601154711ec03883dc942f00842d981231d0516ce01081230b661d0426d83d505e208c22d9c021010a3dcc0918031089a16cc2e284db09ba198c1ed8071008a285c2f18401152306c45d84a17804202147b9861d02460f8c2af8401222a2ee4541915d15211aae85e871f066d03ae0758af50d563f541d78fc8930f2d8c8628b6481d703ac68745c78a8612742508f0509020da420085c68ef317542ee901c81d703ac7e883b11f8d1aae1dd83a91fcd15365a490c51699145607e82c8890f10041b4436d86be0e4c4b942e786be394a165c39512e507fe26c8a4f0a2623bc7db41d78a2a0db45dd403f929201dc1a282e705ea39f4165854d007e09ac0db81ff0ef2261c0eb86350d56185c243866686a30d445e149b9980a43145ff486f92920e44844886e92d325a45758bf1183e2ab2461c53f20b22b4a44ec2311ec208b243cc5130a9e43e47c9486f92920e445dc8aae8fc748045e2465191de339a2d4d0250b050db61b68371172d14561b7837117010b668298c0285332b6c5f789d083ff14544e3416982960d3a07ac9490bc603d2085c1ff1e9500860b4810b03d61944085802103ca0a640f581dd02d204a43f182610cc621bc2d4841705b2414c4dc90c5120121be20b903b096e043443c8a270a0641c44378be910b921e61a28513101e21e44618eff047222723f1c10b03d605a409480210532)) (q (ReplayFast.packedGroup 6 0x372401082f3023e0464545838f0cdd1c1e16a81e504a61a9415d817689b3123409282d51b920084190811d09b119be48a82590bdb080c0bb44cf899e19322efc2d5023a15d22e7cb2f011302244b542b7856e36c22e3c861069e2caa2d9c70302ed16ae037822a8b1332b42ba457d8afa053c0a58c1c8afb30e40a68d488ae3082c8d84551926622a40448aba8a9b14f42de90250b010ba607e82e8899f3be486684ce8a97128429fc9511626022447044d9871e478a263c0d1042112e606880cf22dd10f614382190d9510c65dd8f0517d910860988c3c87bf20c4726826d18310da6482832511710d9e47c837111c10d8e511886886a30084190866485eb0bd4645425f908a097c0198aee85eb0bd464083b91f150bd61e283ab19050bc67c68f0083ff15140ff42e996f20b22173c1251cb90b668818034848b091411842d795ce08e44f042c786d6107a14ad1d5084d096e86a8247847a10a2122c885059203f421441ff871e0f7c0418e4e8217240c46c88f91dbe238201fc0b5208a07d2016cf811c3a052c6bb4021804200b46e482d50246411c7b9876d03d604640068543007e042c72785bb000e440c0ff86630c8507fe1af919509ba1da41a48f4a821700840168dc91ee60b543b6800d007e1c2c82381ed03ba048c08581ff0c0a096c502824513f229ec123425b8482144c3858543028e0ce4890817d092e21b4066807114f616ea120c1650926100427f41ff821640ec332410b805a008416a876d001a37247b9803f0a86048c26e810b03fe033c28b8d6d0482091e2a185ba84830d8c8a2910283ff00b482382d5004237247b9876d001a150c01f812309ba042c26d814703da364419c817d224207fc1e9866f016907fe6c8851305aa048c26d876d001a37247b9870b03fe01c41ea902307fa11520ffc76d0b8d042e1b39194819f03441a4403f819e198c010802d208e07b40e9803f217a364485e85131e9a222c3aa9151049100fe01f80cf0b8a00840168dc91ee60b543b6800d0a86051c82381eb03ba048c2ef863d072a40ec55286252206161425b8481042e0f6c22b81ff084e060c08541ff88ae11ec07d810b893a144c085919118b1042e46f88750e9a22b2067c03f005a008416a876d001a372433287790bb2033c35c40f597722a3a067c071058e06fa01fc021005a0b543b68123007e198c17885b520d2268a01fc02d00420b543b6800d1b9219942eb803f140a39a201fc0210246293c2718f4a805b00843a081ff004200b407a80cf007e079416184b1053e08a201fc02d205e198c01081ff005a03d4067894902460b641a2803304c2042c45e83a506aa007c01f846d1392182420f822104360d7c14a87151272096c525403f868a0b6405682411496091c12d852f05ae0dcc2a88ef70aaa348c0e9803e85af2a044dd9053173d09067cb908918d1042e4a4812300620e5467682d70b060bd410b87690286137408540cf917a007c01880330e16150c2dd8e4f0802033c3b681e5058609346768211045103d601681ff004203d4120876d09622f8464f4241804200b40ff80f50481042e085858912050906019826112920d14091902f0cc629d416c8a4f09b23e441208efc81eb150c07a85bb0eda0b9c64f425b93ca301c8298aae848f2f142e88bc084830dc412340f5803e00c4019870b15de393c200825b018a033e0568a90805b07fc016870b004200cc07a8975019e0d44174824113bd0ba60168021068a033c4ba82e90a260d8c7de8f930a9e152c2f64363911643143aa435192ea0d147e082e921f2144c7df42e987ea124c135c4ff09f20dac2104247978a2f6c56a42418b92417a09cd1931e3103d60f28d8c819f07fc010853f019e0e542a6919505ad033e0ff802d209e00843858949068a033c53a80f50aae19dc0918a4f09b229cc16c85991f7103d62c18e5305ea084c79e84e11e4e3eec7dc85f30b55033e29f91950aae32cc20f402d806607fc1a28021019e155c1b1824704d616ec01681e506d203d2016c033019e0d8c7f9824704d600840ff8557072616ec1b0802d068a098409c89df13661184120843109720f440228f8f101634a2120cd6505d217fa09cc345019e0d8c7f98033048e09ac01081ff0aae0e4c2dd812304c20d84018843d10de0da40e984311036189c0a1813904820d441b984c70b161d2c5cc44c790022e2a1a8c351138a274c83244b987c23c6c38381be827316246bf89450b1604e2218c3d3079e145c27c90f91f523ec47df8c891f2617c4218436986d20bd221ec9490246155c1a28f951f563f041c8843d1036187417a81d3177910f61e983cf113a3ecc0e9840f1cc10da630e889d07a6206a135c247019e0d8c7f980210246155c1b0803303fe0da413581e50b6509ae23a834504c210f45b4826b1f6a13fc536815321b62af221ec43d0972277c2c989db17f512e623a85990b1e2e6c419845d1f1d10f67ca8fc11aca2b948cd8f1886d3033c1b180210aae07fc2dd4247819e0d8c01081230aae07fc1a2839508ea16ec4a4836714ea293c26c824686cf0e542b84247898e3eba120ce4509722512067c0210246033c12381ff05560bd40f6854d06ce090421e881a8483008406782ab05ea09043b681ff0a9a171c10b8031048e048c0f6814303a612dc2be83690a5a0f542e784f90a06) (ReplayFast.packedGroup 6 0x191c32542bf866619b215bcd0507da051474c425ba35a0222120cdc904823dca0f2c1dd19ba3f5c4db41aba01e065a0d2cc672029065e04486470c9d04ce5d487d6815f436c057901681eb0c6c044408d9b92049476a892a81130224408808c811300841908089011a07b461f89490efa0d1413080f503da2a7c08f877100fe0bc43bd40f580420c84046877d011207b461f826112920d1407a906f035a267c5998abb04aa228a07ac949017f04cc45c408d817e0084190808d12920d4407a8197096208cc83790171141065e05f906f00420c84046894901ea240c4409053114103d605f8021064202240468949035502fe0108321011202344a48351166629ac55d80bf133e423c25840bf94d6414c55d408d80420c8404480bf06a20234258823301ea065c0d590171142130c54d4197834a05c40cb41a5a0de04ce836886881eb29ac80b8aba817f359c26984c1115e134c836885106f6048c42e408d811a008419080bf00420c8407a8089011a05c4099819791e206ac1688635069e197432f834d034606940cb897f051e1cbc395868f06020e2c86d41aba0de22a2099ca6b0c6a437c58f40f5811a00841908d67017f048c3b440af8466054c41f408d8b4a00841908089068a0d442f780f5011a171c2a888f105a20ca41198beb03ca14bc31c82ff015e0d3c1a680e5017e19742b48552815f06b412a865d0ad238aa046c13304b618a41a28d67096e02bc046864b0b1a26340d588b2811b06b44308ce309a6023212dcfe10baa2fac812858320621b2c313864d096e213c3b4413394ea2f5c09982bf0b8e269c0f241338c5229d440a82f30c9903d607a835110f603d40448351068a00841908a7504be04ca12bc1a304a907962e788fe8267096c17a40f586a202247f085d50d8a2f5c1f9846d117a3bb4069408981122044044835103ca0b0c14382d501ea06046d840f581120d4409982f901121c746e480f5125604cc16a835100420c8412b83670d69095e04483510266327a07ac08903ca0d44161828700961c74383813300420c8457081290a8e11aa044cdc9011221f4044800d0112048c01083210ed2022415b802106423b0c6b3842307be095c2e280f51e0a12841b98b9284af0d441fe8543117a095c2dd43fd8cde022212bc0891b92046408f866f1c9e0ff412b80d28847359c010832101120adc09984230b8a03d423985fb094111ce8448bfe856f0adc16a83510bb205dc2db88c288470224099802105aa3724190811f023219bc1c783670b750ade385866e811304cc04484231b420ada211c2d50ffa12e42268453005e162440f42b789b20ada179ce0b09aa3dd215bc021064202242e2813308e603d415b82bf0b8e0dcc2a590891d9d0ade01082f306a20adc04482d50bb205dc2db8133202611b4301842288e704cc23944238456435421242b780420c84527808905aa0d442ec81770b6e04cc80985c505e60adc3a080f50b8e17ec2a542b7856e08ac09f888508450ade86a823d08450226817813300420c8415b89490e2a022476d893b069d0ade01082f3056d11ce31486e30c990ade15b82d509b211cc037864889b304cc26c85de88e700841a882b7064204cc16a881f0c0a08ac4428473096e1ee46b3853f0b8e0afc1b9854a88e70adc0998ae121910afe4a3906d160d0ade01082f300420c8415b835108e604cc16a8dc90ae2207c2bc822b057e05dc0e7802f0aea190c79d4579a02617b22b8c60509723eb215bc02106a20adc239c23d22950ade010832102660b546e482b7023a0494727838f04b216ec49583678c86440a15bc021064204cc5708a4f09c60e7c3cc8d67216909763f090fe84ab22e40cd893e82670084190813312920954761865084ab0d4416a8dc9056e09540f282c3050e012c12e85c50c9211cc08e89d70c4a189c32e425d917a1824236914c84ab0adc1a8813305aa0084190857104aa17742ed81770e0609741b380330af210142bd8cad0dfe1aaa2bdc9490ca115e66608c951235095601082f302660adc1a882d50ae2160c1cb8395117a37241b3811d125604944eb82548ae723bc32f43df95521fcc5ec436785aa372440f90ff1dba241c2d542b786a20b546e482b706ce079416182872232012c11585790e1e15cc2398fec86cf0b54099857106a20adc2ee817704ba00cc8318aad0c250ade1a88dc9056e079416184b1050e182412584710fcd0ade15b80210642138416a811d1c490ade16a81330ae2160c16a881f15c212e41cd413386a23724010832117d63f842ea8259056e0d9c099892b072a10042c18219043a18241ee8457096e23bc291413380420d442ea8beb04ae0adc1ef8367064237243b4813320f6345a099c8b9127e04cc58f43df80420d442ea82b70642048c33784dd072a160c10e83dc86cf0d442ea82b70c5200845f582591b920d9c49583950b06087463583dc86cf18a4010832112850ade3a6802106420d442ea8fe115fa08645f58259042a15ec2718a4f0c121ef48d78457043a368416a82b706ce3b0c337860b06be23bc4b38fb686cf138c52781ad0ef21e3c3e583df06ce232a3c7cd4b11011de645c83df133d1d36010832106a22fac12c857b0e83293c6b3457b9b9215ec2f2471d849e1c72044c08911fd1c760f282d502ee0aec13f471596663b6c597466f85aa))) (q (q (ReplayFast.packedGroup 6 0x3e2487c8f86823b0224059803f0642079415140b3807e18fc16987b50642006c08e812516720814059409d807e376c0ee81eb19ba151c2ce408d89ae475a01fc03f01120c6c3da82d51b92006c332808d1ee6003438583f70bae18042128181013a0bfa046c089063600fc3da801b235a07ac0ee82d51b92023412e905d19ba042444483f507bd0236044831b003600fc3da91ad03ba02343b4819703d604a426e8edd021a21cc5e341ed8dfe0dac64641a584a6426a01fc1ed003600fc0cb80890f6a0c6c8d6811f023207741798ba90ed23dcc0d2824199ba0fd413541ed824600fe01f80890f6a065c0f687691ffe12742418615053107b601f80890636006c0cb876912fa32ea085c381119500fe00d825b03ba07ac08e8bcf01121ed401f801b10f6022418d819716d613845e3403f832e00fc1c88a190cb900fe00d80890f6a065c085902f12fa2bc401f87a91dc6172c471908b22ca1542085c01b01120c6c3da811d024a0bcc0ee91ac81671d5c80682d8807f10c42c587a8804313445bb401b81ea006c01f8dc905aa411c0918f730eda046405980210c7e02d605a91030c7e198c59c800d042e150c32b84db12e631bc2dd40b381ea00fc16a876d0036003407a801b007e048c0cb8241198900fe00d80f500420b4c08c803f0c7e2ce4104834721e60c4a01fc01b01ea008409180b3007e065c8d681d30216077408f87971752069466e85530aaa1f8c75f86fa834b446c7ff40c3818201ca01fc01b01ea065c06180210f6a0b4c05991ad023e04640e981dd056e0e3c7b9803f0cc62bbc3b484dd0892100428988ef22363fac5e08bbb175a1f7c2b39114807f074c0d2852f0c7e440c01f82a70b75069623a80cd09b62d1c07591d71681030e091801b803603d482382d50eda09cc82e81eb1dba03d400d90471b920aa416a876d04e641740b389b7004243cc0d280c30cc60e4c65340c3803603d40d682a9208e372416a876d20ba059c4db8021130207b40ee85e30cca18fc1738315016a440c26b8217042611d402880c316d210446008f21012a2bcc1588b3e84e703d41a886630036411c0f682bf032e0b543b681eb03a62aac76e84dd0ed206b426c84b9067a28640d18497046609cc10b865d085600b42b48df486a303d4010801b208e07ac6e481dd0552337416a83510c7e375c0b38a0a86a3108415fc0f50036411c0f58dc903ba0aa408e8367055203d400d904703d637240ee8cdd1256100427f811d0486051416a81970eda0d4401082bf229e0e2c10b8213035a136437f836b0972127c0d18c010e3e303224fc971174213544f44421832e03d400d904703da15c416a876d0ed2136429f81a309850aa607a801b208e0aa40ee81eb05aa1db412e83510042144c31f8663130207b40e98aab04be06b410b8bb7181643e462c884d22a2324a1a8cdc9023a39241c7923301110aa60cb80f500360b543b681ad09b2144c47784b90346386a139c49f172e259413989e0803703d4154801b03cb0084169863f23ae135c1a8401b803603d401082d303ca10842ab825b03da1282210c1e50036186c2108ae104b6074c30c801b0c3646cc7f984490c4e065c07a80210f6a213c1f581ad09b212dc25c81a31812388432e865f188e159c3ef4421a366169c09884fa87d741dc21041e58036096c0ee81eb18ca33740f291b3144e0ffc28b42a981ea0084154863f1bb6006c16983eb0aae096c250c1eb159d0fae07a80210552006c1518021091a3cac7118acc8553065c1548a4f09be40bc0eb8ae1073e3f1c2508bad17820e045a742a9994e006a12fc02105a62aac18a401b81ea008412f82a91bb618fc1f58acf003613a21f5c25f01ea008415486630c7e0b4c08e81251672081412d821723ae135c01f847500a207c45b4823b0cb50aa60cb88ef1432197a0ebc1d71bf1097e07a802105a60aa412f863f06a32aac18a82f50625097e12f819701ea00843da8da10552096c0e9852f03ba0b4c5708aab06a2085c1f5452f9372127c21591510a5d097e15480f50042097c151c4db23ad097e12d81d3055203d401087b51b42065c151825f032e00843da81dd05a62b8455584df07d6085c3cc8b5b238e2d821f5c315061e186483083eb15b90a8e2ca82a308561f7c4dc42a9832e03d401082d3024a047415b838f055218fc313857285532bb43128205055103fe03880fe8aab2f7c5e09205173914be5d78ba0893f1554308852f093e2f0216bc2d718050be617c80348ae32cac5838b1f240a2c4a2abcd5d22063d02218cbd911f210c425e8bba8aa747fc5dd4551963e3cdc589454b9c52469a26cc4d9117114fe4b8819917e5136644088d90b6221a226acbfd21ed12e625c899e898714ac02e87ac897324fc583825521ed12c62de85bf0a86100a243c219050d11ce8f6804b0f9111ae88b85c281532c0c02587510152107c0638a96884730fc4a443fd8c8208341a543df858e13e21c9c3411b9224947988f2907f60e4c65683db0572424a179c2b705e50e2e749833886f716dc30443678356090c2eb851686a3137486483dd15de155c57043018d7216f217fcf2906710be666e848685eb08241a342f3871e179c01a42f1806a100441c41ab9c9e020c1c78eab0069065e044864701ea065c6828f4e832f096c0f581dd032e06ac724891885a3) (ReplayFast.packedGroup 6 0x7c47c345539ac643941414241814e19dc12081850ede440a100c20112090a0660a828086c30ad4224839f06c213e2242c4bf17e9008e242802285eb132474c82f5225d154623884288a9b2de4748403f8c8200fa2a3cac10ced0a5614a84748a7f0b6c16186931b26094c04d84e9060114be10684de89d3150c0b0838f182a02843e440ff841a006c21086830df208b204fc09f01fd0b760bf828283b70b740ed44df9466284226ac10f1415130e10684c3021e282c268c63f099f187c3118aec8993043c21144c3841a29344a6830f226630ea25dc1210236090401a42f98242046c1c782f8897322fc50088c8894318fc106853d0b02178457682db068e345224fc2731cc5108616f8107084112764d6858f13c9117e16d8c2e8873410c21344318b6a2b4a14cc2990069076e0ed8c28885730545744423891a282a210c20d12990f7e26491048727013c0fb403f807e25320cbc2db032d0e2e72785c1089a39a21c0c60708490d9e128831a804b093c0124351805e0b741028b38862b309425242a985861a4a099c0950266029c15489490c8a006c1618693068a0c542368ea30b360c8c7a7431582660aa404a8949058642741bd8a4682670aa4099846d210a166c75142cb8bb205da099c01b0552252404a86451fb247ac19790850b36163477681331d460b2c19183510a7a2fac2ea83150a9a3a04812861b045a0f4c25243518a260d143aa8f4c865f0fdc20f4133800a2c8409981768643436420f431d82c20cf2135c26b05a70fdc01a42a98a920aa20cec2d30c3e067218dcb8304850c5e1798072862b16a42de42ff8e1a469452342f381ee420216cc70b0b7a096401a42d387f2287a0cec7a10e323a9a0cac2d917ed025600d809482ab33f42b68d36815f3e842b68ec8812b42140aa80af1292169404a819d05e60b4c0ca896303c906562c6859705fe244c3b9877503290bfe489890c85a70674842859702aa1634169894885e742142a481550b2e02bc0018949012a3f3444c82f3024a2612179c597056f075415b42d38b4a1e4c48f8791032906768428155015e16342cb8003129202545068a69165a244c4ce812584a60794092819c82ab02bc4a4809502aa17547f087bd05a611b430482ad069a25240aa80af0f7a297c802891322b2264a169c949012a14f43d090850b1a166c2cb85a515fa07e416982f3234624443c0878303290bce8e78a7085a727fc52e8913131d055605790850a92055456f862920563bd20aac58d0b36000c4a4809514ce282457d846d1dda244c4cc825303ca0b9c092c29305e502be18a812502aa42142cb89490b4a025417f80af0a7a0b4c35e858d0b2e1f0c3e2819485a72ae460f8b2708721d72057c31502aa42142c685971292025457580af05a50c560928155210a166c7518949012a11b417f83150baa14f430487a1055a0d344898317183e34d458a43178586262218ac095210a166c751894905fe055442a858d156e307c18a8b2282ab42140aa8fcc85ff049484281550c5e166c75185971292025417f8931015e257c571895685ff163418a82ff17d608cc80b892920e10bfe8c0895a82ab165c0aa86bd14b5055604a858d0b363a8c406894908da1ad41fc815505fe175490f860885ff473c54e415594ae298c0aa90e714c1049604a90851f9a0bfc4a4859b1d4604944329070824b165c092831587f21ad217fcd35122d0bce1718c14824b27f4057812521b5079612986a50f920a4c0528937019e0792173c25302ed0b6612c893685a7165c2c6896881ab0fe43af8a3b0c3e0352165c3f91ff232b20cec2530fa217840bb4095833a1d1c04a42b7a0361a2c25d40959a6a108c04a82b720da254a15bc423012a3b9a151c2e10545025600d82b7012a191c8cb42bf8a7a2bfa15bc0950c8e24b212fc4e52061025604a801b210a097c37b85971651097e2cb878c812b0adc842801b0c8a0afc16582cd12260254161825f03f23cb2165cd3514410afe69a8a78856f067437b9085033a25246b382b717d608cc40686bd20423e949118fc2856f1634147cd351529067600d90051f9906561a7834d032a0674846907d051e10fc34842a98c52133a153c64721090a8e2a28914853300ac79742938a8632ba139c48f094909ae08d88348397006c0e5425f80360a4a12ec01f1e4503060608990825f012c097425b81063702121d04b0485035671c8d7d01a907b62818c6c83d70f144034159830e05620f2c0ef1cc9077622f83170b8a1aa20cbc205122904ce12c8df2824b0554524411f987e02aa08ed00d071d04664e68e2881eb23cc1f288d8816b211488885be8167112435885be813b28fc31c863b17bd02261eb83dd08820b2a01fc1071671006e00d80f501120b4c3208c8e803700fc190811d1b920b5482387eb011218fc00d81231ee6046405a401b807e0474044863f0642411c0f581dd05aa1fac6e4801b0166097404e8cdd07ea07b427c40b3816600fc0448663023a18fc190904703d60b543f58dc91bb6006c12f82a309d22aac7f68edd035a08241098217021a0cf443990630a2612cc5db811f0eee049208fcbf9101d02ce0598088823b00fc1908ddb0036047404487b50246198c31f831d023e074c0ee8ba902663dcc32b85e3096e090409281390906127424289d9065e45445e541258a26)) (q (ReplayFast.packedGroup 6 0x3a6c35081c104f644e483043938212049c09681710302126467a8379882a211a1b3c36705723ab21b3ceb11d7a438c42485f10b450d8600d812a8627018c0c9831286a3006c096434b8cf62eca088c11102890cc60ad81031ab507e621981f881e71bfc1988eb51d72147c6f780f301f208ba1a1c3c51d750cc607b80fd045d0c4e87988948617029c855430582ca329217fc31f09850be60ce800c85eb0a1c13f80a106cd0bc6178829d05fd0bc670389eb213906d60da886682f71fe40bd42df869a0ab43a38e068593434c0e9834d13ea141a155d0e117bd09f6125828284ab12cc38d424782ce0bc2120c6c51bd501a60348d728477224c230889e84070d6420986a311ba02420e4c44501a505de10181c902ed08e600e919e83f317c4232419b82423922000d0e10001030e0cd907e800300045aa81f90ba22d5c0618e8f16a507e600081f8844f14dc8d590d283f308ec32e40c3800208ec5aa80c321ba2d6a061c66316b200048628b54800307e432290a70fee030c537801b063e0002061d229018507e685382390186175433181f88187089c53a824116b20ff40614241844e2d6c00d8a1504822694123882916a5091e4b6822716b6006c50a8a6f048b0b348429211023d090684385ef044e08e67468b5a844f030c29e8c552329030e06181f992922d6a061cb5700361fdc061866316b207e44e98a6e83f30c7c00740c38c7a006c50a853512da160453781f92345006600c80c284130c1419141fb83f6156429c85371abe0f6a0fdce8f23e907c62c5837883d7061408486f8836b066c49e4119836a000c055853d17d63f842ea8119069615fc0e3835f1cc5046631381b5023219320dac949216212dc29e83ed0baa06d45f54119896e19140558fe10baa048472a8c9d0246134c26081191296220a0dac49f003a00bc0e390d11fe906a600d8322834b052c0a68c4282eb0f040d48798827f220411c88a8822b0e9c425404581d2424474b8265081a0112085c3310229017e85686d9095e10ec1a1805e820b16d40d840ef8afa3512034c4a71a0501961268284807f44348d4403787420e7c06386e6801f03bc000c00105ee003c01f856320762dac75b8bc7099e108459b81710bca04b434181c51eb200dc73a8d1b03ae103403286f918f101960da80d723761aca01fc00f000200fc5b58069178e133c1b087f5094a3d640eb8a1d10e2011c18b403fa3ae003e00084e10c7e198c00784a10a5e00fc31085011876184c1cc8c4a801f0004270863f09b6003c0328047023601cc59c80c505b60412032c00f09c218fc00089b1008e1ec4561400f80021384268810b0c7e0d4433184db05ee069409f8121023600d459c862105b60aac0ba84c909760be41fd830f08ea178c1a3851708b2299415d8c3d16d206c400781811d7a31fc7b58d7903f601946904175845e08b4160827d0a9a0a540ba41a58002138431f87b1027e08b460a905b1dc904fe31f83510726089c26f90f322aa4392085c739074248cc0688105868e137a000c00101df19142708be70ae1000600080ef0cc613845b58bc7041a082410280691aa633743fa83471e9501a65b584e100d21ec41cf8f6481df00043318b6b09c20834077821b042e44647c08b51093a2782077c0010cc62dac2708bc7041a08145b584e106c20e4c73a887116ba2d9a034cb6b09c206b470c8255206e068c08588628003000409f820d0b06475c26d863f01de11d41328209040a04140b884a30242046c854806906c20be43fa85e316d20d1c7a8406988ea144c2bd855503e237a463d8f5b1ef20c2c01e80e300d2316433987db0cfe023c68e41058b06475c26d863f08ea1ec48548247034a13240f58105182907ae0d68c0104620b048a684b910c2303c0a48c450a9e31c20d2c1ad0a2616240f888611f0a3d6c62c854f020e305473b417594ca1552082c48d021228e416f8ca505e903be1068583040a475c08280ef027f086c10b921a820b136c2c1863f0242046c01a871b21960902077c20d0b06475c26d863f04121ec425180ef06d643cc0828c1520b60b7c1898347144e0692082c20d041208c4770813f1cd60a540258279024e16fc16f40ef8f62160c31f84290096049c8b58a53020e28e416f8d93068e3a62000c20d0b060814122847523ae136c000821b042e4464077904d0242046c251818500e6043c06386ff0b6a0e8408284b903d60be43ee8431059205d2218c575179a369c1338e028593163c2cc8bdd090a2e6a0f5c63f0ede3bac0b740efa232085c10d84db08ea1ec44d88047073e45ac03984230dfe041487c8e771a3a3d6c40c8f78800308342c191d709b6126431f8475041208142ca83930242046c2518231006a42a481a843105920d5487980c701de1bfc1d08185000207ac5b482f90ede37a20f5cc7f1cf607ec0f58f5e8b2b083423a8209040a06b41c987b11da208c41cf90a9059243cc37f8001048e31644d784b99bca338470888191c2d091e25c88c4848b091488c82468b13387487c8e1a848b08241028245072608c416480fd2101160e27088c6848b08241028393048915ee289847508d6203c7bc4579888e17aa16fc2df20cd15d683c89968ae72d2c5be45718c8e3e022abc88d1101133e30d84ce84db447c44541059e3e39e468f826d0209155628985e316d2) (q (ReplayFast.packedGroup 6 0x1040668c4f17120f440338eb71d62356c25580b701221a0433e86cd00be063475c87251b4502de02c804500860e94056817100a61034009841d19ea3abc02080cd189e0f447588b891d6e00540338d5b095602dc06c91231bde1b7c0be904901c103365e480d705f5014e0228013088203cc23d8015019a014c75b40cd97123582009ceaf00b20e9400a8eb30026041c0338c4f1d760334094804b009e037467a40cd9d5e00540098067189e00f47598059074a010c0b880cd19ea2f2406b841305f503360098107002a006c0e240139ab63acc7578059074a3aec0668eb70026012c023804f19ea313c06ece570a9e3532066ceaf008a01640218b89079e313c75884350d7e011402c83cf1d6212bc75c804500b20f3c7588eaf1712313c01e8ebb074a037433886d922e219a487140139ab6011402c8015002612a42558eb91d6211141e880cd096e2b843b4903b0745033662784b71d663abc00a804302e20e0c67a81810ed2144c8a386568027356c7598eaf008a01641d28043019a0f4475891630db61b7c33f9049031a368c071817102fa06046f78cf50082036400940e3808601641d2804507a23ac48b186df209206346d180151db903366ad8eb31d5e01641d280150086313c01e80cd01ba19c4856818d1dba368a06ecc4f008601aa066ceaf007a01641d2804302e20e0c67a8183030237bc6d18d9d0dd1014e3318768808b014c0228eb680cf041c023835080a73ad402c83a5002a03cc0338def1d5e014c62787451d623aec1ab80030a3e3ae426e864506cd014e05680431d5e0c0c33d86f50ce21a7c85680631bde039c02c83a5002a05c43358cf50302368c03c818721e613746ad8663031a462c029838d202102b600a836080cf3ad47578059074a00540798067189e1d147588ebb00360d5c217812b02e2060c67a8041082a1a1406e80e30d021ca436a81f080cf06b40218171030619ac67a405381ce010c6278053007a0c0c0d3867108b61a2414482af1d4a38cc116405980b200540668eb680b3136c00ac0151d6e019c022ceb501e614840ac401581e612640338eb509463abc02c8015081a011462787451d763ac4071872921c6010c26b80ad00fe1ad422686e1038206da071c3570db61b7435686f30f3a395c1108ea501d217dc08a407f80fe23dc47c40ad9b2a20447e2407f8b1a05b2022c0450086038c01e83030ce619ec35686f51b520ddc1be8eb106aa0d647598ebb010a11240fc854f1d7a395c34d85771675016602c840d02e501660338eb51d5e011424c804301e641a4627803d060619cc3568da906ee3ac41ac90431d65011607983a7077e3ac43a28c4e802b005425b804309ae359c4764015896e019c75a804302e6135c00a8c7511b1005675781431d620d5c217805909ae0e9402180f3082a103c67a807f0fb6012c8a680ad1bde05c40c0811b1b4601e40c381a1189e00540228ebb03e6040c1108d5b1cae051c2a7864711f106860c38043060619c434f851f21e6356c25684eb2315050e26b83a51d5e128c24c804301e60f4c6278ebb01c600f418180030ce219cc33d869f0d5a1bd40d08415081e33d475987db00964534818835f23ea11246f781710302046c27282bf1b46050c0c383308343010c46c837d03f202ac2c685971d7a234c2ea88d682e7019c75a804309c2198c235406780ce06dc1b58cac80cf019c02180f3088211dc23d81731d6e2e241e784d703f63aec75881bb1006357c0d081b9038313246ad84af0a2e3ae20ddc1731d6e010c03380f3088211dc75d84d707c606ec055890311da135c88a86c10b8a45b415541bb880206de0218513101e3ae20b9c067088212dc4278b43094903860c68da280cf10340708def00ce3adc0218eaf201a1294427861b0c3e188c08684cf0286356c0b981b7189e011c1e888d11d76195c7588585095606e647389bf11d906de1d28eb7081a126401e86e90ce219cc85686ad06ee004438284a90a263ae20b9ceb7008608f47898eb1212e43d2033c4991712313c757834301be05cc01e804300ce19cc3568da906ee3ac41aa838682e700f402183a5079e019c75881578ce61ab46d440e1881a12640218173074a3abc80690f31ab6055c1ea83cf189e3aec758803d1b521b4436b86d900be19ec2168eb901c23af472c8ea482af43cc6ad80431d6e129442784cf207a2dfc75c8da30952063444b801b0d2e06b444186a102e23c2c0ab4173847a05cc6b091a882e7110464c9050808703cc0218159836237ba06ec0dd06ba024202ac6d70695010e0798313189e43cc6ad814b1d6e1d140238b891d623abc75a8357074e006c0738ebb0726368c081805519ea05cc20a868506f20564021851f0d0e1a7475286f508f101568798d5b0626313c02380f302963adc7578b891d6a1d147588357074e006c07383931b46040c03c842f0312015400a8043038201148934043a1e6356c1898c4f008e03cc0a58eb71d5e2e2475a87451d620d5c1d3801b01ce0e4c6d1810300f23aec02a82211cae010c3ce86d10db2199c3708729037206ec31b84ad0c2d005675d80f3081a02b4132804504423a8400a8e571d360dcc1ba81b703b1011675d8ea5045217dc022827b1d2900561108ea11cae3a6c021854f036e00520e0c0791d763a9411485f7008a119414586f11d5a) (ReplayFast.packedGroup 6 0x34bc2e486b710810196147807900ee01ec0328ccb1ac63342032c6630566019437f816302460a3c03a81ab09f210040b68251058209ba0b6c16d050906ae147855300fa01dc27b8d2680cb0a3c331807d00ee01ec032861f09e613dc6838d3d0b76093412085791a7606c428f8ce480cb058c091828f09aa06c40ec80650d06013c0f082430e3206aa032c07500f201f403b806501a60ffc66184f919ca3044281814906561c5a0b6c2690d05048e331828f00ea1234211816305660abc27c840107fe05b4091827c82db0abc2118163018a123427c84010cc60484121816d04a20a1439a863d167509f6069812104fa05b45bc42af8846058c28b8453193a04840d5428f8cc60a3c1698181051e0abc04d80a1014e01d415b8d9304a61884171838b06750ade03e86cf0ff642dc40242af80f201f46b78836851f060405382f9051e2024157800108ba0ada157c18105f20a3c03c807b055e060405382f9051e028403a807d060a36e458586ed10a609ec36084930e4e13fc31e83950896157a15bc2f90136028403c807d00f637646d98dcb05420adc3d28db8851f029c03c807b051e0c046d98d631b950c0603c807b08c20cb43d542fb8be6377a17cc23f17090a3e182807d00f61b3c14742f580f201ec19642d380f201ec168832d0f650b4603c807d1add0b1e0b6875e857b1b3c41b87a3231e209a159c2a500f201ec0b282b2856f01e403d82b38d9e0abe19687c4854b01f403d8809051f363c402416fa36e05ba079c72700ee01ec07982a519e633e42ad856719fd03ce393828f00ee01ec686855b01e50a9603b85690ad634e42db8c50851f01f403b86c719f5095e03e807b1b1d06f60d18dd48373094c51d90bd0b7d0466248848d091e095c0908034812b04642608095161d046604a8b0d023104ce00d8a02823340ac4574095929202540de8133051e046469a8983112e048c26981a313e20d4c193901a823334d43178095026615243228ffd1fc6046480f84d303723f6a147c6451a6a0a3c52c902d03810a3e69a828f20de225a147c9490b4a06f431785cd0e0104ce0998b25051e0f7c6b3428f8b2e163469a828f037a0a9456589bd00360b24515428f851e0a961b9849a851f25240de8d35174e2eac3de89bc84df0bd4027831a837b18a40de82d1012906f600d90850c8e16342cb826f037a0a3c08c82b6851f244c147426fa10a165c2c681bd0f1a046444341bd803619144aa82a712261312051c41f0852028c13740cb8fba15ca064c083010a032406581bc8517251c0cf8b06851303f414a427d8242046c02f815f21de0a1a014c02b0052057a12bc0330a8a094412b427b806a2c848a1426f810a0b4a12bc5bd184217020afc15f0069069612b8362829f36640d2814e848f2cd45888970847b009400641c3894a44a40cd416b82d6070a114c0470629083e86984168417031487842019a6606120a7cc27029e35420ffc05903f71af420b4045808a25720fcc39f074200cc26341f3803628f20f8c7b1073507b61a98a2f0a4d01fe03f88fd11ea165c155409182ca02420eec01b1461076600d81ea83930584149838f126e42f42de41c1915234d445241bb81c21382054c0990f62036c05490fd0ead06de046800e834f0b2402c41a1869a0d3c159814281b7036c6a141978a8a065a0c6c3ed0601062e2a0820e813b18a404e41878f1a29520b9c54306d905b629e81fe82b337248114155a42e0bba0a1c2cd177241c43458f2d087e062c38941299aae0dbc29681dc822b3ca422f40f5857a09f2079c1551a8102ae05582aa81d3169447980c12021038626b8d9701c221a447684b723f222e2070c4d71b2e23b407080e90a1612dc161911513e6148a074cd9709ae1cc451680e791f2038e00d805912962202070cd9709ae038446c8905096e038c81c40e181c2365c26b873101ce28b447c40e789ae038400d80591b2e23b42a480e711e6151c2ab82ee81cf03644818fe51209038e6cb84d70a1623b2070cd9709ae23b42858d9709ae12dc434917f117103766cb84d711da122428284b709d6148c1f18457083e080206dc09920810366855848d00be21ca066d1330631030607a8902815b23645af8868813302641fc82c70181026606e8663003602b417c80db1292036404c841f084e11b4303847121aa013411587dd054a082c06683368133036c06c809900360fc43ec86631292140c070899b0555026606280990aa103860708f1104dd0386236860115fa082c0e440d98036036206ec01b01c20b6c06d848d08fe02b464280dd003a012c87f84f5084d038600d866301ba012c023804f08520c8c45d40dd81b6123423f80d9815a0be406c8756819b188c066850301b9024e871809281b31e243ec40c181b60fe406c8d7b04b2180406086b881bb36148dc40d987f2319441f87cf0b7e091c2ec86b908e238d2066c2ab0df625bc5e28b3316e245fa056c0ad0a2e0b0c056845308d2182205bc28704fe02941278034815b412c056920b209613e424980b7014a0a6205bc425070209f423840ad81aa006c3ec40919c1a0cf2033cdeb0fa1017e02581090302049a02cd0e11105007e019801f03ed014e0f68d3f1e190116228844707ad010e1998b44802b16dc81340138086005402c83a5008a3abc00980ad02e2014c206841d19ea))))) (q (q (q (ReplayFast.packedGroup 6 0x567c2856b1ecd002e45c801b00b200540128043017e0b7c0054043902200960218905002a240c012801b00f62364060807900fa21a4056841908ae01fc03281a5035a0c1c87d80b080ff220400d88f90aae4264509898a80fb01e400a800c80f30054012807b0182240c00d8059082e04fc03c90d3225a23e40e98d87055501ee00a89031102006c02c807b001a105c1678ed880f7006c00a8043120a038c47c80a903fd01e6440801b00b20754107407785be0162021c01b00b2005448182eb0c1e1d2a00ac02511e6005402181c100ee01e403e8a2500f501f615588d90036241439888f900fe269c8a888591196074c2ab88e101ba11cc08c84a480f314f4012801500ee241402181c100f240c43af807b86d2220203cc0090a7a158c00d80590342247445040778086070400d80590e6201dc7d281d30d16228429f80be80ef3a3c07340438036016402190d30592155a00ac077002a105a03bc01b1d1e01dc129855700360bbc02c4077817e009403b807b00f216f203dc8f30c42048419e88e102a6238c72d4079804a01d4479407780ee1cc405f8061120a0a4c590833d02c20e3c01a82d9032e0b2a03bc731003602fc030890523420094479804f03ee00bc2a282d900eb171441240618bde1992021c01b044e0162012c665002a070404c80250086397c26c40439022009600a81c10132006c02c802511020bbc19f800a804b23e400d894b00b1005600a8881003601641678ed91206434c0e98c3f0aad005600d81a68017236447c80150016238200ac90311da06ec42780e8801748144764009802a0a9c00a800b0c5e192c004811f03a6018403a804317721714626868b004900260308009002a002c317864b0b221c9c2cb807500861dac91487d080c301846dd80098012002e00a8d350f3d002602180150c8a18bc3258bb920e2171400485630ad201dc8af90130352004a004c061002a407c02185a50016002405e80b90176174c37e86cd219e444c17e84a902d204f203bc0150c5e192c2948569201201da03ac04300f23a3c03a4079812a005203ac01b00e901de00d878a80eb1edc3c5406593f6036a021c949002b01dc0bc8014804b006c3ac4015802a1cec0218733004a198c6dd87528087010c00a807900fa01946b7874280cb1b0c021807900fa35bc3ea40438086018687087d280871b0c021801500ea01f403b806101aa1cfc03286c90ea50196331802480c3005403c807b065a1cda021c02500fa01ec33180430fca363c3f44043804a0054331804304ae1b0c3a74043a0e6005600a80258fde41bc3974015802a0b44870881c802b0054012800d00c218fc18f804280c30054012800d033a019433180610ec21b3c3ba40618cc601f403b807b04e21e8c40486350cbe01841a74065804a005400682d10faa06743e686630d9e1fa2021c2db00ea01e403e8077139e05941a08dc3199e0cf41ff867504b216e43ff8cea802b010c00a831f00fa01ec7788d631e8d010e00a802500fa01dc03d834500860bd43ad8efb1a4e198c3e282b11e4a0a5c6ff404380f21e9c86d879a802b005428180250036019402180c480cb1e9c89d877e8087198c17a87c50562440438b401580f60054032804300ee342c0bf8e0105ea1e9c0d18716818b197c319876280cb0bd428587ae802b010c0128077204a00546b1806502de13dc0e6863d08921c9c0c08d2f19ee15b46924065804a01942dc8015204a2dec812844901e501960c08043804a010c00a8025008640940328261039e2dec3938449018a425403c8dcc818b42548128079018a15b46d240c5a12a01e46e340658086009403c80770b72019466b8de3022e37743318e091b7e17d432f8633104d01960218025204a0194062829701fa08d2062c5a5018a045e331823e818b002c05e80bb00f201dc6648cdb19b233341c285690a31019602185b9004a01e403b806519aa378433180c51c120bec6de4065808616e4012866300ca0316285882680cb11840328dbb0f9a14243d087d480cb1d843d085090ecd010e03c807b166236dc02180c500ca10742208c630961031603c807b1662009439e80659b66146c6da807900f619546d6404380f201ec6db8b31089a198c11f8db3166201d403c807b0a3e366c0768e691b5d0096012806505a50096032828f0246010c305828f00ca048c021807900ee01ec0128ccb1d3e094c1258e7104b603141a48cd0818b48cc8868a96804b048c147807700f60094199909d1a1634046aa865519be14746844025804a0a3c03281230086204408b80c501a2001c0ac8dd3213a3fbc14e90b304b9045e147806502461c6c03a82550cc6010c2208e6b05e60a24703909d0d26013c19a8c2d152e045c88192330c7a194c0df404380ea01f403b807b084a341c6698dab049e010c6934123851e01f403b807b0246341c66983331a4d048e032828f024606ac3e3840906ca48cc0328663057a0a920d5c07504a632e42748b30824701d42038c350d250196147806502ca0c140c2910d084601d40b28cd300f201ec03b8ccb049e06ac00d807502ca334c56c85a7024506ae0b283f107ea2a2c2118517024705940c28b8309f61a0c31182871c960ce2032c01b00ca0c2c03281ab051e048a0d5c07900f61efc57b917a824701d433182f11022154c03e807700f6) (ReplayFast.packedGroup 6 0x12a03ed0a7004e3a3c76d8b1a80e3217c58f4055811a012e37b8a60808b02348eb80a9096e0bfc78280fc803f006c03e8ba90096135c861861b003e01f404e8071012a051c33189dd0c3e120424f8045040e27545bd839701560f4402a84270cee060c245822b03a60d1417780ef00b1015622b820707c6479420e805503a602ec0c9852705de219205dc18502a613c407e40ab8096430c24789dd083e37ac20540458096135c8618095003e051c4ee8513091e198c8648223043a070c02280a307a246f2051c34501790276876804a812b012c09090c3091e277405d80051be501f602590c30c36187c8cc804f0922135c11c812f0452007c0a38663091e12044ee80fd0aba3d54214842707c6432481d805504320a1c03e880f09d501f60d680fd182e01f443284ea80fb03f437b90110b5e2a4a02ac6cb04560a14174404b803e012c00d8095214e3fa4051809d0c59012e00d807d00aa012c051c0c3094a0c5430f90fc809712dc05180fd0156030c005804b0a0a40441f18cb1083d01f600580c30156028c07e86b507c640440254055814603f405580c30016007c03e84b700aa012c84184b5124d01f6061800b003e051c11481a900f9025600f80ab0146144c04a40c38156028c00f85131542025604a83450185025604a88ee818706a47a64095812a0922055c0ab201a028c08d81210176127c0cd80350292029c00683f7065e0e3c54340bb8242403400f803301762c0c12c81c9017d02ee0538181017e0032055c0a30a26007c05588ef035206940d68e1a815718a4417801f012a3a3c41040a38cca1ee4211801b00bd0156477826d0491012e4ac80c315b5007e153801b003e403402580d901d2023402a841f23d60cbc78480ab05560e8c1ed851311de028c08d811c8147046c05182051da616dc0e88223002902ae1f180fd011a0afc477848109d5015602a83cf07aa11b400d801f201a012c06c808d0016046c090838f04d603f400d820503b60ba405540558036007c02580d9011a4034074800b094a127c240861f03b6015423682e9017603f4477897912e502ee10280fd0036062c1e880ab827e08aa02ac01f01d2023402a83fd0cc9015613982368097007c00d80d9003e144c04682f70b4a002c02a80ab055606940d688ef0036012c11483d3043a38dc728856b1bed012e7188499081a0e94620803d0196017c0258d9f062a415c06680bb1a9e0d5c6d486d10dae42b4372867b028215941c48e4707d2107472040cb9c6200f4206842719d211245d981571c6d02ae00d801f04721ec4806808d05ee0e942b1853d0c82083479c805b0a2623bc027804b034a06b46208df71bda33a406b868c80ab023400d801f201a1ec40058499081a0e9405584b7094606940d68e1100aa012c09382bf0202041c0668e130196018c0a840cd879e46f2065cc37007a351c17b8da90da242b47ee851318b101567088499081a0e942148ce107aa0f3c0208c3700aa384a055c01b0f62129411484cf041a432202ac0551b51007e00d801f011a02ac0d287b11606012c18a84b711de1492055c01f011a036c0d281ad015619041f580cb0212108a065c01b024e012c3dc85e3072238b2055c01b003e40340d6808d034a123406d91b307e208e4264884f0f62032c40880cd027a10a41e78143015641dc5a28347144e0a6c1404143841a0a7c4d58391114e0a0410c8e1e815742e415585e30722331c71d80ab1bf504f600d84c900be012c61e909f105a41dc3ca40cd9022006c80684c9091a11b43dc82c30096182484f882d0e1e0332065c01b003e02340d280cb0f72057402f86ff1879032e046801b0279007e0a187b9003e0604211401f811a40340a1846d0e3628b400d86b501b6144c477905907b605540658ef31f0a3d6c16b854f1cee088400f8ba282ab23bc236822522962e442e2840b132a1a9c1554143811a199209fc1d305de050a06dc08d027e036c05381498f72199206dc01b011a1ec406d8664827f023409f80fd003600343d88b03010e052406dc0db0d6905260d2800b0292055402e824682ab152c4e8414990fe2c7a0a1ca431076283a09fc08d0036026400681a5027b04f44bd8187141e15bc490413d811a213c25b848d027e04f459a87f9048d04fe4cf8be9121d04f6046894b00ba0554595407180e211bc1f04129826a117c129811505723282091c44303e1047e21c844315a104661a682670651045e532800081fb23548c640f38b260002074c46723a5039e2cc812881cb0dc400040e39d1e252206ec19f22fe0f1c29340d587760002055c56b0155031604d80a108be0b6c7948d93197205841c740c1a18a002205fc2e1197902f60348027015b02b46c040bb9946362c0a48e36802b005400940b98132036c3ec83ef0a2102be16291be804f02bc5e98561015e2f4c0f48026815f02bc05c82a7055502e647380b9174e006c42b8a3c817302bc00d854910460c7c0db40af96322a5400d8a3d00ff0d341a780e500fd009e0f989cb004e252c5e94027815e239c4e5866317ba009c58c40af8556006c0578a3c81630a9c04a40af854e091454a40ad8e4202ba054d0e11611024e00d8747146d002600481a080ff00240a1407d835a125a03dc94f143501e63dd90a710222a8443d84e080cb033c28b4043a1c22e32012c3a30125)) (q (ReplayFast.packedGroup 6 0x20440588075022a14c403080b90cca005419c862302160f8c89b407580c202e4129833b002a1992030c0f500c2364c3108075189101860e380f5102202c408a8061002a415489281c1015e0f940aa40af8a6244da030c115038e018409f83e5102202c42988ba5015d03d607a8664815f02bc0ba40f582a603d40e48509039a040472d81568203006c08041cd802a07320e4c015039204540e6d0b30b8a18320e4c3e51add071e07a8664835706ac7b641c3817204a207ac0a701ea0014238871a837b362408a40e581ca02c20dcccbf079230ca0d5cf7909ce37120d4c0ef03fd069e50280cf08f9063e0c78f7a80d70e94035406d874a01b20c0c3a5030100061d3800083430ec4000419d875e00020cbc3ad0001063e1d98000831b0edc000418b877e00020bdc3cb000105de1dc800082df0f0c000416b876a00020b3c3bd000105961d5800082930f14000414388c6000209ec3a9000104de1e68000826b166400040fd89f603f2094c4fd01f9042e27f80fc81d70fe407e40e187fe03f206ec40101f903160b380fc8173059407e40b7892603f2059c49501f902be31991ee814b071c05240938cc6024a03cc66300f1019e362806681570c8400040a5840a05da020c0410405027685381a48137429c0d581971432196a04cc149027a05040d3817a810704bc0cf80e680e30f5c0758000805f0f0400040158106005400bc01b014a038409b8070802b005c5f581a5002a04d401786930f920b1465582130252063435c85430b7e02cc1ff819d1da500be00b8083005e005416d833d026a03142398099009a1bfc04d8cad02ce100414c409b802e005416d87490679005600b8083005e033c50282a901320c140dc8015080502668f98472802b2fac22480650c86069401984012206216c0ce82d504120052017cbeb034a007c000802f03a6204417680b08107005c04190e88123117400040838036005c0418e8f031e2fac0d286310cbe197428185c51846312407e854324163052041c083034a3b6c08a40838106074c08a8811013a005c04c816501220cf48fa82db12cd026604d810b0131026e00b809b0679027e171831c813b02c406e8edf0285026e16d819d19cd026607e8017067a054c0ce818b09d9020e00d80170106427430380b681070264041846d01360b0c30490d70fb2107a04dc08301363a3c0c7846d0586027c304809d2179020e00b808323e202c2041c001013205ac07e402f815e02ac0f240178586094c08a833304662044058801701fa1e1c35b85c507c62e14304401784a600bc00d88110162020c08a823309ca005c0b781010342002c52784e316e602e20b7c78501b900be041800104a60ccc04d8e9f0036026407e8811005e02c40b5c28d028702a4076d06d102503760d3834f0281020e1298115102202c429882a1010608cc46d8d1681370b0c5e888110162026c3498283022a08cc29881b101f6037204dc0ed013606c2076c1af01f603b414186930466045440880b10a62037620d85ac8173055c42b8148816f3e8c05c8a46814b204408a80b1020200bc070853101ba000405b84bf014903862818c850339037608a88110162040401780430a62037442780fd002e144c79983e504663dc488581a881bb12dc2fe80e0816f050c03880cd01ba355a052c52519de069a017c811020202640c785130fb2109c052841f0c0e05bc017803302d602da0b7c01f1c921792080c10102de026428987d90ced05be08081bd02dd058e0b180fc837b007c00081c302d212fc0de8ca701f906f60de800a83871af40e0d0e102c105be09386bd02b90406080816f03374384010416fa1c2058416481688203066c080814902ab1bdc0aa41018202066c0e081610dee05ba0e0c1c12256140c460800a8383045407e819d221d04060cd8659022a20440588531024e040401082cd148a47bc07e419b90220454058853121c204540a1816100e20b240b482db148a03f40ce819b1e6644fc27741bb8ac202c208ad0e1022906de0cf817a816302c48c340938162024a0d5c0b115f1010e0588042801702c400541a781620a2a0d2c0b10555068605881d6833b02c4477419b8162279a0cbc0b11495062e0588532830302c42d0417f81621fc20bcc0b1175905d60588be482df02c454d416981622b6a0b0c0b1148505760588aba82b302c459a415781622e020aac0b11501054605889ba829302c4514414381622e320a0c0b1160d04fe0588ba0827b02c44a34133816225c2097c0b1121d049e0588a0e823b02c451b411581622f8a080c0b114d503a605889c681cf02c44cf40e381622b2206dc0b115a9036605889d0819b02c44ac40cb970603f2061c0a71c0e1c6c77082c3052902ee24680fc8163038c0588ee8816b05d400040ab826a1ef4129811502520a4c05a83f30bae11a422a409d84a604548f485d71a2d025627c80fc80fb30f407e4055833205ea028cc2b09ce3242025c58707b20002022c051000100860108b1d0cc601c2010c01b140601f458b804b000216640108e3d13250086025800108c601f458b85990036280c0228b010bfe210c15681d31c0e24d401088ae80970114580801f0152006c5018857115d0116099807d162e011458d80e70002012c90380a880970154038404588c201c42e485f923be162c0008027008a) (q (ReplayFast.packedGroup 6 0x40ec002406b8ca60012031c63f0009018631e800480bf135c00240418cae001201ec655000900e6054852b01820a4201ac195047900c64758ee3004d004607e8a070215000e00886bb000a004401a8039003600c402c8f7b000600f47bc805f00c2105c62e91d707a601047ab8f6301961f04031810f095e35c2031c8e50a9e434a030c05f007a3de401c80b90081017e01e8f790072006c03e80410196078a01ec517006a004401c801b007a033c7a4403d800a023437c836102c602cc065844b0215004600280350072006c018805907c2135c0088f790082032c01e81e3017207ea01ec03507c200f4886800509ae006c07f8ad906fd0046008911d1c2d0046002803520ea00f433182f707c2135c63b8f7b0062006c06f806d0ce21b6485680ff15b243cc717850d1ae23df47b1818902760044391403d806a00f41ed4041835a26bc70b403d807a01947a4403d800a00d401c83e1006231dc7ab803d00d619e436984d7003601647bd80410892158c0c0854f1ce6434c20b805f01fa0314341405f800a00d426b8039003602cc34140419ef200d40188c7700723d5c01e806b0ce21b9400d8f6d02520d6421b83e700be104201ac0351eee01047b1816b1ef501060208061006e31da030c0351eee05bc7ab4041800a00d481d40398a12036a01ac031006a3dec8218f57029231dc88c8745083e104437f88cf0a163de201acf631ef605947ab4031813a31dc01c8031208600d2018c0411c2e00e401880bf09b606b488684a301f605f46e740318082385c04e8c7700720514018910d073600d2020c09d21e63c5201cc09d18ee3dec00180b700c606b4886851702e202c47bc80d91ae206440be81831b8a346408180391eae018402086711eda1a7c0ad842904bd03660028cf1221a051c34a863f011604440fa4063800a006c04e8c771c2e3c54031810f011a041c0f1812a816f02741ed40b1813a31dc06b80df1a32060c70b409d8d76385c0d1819a80c7018c0a38f1481370c7c002409981522eac54180c11455024e3318004810f18c4319802680c3035c609405180c2020c0288087029202dc61840879f96139c6e8405182f6059c0284083810605ec0b38c96810732d40a48fd280c306e46b4818b01c100d603080351ed1020652087f313ed01e68378b2c80bb35e47c384a91f0501567c1851d1f0d013e28580268087010c0278c8302de3e72027c13d032e321a021cf91190206347c5403582f63d8a00ac17d0359002e2f181730d61001e459807f1135001600288110015001600d8005000e05040418035002a056400f80210e12050c3154035800a020c0038043028100560058005000e01740a04007800a020c0bf800b081a28b400a8006800b001402a8079000f020c05d80070016156474785610a7614e40278035012501e6041800b000a02ec51680078102001a02ac0050106010e05d80e30949005602180870135001600a800500aa01e404380990137069404d89610229026e747800a810f429c0054079801603640a884890a1e18cc32d84eb205217141f181bc80ab0054002807900aa04bc04180d900161eec25b91da80f3002c02ec0790105015600a805d000a0154099405d8016021c02e81d31b0e30fc0d291790229021e041801f001603cc04e405d856209d480c808708ae10a200ac00b002a05a431984890a1e196c27585c507c6362404d4015a38e1af40b0400b801641bc02e801502ba006c35e812680bb006c0738127129602c202ac00b0332017402a818681c7020c00f84e081b70d6c7bc40978176025201ac035018a005a049c0bb0201020e332801b0382024c04b80db01060b3c86980e3023203a2071d0d3059e480c08c80d8812f038c002809681c7024c041892f102605e40cf86330a16196c29390bb06a5036e041892f002a024c16480da8127006c09380a9125e020e04180858152200401040838036020c00280e301b6047416480e901b60214049856081c703e4041800501da03940718373102202c2072c8111cce0392071c2c901c503b604180ed21c20362076c00501da074c0ea81ba81db434c04bd0e102d1020e08f80ed012e020c8fe80d8812f006c0e081b7012d047e00d80150382047c35e80da823f005408f880102d1047e00d82c9038102be057810b016600d2080c131002d03ee251817d03560252075d043083e037608f8474819b1414013406180c205dc0d08c7680c3063c63e40178216169c07e40158cca00540308017012f43840664017802e41b401040178a1644542e28017099a067c0f64017a2fe120c05440158cca005c332801500c242cc2eb8d590d7232ac04b869280cf032404b8253066e0b8c8598a3b089a0cec0339175206603ac56b409784a60cdc171833b1476025c8ba80dd164103e600d81c081eb03ac20f40e19bbe401c2738ff6817f35c47bb814d029631dc8268e16816f32a42738cb4810b3e640584005800a14246738061001a021400285090dd617143304085834a308c0024007810a042a002c0b9000a01840068007016e03840e1810b08a6317a003c007067a0cec31091c4816f018400680af017e02dc3ff8bf7164200d419e80cb0dfe38fa05bc665016e145c0e140b781a603e407d8061001a02dc1bd8d30816f0dec19d40af816e03740854075819603f405b827a80c3) (ReplayFast.packedGroup 6 0x8a478d858502be15e41a480a30b7608f200cc02f0032002c023906901663972017c035006e0114001800b028e00ac0499043005e11ac04e800b012e14248039001026e32d2017c02f0056002c0a784a5013a02ec2848082806f00d4049800b01d6012a01ac0030016024c0d380dd008500be049800b007e41340174031812600c400185cb21c22a62019c003111d00c637b85cb0036024c17b8080805b021c32d4001843a0002015c06b0001009e1128000804b08640004015843e0002009c2230001003e10a8000801700f4000400987b60112003c001007a002400d81ad1752001c0c181210236002c007815f182a314a007c009035a048400a910d0a2e003a005c1ad0012048400a8183221a145c5d48a51003633c400380930bd2002c01340098002001c00d90cb035a2ea40018079221a33c40498009030600545588ad9002600942f480270c4236c43888f171ad5009e00080611472160460a8486804b01c455880610a7a28ec51c82e51e7e20aa009c00100362b6403084050a7a28e460a843d02d9003e00d800ba19601840d68ba90006001c038839512120d7c826805100e9002638d81ac800f000c049819b20de008c3f988eb064a21da002c32512ed000e04d8001800a000c000820d011620f4003830f149a0d1a003c001000608340038005045a022c00490e5061a0c2429e810f193500260008063061e0c440894007899e0002002c003000e0004002805f01fd001e000801b0032429c0074003a1c2021c01380930006400c47540038042068c1a780208003051c004802b03d2429c0ef81d30126006c74785e30006188429c800100b2434c20b86050b660344012800680030024005802b000a000402f81ef214e3a3c009802d0126178c002805f096e04e42fe81a31f12387c28185051f9e032c0d6402d9002002a001c5590011000600490a7001200ac0f480930002000c08b820b0b3d000e004802b03d2024c0fc83a10e5a08ba000c00509b600ac01b804901ee281400180011e8900ae2b080088017008400490a7004e024c862906f11d50026004906f03350026004800b0047438444b400b8126002c01580230fe62392015c7f311d5008e00d80590b16172c0608f89004202dc2858f848017006c02c807f11650006002805f034200047ae4009801241bc002800b00be0212004c02b000a002c02f80930ac612dc01684570012008405488b70c66142c40b802301ea22d2004c01b00b24384004402d800a000c1e7801b00b2024c2b18005096e00b4485800991d6002444b402d804222dc7f29115116a171429e807c8057002c002801b0ac6024c02f802b00060f3c4b390cb07aa00b40d988df128223aa016c00b000a006c2b1809300be00ac00183cf12ce432c1ea81b30036001425b8059007200b40048941112d00b601088b123f622aa015c02b08c200b44558059001208ea016c461005a00c442b8a7680630024042402d94421fcc4f6402b810200ac5348a990476015c546402b80fe0212009c8010151002e0498563001611d400980030122050c582807f14fd002e016802b00621c6c030802b005a00c40538439000a024c787820b0016046c0f3844703fa128c09281ca8063024c00d80310416037428a80b1024207dc18b8230806347ac8408073015500b6049802d0126000c777801b02460dac019803510c200c201ac1351c3a26bc7c240339dde06d4018ce1d1c260594708402d828606b40da8e1d034205ec7098c37223210e2015c4db0009002e0498f0f003600fc0058a5101d601f2009c01b08ea01ec001400b814e31cc0614005812601b4005800300a6010430d80311f02013c7bf8005018e119c2238443016a3e0c0198f64800b00c40278f7f1f020014036809300561bbc0168013006a3e0a027c031000a01947a540318016000c1b5801b00da015424c800b000600c422180be8063014c00280410c36024c03680550996051c24c800b009e0f74001801b0062142404a823f03d60d82018cd751ece12ac01840558082186c002809300360154252809880ab001403680930036015402e80a9151207740608bbe80bb280454686f714690156868804080a7001400580030126069c015c00b00060dac0278f4b1c1e14747a6400b8126001422b800b0056013c0368053136a033c377802d002615a402a8e1e805b0d14052885a8057001422b8065009e248a005c093000a01b401581470016019405b8f4f0be23d42005c09300da0234002802b004e00b402e800b217a01a2016c04f00da024c06285f10059031622b88fd0be2014a05bd0751c5d0236027806d011a3d6470c80011eca0ad428f8f7e811b01b406a819d1ea60e840ce8f53089e146c7ad400d8922123c215800c80f328140d8404fa1964434036804f074201c2027c06d221a145c00281470126041403c804f00360f8405b80a3011a02fe56c83a2816f085c10d8e42816b3c6c1b58e6b012901e600280410c3a013c03c806d066e404c35d827680f30d1450280cf1c7e270c6d882dd035d013e0368cf1000a024c81a86bb037d00d62b4804e8067159c066402b80f223f200ec0330056007401a40b3818e02cc07b8033073601c2059c0b3006602d2059c0c700660e6c058c06113a9027602584a5089e188c415408d84e60e8a002d1d7000901f68ca800480db)))) (q (q (ReplayFast.packedGroup 4 0x414056870b074500560028015004a009c001801b003a00241a28265005209e401a80370073068c8f34037800237c461c8ce31bce04ac01d80d71d9a05c43578681011d00d60008345000e44340828ad9005e0e8c056402f800e064c1a78a088053006c00a8005003e374c14287db0002001400a82850142009c001801b00120d140968107001603ba00fc0010255002600080050036000c00482bb002a0b9c3e482e30389002600286a500261a4c02682530192006c00f8029013e3054163835f047e0022014c69304a603240018067140a033c56b81250ddd007e00086a50d2601341298e4f013e04aa002c01b000200140548f3700410016000801d000600144f88f3713dd001600f801d0fe6001200fc01b003a41bc506401da0de000401080a9097a455a00cc0b9030900361ad800b068a26d2000c0030016051c00d8019003e024c2528623000201bc79a81211e36432c56383491b6206a2000c00b094a123c248801b00320c54014815f003a0f840098001005e0a8c006402f8006002c00c801d07c212941a280bb06b61aec4da401d80161294247801b0922057c0148315005e006400f800301263c6c865844301a60d24078801d040100be00584a501760d6c24784910c3e000c0a3801b0032007c015809307ba01c4044800100de) (ReplayFast.packedGroup 3 0x1a642e48d10801700041a28079003202e4008810d0389001e0008360800b002c000801b15b22ac40018147000a001c678910d020a08441d18517017900160008003000a002400d801f028e2b645588ba901de009c00986f9008e381c086810917ee09fc00b82631e360032004c001000a006c00a80c915622b6400480130df2011c13f81090056016c2dc80af20de3dbc0544009803a0014004801500060d1400780250016051c07740258002006c56c8ab100060d140038cf1221a1f6c01781052196084414380ad00260e7400583e0801f000400e801b000600241a2801f002a001470380a7001e26a4003910d005e)) (q (ReplayFast.packedGroup 2 0x4452003c005000d00060028001000f006c02c86f70065000600480070002006c002807680130024002801b00b2002e19286f7000621aa000c01b000a01640048001000603040114001800202a445888ab06e6480c0104009972a001600e801b0072001c00480050006033c6258079003a006c8bd80810016) (q (ReplayFast.packedGroup 1 0x227c3b289011db601fa004c007000a006c02c800b0036001402c8007000200242e480c10006421c44b850b005900260008005210e289447d88e90062) (ReplayFast.packedGroup 0 0x24c00180050012001c000801b00b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30630 : (runProg 6 (evenMask 217) (s30630,get4 s30630 0) p30630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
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
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z440 74)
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
  have u140 := (R Z3433 u208 208)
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
  have good : Claims4 f s30630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4535,Z7843,(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R Z5342 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1914,Z5857,Z1914,Z1914⟩,⟨(R u128 Z2912 128),Z7431,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z5462,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,(R (R Z6848 u31 31) u98 98),Z2083,Z2083⟩,⟨Z3375,(R Z7533 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z387,(R Z4898 u76 76),Z387,Z387⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z5599 u96 96) u107 107),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R Z2347 u125 125),(R Z6972 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3824,(R (R Z7658 u31 31) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u74 Z683 74),Z5212,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1773,Z5715,Z1773,Z1773⟩,⟨(R Z2661 u116 116),(R Z7262 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4265,(R (R Z7764 u28 28) u116 116),Z4265,Z4265⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4603 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1008 84),(R Z5364 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6758,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z2962 121),(R Z7454 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4811 u76 76),Z290,Z290⟩,⟨(R u71 Z1169 71),Z5485,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6865,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩,⟨⟨(R u74 Z484 74),Z4950,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u84 Z1435 84),(R Z5626 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2472 48),(R Z7000 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R Z4020 u76 76),(R Z7696 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R u48 Z776 48),Z5247,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1816 u107 107),Z5750,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2690 u20 20),Z7314,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4350,(R (R Z7780 u31 31) u116 116),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5387 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z6790,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z7476,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4841 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),Z5529,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u48 Z2248 48),(R Z6883 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3521,(R Z7598 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z519,Z4998,Z519,Z519⟩,⟨Z1590,Z5661,Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z7036 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4080,(R Z7730 u116 116),Z4080,Z4080⟩⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,Z5781,Z1832,Z1832⟩,⟨(R (R Z2770 u118 118) u125 125),Z7352,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4408,(R (R Z7796 u31 31) u116 116),Z4408,Z4408⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R (R Z5434 u96 96) u107 107),Z1074,Z1074⟩,⟨(R u48 Z2044 48),Z6822,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),Z7506,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4866 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5572,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6936 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3649,Z7626,Z3649,Z3649⟩⟩,⟨⟨Z631,Z5043,Z631,Z631⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z7224,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z4211,(R Z7748 u28 28),Z4211,Z4211⟩⟩,⟨⟨Z895,Z5301,Z895,Z895⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5811 u107 107),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2864,Z7391,Z2864,Z2864⟩,⟨(R Z4452 u96 96),Z7822,(R Z4452 u96 96),(R Z4452 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4543,(R Z7849 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),(R Z5347 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1922,Z5866,Z1922,Z1922⟩,⟨(R (R Z2927 u116 116) u118 118),Z7439,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z262,(R Z4795 u76 76),Z262,Z262⟩,⟨Z1129,Z5468,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6853 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R (R Z7537 u31 31) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4925,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1379,(R (R Z5608 u96 96) u107 107),Z1379,Z1379⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6978,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3868,Z7672,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z710 7),(R Z5222 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,(R Z5721 u107 107),Z1782,Z1782⟩,⟨Z2665,Z7272,Z2665,Z2665⟩,⟨Z4290,(R (R Z7768 u28 28) u116 116),Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4614 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5371,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z6770 u31 31),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7458 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z294,(R Z4824 u76 76),Z294,Z294⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6869,Z2196,Z2196⟩,⟨Z3471,Z7582,Z3471,Z3471⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4970 u107 107),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z5639 u96 96),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z7004 u31 31),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨(R Z4036 u76 76),(R Z7702 u31 31),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5253,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1820,(R Z5757 u107 107),Z1820,Z1820⟩,⟨Z2735,Z7326,Z2735,Z2735⟩,⟨(R Z4372 u96 96),(R Z7784 u31 31),(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,Z5394,Z1050,Z1050⟩,⟨(R u71 Z2016 71),Z6800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7481 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4846 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u96 96),Z5540,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u48 Z2254 48),Z6919,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3546,(R (R Z7603 u31 31) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z551,(R Z5012 u107 107),Z551,Z551⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5667,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2560,(R Z7193 u31 31),Z2560,Z2560⟩,⟨Z4100,(R (R Z7736 u28 28) u31 31),Z4100,Z4100⟩⟩,⟨⟨(R u65 Z851 65),(R Z5277 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z5790 u107 107),Z1836,Z1836⟩,⟨(R u63 Z2827 63),(R Z7364 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4416,(R (R Z7801 u98 98) u116 116),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4749 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R Z5440 u96 96),Z1079,Z1079⟩,⟨Z2059,(R Z6831 u98 98),Z2059,Z2059⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4872 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5577,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2313,Z6943,Z2313,Z2313⟩,⟨Z3665,(R Z7634 u31 31),Z3665,Z3665⟩⟩,⟨⟨(R Z646 u79 79),Z5048,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1706 u98 98),Z5698,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2620,Z7244,Z2620,Z2620⟩,⟨Z4224,(R (R Z7752 u28 28) u116 116),Z4224,Z4224⟩⟩,⟨⟨(R u84 Z903 84),Z5310,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,⟨(R Z2875 u127 127),Z7405,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z4459 u96 96),Z7826,(R Z4459 u96 96),(R Z4459 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5352,Z969,Z969⟩,⟨Z1928,Z6725,Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R Z4801 u76 76),Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5473 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6857 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7552,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),Z4940,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5613 u96 96),Z1389,Z1389⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6986,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨(R Z3984 u76 76),(R Z7676 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5237 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z5728,Z1791,Z1791⟩,⟨Z2671,Z7279,Z2671,Z2671⟩,⟨Z4301,(R (R Z7772 u31 31) u98 98),Z4301,Z4301⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5377,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6774,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7465 u98 98),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z298,(R (R Z4832 u76 76) u96 96),Z298,Z298⟩,⟨Z1197,Z5503,Z1197,Z1197⟩,⟨Z2209,Z6873,Z2209,Z2209⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4976,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1485,(R Z5647 u96 96),Z1485,Z1485⟩,⟨(R u57 Z2512 57),(R Z7010 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4044 u76 76),Z7717,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5259 u107 107),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1824,Z5764,Z1824,Z1824⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7337,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4388 u107 107),(R Z7788 u31 31),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨Z88,Z4704,Z88,Z88⟩,⟨Z1056,Z5412,Z1056,Z1056⟩,⟨(R u71 Z2022 71),(R Z6809 u31 31),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 Z3103 128),(R Z7486 u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4853 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5547,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2260 48),(R Z6923 u31 31),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3632,Z7613,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z5019,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z5672 u107 107),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7200 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4108,(R (R Z7740 u28 28) u31 31),Z4108,Z4108⟩⟩,⟨⟨Z859,(R Z5283 u107 107),Z859,Z859⟩,⟨Z1851,(R Z5794 u107 107),Z1851,Z1851⟩,⟨(R u63 Z2836 63),(R Z7372 u98 98),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4434 u96 96) u107 107),(R Z7808 u98 98),(R (R Z4434 u96 96) u107 107),(R (R Z4434 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4772 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5446,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2072,(R (R Z6840 u28 28) u98 98),Z2072,Z2072⟩,⟨Z3351,(R Z7525 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R Z4880 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u74 Z1322 74),Z5584,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6955,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3690,(R Z7646 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨Z1726,Z5703,Z1726,Z1726⟩,⟨Z2651,(R Z7252 u28 28),Z2651,Z2651⟩,⟨Z4240,(R Z7756 u28 28),Z4240,Z4240⟩⟩,⟨⟨Z908,(R Z5318 u107 107),Z908,Z908⟩,⟨Z1899,Z5829,Z1899,Z1899⟩,⟨Z2884,(R Z7414 u31 31),Z2884,Z2884⟩,⟨(R Z4464 u96 96),Z7831,(R Z4464 u96 96),(R Z4464 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),Z5359,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6753,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7449 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z286,(R Z4807 u76 76),Z286,Z286⟩,⟨(R u71 Z1161 71),(R Z5478 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R (R Z6861 u98 98) u116 116),Z2136,Z2136⟩,⟨Z3425,Z7558,Z3425,Z3425⟩⟩,⟨⟨(R u74 Z472 74),Z4946,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1393,(R (R Z5620 u96 96) u107 107),Z1393,Z1393⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6996 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨(R Z3996 u76 76),(R Z7692 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z770,(R Z5242 u96 96),Z770,Z770⟩,⟨Z1803,Z5743,Z1803,Z1803⟩,⟨Z2678,(R Z7288 u116 116),Z2678,Z2678⟩,⟨(R Z4318 u96 96),(R Z7776 u31 31),(R Z4318 u96 96),(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4640,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z5382 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z6784 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7472 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4836 u76 76) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),(R Z5518 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u48 Z2243 48),Z6878,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3505,(R Z7594 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z503,(R Z4986 u96 96),Z503,Z503⟩,⟨(R (R Z1496 u94 94) u125 125),Z5655,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7021,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4068,Z7723,Z4068,Z4068⟩⟩,⟨⟨(R u1 Z819 1),Z5265,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1828,Z5776,Z1828,Z1828⟩,⟨Z2764,(R Z7344 u31 31),Z2764,Z2764⟩,⟨Z4400,(R (R Z7792 u31 31) u116 116),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5422 u107 107),Z1067,Z1067⟩,⟨Z2036,Z6815,Z2036,Z2036⟩,⟨(R u63 Z3228 63),(R Z7492 u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4857 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5555 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6930 u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3642,Z7620,Z3642,Z3642⟩⟩,⟨⟨Z620,(R Z5027 u107 107),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5677 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z7212,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z4191,(R (R Z7744 u28 28) u98 98),Z4191,Z4191⟩⟩,⟨⟨(R Z887 u20 20),Z5290,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1866 u98 98),(R Z5805 u107 107),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2855,Z7383,Z2855,Z2855⟩,⟨(R Z4446 u96 96),(R (R Z7815 u98 98) u116 116),(R Z4446 u96 96),(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4776 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5455 u107 107),Z1105,Z1105⟩,⟨Z2079,(R Z6844 u28 28),Z2079,Z2079⟩,⟨Z3357,(R (R Z7529 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),(R Z4892 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1355,(R Z5590 u96 96),Z1355,Z1355⟩,⟨(R (R Z2342 u110 110) u125 125),Z6964,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3799,(R Z7653 u31 31),Z3799,Z3799⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5200,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1735,Z5711,Z1735,Z1735⟩,⟨Z2657,(R Z7256 u28 28),Z2657,Z2657⟩,⟨Z4245,(R Z7760 u28 28),Z4245,Z4245⟩⟩,⟨⟨Z917,Z5334,Z917,Z917⟩,⟨Z1905,Z5835,Z1905,Z1905⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7421 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨Z4506,Z7836,Z4506,Z4506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4536,(R Z7844 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z944 84),(R (R Z5343 u96 96) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1919,Z5858,Z1919,Z1919⟩,⟨(R u128 Z2913 128),(R Z7434 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4790 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5464 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6849 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z7534 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R Z4899 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z5604 u96 96),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨Z2401,(R Z6973 u31 31),Z2401,Z2401⟩,⟨Z3825,(R Z7659 u31 31),Z3825,Z3825⟩⟩,⟨⟨(R u74 Z689 74),(R Z5213 u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1776,(R Z5717 u107 107),Z1776,Z1776⟩,⟨(R Z2662 u116 116),(R (R Z7263 u31 31) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4267,(R Z7765 u28 28),Z4267,Z4267⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4604 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),Z5365,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6759,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z2963 121),(R Z7455 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,(R (R Z4813 u76 76) u96 96),Z291,Z291⟩,⟨(R u71 Z1171 71),Z5486,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u74 Z2166 74),Z6866,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3445,Z7577,Z3445,Z3445⟩⟩,⟨⟨(R u74 Z485 74),Z4956,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5627 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R Z7001 u31 31) u98 98),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4028 u76 76),(R Z7698 u31 31),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R u48 Z777 48),Z5248,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1817 u107 107),(R Z5753 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2691 u20 20),(R Z7322 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4359,(R Z7781 u31 31),Z4359,Z4359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z5388 u107 107),Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R Z6791 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7477 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4843 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),Z5530,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u48 Z2249 48),Z6911,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3522,(R Z7599 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5000,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5663 u107 107),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2550 121),Z7182,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4091,Z7731,Z4091,Z4091⟩⟩,⟨⟨(R u65 Z845 65),Z5273,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5783,Z1833,Z1833⟩,⟨(R Z2771 u125 125),(R Z7356 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4409,(R Z7797 u98 98),Z4409,Z4409⟩⟩⟩,⟨⟨⟨Z141,(R Z4746 u76 76),Z141,Z141⟩,⟨Z1075,(R Z5435 u96 96),Z1075,Z1075⟩,⟨(R u48 Z2047 48),Z6823,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7508,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4868 u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z5573,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6937 u31 31),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3651,(R Z7630 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z632,Z5044,Z632,Z632⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7232,Z2613,Z2613⟩,⟨(R Z4219 u107 107),(R Z7749 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩,⟨⟨Z899,Z5304,Z899,Z899⟩,⟨Z1871,(R Z5812 u107 107),Z1871,Z1871⟩,⟨(R Z2872 u127 127),Z7396,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R Z4454 u96 96),Z7823,(R Z4454 u96 96),(R Z4454 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4544,(R Z7851 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R Z5348 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,Z5869,Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z7440,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z265,(R Z4796 u76 76),Z265,Z265⟩,⟨(R u7 Z1132 7),Z5469,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R (R Z6854 u31 31) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,(R Z7538 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4933,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1381,(R Z5609 u96 96),Z1381,Z1381⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6979,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3955,Z7673,Z3955,Z3955⟩⟩,⟨⟨(R u7 Z714 7),Z5223,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z5722 u107 107),Z1787,Z1787⟩,⟨Z2667,Z7275,Z2667,Z2667⟩,⟨Z4291,(R (R Z7769 u31 31) u98 98),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4616 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5373 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z6771 u98 98),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R (R Z7459 u31 31) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R (R Z4827 u76 76) u96 96),Z295,Z295⟩,⟨Z1177,Z5499,Z1177,Z1177⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨Z3488,Z7587,Z3488,Z3488⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4971,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5641 u96 96),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7006 u31 31),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4041 u76 76),(R Z7706 u98 98),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5255,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1821,(R Z5758 u107 107),Z1821,Z1821⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7331,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4379,(R (R Z7785 u31 31) u116 116),Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4700,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1051,Z5395,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7482,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4847 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5542 u107 107),Z1235,Z1235⟩,⟨(R u48 Z2255 48),Z6920,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3547,(R Z7604 u31 31),Z3547,Z3547⟩⟩,⟨⟨Z553,Z5015,Z553,Z553⟩,⟨(R (R Z1605 u79 79) u127 127),Z5668,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2563,Z7196,Z2563,Z2563⟩,⟨Z4103,(R (R Z7737 u28 28) u31 31),Z4103,Z4103⟩⟩,⟨⟨(R u65 Z853 65),(R Z5280 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R Z5791 u107 107),Z1837,Z1837⟩,⟨(R u63 Z2830 63),(R Z7365 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4422 u96 96),(R Z7803 u98 98),(R Z4422 u96 96),(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4769 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,(R Z5441 u96 96),Z1082,Z1082⟩,⟨Z2062,Z6833,Z2062,Z2062⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4873 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5578,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6949 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3668,Z7637,Z3668,Z3668⟩⟩,⟨⟨(R Z647 u79 79),Z5049,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1713,Z5699,Z1713,Z1713⟩,⟨Z2623,(R (R Z7248 u28 28) u31 31),Z2623,Z2623⟩,⟨Z4231,(R Z7753 u28 28),Z4231,Z4231⟩⟩,⟨⟨(R u84 Z904 84),Z5315,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1895,Z5825,Z1895,Z1895⟩,⟨(R Z2876 u127 127),Z7407,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4460 u96 96),Z7827,(R Z4460 u96 96),(R Z4460 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),Z5353,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z6727,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7446 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4802 u76 76),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5475 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z6858 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7553,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5615 u96 96),Z1390,Z1390⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),Z6988,(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127)⟩,⟨(R Z3990 u76 76),Z7677,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z758,(R (R Z5238 u96 96) u107 107),Z758,Z758⟩,⟨Z1792,Z5730,Z1792,Z1792⟩,⟨Z2672,Z7280,Z2672,Z2672⟩,⟨Z4303,(R (R Z7773 u31 31) u98 98),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4634,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5378,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z6777 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7466 u98 98) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4833 u76 76) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1202,Z5504,Z1202,Z1202⟩,⟨(R Z2210 u171 171),Z6874,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨Z1487,(R Z5648 u96 96),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z7012 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4055,Z7718,Z4055,Z4055⟩⟩,⟨⟨Z811,Z5262,Z811,Z811⟩,⟨Z1825,Z5766,Z1825,Z1825⟩,⟨Z2757,Z7338,Z2757,Z2757⟩,⟨Z4391,(R (R Z7789 u31 31) u116 116),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4711,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z5413,Z1058,Z1058⟩,⟨(R u71 Z2023 71),(R Z6810 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 Z3104 128),Z7487,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4854 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1265 121),Z5548,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2261 48),Z6926,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3633,Z7615,Z3633,Z3633⟩⟩,⟨⟨Z599,(R Z5023 u107 107),Z599,Z599⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5674 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7205 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4111,(R (R Z7741 u28 28) u98 98),Z4111,Z4111⟩⟩,⟨⟨Z864,Z5287,Z864,Z864⟩,⟨Z1853,(R Z5802 u107 107),Z1853,Z1853⟩,⟨Z2848,(R (R Z7375 u98 98) u116 116),Z2848,Z2848⟩,⟨(R (R Z4435 u96 96) u107 107),(R Z7809 u98 98),(R (R Z4435 u96 96) u107 107),(R (R Z4435 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4773 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5451,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2075,(R Z6841 u28 28),Z2075,Z2075⟩,⟨Z3352,(R Z7526 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z365 71),(R Z4881 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u74 Z1328 74),(R Z5587 u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2334,Z6959,Z2334,Z2334⟩,⟨Z3691,(R Z7649 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z654,Z5196,Z654,Z654⟩,⟨Z1729,Z5705,Z1729,Z1729⟩,⟨Z2652,(R Z7253 u28 28),Z2652,Z2652⟩,⟨Z4241,(R (R Z7757 u28 28) u116 116),Z4241,Z4241⟩⟩,⟨⟨Z909,Z5321,Z909,Z909⟩,⟨Z1900,Z5830,Z1900,Z1900⟩,⟨Z2885,Z7417,Z2885,Z2885⟩,⟨Z4474,Z7833,Z4474,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4590 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),Z5360,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6754 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z7450 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,(R Z4808 u76 76),Z287,Z287⟩,⟨(R u71 Z1163 71),(R Z5479 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6862 u98 98),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3427,(R Z7568 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z473 74),Z4947,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u84 Z1422 84),(R (R Z5621 u96 96) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u48 Z2459 48),(R Z6997 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z4002 u76 76),(R Z7693 u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R u48 Z771 48),(R Z5243 u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1813 u107 107),Z5744,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,Z7295,Z2680,Z2680⟩,⟨(R Z4319 u96 96),(R Z7777 u31 31),(R Z4319 u96 96),(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5384 u107 107),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z6785 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z7473,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4838 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1209 84),(R Z5519 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,(R Z6879 u116 116),Z2245,Z2245⟩,⟨Z3506,(R (R Z7595 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z514,(R Z4987 u96 96),Z514,Z514⟩,⟨(R (R Z1497 u94 94) u125 125),Z5657,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7022,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4071 u96 96),Z7724,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨(R u1 Z821 1),Z5266,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1829,Z5777,Z1829,Z1829⟩,⟨(R (R Z2766 u118 118) u125 125),Z7347,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4403,(R Z7793 u31 31),Z4403,Z4403⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5428,Z1070,Z1070⟩,⟨(R u48 Z2038 48),(R Z6816 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7495,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4859 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z5557 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6931,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3644,(R Z7621 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z621,Z5031,Z621,Z621⟩,⟨(R u1 Z1669 1),(R Z5678 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7217 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z4199,(R (R Z7745 u28 28) u98 98),Z4199,Z4199⟩⟩,⟨⟨(R u84 Z891 84),Z5298,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5807 u107 107),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2857,(R Z7386 u116 116),Z2857,Z2857⟩,⟨(R Z4448 u96 96),Z7818,(R Z4448 u96 96),(R Z4448 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5458,Z1108,Z1108⟩,⟨(R Z2080 u112 112),(R Z6845 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3359,(R Z7530 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z369 71),(R Z4894 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1361,(R Z5593 u96 96),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),Z6965,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3800,(R Z7654 u31 31),Z3800,Z3800⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5206,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1736,Z5712,Z1736,Z1736⟩,⟨Z2658,(R Z7258 u31 31),Z2658,Z2658⟩,⟨Z4248,(R (R Z7761 u28 28) u116 116),Z4248,Z4248⟩⟩,⟨⟨Z935,Z5336,Z935,Z935⟩,⟨Z1908,Z5853,Z1908,Z1908⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7422,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4523,(R Z7838 u116 116),Z4523,Z4523⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4539,Z7845,(R u1 Z7 1)⟩,⟨(R u84 Z945 84),(R Z5344 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1920,Z5860,Z1920,Z1920⟩,⟨Z2914,(R Z7435 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4793 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5465,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z6850 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R Z7535 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z405 1),(R Z4901 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1368,(R Z5605 u96 96),Z1368,Z1368⟩,⟨(R u48 Z2402 48),Z6975,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3854,(R Z7661 u98 98),Z3854,Z3854⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5219,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1777,(R Z5719 u107 107),Z1777,Z1777⟩,⟨(R Z2663 u116 116),(R Z7266 u98 98),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4270,(R (R Z7766 u28 28) u116 116),Z4270,Z4270⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4606 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),Z5369,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6761,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7456 u31 31),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4817 u76 76) u107 107),Z292,Z292⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6867 u116 116),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3446,(R Z7578 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u74 Z486 74),Z4960,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1447,(R Z5628 u96 96),Z1447,Z1447⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7002 u31 31),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4030 u76 76),(R Z7699 u31 31),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u48 Z778 48),(R Z5249 u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1818,(R Z5755 u107 107),Z1818,Z1818⟩,⟨Z2719,(R Z7323 u31 31),Z2719,Z2719⟩,⟨Z4364,(R Z7782 u31 31),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4695,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,Z5391,Z1048,Z1048⟩,⟨(R u71 Z2012 71),(R Z6796 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7478,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4844 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z5536,Z1224,Z1224⟩,⟨Z2252,Z6913,Z2252,Z2252⟩,⟨Z3524,(R Z7601 u31 31),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5008,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5664,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z7188,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4092,(R (R Z7734 u28 28) u31 31),Z4092,Z4092⟩⟩,⟨⟨(R u65 Z847 65),Z5274,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z5784,Z1834,Z1834⟩,⟨Z2825,(R Z7357 u28 28),Z2825,Z2825⟩,⟨Z4411,(R Z7798 u98 98),Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4747 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R Z5437 u96 96),Z1076,Z1076⟩,⟨Z2053,Z6828,Z2053,Z2053⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z7512 u28 28),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4870 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1282,Z5574,Z1282,Z1282⟩,⟨Z2295,Z6940,Z2295,Z2295⟩,⟨Z3661,Z7631,Z3661,Z3661⟩⟩,⟨⟨Z635,Z5045,Z635,Z635⟩,⟨(R u65 Z1703 65),Z5695,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,(R Z7239 u31 31),Z2616,Z2616⟩,⟨(R Z4220 u107 107),(R Z7750 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩,⟨⟨(R u84 Z901 84),Z5305,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R Z5814 u107 107),Z1879,Z1879⟩,⟨(R Z2873 u127 127),(R Z7401 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨(R Z4455 u96 96),Z7824,(R Z4455 u96 96),(R Z4455 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4546,(R Z7852 u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),(R Z5349 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z6714,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7443,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R Z4797 u76 76),Z267,Z267⟩,⟨(R u7 Z1135 7),Z5470,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z6855 u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,(R Z7542 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4934,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1386,(R Z5611 u96 96),Z1386,Z1386⟩,⟨Z2412,(R Z6980 u116 116),Z2412,Z2412⟩,⟨Z3966,Z7674,Z3966,Z3966⟩⟩,⟨⟨(R u7 Z716 7),(R Z5226 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5723 u107 107),Z1788,Z1788⟩,⟨Z2668,(R Z7276 u116 116),Z2668,Z2668⟩,⟨Z4294,(R (R Z7770 u31 31) u98 98),Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5374,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7460 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R (R Z4828 u76 76) u96 96),Z296,Z296⟩,⟨Z1182,Z5500,Z1182,Z1182⟩,⟨Z2204,Z6871,Z2204,Z2204⟩,⟨Z3489,(R (R Z7588 u28 28) u31 31),Z3489,Z3489⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4973,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5644 u96 96),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2507,(R (R Z7007 u31 31) u116 116),Z2507,Z2507⟩,⟨(R Z4042 u76 76),(R Z7708 u98 98),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5256,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1822,(R Z5759 u107 107),Z1822,Z1822⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7333 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4380,(R Z7786 u31 31),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4702,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,Z5406,Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z6806,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7483,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4849 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5545,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6921,Z2258,Z2258⟩,⟨Z3550,(R Z7606 u98 98),Z3550,Z3550⟩⟩,⟨⟨Z555,Z5016,Z555,Z555⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5669,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2564,Z7198,Z2564,Z2564⟩,⟨Z4106,(R (R Z7738 u28 28) u31 31),Z4106,Z4106⟩⟩,⟨⟨(R u65 Z854 65),(R Z5281 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z5792 u107 107),Z1838,Z1838⟩,⟨Z2831,(R Z7369 u31 31),Z2831,Z2831⟩,⟨(R Z4427 u96 96),(R Z7804 u98 98),(R Z4427 u96 96),(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4770 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,Z5443,Z1088,Z1088⟩,⟨Z2068,Z6835,Z2068,Z2068⟩,⟨Z3326,(R (R Z7522 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4874 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5579,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6950 u31 31),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3670,Z7639,Z3670,Z3670⟩⟩,⟨⟨(R Z649 u79 79),Z5051,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨Z2632,(R (R Z7249 u28 28) u98 98),Z2632,Z2632⟩,⟨Z4235,(R Z7754 u28 28),Z4235,Z4235⟩⟩,⟨⟨(R u84 Z905 84),Z5316,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨(R Z2877 u127 127),Z7408,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4462 u96 96),(R Z7828 u116 116),(R Z4462 u96 96),(R Z4462 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R Z5354 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,Z6748,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7447 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z271,(R Z4803 u76 76),Z271,Z271⟩,⟨(R u7 Z1148 7),(R Z5476 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z6859 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7555 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R (R Z5617 u96 96) u107 107),Z1391,Z1391⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R Z6993 u28 28) u98 98),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨(R Z3992 u76 76),(R (R Z7688 u28 28) u31 31),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z761,(R Z5239 u96 96),Z761,Z761⟩,⟨Z1794,Z5739,Z1794,Z1794⟩,⟨Z2674,(R Z7281 u116 116),Z2674,Z2674⟩,⟨Z4306,(R (R (R Z7774 u31 31) u98 98) u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4636,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5379,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6779,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7468,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4834 u76 76) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),Z5506,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u171 171),Z6875,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z496,(R (R Z4982 u96 96) u107 107),Z496,Z496⟩,⟨Z1490,(R Z5650 u96 96),Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z7016,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4056,(R Z7721 u116 116),Z4056,Z4056⟩⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,Z5774,Z1826,Z1826⟩,⟨Z2758,Z7339,Z2758,Z2758⟩,⟨Z4392,(R Z7790 u31 31),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z5415,Z1060,Z1060⟩,⟨Z2024,Z6811,Z2024,Z2024⟩,⟨(R u128 Z3116 128),(R Z7488 u116 116),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z334,(R Z4855 u76 76),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5549,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2262,Z6927,Z2262,Z2262⟩,⟨Z3635,Z7617,Z3635,Z3635⟩⟩,⟨⟨Z609,(R Z5025 u107 107),Z609,Z609⟩,⟨Z1659,(R Z5675 u107 107),Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7209,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4114,(R (R Z7742 u28 28) u98 98),Z4114,Z4114⟩⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨Z1862,(R Z5803 u107 107),Z1862,Z1862⟩,⟨Z2852,Z7377,Z2852,Z2852⟩,⟨(R Z4439 u96 96),(R (R Z7810 u98 98) u116 116),(R Z4439 u96 96),(R Z4439 u96 96)⟩⟩⟩,⟨⟨⟨Z194,(R Z4774 u76 76),Z194,Z194⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5452,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2077 u112 112),(R Z6842 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R Z4889 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5588 u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,⟨Z3696,(R Z7651 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5198,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1730,(R Z5708 u107 107),Z1730,Z1730⟩,⟨Z2655,(R Z7254 u28 28),Z2655,Z2655⟩,⟨Z4243,(R Z7758 u28 28),Z4243,Z4243⟩⟩,⟨⟨Z910,Z5322,Z910,Z910⟩,⟨Z1902,Z5832,Z1902,Z1902⟩,⟨Z2888,Z7419,Z2888,Z2888⟩,⟨(R Z4478 u107 107),Z7834,(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4591 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),Z5361,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,(R Z6755 u31 31),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R Z4809 u76 76),Z288,Z288⟩,⟨(R u71 Z1165 71),Z5483,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6863,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3428,(R Z7569 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u74 Z476 74),Z4948,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1424,(R (R Z5622 u96 96) u107 107),Z1424,Z1424⟩,⟨(R u48 Z2461 48),(R Z6998 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z4008 u76 76),(R Z7694 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z772,(R Z5244 u96 96),Z772,Z772⟩,⟨Z1814,Z5745,Z1814,Z1814⟩,⟨Z2683,Z7301,Z2683,Z2683⟩,⟨Z4322,(R Z7778 u31 31),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5385 u107 107),Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z6786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7474,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4839 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1212,Z5521,Z1212,Z1212⟩,⟨Z2246,Z6880,Z2246,Z2246⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z515,(R Z4988 u96 96),Z515,Z515⟩,⟨(R (R Z1498 u94 94) u125 125),Z5659,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7024,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z4072 u96 96),(R Z7728 u116 116),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5268 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z5779,Z1830,Z1830⟩,⟨(R (R Z2767 u118 118) u125 125),Z7348,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4404,(R (R Z7794 u31 31) u116 116),Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4736 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5431 u96 96),Z1072,Z1072⟩,⟨(R u48 Z2041 48),Z6817,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R Z7502 u28 28),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4860 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5560,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6932,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3645,Z7622,Z3645,Z3645⟩⟩,⟨⟨Z623,Z5032,Z623,Z623⟩,⟨(R u1 Z1672 1),Z5681,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z7218 u31 31),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z4200,(R (R (R Z7746 u28 28) u98 98) u116 116),Z4200,Z4200⟩⟩,⟨⟨(R u84 Z892 84),Z5299,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5808 u107 107),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2858,Z7389,Z2858,Z2858⟩,⟨(R Z4450 u96 96),Z7819,(R Z4450 u96 96),(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4779 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨(R Z2081 u112 112),(R (R Z6846 u28 28) u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3372,(R (R Z7531 u31 31) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),(R Z4895 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z5596 u96 96),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6969 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3821,(R Z7656 u31 31),Z3821,Z3821⟩⟩,⟨⟨(R u74 Z679 74),Z5210,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1738,Z5713,Z1738,Z1738⟩,⟨Z2659,(R Z7259 u31 31),Z2659,Z2659⟩,⟨(R Z4262 u96 96),(R Z7762 u28 28),(R Z4262 u96 96),(R Z4262 u96 96)⟩⟩,⟨⟨(R Z938 u20 20),Z5337,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1909,Z5854,Z1909,Z1909⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7425 u31 31),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨Z4524,Z7839,Z4524,Z4524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4540,(R Z7846 u116 116),(R u1 Z11 1)⟩,⟨(R u84 Z947 84),(R Z5346 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1921,Z5864,Z1921,Z1921⟩,⟨(R u128 Z2924 128),Z7438,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z247,(R Z4794 u76 76),Z247,Z247⟩,⟨(R (R Z1128 u94 94) u118 118),Z5467,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z6852 u31 31),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3380,(R Z7536 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4921,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1373,(R Z5606 u96 96),Z1373,Z1373⟩,⟨(R u48 Z2403 48),Z6976,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3866,Z7667,Z3866,Z3866⟩⟩,⟨⟨(R u7 Z707 7),Z5220,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R Z5720 u107 107),Z1779,Z1779⟩,⟨(R Z2664 u116 116),(R (R Z7270 u98 98) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4282,(R Z7767 u28 28),Z4282,Z4282⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4611 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z5370,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6762 u116 116),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z3018,(R Z7457 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z293,(R Z4820 u76 76),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z6868,Z2194,Z2194⟩,⟨Z3469,Z7581,Z3469,Z3469⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4964,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1464,(R Z5629 u96 96),Z1464,Z1464⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7003 u31 31),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4031 u76 76),(R Z7701 u31 31),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨Z779,Z5250,Z779,Z779⟩,⟨Z1819,(R Z5756 u107 107),Z1819,Z1819⟩,⟨Z2731,Z7325,Z2731,Z2731⟩,⟨(R Z4371 u96 96),(R Z7783 u31 31),(R Z4371 u96 96),(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4696,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1049,Z5393,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z6797 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3079,Z7480,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z322 71),(R Z4845 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1227 84),Z5539,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2253 48),Z6917,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3545,(R Z7602 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5010,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5666,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2556,(R Z7192 u28 28),Z2556,Z2556⟩,⟨Z4098,(R (R Z7735 u28 28) u31 31),Z4098,Z4098⟩⟩,⟨⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,Z5786,Z1835,Z1835⟩,⟨Z2826,(R Z7363 u31 31),Z2826,Z2826⟩,⟨Z4412,(R Z7799 u98 98),Z4412,Z4412⟩⟩⟩,⟨⟨⟨Z163,(R Z4748 u76 76),Z163,Z163⟩,⟨Z1077,(R Z5438 u96 96),Z1077,Z1077⟩,⟨Z2057,(R Z6830 u31 31),Z2057,Z2057⟩,⟨Z3317,(R Z7513 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4871 u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,Z5575,Z1288,Z1288⟩,⟨Z2310,Z6942,Z2310,Z2310⟩,⟨Z3663,(R Z7633 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z644,Z5047,Z644,Z644⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z7242,Z2619,Z2619⟩,⟨Z4223,(R Z7751 u28 28),Z4223,Z4223⟩⟩,⟨⟨(R u84 Z902 84),Z5308,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨Z2874,(R Z7402 u31 31),Z2874,Z2874⟩,⟨(R Z4456 u96 96),(R Z7825 u116 116),(R Z4456 u96 96),(R Z4456 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4558,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5350 u96 96),Z958,Z958⟩,⟨Z1925,(R Z6722 u31 31),Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R (R Z7444 u28 28) u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R (R Z4800 u76 76) u96 96),Z268,Z268⟩,⟨(R u7 Z1139 7),Z5471,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6856 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7546,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z5612 u96 96),Z1388,Z1388⟩,⟨(R u63 Z2413 63),(R Z6983 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R Z3976 u76 76),Z7675,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5235 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,Z5727,Z1789,Z1789⟩,⟨Z2669,Z7278,Z2669,Z2669⟩,⟨Z4298,(R (R Z7771 u31 31) u98 98),Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4631,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5376,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7462 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,(R (R (R Z4829 u76 76) u96 96) u107 107),Z297,Z297⟩,⟨Z1191,Z5501,Z1191,Z1191⟩,⟨Z2207,(R Z6872 u116 116),Z2207,Z2207⟩,⟨Z3491,(R (R Z7589 u28 28) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u74 Z491 74),Z4975,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5645 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R Z7008 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4043 u76 76),Z7712,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5258,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1823,Z5763,Z1823,Z1823⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7334 u31 31),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4387 u107 107),(R Z7787 u31 31),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4703,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1054,Z5409,Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R Z6808 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7484 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4850 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5546,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2259 48),(R Z6922 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3613,Z7612,Z3613,Z3613⟩⟩,⟨⟨Z564,Z5017,Z564,Z564⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5670,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2576,Z7199,Z2576,Z2576⟩,⟨Z4107,(R (R (R Z7739 u28 28) u31 31) u116 116),Z4107,Z4107⟩⟩,⟨⟨(R u65 Z856 65),(R Z5282 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,(R Z5793 u107 107),Z1849,Z1849⟩,⟨Z2832,(R Z7371 u98 98),Z2832,Z2832⟩,⟨(R Z4428 u96 96),(R (R Z7806 u98 98) u116 116),(R Z4428 u96 96),(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4771 u76 76) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5445 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2069,(R (R Z6839 u28 28) u31 31),Z2069,Z2069⟩,⟨Z3327,(R Z7524 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4879 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5582,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6953,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3689,(R Z7645 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z651 u79 79),Z5052,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1724,Z5702,Z1724,Z1724⟩,⟨(R Z2634 u179 179),(R Z7251 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4236,(R Z7755 u28 28),Z4236,Z4236⟩⟩,⟨⟨(R u84 Z906 84),Z5317,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,Z5828,Z1898,Z1898⟩,⟨Z2878,(R Z7413 u28 28),Z2878,Z2878⟩,⟨(R Z4463 u96 96),(R Z7830 u116 116),(R Z4463 u96 96),(R Z4463 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),Z5355,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6750,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7448 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z285,(R (R Z4804 u76 76) u107 107),Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5477 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),(R Z6860 u98 98),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,Z7556,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R Z4943 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R (R Z5619 u96 96) u107 107),Z1392,Z1392⟩,⟨(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R Z6995 u28 28),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127)⟩,⟨(R Z3995 u76 76),(R Z7691 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R u48 Z768 48),(R Z5241 u96 96),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨Z2677,Z7282,Z2677,Z2677⟩,⟨Z4308,(R (R Z7775 u31 31) u98 98),Z4308,Z4308⟩⟩⟩,⟨⟨⟨Z35,Z4639,Z35,Z35⟩,⟨Z1028,Z5380,Z1028,Z1028⟩,⟨(R u7 Z1992 7),(R Z6783 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7471,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4835 u76 76) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R Z5516 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2242,(R Z6876 u116 116),Z2242,Z2242⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z499,(R Z4985 u96 96),Z499,Z499⟩,⟨(R (R Z1495 u94 94) u125 125),Z5653,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7020 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z4067,Z7722,Z4067,Z4067⟩⟩,⟨⟨(R u1 Z817 1),Z5264,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z5775,Z1827,Z1827⟩,⟨Z2761,Z7340,Z2761,Z2761⟩,⟨Z4399,(R Z7791 u31 31),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4714,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5418 u96 96),Z1064,Z1064⟩,⟨Z2030,Z6812,Z2030,Z2030⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7491 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4856 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5553 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2282,Z6929,Z2282,Z2282⟩,⟨Z3641,Z7618,Z3641,Z3641⟩⟩,⟨⟨Z615,(R Z5026 u107 107),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5676 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7211,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4116,(R (R Z7743 u28 28) u98 98),Z4116,Z4116⟩⟩,⟨⟨(R Z885 u20 20),Z5289,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5804 u107 107),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2854,Z7382,Z2854,Z2854⟩,⟨(R Z4440 u96 96),(R (R Z7813 u98 98) u116 116),(R Z4440 u96 96),(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4775 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5454,Z1103,Z1103⟩,⟨(R Z2078 u112 112),(R Z6843 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3355,(R Z7528 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),(R Z4891 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R (R Z5589 u96 96) u107 107),Z1341,Z1341⟩,⟨Z2339,(R Z6962 u31 31),Z2339,Z2339⟩,⟨Z3756,(R (R Z7652 u31 31) u98 98),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5199 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1734,Z5709,Z1734,Z1734⟩,⟨Z2656,(R (R Z7255 u28 28) u116 116),Z2656,Z2656⟩,⟨Z4244,(R Z7759 u28 28),Z4244,Z4244⟩⟩,⟨⟨Z915,Z5324,Z915,Z915⟩,⟨Z1903,Z5833,Z1903,Z1903⟩,⟨Z2897,Z7420,Z2897,Z2897⟩,⟨(R Z4480 u107 107),(R Z7835 u116 116),(R Z4480 u107 107),(R Z4480 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4602 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5363,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6756 u98 98),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7452 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R Z4810 u76 76),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5484,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6864,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7571,Z3441,Z3441⟩⟩,⟨⟨(R u74 Z483 74),Z4949,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1429 84),(R (R Z5623 u96 96) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2463 48),(R (R Z6999 u28 28) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7695 u28 28) u116 116),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u48 Z774 48),(R Z5245 u96 96),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1815 u107 107),Z5748,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2689 u20 20),Z7304,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4335 u107 107),(R Z7779 u31 31),(R Z4335 u107 107),(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5386 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6787,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7475,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4840 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1215 84),Z5524,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u48 Z2247 48),(R Z6881 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3519,(R (R Z7597 u31 31) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z518,(R Z4989 u96 96),Z518,Z518⟩,⟨(R Z1499 u125 125),Z5660,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7025 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4079,Z7729,Z4079,Z4079⟩⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5780,Z1831,Z1831⟩,⟨(R (R Z2769 u118 118) u125 125),Z7350,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4407,(R Z7795 u31 31),Z4407,Z4407⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4742 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5433 u96 96),Z1073,Z1073⟩,⟨Z2042,(R Z6820 u31 31),Z2042,Z2042⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z7503 u31 31),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4865 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5562,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6934,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3647,Z7624,Z3647,Z3647⟩⟩,⟨⟨Z625,Z5033,Z625,Z625⟩,⟨(R u65 Z1698 65),Z5683,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7221,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨(R Z4204 u96 96),(R (R Z7747 u28 28) u98 98),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩,⟨⟨(R u84 Z894 84),Z5300,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1869 u116 116),(R Z5809 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2863,(R Z7390 u116 116),Z2863,Z2863⟩,⟨(R Z4451 u96 96),(R Z7821 u116 116),(R Z4451 u96 96),(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5461,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2082 u112 112),(R Z6847 u28 28),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3373,(R Z7532 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z386,(R Z4896 u76 76),Z386,Z386⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5598 u96 96),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6970,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3823,(R Z7657 u31 31),Z3823,Z3823⟩⟩,⟨⟨Z680,Z5211,Z680,Z680⟩,⟨Z1771,Z5714,Z1771,Z1771⟩,⟨(R Z2660 u116 116),(R Z7261 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4263 u96 96),(R Z7763 u28 28),(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5340 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z5855,Z1911,Z1911⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7428,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨Z4532,Z7841,Z4532,Z4532⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30630 ok30630)
