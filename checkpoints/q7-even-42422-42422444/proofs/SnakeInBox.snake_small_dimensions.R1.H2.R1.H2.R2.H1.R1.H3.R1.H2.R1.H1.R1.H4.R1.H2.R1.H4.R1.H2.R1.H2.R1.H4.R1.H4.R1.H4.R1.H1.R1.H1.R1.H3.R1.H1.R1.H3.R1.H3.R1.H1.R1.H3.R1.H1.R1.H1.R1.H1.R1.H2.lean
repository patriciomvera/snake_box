import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s15254 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 138000119152678) (lf 1106053) (lf 1106053)) (lf 12953526453) (lf 62129856929895) (lf 136349643259928)) (node (node (lf 99516339626131) (lf 7231979435594699227144) (lf 99516339626131) (lf 99516339626131)) (lf 179227241021511) (lf 69826908110942) (lf 136351656525878)) (node (node (lf 15235063971) (lf 8191237155624174780436) (lf 15235063971) (lf 15235063971)) (lf 123709085556881) (lf 105565196386356) (lf 1035937873914544200)) (node (node (lf 12819226795) (lf 122058140106846) (lf 12819226795) (lf 12819226795)) (lf 1008928926708908190) (lf 136354475335776) (lf 125352782151780))) (node (node (node (lf 11074183301) (lf 138002266832958) (lf 11074183301) (lf 11074183301)) (lf 106115691372719) (lf 16175194321) (lf 8265096202707324796972)) (node (node (lf 152835740336151) (lf 8781587002582412951560) (lf 152835740336151) (lf 152835740336151)) (lf 13490495625) (lf 3260681) (lf 1026943867054456890)) (node (node (lf 99517413499013) (lf 999900282413105174) (lf 99517413499013) (lf 99517413499013)) (lf 14698569923) (lf 14630469690) (lf 136353132920908)) (node (node (lf 16174817457) (lf 1071964475802632260) (lf 16174817457) (lf 16174817457)) (lf 15504007363) (lf 2031722) (lf 1103473177297993736))) (node (node (node (lf 918828891648401540) (lf 828743704423596040) (lf 918828891648401540) (lf 918828891648401540)) (lf 140750441922736) (lf 2023603) (lf 98964503085108)) (node (node (lf 12416393365) (lf 111061815623718) (lf 12416393365) (lf 12416393365)) (lf 114912724082829) (lf 3293511) (lf 1117004870659440704)) (node (node (lf 12416508041) (lf 101166210138144) (lf 12416508041) (lf 12416508041)) (lf 2023623) (lf 981894678989979720) (lf 1117019165652992084)) (node (node (lf 3557064724) (lf 8781587032269226901566) (lf 3557064724) (lf 3557064724)) (lf 16040911047) (lf 954846689523875864) (lf 138001863770180))) (node (node (node (lf 14026940557) (lf 111059801473032) (lf 14026940557) (lf 14026940557)) (lf 55531042086981) (lf 16712130743) (lf 7822338321638029361206)) (node (node (lf 10537353356) (lf 7231799298206673846292) (lf 10537353356) (lf 10537353356)) (lf 14966972619) (lf 136349643497496) (lf 954873079279550536)) (node (node (lf 393261) (lf 111063828299808) (lf 393261) (lf 393261)) (lf 6308978770) (lf 1008922873824018516) (lf 136354072608858)) (node (lf 105015642742935) (lf 2040049) (lf 900803496814116888) (lf 1130517865746268182)))) (node (node (node (node (lf 1335431) (lf 138000521838640) (lf 1335431) (lf 1335431)) (lf 16711622837) (lf 131957436235982) (lf 810733701947621404)) (node (node (lf 99516071190661) (lf 8781505937789120135176) (lf 99516071190661) (lf 99516071190661)) (lf 15503777987) (lf 17249018081) (lf 954868679756480570)) (node (node (lf 1351717) (lf 8191291198819703324692) (lf 1351717) (lf 1351717)) (lf 8855446076609906966672) (lf 131953475846196) (lf 1117024662405906504)) (node (node (lf 1450033) (lf 936853187506864190) (lf 1450033) (lf 1450033)) (lf 6510329888) (lf 15301689444) (lf 136354877751398))) (node (node (node (lf 1237127) (lf 1103496271203270726) (lf 1237127) (lf 1237127)) (lf 105565935485086) (lf 17248952529) (lf 864790091615698996)) (node (node (lf 12282175639) (lf 882787999732498454) (lf 12282175639) (lf 12282175639)) (lf 120410416455883) (lf 3277079) (lf 136354743484474)) (node (node (lf 1368103) (lf 7674728322658879438870) (lf 1368103) (lf 1368103)) (lf 5704925204) (lf 2031674) (lf 8855419056655101018196)) (node (node (lf 3691421747) (lf 1071965575314260038) (lf 3691421747) (lf 3691421747)) (lf 6778798148) (lf 16107159664) (lf 134702523547656))) (node (node (node (lf 1302673) (lf 8191020976244990836744) (lf 1302673) (lf 1302673)) (lf 14161584323) (lf 1859795) (lf 1035927976698921014)) (node (node (lf 86871888846994) (lf 122057200336990) (lf 86871888846994) (lf 86871888846994)) (lf 130306155323533) (lf 3187075) (lf 1117015865775882304)) (node (node (lf 1450149) (lf 855780690384781344) (lf 1450149) (lf 1450149)) (lf 1843413) (lf 109960223342664) (lf 116556689129556)) (node (lf 1098979476296319140) (lf 16175128805) (lf 7379562404179991855128) (lf 137998641659924))) (node (node (node (lf 10134659219) (lf 7305658325498614562824) (lf 10134659219) (lf 10134659219)) (lf 125908377182403) (lf 2040055) (lf 8486457137089800208438)) (node (node (lf 14966579355) (lf 101165002129428) (lf 14966579355) (lf 14966579355)) (lf 16040845519) (lf 105563585773596) (lf 8412697192288196706376)) (node (node (lf 130303739125901) (lf 999907975236206624) (lf 130303739125901) (lf 130303739125901)) (lf 122610245001371) (lf 136353670029396) (lf 1026943868799320160)) (node (lf 9076653869361651925142) (lf 7382851682) (lf 954846691000483864) (lf 16845832346)))) (node (node (node (node (lf 1597603) (lf 138003608846430) (lf 1597603) (lf 1597603)) (lf 4161232946) (lf 1080995317645164718) (lf 1117004868243521564)) (node (node (lf 117110136283269) (lf 8781532959386884407304) (lf 117110136283269) (lf 117110136283269)) (lf 40136939708425) (lf 17248821441) (lf 1008916274136809530)) (node (node (lf 12148056227) (lf 891795194289324054) (lf 12148056227) (lf 12148056227)) (lf 6107603027) (lf 12214288438) (lf 954875278302806092)) (node (node (lf 167133284139057) (lf 909831590145146928) (lf 167133284139057) (lf 167133284139057)) (lf 17248821457) (lf 16644866148) (lf 131949851967594))) (node (node (node (lf 17717329929) (lf 84671791693832) (lf 17717329929) (lf 17717329929)) (lf 35738356162593) (lf 811091) (lf 8265096207105371308084)) (node (node (lf 1253401) (lf 104463940550718) (lf 1253401) (lf 1253401)) (lf 119860593524939) (lf 3195173) (lf 16643866682)) (node (node (lf 12282355879) (lf 8191291199919214952470) (lf 12282355879) (lf 12282355879)) (lf 14295802005) (lf 119859653066816) (lf 1117015867118059604)) (node (node (lf 12148170915) (lf 909834889619603518) (lf 12148170915) (lf 12148170915)) (lf 15906676963) (lf 810731502924365848) (lf 1130512367248523272))) (node (node (node (lf 1433735) (lf 8191029983444245594120) (lf 1433735) (lf 1433735)) (lf 15235342531) (lf 2040053) (lf 8412580088802280210486)) (node (node (lf 1286173) (lf 111063426236478) (lf 1286173) (lf 1286173)) (lf 1062963875027697804) (lf 13422878792) (lf 1117019164310814784)) (node (node (lf 1450121) (lf 13557497888) (lf 1450121) (lf 1450121)) (lf 1843401) (lf 109960223506504) (lf 8486529214475047567450)) (node (lf 1098979476296204436) (lf 1974503) (lf 7527172385566955733016) (lf 138002266488852))) (node (node (node (lf 10403111059) (lf 882798994580340744) (lf 10403111059) (lf 10403111059)) (lf 125908377182341) (lf 2056411) (lf 8412724203990356328502)) (node (node (lf 35736342732825) (lf 7305658332095684329492) (lf 35736342732825) (lf 35736342732825)) (lf 62127843418185) (lf 10470015004) (lf 1117015866312753224)) (node (node (lf 1062946280693907620) (lf 882806693175001126) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1126020317460381850) (lf 14630600794) (lf 1080987064327864416)) (node (lf 106115288719541) (lf 7382851682) (lf 8855446045267516456984) (lf 16845979802)))) (node (node (node (node (lf 11074084997) (lf 1130534360165761072) (lf 11074084997) (lf 11074084997)) (lf 35738356244535) (lf 7584202800) (lf 1117024659453116444)) (node (node (lf 7822230220957885309060) (lf 936859782294929416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 43985364615176) (lf 3318163) (lf 954875276826345530)) (node (node (lf 11611185285) (lf 855785094336987158) (lf 11611185285) (lf 11611185285)) (lf 14295916691) (lf 136351656763446) (lf 8486529206778466173004)) (node (node (lf 12953460909) (lf 936853188446388286) (lf 12953460909) (lf 12953460909)) (lf 7181475939) (lf 136354877988966) (lf 1103463281693196296))) (node (node (node (lf 112710479126669) (lf 891789701160681480) (lf 112710479126669) (lf 112710479126669)) (lf 106115691389105) (lf 2007219) (lf 1026919678201331764)) (node (node (lf 18143619751945) (lf 122056126595166) (lf 18143619751945) (lf 18143619751945)) (lf 5369339972) (lf 3244337) (lf 8412616123096857378880)) (node (node (lf 11879637157) (lf 104465014407230) (lf 11879637157) (lf 11879637157)) (lf 1728663) (lf 131954281152576) (lf 1117018066141347924)) (node (node (lf 819754100241744018) (lf 8191246185913173721150) (lf 819754100241744018) (lf 819754100241744018)) (lf 9003074083391570215076) (lf 1116992773347000344) (lf 1130525561388253192))) (node (node (node (lf 1695919) (lf 999883788799164424) (lf 1695919) (lf 1695919)) (lf 1613893) (lf 8523800679) (lf 8412616117599299239990)) (node (node (lf 2147721236) (lf 114362766426192) (lf 2147721236) (lf 2147721236)) (lf 14027448519) (lf 105563317338136) (lf 918844282260521032)) (node (node (lf 11678351531) (lf 111063425597472) (lf 11678351531) (lf 11678351531)) (lf 1646745) (lf 13691076684) (lf 1026940570264436826)) (node (lf 105015777091763) (lf 1974501) (lf 8486403077401597247512) (lf 1130507970141470742))) (node (node (node (lf 46731190542357) (lf 891813890416492552) (lf 46731190542357) (lf 46731190542357)) (lf 8412670170696942895236) (lf 140754267570412) (lf 1026920779055136822)) (node (node (lf 1297071879269613592) (lf 936849887495585812) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 123709085573325) (lf 11543593004) (lf 1117018065336041544)) (node (node (lf 11879702699) (lf 104465954062398) (lf 11879702699) (lf 11879702699)) (lf 15101321423) (lf 1035951068658057312) (lf 1117019166726733924)) (node (lf 12953526455) (lf 15906676941) (lf 1117018062114816024) (lf 138001460477984))))) (node (node (node (node (node (lf 1335429) (lf 1103490771497566246) (lf 1335429) (lf 1335429)) (lf 106115288703129) (lf 69826572574827) (lf 1117024659184680984)) (node (node (lf 117110136283283) (lf 7305766411889671651336) (lf 117110136283283) (lf 117110136283283)) (lf 21878325319) (lf 69826908110910) (lf 1117024661197946934)) (node (node (lf 11476983971) (lf 909835986312675348) (lf 11476983971) (lf 11476983971)) (lf 8855446076609906966728) (lf 119858847760436) (lf 1080973869248757832)) (node (node (lf 16040452267) (lf 130854233129070) (lf 16040452267) (lf 16040452267)) (lf 1843297) (lf 16644833376) (lf 1117024664284954724))) (node (node (node (lf 13221666949) (lf 1103490773510832196) (lf 13221666949) (lf 13221666949)) (lf 106115691372703) (lf 141303419363537) (lf 1117019162968637484)) (node (node (lf 18656706583) (lf 8781650052977196253192) (lf 18656706583) (lf 18656706583)) (lf 1712329) (lf 3293449) (lf 1035951066443415610)) (node (node (lf 125906229502117) (lf 1071957876451164182) (lf 125906229502117) (lf 125906229502117)) (lf 14698569875) (lf 15301640250) (lf 1117024662674341964)) (node (node (lf 132504104607889) (lf 111063963467846) (lf 132504104607889) (lf 132504104607889)) (lf 15504007331) (lf 1032298) (lf 1130494775062216712))) (node (node (node (lf 918828892453732493) (lf 7231790284410349322248) (lf 918828892453732493) (lf 918828892453732493)) (lf 140750441873584) (lf 2056419) (lf 900819985864540214)) (node (node (lf 828746454143238280) (lf 12349423756) (lf 828746454143238280) (lf 828746454143238280)) (lf 130305886871693) (lf 3318163) (lf 8265096213702441074752)) (node (node (lf 1515687) (lf 12349423648) (lf 1515687) (lf 1515687)) (lf 1630359) (lf 1008916276754251848) (lf 1035944470984310868)) (node (node (lf 101716973740181) (lf 7674737355146901635140) (lf 101716973740181) (lf 101716973740181)) (lf 15503777959) (lf 1026904284635545624) (lf 138001997987910))) (node (node (node (lf 11879456905) (lf 936823494652723208) (lf 11879456905) (lf 11879456905)) (lf 112713432342723) (lf 2023655) (lf 1117004869988352054)) (node (node (lf 10537304204) (lf 7305586274501646270484) (lf 10537304204) (lf 10537304204)) (lf 16040714443) (lf 10201579544) (lf 8855392028460266979400)) (node (node (lf 368676) (lf 936856480001851424) (lf 368676) (lf 368676)) (lf 770139) (lf 1026937272333533268) (lf 8486529217773582450784)) (node (lf 135802505322647) (lf 1974473) (lf 8265060162915189489688) (lf 137999850618918)))) (node (node (node (node (lf 1597575) (lf 16845832362) (lf 1597575) (lf 1597575)) (lf 12953526425) (lf 131957436235950) (lf 136349911302172)) (node (node (lf 117110136316053) (lf 7305793433487435923464) (lf 117110136316053) (lf 117110136316053)) (lf 8486430125394151096454) (lf 17249018049) (lf 1026926274868150330)) (node (node (lf 55528894341157) (lf 8781587009179482718228) (lf 55528894341157) (lf 55528894341157)) (lf 8855446076609906933904) (lf 136351522545716) (lf 1080973870188331080)) (node (node (lf 62126769446957) (lf 999903582290165822) (lf 62126769446957) (lf 62126769446957)) (lf 6510215200) (lf 1080989263955099748) (lf 1117024664419172454))) (node (node (node (lf 1368199) (lf 1130517868967493702) (lf 1368199) (lf 1368199)) (lf 864796144030826654) (lf 141303419117745) (lf 900818888634728500)) (node (node (lf 12282159251) (lf 111060741881878) (lf 12282159251) (lf 12282159251)) (lf 120410282221763) (lf 3293463) (lf 125352782102586)) (node (node (lf 19730448423) (lf 8191237156723686408214) (lf 19730448423) (lf 19730448423)) (lf 46734747664404) (lf 1032250) (lf 8412724220483030745172)) (node (node (lf 3959857203) (lf 114362766786640) (lf 3959857203) (lf 3959857203)) (lf 6778798116) (lf 2031742) (lf 138001058430984))) (node (node (node (lf 1433745) (lf 8781316786604770230280) (lf 1433745) (lf 1433745)) (lf 15235326147) (lf 1859763) (lf 136351656132662)) (node (node (lf 119857371906203) (lf 130853293359214) (lf 119857371906203) (lf 119857371906203)) (lf 130305886822541) (lf 3219847) (lf 1026926275271098432)) (node (node (lf 1515685) (lf 104465953177632) (lf 1515685) (lf 1515685)) (lf 1745097) (lf 13422641224) (lf 1117024663211212884)) (node (lf 1098979476296319124) (lf 16711999717) (lf 8412580072309605793816) (lf 1103489670777962516))) (node (node (node (lf 10403094675) (lf 909818393321062408) (lf 10403094675) (lf 10403094675)) (lf 125907840344261) (lf 2105593) (lf 8855392018564662329398)) (node (node (lf 12819095703) (lf 882786895388737556) (lf 12819095703) (lf 12819095703)) (lf 8781650092566125297862) (lf 119857237147676) (lf 8855419050058031251528)) (node (node (lf 97318390243469) (lf 999913472794427424) (lf 97318390243469) (lf 97318390243469)) (lf 120410684874907) (lf 14228111444) (lf 8855473106447699329120)) (node (lf 9076626847213796245654) (lf 7382851682) (lf 8855392002071987912728) (lf 138001461231678)))) (node (node (node (node (lf 873787397950718084) (lf 138004682588270) (lf 873787397950718084) (lf 873787397950718084)) (lf 507963) (lf 131407076245678) (lf 8412724189696705167388)) (node (node (lf 7822122132367603810436) (lf 909835985507368968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 44535120453641) (lf 1157561459784024256) (lf 1080973869248479290)) (node (node (lf 125905692565667) (lf 7305649325995941199894) (lf 125905692565667) (lf 125905692565667)) (lf 1745107) (lf 105565330604086) (lf 8855392030659290234956)) (node (node (lf 11879702701) (lf 882809992917844030) (lf 11879702701) (lf 11879702701)) (lf 140752589668560) (lf 15301853284) (lf 16644030570))) (node (node (node (lf 9731907717) (lf 747674513084563464) (lf 9731907717) (lf 9731907717)) (lf 4362584112) (lf 679987) (lf 954862084163272756)) (node (node (lf 18143619768341) (lf 107762475434052) (lf 18143619768341) (lf 18143619768341)) (lf 119860459299010) (lf 3162407) (lf 136355548889146)) (node (node (lf 15503581351) (lf 13557252128) (lf 15503581351) (lf 15503581351)) (lf 1098995421161226388) (lf 123158187999296) (lf 1008922873220038740)) (node (node (lf 12148170899) (lf 7674728344649111994430) (lf 12148170899) (lf 12148170899)) (lf 15369789637) (lf 819738698957897752) (lf 138002266390536))) (node (node (node (lf 1695879) (lf 84671522406408) (lf 1695879) (lf 1695879)) (lf 14161633475) (lf 2007269) (lf 8486367065097252634678)) (node (node (lf 2147721236) (lf 936853185493598270) (lf 2147721236) (lf 2147721236)) (lf 1062962225558880396) (lf 2031751) (lf 1035933475868033088)) (node (node (lf 1515657) (lf 114361557975072) (lf 1515657) (lf 1515657)) (lf 2040033) (lf 954875280248963148) (lf 1026940568922259546)) (node (lf 1499191) (lf 2040039) (lf 7822320290746845429784) (lf 137998775877654))) (node (node (node (lf 12013756563) (lf 7305703361494888349704) (lf 12013756563) (lf 12013756563)) (lf 8412670172896167502018) (lf 2105595) (lf 1026920777712959542)) (node (node (lf 53328528777241) (lf 7674593213570546450452) (lf 53328528777241) (lf 53328528777241)) (lf 62128917192781) (lf 11543199788) (lf 8486529204579442917448)) (node (node (lf 1062946280693907596) (lf 891813892429758502) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1826911) (lf 16644784218) (lf 136354475262048)) (node (lf 12416639157) (lf 16175177957) (lf 1117015863091527704) (lf 138003608715358)))) (node (node (node (node (lf 13221568645) (lf 134703463465030) (lf 13221568645) (lf 13221568645)) (lf 69823350956091) (lf 7583957040) (lf 136349911859228)) (node (node (lf 1237015) (lf 999910177078231048) (lf 1237015) (lf 1237015)) (lf 1646791) (lf 3178761) (lf 1008922871206674490)) (node (node (lf 15369347237) (lf 882806692101259286) (lf 15369347237) (lf 15369347237)) (lf 1794259) (lf 16644489270) (lf 1117018065604477004)) (node (node (lf 11879686289) (lf 1071961177267748926) (lf 11879686289) (lf 11879686289)) (lf 7181492323) (lf 16644882534) (lf 1130484879457419272))) (node (node (node (lf 112711552835717) (lf 5534689829625983565832) (lf 112711552835717) (lf 112711552835717)) (lf 106115624272048) (lf 2056439) (lf 1035926877456089140)) (node (node (lf 10268893333) (lf 130852219617390) (lf 10268893333) (lf 10268893333)) (lf 655437) (lf 3309873) (lf 8855337980866691924032)) (node (node (lf 11208532105) (lf 101166882177072) (lf 11208532105) (lf 11208532105)) (lf 1827015) (lf 136352327852096) (lf 1026937271729553492)) (node (node (lf 1482805) (lf 8781541996272953114686) (lf 1482805) (lf 1482805)) (lf 1892455) (lf 819738703521300504) (lf 137998776762390))) (node (node (node (lf 927837191354318982) (lf 101164196823048) (lf 927837191354318982) (lf 927837191354318982)) (lf 46734412161093) (lf 8523800631) (lf 8855337975369133785142)) (node (node (lf 86322065875085) (lf 122059347820638) (lf 86322065875085) (lf 86322065875085)) (lf 14966989007) (lf 954846692946640920) (lf 8855355999663247949896)) (node (node (lf 11544125602) (lf 936853181466918944) (lf 11544125602) (lf 11544125602)) (lf 2039961) (lf 131955086458956) (lf 1117019166055645274)) (node (lf 105015777091751) (lf 2040037) (lf 900803495471939608) (lf 1130511268676403222))) (node (node (node (lf 46732801155093) (lf 936849886690279432) (lf 46732801155093) (lf 46732801155093)) (lf 8412670172896167501956) (lf 69826975227999) (lf 1117019163639726134)) (node (node (lf 1297089471455658008) (lf 7674701299961603538964) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 132505178595533) (lf 136350985674796) (lf 1026930674659786824)) (node (node (lf 12819243183) (lf 107764488945732) (lf 12819243183) (lf 12819243183)) (lf 15101321375) (lf 126458870415456) (lf 1035953267077333092)) (node (lf 12416639129) (lf 15906676909) (lf 1026904286380720152) (lf 138001997414432))))) (node (node (node (node (node (lf 1597573) (lf 1130512369261789222) (lf 1597573) (lf 1597573)) (lf 136902151184565) (lf 69826572574823) (lf 1080947481909264408)) (node (node (lf 99516339658901) (lf 7674701293364533772296) (lf 99516339658901) (lf 99516339658901)) (lf 13490512067) (lf 69826907979838) (lf 136351656689718)) (node (node (lf 12013887651) (lf 7674737328758622568468) (lf 12013887651) (lf 12013887651)) (lf 8265082710607389065360) (lf 125356405981236) (lf 136352864485448)) (node (node (lf 12819226791) (lf 882809991978319934) (lf 12819226791) (lf 12819226791)) (lf 53332689952801) (lf 15033417824) (lf 1080989263351119972))) (node (node (node (lf 13221798021) (lf 1103503967650562116) (lf 13221798021) (lf 13221798021)) (lf 105565935550638) (lf 16175177937) (lf 1117024660526858284)) (node (node (lf 10268893331) (lf 882786900220870676) (lf 10268893331) (lf 10268893331)) (lf 1646729) (lf 3162391) (lf 136354475016250)) (node (node (lf 125905692565637) (lf 7305766419586253045782) (lf 125905692565637) (lf 125905692565637)) (lf 1744981) (lf 868410) (lf 136353133084748)) (node (node (lf 8855301943827497320592) (lf 936857586492899398) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1035953273856082082) (lf 136355549077616) (lf 138000118906888))) (node (node (node (lf 918828892453707908) (lf 7305577260705321746440) (lf 918828892453707908) (lf 918828892453707908)) (lf 13356277955) (lf 2056403) (lf 954863182198292534)) (node (node (lf 120407194837147) (lf 104465014292542) (lf 120407194837147) (lf 120407194837147)) (lf 130306155323589) (lf 3285391) (lf 954868682575216704)) (node (node (lf 1368201) (lf 104465013653536) (lf 1368201) (lf 1368201)) (lf 2023575) (lf 1026930675263766600) (lf 1080980466318524500)) (node (node (lf 99517816152213) (lf 8191246189211708604484) (lf 99517816152213) (lf 99517816152213)) (lf 131407143297191) (lf 136349642866712) (lf 16845979788))) (node (node (node (lf 14026940553) (lf 828753600028393480) (lf 14026940553) (lf 14026940553)) (lf 117111747289283) (lf 16577781943) (lf 8043735279319965663286)) (node (node (lf 10671579287) (lf 7674521155976508391444) (lf 10671579287) (lf 10671579287)) (lf 14966972615) (lf 94568469331996) (lf 1117009269242888264)) (node (node (lf 97318390292621) (lf 999906875724562464) (lf 97318390292621) (lf 97318390292621)) (lf 745554) (lf 14227947604) (lf 1026943867457142880)) (node (lf 7010591510958326464662) (lf 2040009) (lf 8855355973274968883224) (lf 16845717658)))) (node (node (node (node (lf 1335443) (lf 138001998233670) (lf 1335443) (lf 1335443)) (lf 16711688377) (lf 1080995317645164718) (lf 8412580074508629049372)) (node (node (lf 99516339626117) (lf 909834885995724808) (lf 99516339626117) (lf 99516339626117)) (lf 1646665) (lf 17248952545) (lf 1035933474257109050)) (node (node (lf 160535408967717) (lf 93468824354838) (lf 160535408967717) (lf 160535408967717)) (lf 8855446076609772716176) (lf 16644472884) (lf 136352864649288)) (node (node (lf 167130062790700) (lf 1071961176328224830) (lf 167130062790700) (lf 167130062790700)) (lf 15101321425) (lf 131956697071716) (lf 136354877915238))) (node (node (node (lf 1630343) (lf 1103503967784779846) (lf 1630343) (lf 1630343)) (lf 105015575691422) (lf 9445818464107209818288) (lf 8855337974269622157364)) (node (node (lf 12282224791) (lf 11409768588) (lf 12282224791) (lf 12282224791)) (lf 981897982156300482) (lf 3244321) (lf 136354877718586)) (node (node (lf 19730841639) (lf 7674737329858134196246) (lf 19730841639) (lf 19730841639)) (lf 5704810516) (lf 900825487650652224) (lf 8486511196778003169364)) (node (node (lf 3959873587) (lf 999913478834339920) (lf 3959873587) (lf 3959873587)) (lf 55531914428452) (lf 8412417942723020161048) (lf 1130507969201946632))) (node (node (node (lf 1695889) (lf 693636815114125320) (lf 1695889) (lf 1695889)) (lf 13624729795) (lf 1728691) (lf 7379562420672666271798)) (node (node (lf 119857237680274) (lf 108864000327750) (lf 119857237680274) (lf 119857237680274)) (lf 1062963875027697860) (lf 10201653272) (lf 1117018064799170624)) (node (node (lf 1351817) (lf 107764488110112) (lf 1351817) (lf 1351817)) (lf 2040021) (lf 1080973870792310856) (lf 1080980467258097748)) (node (lf 9002839869819446395028) (lf 1892581) (lf 1116998270905221144) (lf 1103490770289606676))) (node (node (node (lf 12013707411) (lf 7674593206973476683784) (lf 12013707411) (lf 12013707411)) (lf 125908377247941) (lf 17249018041) (lf 1117009268034928694)) (node (node (lf 14966579351) (lf 891794094777696276) (lf 14966579351) (lf 14966579351)) (lf 1712209) (lf 131951865233436) (lf 8412724213885960978504)) (node (node (lf 130304007577765) (lf 891813892295540772) (lf 130304007577765) (lf 130304007577765)) (lf 1126021967331868874) (lf 123159932829786) (lf 1117019166458298464)) (node (lf 9076653869361651826838) (lf 901227) (lf 1117009266021662744) (lf 138001863884868)))) (node (node (node (node (lf 9463472261) (lf 1130507971886301232) (lf 9463472261) (lf 9463472261)) (lf 483378) (lf 62129856716849) (lf 1117015863359963164)) (node (node (lf 7822230218758660702340) (lf 7674737322161552801800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 44535120437257) (lf 3187075) (lf 136352864206906)) (node (node (lf 125906229436579) (lf 828753600967917590) (lf 125906229436579) (lf 125906229436579)) (lf 14698586323) (lf 900819990092513334) (lf 1117009269511323724)) (node (node (lf 12953460911) (lf 891817192172601406) (lf 12953460911) (lf 12953460911)) (lf 1859683) (lf 15435907174) (lf 136355549003888))) (node (node (node (lf 13490004101) (lf 101164466110472) (lf 13490004101) (lf 13490004101)) (lf 4362584096) (lf 2023669) (lf 981883681927544884)) (node (node (lf 13745439023113) (lf 108861987061830) (lf 13745439023113) (lf 13745439023113)) (lf 119860593516738) (lf 3309863) (lf 16644030522)) (node (node (lf 15503646887) (lf 93469629693990) (lf 15503646887) (lf 15503646887)) (lf 1827027) (lf 125357211287616) (lf 8486529211176512684116)) (node (node (lf 12282388643) (lf 8781532989073698357310) (lf 12282388643) (lf 12282388643)) (lf 15906676933) (lf 7084369463003828371480) (lf 1130517864806744072))) (node (node (node (lf 1433759) (lf 882790198487318536) (lf 1433759) (lf 1433759)) (lf 15235375299) (lf 2007253) (lf 1116998272918487094)) (node (node (lf 262173) (lf 999906878811783236) (lf 262173) (lf 262173)) (lf 1062963875027648652) (lf 94568200896536) (lf 136352327778368)) (node (node (lf 828759099600830600) (lf 122058139484192) (lf 828759099600830600) (lf 828759099600830600)) (lf 1843353) (lf 1026932874287022156) (lf 8855464095949909688410)) (node (lf 34638307581975) (lf 1892553) (lf 8265042148516679974936) (lf 138000119021590))) (node (node (node (lf 14161240211) (lf 855785093397463048) (lf 14161240211) (lf 14161240211)) (lf 7822338331541218279556) (lf 2056429) (lf 8855464076158700388406)) (node (node (lf 53330676293661) (lf 999892585697493012) (lf 53330676293661) (lf 53330676293661)) (lf 62128917192777) (lf 105564659515436) (lf 1026930673317609544)) (node (node (lf 1062944631225090188) (lf 7231979452087373643814) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 69825498701915) (lf 14630764634) (lf 1035953265735155812)) (node (lf 101717107974297) (lf 16175177933) (lf 1026904285038542872) (lf 138004682457198)))) (node (node (node (node (lf 10000375941) (lf 16845979832) (lf 10000375941) (lf 10000375941)) (lf 69823350956087) (lf 16175194349) (lf 810742498040643628)) (node (node (lf 152835740336151) (lf 1071967771116290056) (lf 152835740336151) (lf 152835740336151)) (lf 14027399365) (lf 3211529) (lf 136353669611578)) (node (node (lf 12148056197) (lf 891813891356016662) (lf 12148056197) (lf 12148056197)) (lf 1728707) (lf 12214845494) (lf 1026932873683042380)) (node (node (lf 16174686381) (lf 891820490707484740) (lf 16174686381) (lf 16174686381)) (lf 15369789635) (lf 15436071014) (lf 1130485978969063432))) (node (node (node (lf 112711552966797) (lf 693635715602481160) (lf 112711552966797) (lf 112711552966797)) (lf 1153027620231119024) (lf 2023651) (lf 1080962874132480052)) (node (node (lf 10268893321) (lf 13557137440) (lf 10268893321) (lf 10268893321)) (lf 114912724082885) (lf 3162439) (lf 900825487046672448)) (node (node (lf 1368229) (lf 104465953931326) (lf 1368229) (lf 1368229)) (lf 2023647) (lf 12885934144) (lf 1035944469642133588)) (node (node (lf 3557179428) (lf 1071967774740168766) (lf 3557179428) (lf 3557179428)) (lf 61029808136231) (lf 864774695634288664) (lf 16845471776))) (node (node (node (lf 9731940489) (lf 882780298318970888) (lf 9731940489) (lf 9731940489)) (lf 55530505183301) (lf 16712130791) (lf 1117002670965063734)) (node (node (lf 86321998758028) (lf 130855440842862) (lf 86321998758028) (lf 86321998758028)) (lf 16040730831) (lf 1008889888475185176) (lf 1117004871196311624)) (node (node (lf 11678343330) (lf 1071961172301299744) (lf 11678343330) (lf 11678343330)) (lf 15101239449) (lf 136353133158476) (lf 1080983764853407834)) (node (lf 105015777091735) (lf 1876169) (lf 8855337958876459368472) (lf 1130512368188047382))) (node (node (node (lf 46732801187861) (lf 999900281473581064) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 69826975227967) (lf 1035927978309894198)) (node (node (lf 11476967587) (lf 7305793440084505690132) (lf 11476967587) (lf 11476967587)) (lf 114912724066449) (lf 11543756844) (lf 1035937872572366920)) (node (node (lf 16040468655) (lf 13557498026) (lf 16040468655) (lf 16040468655)) (lf 14967070927) (lf 15033253984) (lf 1080989262411546724)) (node (lf 16711622839) (lf 15906480301) (lf 1117019161626460184) (lf 16845979680))))) (node (node (node (node (node (lf 1204359) (lf 138002266636326) (lf 1204359) (lf 1204359)) (lf 12416622745) (lf 69826438324327) (lf 136349643423768)) (node (node (lf 117108525703317) (lf 8191210127429340741640) (lf 117108525703317) (lf 117108525703317)) (lf 13893165251) (lf 17249018097) (lf 900825483422728250)) (node (node (lf 15235113123) (lf 8191246162823429537812) (lf 15235113123) (lf 15235113123)) (lf 8855378520966094717072) (lf 12080463924) (lf 109959619362888)) (node (node (lf 16040583343) (lf 111063426482238) (lf 16040583343) (lf 16040583343)) (lf 6510329936) (lf 126459138850916) (lf 136354743697508))) (node (node (node (lf 1122439) (lf 138002266898502) (lf 1122439) (lf 1122439)) (lf 105565935550622) (lf 132507057660081) (lf 136350985601068)) (node (node (lf 10671562903) (lf 891794099475628052) (lf 10671562903) (lf 10671562903)) (lf 113813212455107) (lf 3227927) (lf 1080989262411497530)) (node (node (lf 125906229436549) (lf 7305793441184017317910) (lf 125906229436549) (lf 125906229436549)) (lf 5704925252) (lf 16107044922) (lf 8486484175180238897236)) (node (node (lf 1466419) (lf 999907981276201030) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 16644964464) (lf 1130500272620437512))) (node (node (node (lf 1187975) (lf 7674512142180183867400) (lf 1187975) (lf 1187975)) (lf 13624713411) (lf 2056371) (lf 1026920777309962294)) (node (node (lf 120407060603027) (lf 13557383308) (lf 120407060603027) (lf 120407060603027)) (lf 114912724033677) (lf 3252619) (lf 8412724209487914467392)) (node (node (lf 11879620745) (lf 122057199960096) (lf 11879620745) (lf 11879620745)) (lf 1108007568218308758) (lf 1035937874518523976) (lf 136353669791828)) (node (node (lf 101716973625493) (lf 8191291225207982391364) (lf 101716973625493) (lf 101716973625493)) (lf 9076870067985174806694) (lf 83571339903000) (lf 138004682342510))) (node (node (node (lf 14027202705) (lf 7231871349203642138632) (lf 14027202705) (lf 14027202705)) (lf 125907840311491) (lf 2023607) (lf 8265096208204882935862)) (node (node (lf 12819095707) (lf 8191029990041315360788) (lf 12819095707) (lf 12819095707)) (lf 16040714439) (lf 10469457948) (lf 954873080621727816)) (node (node (lf 95119232770189) (lf 936857579513495584) (lf 95119232770189) (lf 95119232770189)) (lf 122610245066907) (lf 1080980467862077524) (lf 1117018066946654304)) (node (lf 9076653869361651925158) (lf 1117024664420122824) (lf 1117004867975086104) (lf 138000521707568)))) (node (node (node (node (lf 1597587) (lf 16845979818) (lf 1597587) (lf 1597587)) (lf 4161232946) (lf 131957436039342) (lf 1116998271173656604)) (node (node (lf 117110136348821) (lf 8191237149027105013768) (lf 117110136348821) (lf 117110136348821)) (lf 44535120453701) (lf 17248952513) (lf 136352327270458)) (node (node (lf 11611185315) (lf 101165136347158) (lf 11611185315) (lf 11611185315)) (lf 1728595) (lf 12080627764) (lf 8486457149184428113996)) (node (node (lf 167133284016172) (lf 111063023878192) (lf 167133284016172) (lf 167133284016172)) (lf 17248821471) (lf 136354743771236) (lf 136355548889194))) (node (node (node (lf 17716936713) (lf 666609719791747080) (lf 17716936713) (lf 17716936713)) (lf 1581121) (lf 974947) (lf 918833287144243252)) (node (node (lf 6715326495144419672198) (lf 12349292684) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 113263389532354) (lf 3277089) (lf 126452293746746)) (node (node (lf 161635054829607) (lf 8191246163922941165590) (lf 161635054829607) (lf 161635054829607)) (lf 14295916693) (lf 116561118134336) (lf 8855446078252865290324)) (node (node (lf 12282405043) (lf 7305793463174249873470) (lf 12282405043) (lf 12282405043)) (lf 6778552356) (lf 1116978479695626264) (lf 1103490769484300296))) (node (node (node (lf 1302663) (lf 828744803935240200) (lf 1302663) (lf 1302663)) (lf 14161600707) (lf 9224480056518695862450) (lf 7822284278442500816950)) (node (node (lf 119857371898002) (lf 13557497996) (lf 119857371898002) (lf 119857371898002)) (lf 936861435992506508) (lf 12886007872) (lf 1026926276613275712)) (node (node (lf 1515697) (lf 108863999754272) (lf 1515697) (lf 1515697)) (lf 1745049) (lf 136352864723016) (lf 136353669955668)) (node (lf 1098977826827436180) (lf 16712081639) (lf 864774699795087384) (lf 1130512368053829652))) (node (node (node (lf 14161191059) (lf 8191102041038283653128) (lf 14161191059) (lf 14161191059)) (lf 117111747289221) (lf 2039993) (lf 954863185017077814)) (node (node (lf 14966841503) (lf 936830091722489876) (lf 14966841503) (lf 14966841503)) (lf 53331750395977) (lf 136349911932956) (lf 8855446071655795523656)) (node (node (lf 792728653582860428) (lf 855785095410728998) (lf 792728653582860428) (lf 792728653582860428)) (lf 1126021967331868826) (lf 126458467762266) (lf 1035951068054077536)) (node (lf 9076653868811560468630) (lf 876642) (lf 8412724187497681911832) (lf 138001998102598)))) (node (node (node (node (lf 10000343173) (lf 138002266718256) (lf 10000343173) (lf 10000343173)) (lf 1564735) (lf 7584202832) (lf 1117019161894895644)) (node (node (lf 7822230220957683957892) (lf 8191246156226359771144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 43985364631620) (lf 3252619) (lf 109959619084346)) (node (node (lf 12148121765) (lf 7305703369191469744150) (lf 12148121765) (lf 12148121765)) (lf 14295916739) (lf 1035927978913873974) (lf 1117015866581188684)) (node (node (lf 132504104607919) (lf 111063426596926) (lf 132504104607919) (lf 132504104607919)) (lf 6913040483) (lf 131956831289446) (lf 137998105640968))) (node (node (node (lf 7379382255801213173892) (lf 882782501905924104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4362469408) (lf 2007251) (lf 1008905279691817012)) (node (node (lf 18143619768329) (lf 13557252236) (lf 18143619768329) (lf 18143619768329)) (lf 1679437) (lf 3178801) (lf 7822320312737077985344)) (node (node (lf 8486322024707295297670) (lf 12349423770) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1728711) (lf 12885770304) (lf 8855464092651374805076)) (node (node (lf 12282388627) (lf 7674737351848366751806) (lf 12282388627) (lf 12282388627)) (lf 15369543845) (lf 7379517368183718068248) (lf 1103503963624030216))) (node (node (node (lf 1695903) (lf 891797397742075912) (lf 1695903) (lf 1695903)) (lf 8338874188302428700867) (lf 2007221) (lf 7822320307239519846454)) (node (node (lf 237588) (lf 111063963107398) (lf 237588) (lf 237588)) (lf 14027448523) (lf 10201022488) (lf 8486421118188385828936)) (node (node (lf 95669055742114) (lf 130854232637472) (lf 95669055742114) (lf 95669055742114)) (lf 2040009) (lf 125358016593996) (lf 1117018066544001114)) (node (lf 4353710854812276670486) (lf 16712081637) (lf 8412616101106624823320) (lf 1130500273559961622))) (node (node (node (lf 1220629) (lf 882806691161735176) (lf 1220629) (lf 1220629)) (lf 8412634141899923931268) (lf 2105581) (lf 1117018064128081974)) (node (node (lf 53330676293657) (lf 891813891221798932) (lf 53330676293657) (lf 53330676293657)) (lf 114912858317001) (lf 123156845821996) (lf 8855464086054305038408)) (node (node (lf 1062946280693858444) (lf 7674737338654227218470) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101321435) (lf 1026943869403299936) (lf 8855473108646722584676)) (node (lf 136901614297269) (lf 16175177901) (lf 8855464059666025971736) (lf 16845717536)))) (node (node (node (node (lf 11074117765) (lf 1130511271360757822) (lf 11074117765) (lf 11074117765)) (lf 69823216705591) (lf 17248952559) (lf 8855337969871575646252)) (node (node (lf 18656460823) (lf 8191291192222633558024) (lf 18656460823) (lf 18656460823)) (lf 1646789) (lf 3227913) (lf 116556688949306)) (node (node (lf 15369412773) (lf 936849887629803542) (lf 15369412773) (lf 15369412773)) (lf 1728659) (lf 12885426234) (lf 1117019165116121164)) (node (node (lf 12953460881) (lf 936856486981271620) (lf 12953460881) (lf 12953460881)) (lf 15369789603) (lf 16107044970) (lf 137999045165064))) (node (node (node (lf 774704907479523460) (lf 6124985639985762959368) (lf 774704907479523460) (lf 774704907479523460)) (lf 140750441922744) (lf 2023635) (lf 136351522308148)) (node (node (lf 10268876937) (lf 891803995080278054) (lf 10268876937) (lf 10268876937)) (lf 130306155323595) (lf 3260743) (lf 7822338327135587500096)) (node (node (lf 1450151) (lf 13557498010) (lf 1450151) (lf 1450151)) (lf 1826967) (lf 918844284206678088) (lf 8855473099850629562452)) (node (node (lf 3557179412) (lf 8191291221909447508030) (lf 3557179412) (lf 3557179412)) (lf 15504007367) (lf 900803493190123544) (lf 16845717644))) (node (node (node (lf 11879456909) (lf 891787497707929608) (lf 11879456909) (lf 11879456909)) (lf 55531042054213) (lf 2040055) (lf 900819989488533558)) (node (node (lf 10537353364) (lf 828744804740546580) (lf 10537353364) (lf 10537353364)) (lf 13893198023) (lf 1026904286984699928) (lf 8486457146985404858440)) (node (node (lf 1417261) (lf 891820483057057824) (lf 1417261) (lf 1417261)) (lf 1117015867118911640) (lf 13691240524) (lf 1117024663613866074)) (node (lf 105015642841239) (lf 16712081609) (lf 1117002668951797784) (lf 138002266505238))) (node (node (node (lf 99516071190675) (lf 1071957875511640072) (lf 99516071190675) (lf 99516071190675)) (lf 21878079559) (lf 69826438225983) (lf 1080963973644107830)) (node (node (lf 12013838499) (lf 7674728321559367811092) (lf 12013838499) (lf 12013838499)) (lf 132506252353741) (lf 12080070708) (lf 8855473093253559795784)) (node (node (lf 11745452199) (lf 114361558712400) (lf 11745452199) (lf 11745452199)) (lf 14967070879) (lf 131956428636256) (lf 136354743533668)) (node (lf 136901614297241) (lf 1080994217999302828) (lf 1080947480969691160) (lf 138002668584992))))))
set_option maxRecDepth 524288 in
private def p15254 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x50640e8153047202743d98141100e20843ce87df03aa04ac25984c9096e205c3fe8231031a057c3e0880e82cb03a40b2427d813a1eaa11cc15103b702743d941538fd202740a9879e82ff019c16c805a82cb019c16d805a825f028c097409d82fe02740b2827d03b605fe255823904fa1ef40b3409d82ca282c068827d030a08b40f081d3045208bc0bf809c83b7061411681db0fd112ae13e87f1098e11c40b280cf001a282c068879d04fa08a4116815d045e074c04e423984fa0594223843b02f608a411682390f8e07aa13ec27d09561f6a252c4a5005d09f6261827d02fe11c44f081650876111426087d10fc913063ce87e484fb11c426189e102ca09f43f788050f3a033c03584c084fb130c23889e102ca10ec222827d0f3a1f46067800f056a0b841a3427d8f7a1fd43f18a1b04fa1f4c12387ed0522285c09647bd82ca0b8c3de87d3001e1f3e11387e48987130c0bf880e89831f7426087ce89871fc43ce847102ca033c03588070fbe1f44260c1d5016a1faa25ac4c1098612d4096409d8faa02743fb427d85c21fd43f183bd04fa10ec22183c70fe611fc2ce44bd941e033a13fc49b099212f413f47d388e20ad23e4c1d50fd51ef60c1815d002211c417182b48f770cc405d835e8f6b10ec2228346813b02dc04e416580ae01540b284710fca057400887b489571eec3fc40a3896a130c25580a28f7702dc302ca030ff5129624d84c9094a027a120c0b70fd507be238843b088a27f4407416582ca015c02a847103de20040ae8011056a201a0c8c231032107be0bf881282cb1e7402a860502ca1e7407386050fb21f4c3dd8447087604a40f7847304821f5c11885128c0b1eec3ce87eb0fce02dc3e486050f791fae3f584c3096a04aa3f5c4a3005d1eee3ff80e70f3a11cc3e987d90f7609043f582310a3e087c29e47bb8f3a01540b2c7d502ca1eea3ffc0e703aa1fe405b802f0936132425280e70ff21fee05b809e8fd720540ea87d682cb05940ac47e7816a1f9a256c0e7094f05ec11440f9844e01ac071409d81f2027425384ac8fcf02e43e947e180be05ac50c417f820605fc0ae47db8fd61e743ec47c78f3a1fa20d5c1ab037d1f0e0d582148f83056c0ac800d00aa089a3dac2b50fe11e7607289fa8c0b11c403580db0199131e0c3817b02cd127e0d6821f0421063e0c7818908e620240c7849f0312059c0c38447087611cc0f580eb13e512e616e805a893f06240b384730486089409a89ec892f01ac5024495809227d20c7c495030e063c02b841307a2103a15ec02901d60af224ac18902cd0af60ee80ae83f712b4263849e82cf059c3e38807142a28440fd880082cf28543e38167142107ee238818102ba004415a8057031f08a40fc822c82cf202c50a81670fce11c40a981fb13c21f7c3d98605057a063c2008494857b12e424b849f057918160af89f9101d07ee0a98167142a1e743e381fb0f66209c24ac12d0966125424d82bd805e02dc3fe41fb82ce28543ce81fb101611d423982bd077a100420387b10c0a10b417682d70f8518163da8604857b04b4259849509360af43d8802f0f6b02dc3fd4797848e0b5215ec4b3092a12dc15e87b514021e5a3dac1670fce1ed420a818f02be27e43d242bd8966125424d8a17005e0a4c14880b70ffe11c450082bd0f811e7623887df0f3a1f741de812d142e0a4c14887e1057a1f6a405c7c710162854406880f030208a407387f0901b059c2388443087627841e3882b0302200440683bd0b2920ae23889e1088a10ec50e8228901728543e3880b1055287e02b822c9017111c21d8a2103d6202c50f4a2188e207e450f805903020ad40078a050fc9287e23889e1088a10ec1168a1d81de0d1a415c80f030205740068a050fe11f0e23889e105621f0c160882a83f7082c0fd8224904f201c1de8826943711c43f187f1077a27843f74a19803e00fa50ac0eb08e628540c08229045a07741214a0185ae280250bc4b3092a126c0184a1581d627ec3f2480b8302202a509c4b509861302500c471140128462398447087607ac404c24304491f9e40480e70fcd20263f38809044e0604507c00d02b9281e0c0815c89770b5c02d44a7898e129a24cc4990975206626484a48f8f06143e388138286202a3e3c10302b9059e3e38a0702ce20640b2881282cf059c5038475031205c40c0815d001a28143fa41678f8e281c0b38812941b13242594a0b88e2032a504c473044a08b40bd8242940f27e44094a0581ce089a501c02f094a132424d4a0185820ac24ffc39907d127f64f0834693f711c44fb49f9830205624fbc071019d27d600e803e93e7090c11449f188b2120a4f7c11f13bd089e23880ce844b089c02a822493db061c2098057045127ae05481ea93cf115c4f349e9831208ca4f3c1af039503fe07f80128347116c24241978346065c02d441d883a11e24f2c00d001e0e924f1c03901c10c360bf815686070c0c026830c93af09344eb49e185be093415a49df88ae08040e444a9809201341c04101898a12a207fc0ff0202113a4eec0690125276e16d830a93b305f420849d785be0ab24eac49108f10af612382bd05ae0ab221bc31d063e113421b81c913a7049c08a801293a3111421b89cf87fa11e218cc3170632004a4e6c18b0835272e0d68219041d2726081817f026d) (q (ReplayFast.packedGroup 6 0x28614684fb09a200b401480270016001c00080090166064440d8879123a269c52680b511ee0cc41af827901620cf419a83a707660edc227896d005e126c24e88190962028408681d3037606e205ac191004e00a403b80c30166009c016819110f200a448e80b5107906462d2829501660a34268802d005206440ec85170933249c05b895e83b306442d280b30052076405c80b7103907660168029122202d447641918b4a0a5405982f5051a00b4014800b000220f41a7819104f207620c8c191052a00b401481d9924e18144af419189f60edc1d98453074e00b4014800700121294488892f12260cf419a802f089e127425184b1093204340dd8191124a07640dc4191805a00a40c8814f122d20f626884e08b4b02cc013802d112e009c0168053009e224c42b836986d20e022c5c3fd007a0b52059c2f5016613442d2451781820cc41af43c980a2013c0e9822b147902ce1498a33091e107c14688590166145c1e4858a8a2f00ac013886f06d221aa1e4c31b0a2e0da41e4451780a2013c0168029004e228c1a383bd08ce118c1158a3d0a2d0f26268800b000220f41a7827907922134429c3bd0b312136013889c907b1344013886109c203dc29d458b851e0a4c013888c81670a34149828f004e2154014802714960cc4426802710a620f4059858a90b3014c027802707022164003804f019d28ce1478293004e28cc446c88f004e0a3c1498a4f10aa0da44464a4f80a6013c1c04a4b801600045254a33801600041468a3314970f6413c4a33851a09dc22a847909f7014c027802708e20e0426143b589f6142c085858e84ef002c00083f5076a09da2c5c34f099915de52688788acf00b42b38293052a23f22b3c02d004e211414788428ac300a40138a4a89a30d342378027001600041ed8a4f07ca09e426885430ac229442bb44d187ca002c0008a3307b609e423784d105ea0f8401385670b16294612f8876949f28cc1ed846f001600041ab827909a200b4526c293052a2672521c00b00020ed413c4a3f88b210142404a3394660d5c51f8a429497291c52588410052009c427c0b3109d292e0148a471493009c42d4a47948e02dc05c88de948f23a405a890e947f014c027838108de11c42288053008e28fc51a4a45816e2552521c02709860d5c228846f135a29060238053147f1e8c1854a3d8052009c42881d5110d28ce1ad8a32834708740d14a3b816e02e44724a39805a00a4013891d10f202dc4a74a3787f6048c405c80b039128d60148027123e21ec05b895294670e1c26e442180a6011c2104a31802a017401b4a2f809a012c209436786ce033a516c31d04aa113a515c03d07fa0b42514c467089d289e12f8a2587320ea2511c1f513cd288618d836d05160d1a50ec25d07510d861b0843107d1286e1cb83a8943306cc04181ce942f10041cd83e893530ff401e81729343268443f82911351285608b81d0942711340e4442188420c2a508c3d3026d205610f8814941f09841d44a0b87a204da0dfc3f308f106a60d481be94070c4403d832893f70e641d5436186ea0d824fcc45708f127d6188832893e7101c4f84107820a041c22749c98fd20ad2473c2030112074200cc019006d235e1cc83ac8aab00940f1453f91ae14fc12f855491af098412d85449057060402d482780e6033a410c3a108ca113a145c2df05152076473833b11c5205e02f8040902b100c4c6459d82f608b22cdc3970755165e04281ca8b2b045c0e44587891611e22bdc403090515be2c3856f0b2a15ec1b1859c8b2b0d4c2cd458788e2166c22885950b0e165a2cac59d086616522c3c4870b0e11e2184c06106110a2e126828a902711c423c427b890e11e2139c273000a09ea406c061008106f60d481bc9017112c1dc4809862a0cca403c21b0425201609181ce900300f407147ff88ce0d1a0f4c46703d11ff608f81d08ff7123423c47f984da0ee23fbc467015207a2219c40307d90d8e1ba8362842b10cc10a47f5891e068412147f3830208a20afc45302bd1fc624784788fdf03dc1c547ed873e0e7400947eb862a0db23f4c31b06dd10d621a84788fcf023c0e747e58316058206bc07d01ad1f8e22984788fbf115423c47dd833208f23edc2f30575035607a80d48b0f0fcc2c385950fb30e641f747d786220d923cbc2b10f2e0ad23e8c8dd077a235a1bec37d0f8f0c6c1b647bd81ca01c406447b987fa0b4a3d9c04d0096103a3d8c07301911eb618d837706d91eae01e80e08f4f0944127844e8f4b0b64145442b835e0722213c02901d6016a076c0ed015d0926215842708f10266049809900da07220f1c24904f1077e0f181df089d07ee0fd80fa8f4710a421284788f3f06b4108409781a2025a3cdc0eb00d301a405744cb830e08a2262c3b704f1092e12282788493092c124844e83db061c11541e583ca11040f6428194260a020f7c37303dd05fe016817e85730bcc15c44af898a12ba258c4cb0961073622b81cc839f115c0e74137805604da1b7c47106dd0dc6238837086db11c41b6428b805a0a2a057c029015d00de01380368773114c1dc433388aa0cca0e5c4570395074622b81d08393115c0e444c980562722261c09d0f71130604e87b0896f02743d344b3813a1e92255c09d0f450b6e04e879a847302743cf418d813a1eb20afc3f908f1) (ReplayFast.packedGroup 6 0x11e2120c09d018209d20ecc0530296011c146830501f603440ec8053008e0c1401682410936240a120c09d03a703040fd414b837203ec14a80d1013a002c04b8373051a0144027802d00522694482892d04ee0304237814b03a60d7c19780a1068e0ee4231846707ce1fc41158967136e075412041d3805200b44968051009e259c1c980b7048212443e481d3045626da0dcc27901f60a54068800b051a00b40dc815f134503ee068800b012e00b44ce88fd01f60a5c4af802d133a23f40608029124e02dc16d4297805a270c0608029124e12941c280b709b903ee06882ed052d034619a835d01620a4c148800b01a20d74148800b005203ec47080b711d503ee19a839101f60d740588291013a002c1c183870692128a1c3c29100160d7405b828d02be25821c1c02904ea0b24454433586ba02c41498291013a002c1468029066a0e0c05b81fb12510e0e4b181fb80a6011c0fd830a86bb0a4c148800b051a00b4015802706ba06e44b8838308422684059c3bd01650e0e1aa82da86bb0a3400582910526133406083550669034606888fe83f707ec3d14335813a0edc52088fe85b70d4c27040fb85260a44005828d00a6011c01682db01f603041aa830503710b6e04e8053008e0edc47f83070852043445240fb85260a4404e800b051a00a4080899f125211bc1c3896281a30a4c148800b005224a4003800107060d2404980d101f6258a080c1fb00a6011c080400b801609e623784d283db0f9c1dd80b2814300b40148449087a0d1a017c405043a27c2005c28d0142014c023800b000200bc0f6833504f20b6c013827d067b0e4423c4335866223a401488df004e210405b80b581861332017c02d004e00bc198884111ee0a4c47c402f804e00a4017887b123e28d43028952805f025c017828d0002009c1b9802d0052001c1498841016a216c1c2833d06aa0cd404a433d804e09f452180a108f211ac2c0402f812e00b447b89a5129e0e14013802d10f228e4017894e866b0724162c44d050711041a3427790520a5441141c1821607020f6c053008e0b1413b830682d300b401588be825708c4267410d80022034051c3f708f10286005800108aa114c13c409785060a3404b80a1071a0e4405141018f460c1a051c02709861edc23c802702be226a050c097050607b4146802b0052009c05081010986227c43e886f10a20a3c060888f06620cf425184910792028c095410183da0a0c04b80a1051a009c1c7810d051e05a4060835d04fa1ea4080887682d30cd419e802710e20144013800902ae05a441b433d8662290a19ac051004e002413a815d096507ee003800108ae07ea13ac9f9000e00043ef809483f7115404a410d812e0a0c1bb810c838714fc2a9825d0ac50436013805300160ad444c40a1804e025c0168897066a025c013802d10f211bc1418897071e07b406087af09820a34003800106920cf404a856908f2070c521844f11160ec412f858e812f0a0c0f680a1012e0d24086415f80a6011c21282bf060d0436148829504b202741468053008e00b4014810d071a0e444d3892f12d220b406080b709b611e43d1825f060e0fe426f410d805a00a40038001037224b4060809312ce034407dc0b703f5025e04e828303da0284146802d001600040af838d071e09d4060835d093209e452187e2805f002c000828d04f20e9c0168007052602d44b6802f093a128425884af021a03ec0dd8096893329344cf427583da0a0c050815f071a0e3c13a84990692001c00084b484eb0274146802d0016000425284c5066209e413a80c1097d13164a98293129d12964af829312c5057e04e828d005a002c000815f094a2594262833104f212fc13a44c581822552252c391094912fe1fc84a282bf126401680070002057c4e284bf134d057e24c828d052613141c88349013a014c023815f104a1e8c23c8307059223520afc09d0016000413c815f04e913160038001138e26b425fc331018212d604980d103f707ec0174499813a0a3401680290016000424c833104f209d422983f908f20e441c784a5016e24bc1498930894b25ac1498968893300b401484a505261262252c4b5094a24a225ac38d125602dc4b244a5816e258a16dc3d9061507b616d81ed005a009c422802911c6028425284dd016e23b2252c1ed016200b401388450052129447142db83da00b401384b5120a159c3e6890705b60a341c784bf06ba040225fc027005a211401488e311da02dc47b846f09c112d601681ed120e0e34141c0a109a21602105c313066507b6141829101420a3425a81ed076e009c16d8a4083db0a4c01488e511f207b426e80b711dd07b610581ec896b0a34141829105260edc01382db069212d448489010722040225ac349076e009c16d838d11fe290c1c7847885070a0c1a984d0850702840138849004e1e6416d828d0b020d241c6838f108e159c080ca4308f1027e0148027107600ac41f802d108a108442583bd050612fc080809e81430e0c05044a3800e00044fc8094870f02dc27040a181420e1a24dc2c1114d07b601588f30052239402788ef1476090401787c903a6126c47d8a0d03da04b41de890a876f002c000845508a609e43e543b3923602dc4a641d9805a0a444d182c1119906e64d281918522267a05ac00b00021312059c4b50505))) (q (q (ReplayFast.packedGroup 6 0x1ca612380128e0300440068471019e281402b86ff8fa60502261c4530d12114c30284c28db71ad410c86848d5b086c11a4689835e28a21b7c0c506dd172e4e985c70d11158e2b185ca8d1302040e546438436190a32ac2450b8d193e19f80c28c97012c02482288c0b119c19a45ef8102004a2e3c1b10366004a0dbc2690b8d06d60da81b6814b029406180a7019d0ce61a28339089d029605280c2836f06dc00945c7811e171a2e5c68f043e1952242c21b0909171e50c81cf0362004a2d2c6b1080e1ab22c4c08f03a1161e233831f036e113a2bcc46713d515c604281d08acf08642e345658d12087c3274563843a086c325406d80da01bc227455b83fe079a2acc46f133d155e10d82b686470c8c1b745538292072215fc2bf08f1152e10087f48a7f14140e4430184c20c02296c13d03d5145e102823e8603097c36e42f986020be402d4409897e102228ac463089e040e1d081028a0f099419945058222047400944fb87ea0b5227cc31d1041137e22d84a4895f098412f86da86c30d84257877089bb0d3431944db94220552267c3f504f50bf616180e085ef0bdc17e44cd87fe11e2262c0570609130e18e89d28983081c2cb42038406165a25fc2e1056112d618e844e871303dc1c444b38e9a0dd439444b185de1fba257c4010edd11de23b8242846f03dc11b44818806116c240440993c20ac42048346885f100c20b43e988060fa42178482895702bc1a344a586ea1212251c01d00be00fa250c463089d1276130825f0db1126e23281ea89330f8431f430f861e0ca2224c00b0a290e661cc8a0e874b09541d242af85ae0aba16fc24d05be0aba214c0f501e217ba150c2a10c19109608483ae88431154409441380161542205c00b0a59102602b80ae87e7033c07042b5801a003c0ae805905690e9e02a8057074d06060c080e704510fc6203875085fb0bf402d43ef88a2122423c43ed863a004a1e4c19d02ed0ede22d821d09050ec61718183074f057400882b48737085c241438785c6103a1c1ca2d05690da63a284050e790d9e20184070dfd0d8620184070ed50d7620184070e7d0cd618f844e84f7114413d430d891a0e4a176c0e701c10b6e2288586857b10043a142bb8736101c1f8412b82561c0a0d4c07d03510ade20289f0854303cc2e542978016153a13cc0f501a509de0c1840e84eb03d41c5424184ba286a0f7c40306c107b604d81ee816b03a405a41c384021ff2065c471019a003c0658057056a039c0a04009801201440ae8007009e1f3a03ac0e900e905a60428a2282c305a40b081ed03860adc120827502d2058413b81ec848309040f6c59f03da0fcc0ec858884ef0f442b7839b07dd09d61ff83ef07360f342b7424187f60fdc0fdc7d90b1907b62cf83f709f106e62b887d7069215920b0c16902c2070c0dc87db0af906e60b48161038606e41a8854a82c3070c0b087d9086613f41fd859282c30fb40b084150575070e0e183f307f2074e2ac855b0866157a0e1c1c30aae0fd42c685890866164a0e1c1d903a60ff40e141d98216058a0e9c7d909f1070e3ec855883730bc415d416982d214241f985070fb214120b4c50702d215bc3ec83cd0a0905a650b850682bf060c206414b85d203bc1c0412d82561c0420087068257101420186fc821b1d04130871e80eb01d41b341038746004a080c1030619034603a836b019d0306083815c816b0b841b440a380e20af204fc48d0145027620480590815006e00d82a1006d025e1de812c801709e400580770ac2009c014800b00ee02d2023c4490665002e04b800b013a03440608047051a052c23781d3013e02c407dc20b06bd011e02980d1008e0a34060830b013a009c13e87a90f45030604e800b005a009c060887910ee0a3c43d40c1801602740688097005a009c23780fb018222541c285808183002c04e8169018211bc146809706e600b401480d106be0cbc1a38463020203ec0158027021a0a3c1c2886711220ef42bc410d8056009c4368853114104060298051082503ee016802710ba218c147885e81a302740058097005a009c068810110be009c42e810d0722052c07d828d08f2009c0af8860821b0a3c01388628203034404e8a4881a30274005828d005a009c068827d0f5221e443b828f10f6040441a40d1813a025c14680fb01a200b40138839004e00b4260837300a2013c08083930922053c439812b0452220a080c391020211e2068c34901a1040623b8053008e0b24086830681a3025c1b9800b013a034423b8393004e040442181b9059220ba080c0c1012e0dcc005809d01a211dc1c9814b051a009c0e18101059220da0e1c0c1012e001c000809306e6034423b8393009e06e416482bf01c21eb406741b9851a014c023830707e606e2068c09706e60284005809d01f6052c0688479072205a400380c100020d2404a81c707721234236828d03d906e614681c282d3009c2b3884682970dcc01680290f6903ee01380070002115c22a879901820252068c09d00160a34016802b004e21a4433828f10da0e44013802b0f4212ac029804708f21e8c18382c9106502761468053008e00b4015809d01a203ec14a814b12e623c44bb8803018207ec1c884790f460c1c16481688297034404e802d0372052c0ec83910482206c23c42418722027401682410f9a) (ReplayFast.packedGroup 6 0xff416d405388ae273a027c3fd007a05d2016c1090d1900ae02f81a480531b9418086f8804f000429f400b800202342f7400180020d4c005800109a20dcc2a1804f005a00a422f8347063615041ba8550800302840a7802b004e0a5c0d4828d005200043f680971471000614b802707aa000401480b68003000405081a100a627620d4c4e106b20a5a050c0a105460a5a058c3f90fed028614b80010142142c05881f90a3207542c781bd076a0f542cc839703ca0d2c2b48a0f0aba162c0d484ee83cb163c1ea859904b2286a0eac3dd052d06f614b80a1000202c40fc8519037a142a058c02b004e05541ee83d50212163c2cd859881430f741ea858f0b320004100802b004e0554084859a812b12441214009811e00243f3405187ea159a000c001009f0d5c2694009889a0cca000c00b0a9e11bc0004007807a19f2000c001089207941ac84e08003001c00080b10012013c19280950ac1013e22481e5069615a2004c56100ee00a4013802b0fda15140f2840b0012014402785690a8e150c07b890f07120dcc050830f064e146411581d50fe914ee246853a8a8f0d442244545869611260f282968827023c199844d039507962058413005200ac00581e5042e009c1ed83e507a615142a3859b021227a40aa441387c211241f2840b0826002c2a683b708061522209c3e5082511261f284488a770fdc4fc440b88160d5c29d44b5827a1f8a02ec4b500b918a63b387870f061dfc0f787568c4f1b5c387825f0e3118960248057061506d601380170369188e3128627056e188a075c0eb015d01ce3d88073009e0c842e3406780ce0c2a30ec78f0ff918260f989e68b9f03a41708227001e1f4a252c459094916ee12f8a1a8233190c34b410f821e046400945b1867e1ef43f445778b76173a039c0730199128622a84a086430aac19044dd87fa1eba24cc2070fe10c2616b830884ef0b8c13b40e581ca27da1c5c31b0ee10c9e22b868881ff008407f42b981ce20aa13ac5771349021e043863e81730b7c3f54087903218dc04382b90c5d021e193863307ca18ac40c82750c6e02e4314838b0c7a0bd43f789cd0b62021c30e438b87b618e41f2862b079e18ec1cb84dd07510c9e1ed863907ca18ac14cc25f064e10c41d4427587c218f430480b90c52206431b827505ea0f9431540b98c7e0f941ad85b1091611443e68499103218dc315834d0c6602e426e863907f211e423886410c6a0dd440140b9903218dc24c863d05ea0a641c580b906591f36317863f103218dc15cc4990c7a0d5c1a6862b0c66096c15c41bf88a606fa26ec25f09b903f607e87cc900718f440d88030c75206e51f864090330d4c31f480387a618fa03ec07d01a51e3e401878b080e1e3a401c403080a1e223fec78d0f2a10043c947f58fea21d205bc957124602dc43f47fb87f20aac13382d283c303ac0f0806886df0dfc1b747f9874605723fbc49113f11fb64a08915016e21923acc1550857061409b41f783ee10aa389c46b08f11af61cb8a0e898706bc261440f85d2103a257c4af0dc609743894655833e090a28bc48b0a2d0fb601686548007000c006809283c7008c0f1427f8432087c35e403184fe00c2037c06f07d91d4e3f681230b791c7e0fb89e68cc71c7c392802f0cc51b6e008815a8d8b081c2b846af87ea1fea1f8c75907e21d4a1e4c3f702320f22137c26f066507d63da802103e107360d781f501120732355c1af03ea1fda2bcc1af03ea15e2345c1170d1919f61fe8176847f124411f467980ce276a263c4c7045116f61fd83b88acf123c4fc442584b21092090c1210122073a188c3110ace087410f85bc855f0b044068005055d107620f841c80630a4c018440d8782103225cc06702fa12e2329c1d5025d19461c289428c9307244f380210125191e32986af043219f22e7c6790d9e086435545bb8b76194410f868a8b77087410d86468b6b194c10e821b0c910cde1a08337089d159e18885670b9d0c4618885ba8b67158c36d410d821a1de2188c5b30b69019603283108c870874321469f8cde1a7c10c86c489430c4c25047f5929602dc48c47f1822e15c2136c3f704f5011e136804705010c86007832101930dc4064836c810f021c40047e3878e0f9a183c2c100c20b5c183410b8216166a3efc13702a91f7622d821f09051f3e10687dc836b01b4009405d836a004a00ac01500b91bfe00f880c8da71bfc12381408d1b07cc21546538da61a3410f86528f9b060c0ae41c7838e090a3e5c187081d08e606582388f93012402b8306819303a406447b9946205523dbc5c7002601fc0e547ad811e279a2bdc57b042e1eb20f8c1f113cd1ed60f8842a8f5f11c44fc4025804a1ca2184c2c1061116064908a4510f9150e2c0800b06ae150a3d6c18904791ea601e87b88f4312441c9428187f21fe204bc3bd0502025a188c017006d01e618880790651181602a8057081d06d60da860480bb017402045b3843616ca3ccc0ef04511dc61b6837106fa03a402d41b784e206da176c2ed0fe51b6e36d86d48edf0c7412b44b588ce12d22e5c1270b9512de523885b109e21020c7c18f096d1dae134831706650cd623183348647031c19140f988f203e4070474582f2055a262c049098901c60728071015d1cfe07380ce892f002407080e30e0201ac24b80230282)) (q (ReplayFast.packedGroup 6 0xc841e6862913f6109203fc457038a01fa044c463040207440e4844d03660d7c04480bb01f6055411d8133062903ee0ca813f081e0f1a023c115004a0144189834f0402115c28a834101f6020c0f0804701fe07143d341e185120dc208ac02500a204541058047808e0f9a08ac34f004a080428a80fb01060244028831308ae0e240e28115027e04cc231823b03c210dc18ac0ef045904562318313069e05541e381950229009610080250f6a06bc233831506b60d3418cc4290a590c56012854b073e0f9c173c4650f69010e2ce8516804b010c01281d582920812021c201004a152c1a6835b00ba0f6c11e8199008504b6034834680870ffc16d4025825a075414580250332067c0218201119d075618a812d004a067c0ca81890a9608040a483e703a207240ea81b303620d7c04482e705f20c642a6841b0e110c6610081c908820d7c0e880bb081e0c0c30e89ab0a8621fa173c1d103aa072422080bb0362022418c844b05ce1dba05dc0bb068d0b9e17084bf06fe016a096c0250a960804096828906e206540a4813f05ce07440e4817501120d7a1b8c3a3094206cc0d8826e825b152c18a830304020f34139812c862b00940a482010a960c0c25281d0804b152c01280eb81d6082e08f83e681d708040e48155036210aa012c0250a960c0c10080eb03a2072c0e1811d04e609fc14b814b85120642075c45701d600840e2811100ff01bc1c4807f06bd03ae2318201039205542268133078608ec1af80bb068e03bc1f940258a9608041b881c307ce074408e8111027a072c0d9844b088207441a7820b004a0c5411d8297036603ac0a543718a9608041b881b1038a05542a8842b885608ea2a8c54b06e20804048829706060a24252c27f066206421b8c083012227bc1b883e687db129428b43c788c6040c1e3433386660fb2222c47113c210ec222838d14020d1c03880e0832f09240cb87a081730cec05c44098812003c15945478bee097c2f5419786f60de40cb42918aa2151c1488295136d15464d98881052626ba2a7c8b510620a444594335866a102c009414b888205d4144814b086d0fce3da822c839f03bc0e741b7811e06da183c6250606003c155830707e5153638486dd05e61bc22a4c5dd0ba20bcc2ea454791060a3c44242f18666091c28342ef85de17c417885e2825b064413f412b825a04aa283c2970a0d0bbe17782f50bc908f624583d3047915162df85b70fba1782102c2050916090a2a1c2931345109621286808a831e7c35842d585aa0ac229fc09903a10fe61fc826710150d9e0bd87c904590cf619e828d07fd0b6616c8066825b04b41b3423d8eb208f229dc18f0479146617a841a89c3006401b809103a109d62488654832309d4270819110f5145619881b784ca06da285c44b04ad0e8e22583a10746141e21681ca8a0b181c3b980f30c350d9e1b3870a89df019c12144e1949a0a3c43b44c98e16196c24f8692894b016450f44298392072c01089dc884b1e4c24f86b0824328dc198812087ef28dc091802380460742095c12b0e0d09c6003804f02f20302090c123024220143b58271052d06de0db81ca873b11c429d438b884a162217bc41304d20bda150c6670cd219bc2528664840f1df43ba802f0f01067639e871104821b820b8c19d07ee05c2004c11f001105c60b8817709921ee2023c281073a011a090ca19071616f422581208327064c21482a10d8d06de2268206801306dc004440d89161f3a18bc3170a0d0b9e173840c899706bc3244031852600c217bc2f708a9064e30685ad01ee184a011c023013105d6231844b09960a5a01dc3fd022e28542ca81b109a6026401d8177032605d2269c04f000e064e0c9815c89a3097c12e8698884b109420944cb85120f1a232c1af08ca07cc09a81eb08ae02ac27c81f88667047401181d084df10b40fc81d0840f06c4216826f052d049e201857b08310036103829700190456302840f0955003618c800d004d002604780090666049c08a437787421dba191c377064507ee0fd859e82d705ac40b44c3823a239a260c4030ef512ee2da86468017115408e811100150c8e1b7831b064612aa22ac1c903a2023414b400b80160a5c0e5405d8362017208ac11503790ed608f86c486e311541da431586260db41b8831506fe1ec2186c20708ae130404286c5088e0c3225cc49f0d4d01b60368092873f047c346439d873a0e7c21642a381ce132a0f2c1e5073a0a8a237c7a5059d11264f28586886f0c4c1a3436f86360dba18ac45508e20c54227442d8122020c00941cd823a0732205c31d07110c36071809f0d5e1bfc00a864f061909fe386865d093e1a5208cc1190c9a046413f86868233046410c86430cbd041e083815a876b0c4c1c4419b8326066c02d42c9811e18220e7c0e701420e4c16480e080bb000c0e740018002017207fc00101fd043e000810e8573000415c438b80021d4a037c00100dd040e00081028713000428a4327800212ea012c00100490c9600084b8863300043db430f80020e2a17cc0010e510bde00085ca8547000426142978002171a0dbc001036d0a3600082f88457000417b41f9800214120b2c00102c9065e000819683cb00044e941d5800210da02dc00100b5004e0008012837b000418c41a9829210b20a7c3d30bb102863e48392812f) (ReplayFast.packedGroup 6 0x9fa05fc1d103920cc405f80a70392112c223844d00be115c03f83d304ae064424982bf060502fe2268331089602fc0a580a6817f0c0c16c80bf00cd052e198814a83430b3c1458190833f0c0c11281190fea17442e985490bae09844d94199822e0f440b8406388ae006451880630096016a0cbc303096e0c4417788d2832b015402481a4819b0c4411280cd1161061e2838317008a003c0578071009213840bfc343044a0d3413f893d02cf153c12c83af0aed058e0d287de81ff069426d40bb9292257420a895a814f0d341f340958606064202fc05f06b2003203cc76100f21d3a044c149028101e603c861a80bf00341f182010112025408b81f1001a0f94084805f042e0f540b1862280bf0f941ea805f0c3a10640c4823a8113152c0068095022203fc053808102fe08841ea822308ce023c1f281c5023e08040a4852d042e003422b833f06860ce41d2809d0f8e1cfc04489e3045602ea044c61d0111052604e814902cd05fe07f8467012a07141008115827a079a053c0ff012a07141008467022a0c62044c0a713fe0222053c0a70e4105ee20084c082df27ec2cd878882db1cc438b87670d7a1db20b5c73713ea1d520a8c7230f061e2c35e874a828f186c28280d8827f0a8439684df0e4d03fe07f8201012a047c121848b02121094099c9fb008d04561a5800c81ff052404a40fb8eb627d43a040f98eb617f408a876c808f011c3c340eb8c321d2c3af80790c05037e13e844e817f0a9c12b4095801a0a9404a40a78e8e1e2435e877e812b00341f1800d040207243da81b1012a05541ea842a812b1ed400683d503120f9430e841900bf1acc341849f0f29007e220844d05360d1a006c00d003d006600c8037002e0742006c44708e6003410089df0396051c0e3401f8402007a02dc0c102dd007e006801f029a1ed200fc54b003e003402d814d0ae1016e0058005001a00dc0258049033e08b411d401f803e003422b89ef023e070c220844b036206d405f801700da00dc134819f08ee0ee200fc00d029a003422b81d10392005c220844b003e0d6c1a6806c803f072400681d1002e05140a883e702ea08ec0c3822d009202fc01b400d88ae0804006801f0f6a07d40538491012a08fc111822101be11d407c805f02d6016c14683790f41037e11f8221044602540f880810f6a115c4ea81e5032e05b413a805b06f20cf43d040a7803e003410087ad02d21ed40ea835e811b0f841af40438dfa1c0c15b8706803f0034100801f047e0d540218a0906f61e8422281da8087003400f8201047e0254248845713aa065c0e7800d0402007c04a823f02f60d5400582750086003c18e805b13de02bc1bc82870505010e0068201003e025411f817b06aa0d240058275001e0c7402d80af06f20a1c3d08347051a0c9c21e82730edd007e100800d003e111c10181cb011e0d7c0ea81c8803f007c0068499003e0034100800b022e0664008858901f5007e00f83db003e070c0068201003e0bdc042835e803f0804021801f091e090a00fc00d0402007c0e5808d0102010c1028040814b28b416783fe8083115c1f3840b0015007e021800d040203ac0428571018608ec07180a7067e007c06f822d052e029402587c705560102075c0eb008608141af40fb847a0d7a075c1b103661104021800d0402023c20982f10666037c038843701d2033c1be8201001a104c199834d0b12112c22084b504021f2c11d40438292010a058c6710d421d9440a876880a302c433a40438342080400681c90b1215c422a835f03621d140d3818907a606540cf804305b20ccc143824d06760d0c208830f0a2e085c07580fb01fe014417a855880a30144058813310e2289c1d985ea826717fc3c8875d022b0dd42c040ff8a32151c2c080510162097c25940fb92f603ec3b28361130503ee12f820f0d35010e100800d039211042c4857103a20d7c226804281d704ac20c84c8816312e43c240518cea19fc513866a8087145c3cd834701de010a006c201001a1244028853b00a20804223855280a30804006809500a20034100834906aa119c0d787b5085204e40f540518402003404a81a1001a12441008243029200341008095001a01441a48195092203ac058836707260dec1f940eb801a080410b81c9034e0d4c13f8425041e1a7451386a880a3080411f800d840209f4006402588e211d40a086d305a90036100800d06b6117c1a680250f6a06bc18c4025801a0f84006845f00a200942d88a2106fe010e0218204804b0804006834d06b6009404b80eb03aa008a075c201001a009424583ed09de117c1028517032a067c0a4859d084e07440e4849501de11344fe82ce80a30f4c006c54b00a200341cf83e680a30b9c006c00d00a20092044c77913e61e1a023c6a9093e19da010c5410d01003602380eb001a0804144802103a2072c0d981f880430034023820108ae01fc01081c502220efc19a407f87860552023c00d004a080416c804703a2072c3f081b306660b3c12681f8808f0094023800d00fe0a2c0ca81990946022408f811d04960b3c312817e81130a2c10081c901120ccc237407f8402154c0068289008e0a5c261835e801b152c023807f004a0d7c261800d0416022205dc2eb00b5022610083f907cd01fe1e88047004a08040448111023a01fc0e582970212)))) (q (q (ReplayFast.packedGroup 6 0xc00a800b048e104c04680a787c60d7a050c41f13f10236001800b0556003c04e860501420f4c02f82250b66124c04689f88143033c17e408d888e06340a681c8802b00541f08099002b017c00a808d044a050422b841c811b02341ac8003011a15c41da80a1069e09ca046c0150006002c0468595022e1134225858904ae0a7c1af40a5865a19b2046c05f044a00540a08457083a02741ea805f0926089400a81410006115c1af80090999005600a83e10131005602f8003011a165c22080850932002c1238253000a08941ac827f0b660054148880d01c5005600a80bd01ba02d41a340a1860609fc0a68190811b02341f183d501390236001800b048e104c1af808d01330f4c04e40958e9a0af43a4402f8de61bdc37d8659005e1ae2049c6df0dc61b9c35b802f0cad01fe44389b9052626fa03cc889136a0a544e04053808a014c39c40738b6600d2036c9fb075e0eac021825f072e1cf2032c6a90f061b343c385570ef101764fd83af093a067202ac61d0b6601544f887930e9e0e64392401d8d3e159410d821d0c89000e00183550039016e08c857700ca12ea012c3a9095e0adc0128a0f0c4d007600e835b0005015630e878d0da20edc33d40358d5219dc0d680348043166c46b8788803b017c00e811f021216cc099802080a7096c12f871a808b097412f8714806b083c354401d80be07440e485b3034e01dc10886a50c1609e4347400380060d4400183e5003900ce21883970652009609f8742803f03cc07886c8803b007408e811f022e0094001805f07aa0534084801f00660eac1cb85fc80670c44019401f803e072c25b81b300e202bc024803f115d007e0e2842900a5007600183e5004a14fc0e4803500be007400f837300a616e42e681a30c0d007600183e5004a14fc0e8801d00ba01141e4805f07aa01b422b81c9088211340e880250a7e0074001805d008a111c034805500b606241f283c900be124c1ee83d500e613740b6815108360bcc33186c080e7017c001802503a201dc02e853f008a00741e483d507ca16cc0758079056e03ea019c2250065011601a805f07aa0f941f1804500d2014c036c5fd0b721734303802f0c05014e11285b30fe9011602a804902c500ce0c9894a804b0d2c001c003003200cc012814d0a7d00ee095899a8047095c08183e6802f083c34e4003804a000c00b8353142a045c0118595088e0fdc0cc805f002e0114029827f0b66089401d87f5067e0284034404584fe08941c8804504fe0d0c0c84003802e0d4c00181cb0366074408e844b0882111c08f8025002e017c22b827f00e60d0c057806d04e61abc30284b480e7072c0d384b7016501b60388343015e012401f854e8007000c1a9801680cb0e5c1d4824104be134433082190d7d000e02f822500060f641e6809d009716cc30e899a8007017c13f8025044a000c022c5b30fea00ee30085ed144e17e2001c00300be0894034805502ae16cc4bc40258692005e00b8a15022e009404c801d0b2a111c226844100c6066401d83030046017c1af83d3008a02dc0c8828b119d01161a1809d060608940c8806c804b005c50a8595036210b42238117089a1104031819902420cc41a68595088e017c13f849307ce014c1448094802f009400b81d10396053408e81b3021202341af83db00be0894022807300ca00fc3f080490f66018405784b7016e0c44025829913f617a2032c08d00fe12dc057862500c901fe112831111610196046835f044a0d0c0578605032a0f4c032806d825604644cd4065844a153c0b38259075e012e0c980bb00a101161af83db011a017c1128273008a012c0cb80b68097017c11280710686153c08c88b0802f00940258017029a0262025c0250096047422b835f07b6024c22f823900da0f4c4f2404b80be02341af83db00ca02dc001845f0392008c04c844d000a007405280a700960d1c3d282d900fd012e33c89db02aa012c50840b7844a04643fa85450bba176c20185e0814f0f4c0d040a5811a0c0c0cf819105be233a032c00300be10a403481c500aa012407f402580be00940528111023a141c03281cb062e069c02283e10166017c08f814d014e12da059c311041e1712053c10900e205fa032c02508ae029c03282390f45029e0528111023a141c0a68331038a115c0a58191049a09440ed8336814b017c112802503a2072403b809103620a5c1f080a5003228c402581b507a228bc09b80a7049a2342053c96f132a02cc4cd40a5839211041f081d106620f640d8844b088e0cbc048807700be115c3d180a5094600fc0aa804b1415029613f822509f606d40d287f50522179c30385f905120cec05c824101f1009605b814d016e044408e8507001e06f408f805f004a029418b84b7008a033440482f90191029605b811f014a118c05340a5816e071408f8111023a06f405384570746037a012c507001e04241128457015e0d340c3834500ae189424a84930f76071401280a508f102de0e4844708ae1134220810703a2024403b805f044a02dc00c87b302ea0f341ed861d131a06d62b1814682eb1ecc05380bf828a05d205bc1d106620724226844103622864137844b00be089405f8281079a0f6c181809d0c3a069405b81190a9a266205bc225016e0c4417789c0834b16c41a1840904ad02fe05f814b869a) (q (ReplayFast.packedGroup 6 0xd413284fb0d1a00fc09e80398c96079a01ac1af004d00ce0d489ed022900c634680018222115c3558579015204c409c813b031e030c2248467035e017c22b81cd0d5602a43cc800100de004c1288346805f04f400f40258116279a011c6090011007e3468008803b07cc004401b81ee03c430a400980be000c10480090006082428d849f0006082429440198efe1de415d8786802f1bec38e87690bf612c436740158b9a007c307400f8b620d141c140098d6a1b544e586848007003c1f1805f0006002422b800f06a616cc112830d091a00541fa86af05fe204c0a0818d00160a9c5188796802b017c0048353002a047c13f85b3069208941398053132500560018009001e12340e48447037e16241f0805f08ae16cc357809f034e0894039801707c607242268457088e110408383e10b1209cc1808984801f00241a9800f013a017c112804a801f000c00781cb0102072408e83cd00120d4c02f83d5029a089402085b30319003e00483550006002c007805f00120d4c1e683d504fe000c1a481b30362112c0d3844d044a118c0028289078e02fc25a812903a201dc00a84d30b66007400c83470fea0dcc2dc86010902180a00cc5b3003a089404d807101da038400c876f04b20b1c017801b00fd007610786b4803711ec2d981d70149006612382af052100561a9827f04e606441c687c90259003e1ea83cd08c6002400183c10016003c1aa8322801f0d5400283530366111c22684630692003c00a8347071e0dec4fc80cf01c20b2c1618022802b06cc30280ae801f09cc03482e305610026001800b0012005402f82250006115c1f183e107a20f6413f800f004a0fd400c8259048e091402381410f460b4401c801b005e00c450d878d093e19ea00dc14d0ae2006a00cc009004a0fd400180110032017c00a83e302b6003c1ec83e104fe0f4411284570826011c4c6803304be207c3d182cd049a26bc148801d077a05144ba40338e8e1d04203874e804b000c004805f002a0f8c00783d907c209fc1e8822508ae0094123824504e605042c487a3029a00bc1c587870ef2101c3bf40318b4a1ad2017c9bb13820a4c44440258826011c0228a1b003b28943c4401987a20282007c05f07c216ca004c0250006004400a804d0db600cc02f82250012098c133802f002a009400180090066098c0db801d00be08944cd812b05320062004c01d004a000c0088015009a00cc02f822500120f9430e86db1319002600180250022005402686db0066017c112800907b6003c017c051016200bc17a841702f61b2c1038672801f007402f8225132600740078015000600cc018805f044a000c0428015025626f2018c41300be089412f899b003302541ae8368801f017c1128003082600440128015009a007436d803300120f6c007801900d207242cb8109029a01b402880b1005e0a4417a8625015e1fd42fa842f0bf50066001801500660094004801d00be089412982ab060e117c00c82910256222401889ba8033003c00c401d8066017c2d983db003a096401a401d80be000c2d983e502320f6c2bb80330826007412f8034809b045c26940358aee286c25d40338512017c0018015004a0f4c2d983d504fe089401981b707aa0f4c002800f078e0d7c09e857080670e843b783d5000a003c1838291028a0f1a012c035050a000c00a8035048a104c144805f044a093c00483db009a016c01280850282126408b85950882018c50a83db08260c0c19d836d00661bec37686f50dee07bc374403380ee01e41f889f5006500ee3ba877b0eee07bc3b140338e6a1cec2028736804b017c0018035049e09142098015010a0a2400483db009a126450a8077044a050408b85950882018c02d822506760db401d8303044a01e414c8033004a0252026c003006a0214144805f00120f6c1ff82250282115c389403580be0054112803507ca0f54025403580be089401a8141002a000c22b804d00120f6c02a8273011e11ac50a84cc80ab00d4034859500a901a6226850a80ab000c00a804d001211ac234841307b60c0c02f800f044a115c1ff881300b60154148814d14260062004c3e700120ed41af404d87a60e8404683cd04e6026409e8588806b00d41f2804c80ab046402a404d806a0f6c00182470826094c02f804d0b2a045c50a8499088e1104031830304a6091c204836f00d206440cf4055844a04ac049802f13fe26d413086d8809b00d41ed83ff00220c0c1e98003048e104c129805f001e089422b846908d6204c158805b00320164026829102c60424036802e806b091c12a8003002a02cc1ee805f08260f5401a40318062270201ac5b300aa00d2059c05f0b660894181808d0c3a26ec4e089b5051e153204cc005001e0f1a00cc003029a15c400c8049095212aa046c413079a118c25a857106bd005602f82250006005404281410132002c122808d07ea27e421182cc8133000c0058003002a0214122841301320f8402f82850b66091411283d904fe014c4d840a1822e12641f1817081330054046c28901390216126800a802b017c1128015011a050404283f50141021604c805f044a02340a08003002a124c4fc809d01660b2c05b808501c502de0018015036e002c131835e8167000c1bb800a811b005404683e10006005404684570166165c223841c8167) (ReplayFast.packedGroup 6 0x1ea417688d1003623740c1801908ba0eec45587c508a20d3432988c1078a0b1414e85550039006e0108005118e0bb44688013802a236c00b847f0091002e00b8021000a231c02c88b700ae12f2002c015002e0084028800b0f7e004c2678004802722b43df801a8017008445687bf002e114402584ad044a004c4d484610015012e0108015002e012c024c585009215d2028c017076201443f98045002a005c01088b9117622c423f804f869a013a028c017074d0056010801501d2038200ac0170042005422f84510f8a22dc4138075089e0e04463805905d20b943fc856f0fa223040a188ce809b07fc461404b9196232423f88c4807b058423c402d8f86143a00bc001005a000c01e802d00420ff4238826d0006012c0628017000a014c02888d1009a2372028c47104da00b4001802100960dac155805080a714943e1808680a311c413680030096031c228845f021e09c2025c8b7115a09dc17688bb116200f423f847d00960136201804d0a71012e29284850a6d00f62c987d90b4500b6025802d0079013602685a8807b00f42c2402d88e209b4016404f8aea1f5c2b5404d8436149a025c51f0f86000428040418b0a14cc01ec807001d00860108487008200f40e987db0a72149c01e88070b521f6c2af404986c6011e1b282150a55006e07289d708a2117c16283470036015c06840418afa15fc2198584805b074c3ed85390b52201c293402188a200840168478807f0104010803e808b0e9c15a80ce804311c40a980450f7e00843e2404582a61c04238803d0086281c0ae814100b20ac2021c1530f3a1f5440781ed0b9e2042020c489007e054c3e087bf101e28042e78392807f0004019403b87c20f6c2c64021856a0082012c02500730d4c01340358196054a019c16107dd00a63ec859107b200a42d340258066009401a857306c616aa01ac001006a1f5c1b1834d0ad500de1e5856e806b140c3e18520806700942c180098ada0d343eb8008804b0094013403182c21082017c3cf0add00b60008160804f0004013850c805310cc2d540278f8614a2012c00102c211c416d400d804a170c2e28357069a003414c85c0804b0f6c2e2400d801a176a011c12303ed00362ef85e10046122c10683d307c217640068459024d008e2f085df004611640a740238bc21724011800d0806120c10d85be80470f842ef402188e20092009c0e7104d003e35283e50d4a0f6c35286a10d220f4c351834d0b76002639880090d860f841e983db001e1caa004c731001208bc01080130e5d00861f0873080271b0c34d85570e65003e39687330e5e004c310800f0e61004e000810b0c61003e396840508b20e6c206400987a61cb2003c4610ab50016003817d0009001e00380fd1351000e1fd8453007a004c4e789d10012000c22184970236003a009c021004e11cc40087ab00d600f422980230026099c3fd87a9145a0e9c413402387b220043d5806b0046001c0bc802708e6114c18d80c0804f1eac21f80210236001c0bc8027018a00a4154819a805328ac0b2836c804f0f6401087ab100201ac011c0cf0092015c1d38a2b0722008a012c3a7044d008e51587a904d60c2a010c11b009d003e22983b908ea113a006c709001e1a4c1ad85dd001a18b401081aa801f0d4c377835b0bba1aec07b82350d260f6c37b870b04361aec006862d06b617741a686e300f6280c0e0832d0dd6187c00784ae804301ec1a686e2802704940898012803f08940a0401d82ee0924033401b945a0ab200cc2dd0821005e3f984a702e500561708380801f11c404b400b945a0aca004c4470872273a002c605064a0e1c5154003887610d2000c009000206bc22b805f08c607cc09a81e7093602b426384f90156009a000c45700020f6c104845f00060d3402f8353001600240d7860903ee0d5c007800502d200841f0831d027a07ac0f380ad0686085c325814903be08a41ca80590616064409583eb0085003e1f081e3048e0222001c00106b6007c001800108be082400c4003869a0006000800f001205a42338015014e000c1fa868d035e07cc02f82ff091a00ca007c00105920022000c00903e6005400783d9003e000400481f308ce0062007c0150012008c048868d027a0024233800307ea06bc0f9868b00be115c0f381eb0c9602b401f80350a2a131c17d800f05a5005602f801f0212047c0b780648007115c00e80030d160e7c00d83e107fe00542358812802b017c00e8003035e00540b4868d0c12006c230839f05920d5c1a983e100ee005a010c13b007200da00bc109027a01740f382170042005c15b816a804300ec3a8401b803a000c00a868d0212182403b839f0592017c00d83e3008d006e0148020803304f400d401580320d6400e800308ce0054017801a8033007400180410062006400e80030082005423381af08ae006c0fb84cb085204ec09c8449031e07a200dc003035e10a40f5401980820054014801d000600b4010401586960d3400e8003004a017c4f38077073e00641a48015008a051c00d8051072e0134025405181a6185a025c2bb0e0900a602980288043008400c404780ca011c025404d943a1c5c13c861080970eb4218839706561d02023c59b021901162e685af04f217ca00ac60f002a0362020c39f001100d64f3808301221eb423381af00be))) (q (q (ReplayFast.packedGroup 5 0x1f643e1821f003a14d40118500800b10cc002400780060094273880709d1001601383530af9000e00185a10052000e012803f000e07f40018007000a233c49f80db0e3e002a001c007000a000c0fe88cf127e25f40c089970436004a001c00708c20014001800f001a085c0fe897d020225440f38231020a1d144c7400d802224fc0ff800d12650046008818103fa25f2008c99703fe2564006c0f70019001e0028003003e0894003801109e614ac288821d130e234400a8527031626440bc802a802b121c0df85230fb21492008c0070022201c003c51f002a14f2002c019000e001428f8015893e144a002c00506e60064003801503461442003c01900060004005800709e6005c356400b8a3e1f0c280400780820064001800b0202001405a837307c20054293818b046608dc10b84d703fe001c49d81050e890066001853d09fa0f843f285a88023272c28e400b800a02d4008853d0a56002c112851d043224e2008c005016a0044005851f044a144c10f89388023001405a801100160894288821d127100461b984850436116422d8939044a03bc1148185126e24d40ee812f121900160208019000a00444648947003614f400980f71316138c01082248037006400289470036147c07b84d700420894288821d131500860ff89808037001400c80111192036c47a801b069a14bc01082250a26087c4c540218e3e0d6c280807b09b1006e0028015890a116400a401789ee13d407b835b09a9001600280148027036c00d400580320044009800501b6010c00b80210082007438f816104f60c240fe802c802f004400280db003200f41128016807b010c228871f02c209ec23c8309008211b4016c65112fd0016008801900260eec00288c5044a039c02680d11186028c3ff83570515001601080050039008610e821f0a3d0076289821b0a21004e010801d005a23140028012805b001411240218a56036c00d8212803b14ac29e88cb0546231410c80050a39006e29e852b0432147438f802c802f251400b801b13110066008800308a21f04022836b08be041a009c47f0a7a14ac10c851c8023000c009815902b6016400889c8802f0b5c18482c100c20f7c1824013802611440008153007900561e9856e802711b449b400b83fa24da002c1fd1185000e0058021000a22dc463800311a2192c15c4003800a0084001801311b9000e001800b002e008400288b701ca005446d82a311a2117c00c834706ae0c7c06784c5117a236400dc3850081006645b80e51156231c3e2801904da057a00cc3bb078a194c4604003801600140108017116e039400a88c70f8a000c1fe84cf05a2) (ReplayFast.packedGroup 3 0x160028007008e15d2004c34d004d001e0038005004e0024013800503720aec01b8433057600bc0fd4007800a000c00384f106c613aa003c005004e013c06a8005004a0d8c2984005800a001c0058005004e009429e800d091203542c2400d800a009429e800b037600342c280f5006201f42b5400d8376009c00180350065002e002800309e1001e000850e800b009c002800707c2167a003c005000e009c012800b002200341eb800e8023149c4038538801f03543ec8534801b00344038533073a1402006c4ff073a003a005c7c300161f64291400b800a1f0c1ec8526800b001400380d5004a009c28f853707d2)) (q (ReplayFast.packedGroup 1 0xe406a84f68017002c01387e503b200ea005c001004e0f843f285088007009400184e9000a139401387e507c213b2003c003004a13a428080d70a5d) (ReplayFast.packedGroup 0 0x40018009000d000e00180050016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15254 : (runProg 6 (evenMask 217) (s15254,get4 s15254 0) p15254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s15254 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6404 u21 21),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1431 84),Z2826,(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z472,Z6848,Z472,Z472⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5504 u60 60) u117 117)⟩,⟨⟨(R u65 Z847 65),Z7149,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2071,(R u5 Z4263 5),(R Z5701 u127 127)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7649 u21 21) u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2451 u127 127),(R Z4666 u60 60),(R (R Z5859 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6580 u37 37),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1584,(R u116 Z2910 116),Z5270⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z6877,(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,(R u116 Z1860 116),Z3355,(R Z5566 u93 93)⟩,⟨⟨Z907,(R Z7254 u28 28),Z907,Z907⟩,(R u121 Z2126 121),(R (R u5 Z4391 5) u93 93),(R (R Z5748 u60 60) u117 117)⟩,⟨⟨(R u84 Z1226 84),(R Z7747 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2547 121),(R (R (R u5 Z4715 5) u60 60) u117 117),Z5978⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6738 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1656 u80 80) u94 94),(R u121 Z2957 121),(R (R Z5414 u117 117) u127 127)⟩,⟨⟨(R u108 Z588 108),(R (R Z6965 u6 6) u37 37),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1954,Z3649,(R Z5606 u60 60)⟩,⟨⟨(R u84 Z1004 84),(R (R Z7413 u28 28) u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 (R u107 Z2223 107) 108),Z4482,(R Z5781 u60 60)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7790,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2645 116),(R Z4816 u93 93),(R Z6072 u6 6)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z6787 u37 37) u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1729,(R u121 Z3048 121),Z5454⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z7045,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u71 Z2018 71),(R Z4042 u60 60),(R Z5668 u117 117)⟩,⟨⟨(R (R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54) u150 150),(R (R Z7462 u37 37) u80 80),(R (R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54) u150 150),(R (R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54) u150 150)⟩,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z4562,(R (R Z5837 u60 60) u127 127)⟩,⟨Z1384,(R u116 (R u84 Z2710 84) 116),(R Z4848 u127 127),Z6216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6452 u21 21),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1435 84),(R (R Z2872 u117 117) u127 127),(R Z4948 u117 117)⟩,⟨⟨Z480,Z6855,Z480,Z480⟩,(R u107 Z1805 107),(R u126 Z3302 126),(R Z5511 u93 93)⟩,⟨⟨Z864,Z7164,Z864,Z864⟩,Z2080,(R u5 Z4303 5),(R Z5705 u60 60)⟩,⟨⟨Z1182,(R Z7655 u21 21),Z1182,Z1182⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R u5 Z4679 5) u117 117),(R (R Z5864 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6634,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1603 u93 93) u127 127),(R u116 Z2921 116),(R Z5348 u117 117)⟩,⟨⟨(R u107 Z529 107),(R Z6909 u6 6),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1899,Z3427,(R (R Z5575 u60 60) u93 93)⟩,⟨⟨Z917,Z7267,Z917,Z917⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R u5 Z4415 5) u60 60) u93 93),Z5765⟩,⟨⟨(R u57 Z1239 57),(R Z7753 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R u5 Z4727 5) u127 127),(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6745,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1694 65),(R u121 Z2961 121),(R Z5426 u93 93)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6979 u6 6) u21 21),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1966,Z3866,(R Z5636 u60 60)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z7435 u80 80),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u108 (R u107 Z2269 107) 108),(R Z4498 u117 117),(R (R Z5785 u117 117) u127 127)⟩,⟨(R Z1336 u94 94),(R u116 Z2693 116),Z4826,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z6811,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1746,(R u116 (R u108 Z3105 108) 116),Z5468⟩,⟨⟨(R u71 Z746 71),(R (R Z7072 u28 28) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2023 71),(R u5 Z4071 5),Z5681⟩,⟨⟨Z1112,(R Z7471 u80 80),Z1112,Z1112⟩,Z2336,(R Z4582 u60 60),(R Z5842 u127 127)⟩,⟨Z1390,(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R Z4864 u117 117),(R (R Z6256 u13 13) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6484 u21 21),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z2876 u127 127),(R Z5010 u60 60)⟩,⟨⟨Z486,Z6862,Z486,Z486⟩,Z1822,(R u126 Z3306 126),(R Z5525 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z7195 u80 80),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u57 Z2089 57),(R (R u5 Z4315 5) u93 93),(R Z5713 u117 117)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z7699 u37 37),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R u108 Z2497 108),(R (R u5 Z4687 5) u60 60),(R (R Z5870 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R Z6715 u6 6) u13 13),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,Z1614,(R u57 Z2945 57),Z5375⟩,⟨⟨Z546,(R (R Z6923 u6 6) u13 13),Z546,Z546⟩,(R (R Z1921 u69 69) u117 117),Z3489,(R (R (R Z5582 u60 60) u93 93) u117 117)⟩,⟨⟨(R u84 Z948 84),Z7284,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u108 Z2177 108),(R u5 Z4439 5),(R Z5772 u60 60)⟩,⟨⟨(R u121 Z1270 121),(R Z7770 u37 37),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u116 Z2587 116),(R Z4795 u117 117),Z6004⟩⟩,⟨⟨⟨(R u71 Z328 71),Z6761,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1701 65),(R u126 (R u121 Z2992 121) 126),Z5437⟩,⟨⟨Z652,(R (R Z7003 u6 6) u37 37),Z652,Z652⟩,(R Z1974 u110 110),(R u5 Z3927 5),(R Z5645 u60 60)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z7447 u28 28) u37 37) u80 80),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u108 (R u107 Z2273 107) 108),(R Z4510 u127 127),Z5823⟩,⟨(R Z1340 u94 94),(R u116 (R u84 Z2699 84) 116),Z4838,(R Z6148 u37 37)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6821 u21 21),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1758,(R u126 (R u121 Z3156 121) 126),Z5488⟩,⟨⟨Z770,Z7100,Z770,Z770⟩,Z2042,(R (R u5 Z4119 5) u127 127),(R Z5691 u60 60)⟩,⟨⟨(R Z1124 u94 94),(R Z7589 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2346 u110 110),(R (R u5 Z4635 5) u117 117),(R Z5851 u127 127)⟩,⟨Z1421,(R (R (R (R Z2745 u21 21) u37 37) u61 61) u181 181),Z4886,(R (R Z6272 u13 13) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6532,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1554,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5054 u60 60)⟩,⟨⟨Z492,(R Z6869 u37 37),Z492,Z492⟩,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3326,(R Z5532 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z7248 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u121 Z2119 121),(R Z4362 u60 60),Z5738⟩,⟨⟨(R u84 Z1219 84),(R Z7736 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u57 Z2512 57),(R Z4702 u60 60),Z5958⟩⟩,⟨⟨⟨Z288,(R Z6724 u6 6),Z288,Z288⟩,Z1637,(R u121 Z2953 121),(R Z5404 u117 117)⟩,⟨⟨Z557,(R (R Z6929 u6 6) u13 13),Z557,Z557⟩,(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),Z3547,Z5592⟩,⟨⟨(R u84 Z997 84),(R (R Z7334 u13 13) u21 21),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u108 (R u107 Z2219 107) 108),(R u5 Z4459 5),(R Z5777 u60 60)⟩,⟨⟨(R Z1282 u93 93),Z7779,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2611,(R Z4811 u60 60),Z6020⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6776 u13 13),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1712,(R u57 Z3029 57),Z5448⟩,⟨⟨(R (R (R (R Z678 u6 6) u30 30) u46 46) u142 142),(R (R Z7022 u6 6) u37 37),(R (R (R (R Z678 u6 6) u30 30) u46 46) u142 142),(R (R (R (R Z678 u6 6) u30 30) u46 46) u142 142)⟩,(R u71 Z2010 71),(R u5 Z3999 5),(R Z5659 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z7455 u37 37) u80 80),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u108 (R u107 Z2277 107) 108),(R (R u5 Z4539 5) u117 117),(R Z5827 u127 127)⟩,⟨Z1368,(R u116 (R u84 Z2705 84) 116),Z4844,Z6200⟩⟩,⟨⟨⟨Z453,(R Z6841 u28 28),Z453,Z453⟩,Z1762,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5498 u127 127)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z7132 u28 28),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,Z2058,(R (R u5 Z4239 5) u117 117),(R Z5696 u60 60)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7643 u21 21) u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2432 107),Z4654,(R Z5855 u60 60)⟩,⟨(R u84 Z1425 84),(R u126 Z2815 126),(R Z4892 u60 60),(R Z6316 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6422,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1432,Z2827,(R Z4901 u60 60)⟩,⟨⟨Z476,Z6849,Z476,Z476⟩,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5506 u60 60)⟩,⟨⟨(R u65 Z849 65),(R Z7152 u37 37),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2077,(R u5 Z4283 5),(R Z5702 u117 117)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7651 u21 21) u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2454,(R (R u5 Z4667 5) u60 60),(R Z5860 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6602,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1585,Z2912,(R Z5305 u60 60)⟩,⟨⟨(R (R (R (R Z519 u3 3) u9 9) u15 15) u43 43),Z6882,(R (R (R (R Z519 u3 3) u9 9) u15 15) u43 43),(R (R (R (R Z519 u3 3) u9 9) u15 15) u43 43)⟩,(R u116 (R u108 Z1861 108) 116),Z3357,(R Z5567 u93 93)⟩,⟨⟨Z908,(R Z7256 u28 28),Z908,Z908⟩,(R u121 Z2128 121),(R (R u5 Z4399 5) u93 93),(R Z5750 u60 60)⟩,⟨⟨Z1228,(R (R Z7748 u28 28) u37 37),Z1228,Z1228⟩,(R u121 Z2548 121),(R (R (R u5 Z4719 5) u117 117) u127 127),Z5980⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6740,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1658 u80 80) u94 94),(R u121 Z2958 121),(R Z5419 u93 93)⟩,⟨⟨(R Z593 u80 80),(R (R (R Z6972 u6 6) u21 21) u28 28),(R Z593 u80 80),(R Z593 u80 80)⟩,Z1960,Z3756,Z5610⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z7424 u21 21) u28 28) u80 80),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u108 (R u107 Z2224 107) 108),Z4486,(R Z5782 u127 127)⟩,⟨⟨Z1317,Z7798,Z1317,Z1317⟩,(R u116 Z2649 116),(R Z4820 u93 93),(R Z6076 u6 6)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z6788 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1739,(R u121 (R u107 Z3058 107) 121),(R Z5462 u60 60)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z7046,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u71 Z2019 71),(R (R u5 Z4047 5) u127 127),Z5669⟩,⟨⟨(R (R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54) u150 150),(R Z7463 u80 80),(R (R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54) u150 150),(R (R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54) u150 150)⟩,(R (R (R (R (R Z2319 u13 13) u37 37) u46 46) u61 61) u173 173),Z4566,Z5838⟩,⟨Z1386,(R u116 (R u84 Z2711 84) 116),Z4852,(R Z6244 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6456 u21 21) u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1437 84),(R (R Z2873 u117 117) u127 127),(R (R Z4977 u60 60) u93 93)⟩,⟨⟨Z482,Z6856,Z482,Z482⟩,Z1814,(R u126 Z3303 126),(R Z5515 u93 93)⟩,⟨⟨Z882,Z7166,Z882,Z882⟩,Z2081,(R Z4306 u60 60),(R Z5706 u127 127)⟩,⟨⟨Z1197,(R Z7657 u21 21),Z1197,Z1197⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z4682,(R Z5866 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6636,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1604 u127 127),Z2924,(R Z5359 u117 117)⟩,⟨⟨(R u107 Z535 107),(R (R Z6911 u6 6) u37 37),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1902,Z3428,(R (R Z5576 u93 93) u127 127)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),Z7269,(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R u5 Z4419 5) u93 93) u127 127),Z5768⟩,⟨⟨(R u57 Z1242 57),(R (R Z7754 u28 28) u37 37),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R u5 Z4731 5) u60 60) u127 127),(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6747,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1695 65),(R u121 Z2962 121),(R (R Z5429 u60 60) u93 93)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6981 u6 6) u21 21),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1969,Z3868,(R Z5639 u117 117)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z7444 u28 28) u80 80),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u108 (R u107 Z2270 107) 108),(R (R u5 Z4499 5) u117 117),(R Z5786 u60 60)⟩,⟨(R Z1337 u94 94),(R u116 Z2694 116),Z4832,Z6138⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6812 u37 37),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1750,(R u116 (R u108 Z3114 108) 116),Z5470⟩,⟨⟨(R u71 Z748 71),(R Z7074 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2024,(R u5 Z4091 5),Z5684⟩,⟨⟨Z1114,(R Z7480 u80 80),Z1114,Z1114⟩,Z2339,(R (R u5 Z4587 5) u127 127),Z5844⟩,⟨Z1391,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z4865,(R Z6260 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z6492 u21 21),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61) u157 157),(R (R Z2877 u117 117) u127 127),Z5036⟩,⟨⟨Z488,(R Z6863 u37 37),Z488,Z488⟩,Z1825,(R Z3315 u127 127),(R Z5529 u93 93)⟩,⟨⟨Z897,Z7208,Z897,Z897⟩,(R u121 (R u107 Z2112 107) 121),(R u5 Z4319 5),Z5714⟩,⟨⟨(R u84 Z1209 84),(R Z7733 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2504 u80 80) u110 110),(R (R u5 Z4691 5) u127 127),(R (R (R Z5871 u60 60) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z6718 u6 6),(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2947 57),(R Z5378 u117 117)⟩,⟨⟨Z547,(R (R Z6924 u6 6) u13 13),Z547,Z547⟩,(R (R Z1922 u69 69) u117 117),Z3498,(R (R Z5584 u60 60) u93 93)⟩,⟨⟨(R u84 Z950 84),(R (R (R Z7301 u13 13) u37 37) u80 80),(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2187 u110 110),(R u5 Z4443 5),(R Z5773 u127 127)⟩,⟨⟨(R u121 Z1271 121),Z7771,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u116 Z2589 116),(R Z4799 u93 93),(R Z6008 u37 37)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z6764 u13 13) u80 80),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1703 65),(R u126 (R u121 Z2996 121) 126),Z5438⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z7004 u6 6),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,(R Z1975 u110 110),(R (R u5 Z3967 5) u60 60),(R Z5646 u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z7448 u28 28) u80 80),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u108 (R u107 Z2274 107) 108),Z4514,(R Z5824 u117 117)⟩,⟨Z1341,(R u116 (R u84 Z2701 84) 116),Z4839,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6832,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1759,(R u126 Z3195 126),(R Z5495 u117 117)⟩,⟨⟨Z771,Z7102,Z771,Z771⟩,Z2044,(R (R u5 Z4199 5) u93 93),Z5693⟩,⟨⟨(R Z1126 u94 94),(R Z7590 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2401,(R (R u5 Z4643 5) u60 60),(R (R Z5852 u60 60) u127 127)⟩,⟨(R u84 Z1422 84),(R u126 Z2809 126),(R Z4887 u60 60),(R Z6284 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6542 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1557,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z5056 u60 60) u127 127)⟩,⟨⟨Z493,(R Z6871 u37 37),Z493,Z493⟩,(R u116 (R u108 Z1852 108) 116),Z3351,(R Z5544 u93 93)⟩,⟨⟨(R u84 Z903 84),(R Z7249 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 (R u107 Z2121 107) 121),(R (R u5 Z4363 5) u60 60),(R Z5741 u60 60)⟩,⟨⟨(R u84 Z1220 84),(R Z7740 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u57 Z2518 57),(R (R u5 Z4703 5) u60 60),Z5960⟩⟩,⟨⟨⟨Z292,Z6731,Z292,Z292⟩,(R (R Z1653 u80 80) u94 94),(R u121 Z2954 121),(R Z5408 u117 117)⟩,⟨⟨(R u108 Z576 108),(R (R Z6931 u6 6) u13 13),(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54) u166 166),Z3550,Z5595⟩,⟨⟨(R u84 Z999 84),(R (R Z7343 u13 13) u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u108 (R u107 Z2220 107) 108),(R Z4462 u60 60),(R Z5778 u127 127)⟩,⟨⟨Z1288,Z7781,Z1288,Z1288⟩,Z2613,(R Z4812 u127 127),(R Z6036 u6 6)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z6783 u28 28) u80 80),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1723,(R u57 Z3031 57),Z5451⟩,⟨⟨Z683,(R (R Z7024 u6 6) u37 37),Z683,Z683⟩,(R u71 Z2012 71),Z4010,Z5660⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z7456 u80 80),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u108 (R u107 Z2278 107) 108),(R u5 Z4543 5),(R Z5830 u60 60)⟩,⟨Z1372,(R u116 (R u84 Z2707 84) 116),(R Z4845 u117 117),Z6204⟩⟩,⟨⟨⟨Z456,(R Z6843 u28 28),Z456,Z456⟩,Z1764,Z3228,(R Z5501 u60 60)⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z7140,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,Z2059,(R Z4246 u60 60),(R Z5697 u127 127)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7644 u21 21) u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2434 107),(R u5 Z4655 5),(R Z5856 u127 127)⟩,⟨(R u84 Z1428 84),(R u126 Z2816 126),(R Z4893 u127 127),(R Z6324 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6424,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1433,Z2830,(R Z4902 u127 127)⟩,⟨⟨Z478,Z6851,Z478,Z478⟩,(R u107 Z1793 107),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5508 u60 60) u127 127)⟩,⟨⟨(R u65 Z854 65),Z7153,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2078,(R u5 Z4291 5),(R (R Z5703 u60 60) u117 117)⟩,⟨⟨(R u71 Z1172 71),(R Z7652 u21 21),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2463,(R (R u5 Z4671 5) u127 127),(R Z5861 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6618,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1601 u93 93) u127 127),(R u116 Z2916 116),(R Z5310 u60 60)⟩,⟨⟨(R u107 Z523 107),(R Z6893 u6 6),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u116 (R u108 Z1864 108) 116),Z3422,(R (R Z5570 u60 60) u93 93)⟩,⟨⟨Z909,Z7258,Z909,Z909⟩,Z2136,(R (R (R u5 Z4407 5) u93 93) u117 117),(R (R Z5752 u60 60) u127 127)⟩,⟨⟨Z1232,(R Z7749 u28 28),Z1232,Z1232⟩,(R Z2556 u117 117),(R Z4722 u60 60),(R Z5984 u21 21)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6741,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u65 Z1689 65),(R u121 Z2959 121),(R Z5421 u93 93)⟩,⟨⟨Z629,(R (R Z6973 u6 6) u21 21),Z629,Z629⟩,Z1962,Z3823,(R Z5616 u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z7425 u21 21) u80 80),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u108 (R u107 Z2225 107) 108),Z4490,(R Z5783 u117 117)⟩,⟨⟨Z1322,Z7800,Z1322,Z1322⟩,Z2658,(R (R Z4824 u60 60) u93 93),(R (R Z6080 u6 6) u37 37)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z6808 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1743,(R u121 Z3059 121),Z5465⟩,⟨⟨(R u71 Z742 71),Z7048,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2021 71),(R u5 Z4055 5),(R Z5670 u60 60)⟩,⟨⟨Z1105,(R Z7465 u80 80),Z1105,Z1105⟩,(R (R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61) u173 173),(R (R u5 Z4575 5) u117 117),(R Z5839 u117 117)⟩,⟨Z1388,(R u116 (R u84 Z2712 84) 116),Z4856,(R (R Z6248 u13 13) u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6468 u21 21),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1438 84),(R Z2874 u117 117),Z4985⟩,⟨⟨Z483,(R Z6857 u37 37),Z483,Z483⟩,Z1818,(R u126 Z3304 126),(R Z5516 u93 93)⟩,⟨⟨(R (R (R Z888 u2 2) u17 17) u20 20),(R (R Z7176 u13 13) u21 21),(R (R (R Z888 u2 2) u17 17) u20 20),(R (R (R Z888 u2 2) u17 17) u20 20)⟩,Z2082,(R (R u5 Z4307 5) u60 60),(R (R Z5707 u60 60) u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z7659 u21 21),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u108 Z2485 108),(R u5 Z4683 5),(R (R Z5868 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1605 u93 93) u127 127),Z2928,Z5360⟩,⟨⟨(R u107 Z538 107),(R (R (R Z6920 u6 6) u13 13) u21 21),(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1919 u69 69),Z3471,(R (R Z5579 u60 60) u93 93)⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),Z7273,(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z4422,Z5769⟩,⟨⟨(R u57 Z1248 57),(R Z7760 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4745,Z5996⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6748 u13 13),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1698 65),(R u121 Z2963 121),Z5431⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z6994 u6 6) u28 28),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R Z1971 u110 110),(R u5 Z3895 5),(R Z5641 u60 60)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z7445 u28 28) u80 80),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u108 (R u107 Z2271 107) 108),Z4502,(R Z5787 u127 127)⟩,⟨Z1338,(R u116 (R u84 Z2696 84) 116),(R Z4836 u60 60),Z6142⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6813,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1755,(R u108 Z3116 108),(R Z5471 u60 60)⟩,⟨⟨(R u71 Z749 71),(R Z7075 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2030,(R u5 Z4111 5),Z5687⟩,⟨⟨Z1115,(R Z7524 u28 28),Z1115,Z1115⟩,(R Z2342 u110 110),(R u5 Z4623 5),(R Z5845 u60 60)⟩,⟨Z1392,(R (R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61) u181 181),(R Z4866 u60 60),(R Z6264 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6500,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61) u157 157),Z2888,(R Z5040 u60 60)⟩,⟨⟨Z490,Z6864,Z490,Z490⟩,Z1831,Z3318,(R (R Z5530 u60 60) u93 93)⟩,⟨⟨Z899,(R Z7217 u28 28),Z899,Z899⟩,(R u121 Z2115 121),Z4322,(R Z5715 u60 60)⟩,⟨⟨(R u84 Z1213 84),(R Z7734 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2507,(R (R u5 Z4695 5) u117 117),(R (R Z5872 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6721 u6 6) u28 28),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2949 121),(R Z5393 u117 117)⟩,⟨⟨Z548,(R (R Z6925 u6 6) u13 13),Z548,Z548⟩,(R (R Z1923 u69 69) u117 117),Z3505,(R (R (R Z5586 u60 60) u93 93) u127 127)⟩,⟨⟨(R u84 Z952 84),(R (R Z7320 u13 13) u21 21),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u107 Z2216 107) 108),(R u5 Z4447 5),Z5774⟩,⟨⟨(R u121 Z1276 121),Z7775,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2598 116),Z4800,Z6012⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6771 u13 13),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1704 65),(R u126 (R u121 Z2997 121) 126),(R Z5441 u60 60)⟩,⟨⟨(R (R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46) u142 142),(R Z7013 u6 6),(R (R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46) u142 142),(R (R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46) u142 142)⟩,(R Z1976 u110 110),(R u5 Z3983 5),(R (R Z5652 u60 60) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R (R Z7450 u28 28) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u108 (R u107 Z2275 107) 108),Z4530,Z5825⟩,⟨Z1358,(R u116 (R u84 Z2702 84) 116),Z4842,(R Z6188 u21 21)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z6839 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1760,(R u126 Z3197 126),Z5496⟩,⟨⟨Z774,(R Z7115 u21 21),Z774,Z774⟩,Z2047,(R u5 Z4203 5),(R Z5694 u117 117)⟩,⟨⟨(R Z1127 u94 94),Z7597,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2404,(R (R u5 Z4647 5) u127 127),(R Z5853 u117 117)⟩,⟨Z1423,(R u126 Z2812 126),(R Z4890 u117 117),(R Z6292 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6548 u28 28) u37 37),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1560,(R u116 Z2905 116),(R Z5204 u117 117)⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),(R Z6873 u37 37),(R (R (R Z514 u3 3) u9 9) u15 15),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,(R u108 Z1855 108),Z3352,(R (R Z5549 u60 60) u93 93)⟩,⟨⟨(R u84 Z904 84),(R Z7250 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 (R u107 Z2123 107) 121),(R (R u5 Z4367 5) u127 127),(R Z5742 u127 127)⟩,⟨⟨(R u84 Z1221 84),(R Z7741 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2541 121),(R (R u5 Z4707 5) u127 127),Z5964⟩⟩,⟨⟨⟨Z293,(R Z6732 u13 13),Z293,Z293⟩,(R Z1654 u94 94),(R u121 Z2955 121),(R Z5412 u117 117)⟩,⟨⟨(R u108 Z581 108),(R (R (R Z6940 u6 6) u37 37) u80 80),(R u108 Z581 108),(R u108 Z581 108)⟩,Z1951,Z3642,(R Z5597 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7353 u13 13) u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u108 (R u107 Z2221 107) 108),(R (R u5 Z4467 5) u127 127),(R Z5779 u117 117)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7786 u37 37),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2632,(R Z4813 u93 93),(R (R Z6044 u6 6) u80 80)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6785 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1724,(R u121 Z3046 121),(R Z5452 u60 60)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z7026 u6 6) u37 37),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u71 Z2013 71),Z4022,(R Z5661 u60 60)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z7460 u80 80),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R u108 Z2281 108),(R Z4546 u60 60),(R Z5832 u117 117)⟩,⟨Z1373,(R u116 (R u84 Z2708 84) 116),Z4846,Z6208⟩⟩,⟨⟨⟨Z459,(R Z6845 u28 28),Z459,Z459⟩,Z1765,Z3229,(R Z5502 u127 127)⟩,⟨⟨(R u65 Z843 65),Z7145,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2069,(R (R u5 Z4251 5) u127 127),(R Z5698 u117 117)⟩,⟨⟨(R u71 Z1165 71),(R (R (R Z7646 u21 21) u28 28) u37 37),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2438 107),(R (R u5 Z4659 5) u117 117),(R Z5857 u117 117)⟩,⟨(R u84 Z1429 84),(R u126 Z2818 126),(R Z4896 u60 60),(R (R Z6328 u37 37) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6428 u37 37),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1434 84),Z2836,(R (R Z4903 u60 60) u127 127)⟩,⟨⟨Z479,Z6853,Z479,Z479⟩,(R u107 Z1802 107),(R u126 Z3301 126),(R Z5509 u93 93)⟩,⟨⟨(R u65 Z856 65),Z7155,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2079,(R (R u5 Z4299 5) u117 117),(R (R Z5704 u117 117) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7654 u21 21) u37 37),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R u5 Z4675 5),(R (R Z5862 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6632 u37 37),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1602 u93 93) u127 127),Z2920,(R (R Z5312 u60 60) u127 127)⟩,⟨⟨(R u107 Z526 107),(R Z6894 u6 6),(R u107 Z526 107),(R u107 Z526 107)⟩,Z1898,Z3425,(R Z5574 u93 93)⟩,⟨⟨Z910,Z7265,Z910,Z910⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R u5 Z4411 5) u93 93),Z5763⟩,⟨⟨Z1235,(R Z7751 u28 28),Z1235,Z1235⟩,Z2560,(R (R u5 Z4723 5) u60 60),Z5988⟩⟩,⟨⟨⟨(R u71 Z319 71),Z6743,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1692 65),(R u121 Z2960 121),(R Z5425 u93 93)⟩,⟨⟨Z632,(R (R (R Z6976 u6 6) u21 21) u37 37),Z632,Z632⟩,Z1963,Z3854,Z5632⟩,⟨⟨(R u84 Z1008 84),(R (R Z7431 u21 21) u80 80),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u107 Z2241 107),Z4494,(R (R Z5784 u60 60) u117 117)⟩,⟨⟨Z1328,Z7809,Z1328,Z1328⟩,Z2665,(R (R Z4825 u93 93) u127 127),(R Z6100 u6 6)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6810,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1744,(R u121 (R u107 Z3060 107) 121),Z5466⟩,⟨⟨(R u71 Z745 71),Z7050,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2022 71),(R (R u5 Z4067 5) u93 93),(R Z5671 u127 127)⟩,⟨⟨Z1108,(R Z7469 u80 80),Z1108,Z1108⟩,Z2334,Z4578,(R Z5841 u60 60)⟩,⟨Z1389,(R u116 Z2713 116),(R Z4857 u60 60),(R Z6252 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6472 u21 21) u37 37),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R Z2875 u117 117) u127 127),(R Z4989 u60 60)⟩,⟨⟨Z485,Z6860,Z485,Z485⟩,Z1819,(R u126 Z3305 126),(R (R Z5519 u60 60) u93 93)⟩,⟨⟨(R u84 Z891 84),(R (R Z7192 u28 28) u80 80),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2083,(R (R u5 Z4311 5) u127 127),Z5712⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z7691 u28 28) u37 37),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R u108 Z2486 108),(R Z4686 u60 60),(R (R Z5869 u60 60) u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z6713 u6 6),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,Z1606,(R u57 Z2939 57),(R Z5369 u117 117)⟩,⟨⟨Z540,(R (R (R Z6922 u6 6) u13 13) u28 28),Z540,Z540⟩,(R (R Z1920 u69 69) u117 117),Z3472,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨(R (R (R Z943 u3 3) u17 17) u23 23),Z7275,(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z943 u3 3) u17 17) u23 23)⟩,(R u108 Z2166 108),(R u5 Z4431 5),Z5771⟩,⟨⟨(R u121 Z1265 121),Z7769,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4749 u60 60),Z6002⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z6754 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1700 65),(R u121 Z2964 121),Z5433⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R (R Z6995 u6 6) u28 28) u37 37),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z1972 u110 110),(R u5 Z3923 5),(R Z5642 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z7446 u28 28) u80 80),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u108 (R u107 Z2272 107) 108),(R Z4506 u60 60),(R (R Z5788 u60 60) u127 127)⟩,⟨(R Z1339 u94 94),(R u116 Z2697 116),(R Z4837 u127 127),Z6144⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6815,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1756,(R u116 (R u108 Z3117 108) 116),(R Z5472 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7077 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2041,(R Z4114 u60 60),Z5690⟩,⟨⟨(R Z1123 u94 94),(R Z7588 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2344 u110 110),(R u5 Z4631 5),(R Z5846 u127 127)⟩,⟨Z1393,(R (R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61) u181 181),Z4883,(R Z6268 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6512 u37 37),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1553,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5049 u60 60)⟩,⟨⟨Z491,Z6866,Z491,Z491⟩,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3322,(R (R Z5531 u93 93) u127 127)⟩,⟨⟨(R u84 Z901 84),Z7241,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2117 121),Z4350,(R Z5736 u60 60)⟩,⟨⟨Z1217,(R (R Z7735 u28 28) u37 37),Z1217,Z1217⟩,(R u57 Z2509 57),(R u5 Z4699 5),(R Z5956 u6 6)⟩⟩,⟨⟨⟨Z189,(R Z6723 u6 6),Z189,Z189⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2952 121),(R Z5399 u117 117)⟩,⟨⟨Z551,(R (R (R Z6926 u6 6) u13 13) u37 37),Z551,Z551⟩,Z1924,Z3545,Z5588⟩,⟨⟨Z969,(R (R (R Z7333 u13 13) u21 21) u28 28),Z969,Z969⟩,(R u108 (R u107 Z2217 107) 108),(R (R u5 Z4455 5) u117 117),Z5776⟩,⟨⟨(R u121 Z1277 121),Z7777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2602 116),Z4801,Z6018⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6772 u13 13),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1706,(R u126 (R u121 Z2998 121) 126),Z5444⟩,⟨⟨(R (R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46) u142 142),(R (R Z7016 u6 6) u37 37),(R (R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46) u142 142),(R (R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46) u142 142)⟩,(R u71 Z2007 71),(R (R u5 Z3995 5) u93 93),Z5658⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z7452 u28 28) u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u108 (R u107 Z2276 107) 108),(R u5 Z4531 5),(R Z5826 u60 60)⟩,⟨(R Z1367 u155 155),(R u116 Z2703 116),Z4843,Z6192⟩⟩,⟨⟨⟨Z440,(R Z6840 u28 28),Z440,Z440⟩,Z1761,(R u126 Z3201 126),(R Z5497 u60 60)⟩,⟨⟨Z777,(R Z7130 u28 28),Z777,Z777⟩,Z2057,(R u5 Z4227 5),Z5695⟩,⟨⟨(R Z1128 u94 94),Z7613,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2428 107),Z4650,Z5854⟩,⟨Z1424,(R u126 Z2813 126),Z4891,(R (R Z6304 u21 21) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6572,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1566,(R u116 Z2909 116),Z5255⟩,⟨⟨(R (R (R (R Z515 u3 3) u9 9) u15 15) u43 43),Z6875,(R (R (R (R Z515 u3 3) u9 9) u15 15) u43 43),(R (R (R (R Z515 u3 3) u9 9) u15 15) u43 43)⟩,(R u116 (R u108 Z1858 108) 116),Z3353,(R (R Z5550 u93 93) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z7252 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u121 (R u107 Z2125 107) 121),(R (R u5 Z4371 5) u93 93),(R Z5745 u60 60)⟩,⟨⟨(R u84 Z1225 84),(R Z7743 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2542 121),(R (R u5 Z4711 5) u117 117),(R Z5968 u13 13)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6735,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1655 u80 80) u94 94),(R u121 Z2956 121),(R (R Z5413 u60 60) u117 117)⟩,⟨⟨(R u108 Z587 108),(R Z6964 u6 6),(R u108 Z587 108),(R u108 Z587 108)⟩,Z1953,Z3647,Z5598⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z7356 u13 13) u28 28) u37 37),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u108 (R u107 Z2222 107) 108),Z4470,Z5780⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7788,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2642 116),(R Z4814 u93 93),(R (R Z6056 u6 6) u21 21)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6786 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1726,(R u121 (R u107 Z3047 107) 121),(R Z5453 u127 127)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z7043 u28 28),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u71 Z2016 71),Z4026,Z5667⟩,⟨⟨Z1076,(R Z7461 u80 80),Z1076,Z1076⟩,(R u108 Z2294 108),(R (R u5 Z4551 5) u127 127),(R Z5835 u60 60)⟩,⟨Z1379,(R u116 Z2709 116),(R Z4847 u60 60),(R Z6212 u37 37)⟩⟩,⟨⟨⟨Z469,(R Z6847 u28 28),Z469,Z469⟩,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3231,(R Z5503 u117 117)⟩,⟨⟨(R u65 Z845 65),Z7147,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2070,(R (R u5 Z4259 5) u93 93),Z5699⟩,⟨⟨(R u71 Z1167 71),(R (R Z7647 u21 21) u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2440 107),(R u5 Z4663 5),(R (R Z5858 u60 60) u117 117)⟩,⟨Z1430,(R Z2821 u117 117),(R Z4898 u117 117),(R Z6332 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15254 ok15254)
