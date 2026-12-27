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
private def s27658 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 900805695837372444) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1117002671636152384) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 1130507971215212582) (lf 6510223433) (lf 6510223433)) (node (lf 3162391) (lf 7231979452087373643814) (lf 3162391) (lf 3162391))) (node (node (lf 1433735) (lf 1117009267363840044) (lf 1433735) (lf 1433735)) (node (lf 9002839869819446395028) (lf 1080973869248757832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51683154083866) (lf 8781316786604770230280) (lf 51683154083866) (lf 51683154083866)) (lf 136350985674796)) (node (node (lf 12282224791) (lf 1026919678201331764) (lf 12282224791) (lf 12282224791)) (node (lf 106115691389105) (lf 1035947769519194202) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 7305577262904345001996) (lf 1892581) (lf 1892581)) (lf 16644137066)) (node (node (lf 15235113123) (lf 8855473083357955145782) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 137998104789004) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 101165136347158) (lf 811059) (lf 811059)) (lf 8855337958876459368472))) (node (node (node (lf 1597603) (lf 8486511165991677591580) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 8412724209487914467392) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 1130507971886301232) (lf 1745107) (lf 1745107)) (node (lf 3195179) (lf 936849889374634032) (lf 3195179) (lf 3195179))) (node (node (lf 1204243) (lf 136350985437228) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1117015866581188684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 891787497707929608) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 119856096297018)) (node (node (lf 50031738724379) (lf 918834384642457654) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1117024664016519264) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459)) (lf 702645113209454616)) (node (node (lf 99517413499013) (lf 1080969471201902650) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455107) (lf 1130488178931875862) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763)) (lf 8412697165899917639704))) (node (node (node (lf 7231862348606289805445) (lf 1116991675177533484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 8265060189303468556360) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 1130517868430622782) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 1071964475802632260) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 1116998272784269364) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 981901275455766612) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 7231916385199915925512) (lf 15369789635) (lf 15369789635)) (lf 1026930675263766600)) (node (node (lf 15944663597068) (lf 864791192469504054) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377182403) (lf 136354877915238) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574823) (lf 6272586620770541846548) (lf 69826572574823) (lf 69826572574823)) (lf 8855247886883911794712)) (node (node (lf 11208532105) (lf 112158642372666) (lf 11208532105) (lf 11208532105)) (node (lf 43985633050636) (lf 138001058578458) (lf 43985633050636) (lf 43985633050636)) (node (lf 17249018041) (lf 101166881308704) (lf 17249018041) (lf 17249018041)) (lf 1080947480969691160))) (node (node (node (lf 3020005381) (lf 1116998272247398444) (lf 3020005381) (lf 3020005381)) (node (lf 12282405043) (lf 1117012567777820744) (lf 12282405043) (lf 12282405043)) (node (lf 1745049) (lf 5682227753418909384712) (lf 1745049) (lf 1745049)) (node (lf 83572212875288) (lf 8191291221909447508030) (lf 83572212875288) (lf 83572212875288))) (node (node (lf 117110136348821) (lf 954862084163272756) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956087) (lf 136353669791828) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 8781505937789120135176) (lf 1892455) (lf 1892455)) (lf 1080980467862077524)) (node (node (lf 53330676293661) (lf 8855392018564662329398) (lf 53330676293661) (lf 53330676293661)) (node (lf 179227241013314) (lf 1103478674856214536) (lf 179227241013314) (lf 179227241013314)) (node (lf 17248952559) (lf 7674638249566820237332) (lf 17248952559) (lf 17248952559)) (lf 136349642866712)) (node (node (lf 1450121) (lf 1080989262411497530) (lf 1450121) (lf 1450121)) (node (lf 14027448523) (lf 138001863180320) (lf 14027448523) (lf 14027448523)) (node (lf 69826371108926) (lf 891820483057057824) (lf 69826371108926) (lf 69826371108926)) (lf 1116992773615435804)))) (node (node (node (node (lf 1204357) (lf 8486457122796149047324) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1117004870659440704) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 1130525563401519142) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293463) (lf 7674737338654227218470) (lf 3293463) (lf 3293463))) (node (node (lf 1695919) (lf 981879283881033772) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1080973870188331080) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868826) (lf 7231799291609604079624) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 136351522578484)) (node (node (lf 13745439023113) (lf 1035926877456089140) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624272048) (lf 1117024663613866074) (lf 106115624272048) (lf 106115624272048)) (node (lf 2040039) (lf 828747003226963980) (lf 2040039) (lf 2040039)) (lf 6715317487938654404632)) (node (node (lf 11611185315) (lf 136351656525878) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 134702523580428) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 7674584207470803320854) (lf 2056437) (lf 2056437)) (lf 8265060162915189489688))) (node (node (node (lf 2483200005) (lf 1035913683316555804) (lf 2483200005) (lf 2483200005)) (node (lf 12819226795) (lf 8486529200181396406336) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 1130534360165761072) (lf 1794259) (lf 1794259)) (node (lf 3211591) (lf 7305793455477668479024) (lf 3211591) (lf 3211591))) (node (node (lf 5570256915) (lf 8043600170231632674868) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719541) (lf 1035940071595622476) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510329888) (lf 1071931485487104008) (lf 6510329888) (lf 6510329888)) (lf 16644137018)) (node (node (lf 120407194837147) (lf 1035927976698921014) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 8855473108646722584676) (lf 14161633475) (lf 14161633475)) (node (lf 60480320782378) (lf 936849886958714892) (lf 60480320782378) (lf 60480320782378)) (lf 8264916047727113371672)) (node (node (lf 8412526040113556504708) (lf 981894675969933370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 1130507970141470742) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 101165404782618) (lf 2007269) (lf 2007269)) (lf 1117012564556595224))) (node (node (node (lf 1630343) (lf 819749697295401004) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 8855355999663247949896) (lf 16174686381) (lf 16174686381)) (node (lf 1728663) (lf 1130517868967493702) (lf 1728663) (lf 1728663)) (node (lf 774702708119928856) (lf 1071965575314260038) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 99516071190675) (lf 900818888634728500) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 8855446078252865290324) (lf 16711622809) (lf 16711622809)) (node (lf 1035953273856082082) (lf 8191147077034557440008) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136352864723016)) (node (node (lf 10537353364) (lf 900819988146356278) (lf 10537353364) (lf 10537353364)) (node (lf 125908377247941) (lf 136355549003888) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235950) (lf 7231817312605183361044) (lf 131957436235950) (lf 131957436235950)) (lf 7084369463003828371480)) (node (node (lf 1450151) (lf 136353669611578) (lf 1450151) (lf 1450151)) (node (lf 112713566560397) (lf 1130514567479771162) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 909823886718533664) (lf 2056429) (lf 2056429)) (lf 1116987276057215004))) (node (node (node (lf 112710479093893) (lf 8486403088396713525292) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 8855446071655795523656) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 7231754255613330292744) (lf 2040009) (lf 2040009)) (lf 918820095219302428)) (node (node (lf 7822230220957885309074) (lf 8412697181293080428596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864796144030826654) (lf 136353669955668) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 531485236082262086) (lf 8781532959386884407304) (lf 531485236082262086) (lf 531485236082262086)) (lf 119855827992666)) (node (node (lf 6510092321) (lf 8412697182392592056374) (lf 6510092321) (lf 6510092321)) (node (lf 15503777987) (lf 1130507969201946632) (lf 15503777987) (lf 15503777987)) (node (lf 132507191877809) (lf 999900282278887444) (lf 132507191877809) (lf 132507191877809)) (lf 8265006119719660945432)) (node (node (lf 58827831877675) (lf 1080990361923141690) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 138003608223776) (lf 13893198023) (lf 13893198023)) (node (lf 17248952545) (lf 936857579513495584) (lf 17248952545) (lf 17248952545)) (lf 85769020981276)))) (node (node (node (node (lf 1204359) (lf 8265123215508996046876) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1117009268706017344) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 1130507971483648042) (lf 132506252353737) (lf 132506252353737)) (node (lf 3277083) (lf 1071957877793341482) (lf 3277083) (lf 3277083))) (node (node (lf 401421) (lf 1117015864433705004) (lf 401421) (lf 401421)) (node (lf 105015777091751) (lf 8486457149184428113996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 828747002958528520) (lf 1826911) (lf 1826911)) (lf 954863185889493046)) (node (node (lf 101715094462613) (lf 1080962874132480052) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441873584) (lf 1117018066946654304) (lf 140750441873584) (lf 140750441873584)) (node (lf 2040037) (lf 7674539165976971395084) (lf 2040037) (lf 2040037)) (lf 7822122132363240767512)) (node (node (lf 125905692565667) (lf 136351656689718) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646729) (lf 1130517865075179532) (lf 1646729) (lf 1646729)) (node (lf 2056439) (lf 891813891356016662) (lf 2056439) (lf 2056439)) (lf 8043735262827291246616))) (node (node (node (lf 11074084997) (lf 1117024659453116444) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 1026926276613275712) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 138002266783818) (lf 14698569875) (lf 14698569875)) (node (lf 3293515) (lf 891817192172601406) (lf 3293515) (lf 3293515))) (node (node (lf 14161191059) (lf 981883680853540916) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1117024662674341964) (lf 12953526455) (lf 12953526455)) (node (lf 17248821471) (lf 828753600028393480) (lf 17248821471) (lf 17248821471)) (lf 105562445430848)) (node (node (lf 981870491076804746) (lf 100064014319670) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412161093) (lf 136354743533668) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177901) (lf 7674728317161321299980) (lf 16175177901) (lf 16175177901)) (lf 1116987275788779544)) (node (node (lf 1324114369164140578) (lf 109958276907066) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1679437) (lf 1130517865746268182) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 936833390257373210) (lf 8523800631) (lf 8523800631)) (lf 8855446045267516456984))) (node (node (node (lf 13490004101) (lf 900814488306401324) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 8412670170690432434248) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 1130517869235929162) (lf 2023623) (lf 2023623)) (node (lf 954846692946640920) (lf 7305793463174249873470) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 117110136283283) (lf 8265060178308352278580) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 8855464092651374805076) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531914428452) (lf 909828288926007304) (lf 55531914428452) (lf 55531914428452)) (lf 981896878281670732)) (node (node (lf 10671579287) (lf 7822338321638029361206) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 1103464381204840456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407076245678) (lf 101165002129428) (lf 131407076245678) (lf 131407076245678)) (lf 1116992773347000344)) (node (node (lf 12416589989) (lf 1035947767908483130) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323533) (lf 137999715434528) (lf 130306155323533) (lf 130306155323533)) (node (lf 140754267570412) (lf 108863999754272) (lf 140754267570412) (lf 140754267570412)) (lf 810733701947621404))) (node (node (node (lf 918820095354028164) (lf 900814491930394668) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3557179412) (lf 1026930673317609544) (lf 3557179412) (lf 3557179412)) (node (lf 16711950549) (lf 6124985639985762959368) (lf 16711950549) (lf 16711950549)) (lf 1080949681804935196)) (node (node (lf 1252030384833749010) (lf 1117012566435643444) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 864796144030826654) (lf 1008926171754922074) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577847527) (lf 8191291192222633558024) (lf 16577847527) (lf 16577847527)) (lf 1035951068658057312)) (node (node (lf 2886000675) (lf 981884782781349942) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952529) (lf 7305793440084505690132) (lf 17248952529) (lf 17248952529)) (lf 1116998270905221144)) (node (node (lf 783720904639398026) (lf 16643866682) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 134702523777060) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 936849888569327652) (lf 3195139) (lf 3195139)) (lf 8043645193033766928412)))) (node (node (node (node (lf 1335435) (lf 8855419025868775440412) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 981890278997311552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670280) (lf 1130525563669954602) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943))) (node (node (lf 663561) (lf 8855473077860397006892) (lf 663561) (lf 663561)) (node (lf 105015642742935) (lf 8265123241897275113548) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 792708304429383688) (lf 15101321423) (lf 15101321423)) (lf 136351656796214)) (node (node (lf 10268876937) (lf 1080962875072053300) (lf 10268876937) (lf 10268876937)) (node (lf 5033746499) (lf 1117019166458298464) (lf 5033746499) (lf 5033746499)) (node (lf 1974473) (lf 855760899175350284) (lf 1974473) (lf 1974473)) (lf 8486204919017992585240)) (node (node (lf 15369347237) (lf 1008911876090232890) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 1130507970007253012) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 7231979443291280621590) (lf 2056419) (lf 2056419)) (lf 8855392002071987912728))) (node (node (node (lf 13221601413) (lf 8264952087519248678956) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 136352327614528) (lf 7583703085) (lf 7583703085)) (node (lf 46734747664404) (lf 138004682702958) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244399) (lf 891820490707484740) (lf 3244399) (lf 3244399))) (node (node (lf 14161240211) (lf 8265006135112823734324) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 8486484175180238897236) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 828755799051681800) (lf 6913040483) (lf 6913040483)) (lf 981894678989979720)) (node (node (lf 18143888236557) (lf 8412580088802280210486) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 136354743697508) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080994217999302828) (lf 7674521155976508391444) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 8043591147639215128600)) (node (node (lf 15503646887) (lf 954875276826345530) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 1130493676758532122) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 7674755346455666966554) (lf 16577781943) (lf 16577781943)) (lf 8855464059666025971736))) (node (node (node (lf 1269899) (lf 7379562415175108132908) (lf 1269899) (lf 1269899)) (node (lf 3557187603) (lf 1117009269242888264) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568218308758) (lf 1130534362313244752) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1026904286984699928) (lf 7674737351848366751806) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 117108257235077) (lf 8043735278220454035508) (lf 117108257235077) (lf 117108257235077)) (node (lf 32438948806682) (lf 8855473099850629562452) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789605) (lf 7231979435594699227144) (lf 15369789605) (lf 15369789605)) (lf 136353133191244)) (node (node (lf 14966579351) (lf 918834387998048310) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 137997836353544) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584202800) (lf 936830091722489876) (lf 7584202800) (lf 7584202800)) (lf 954846689523875864)) (node (node (lf 1515685) (lf 119855223881786) (lf 1515685) (lf 1515685)) (node (lf 8707800064226900869260) (lf 138000520839200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438225983) (lf 130854232637472) (lf 69826438225983) (lf 69826438225983)) (lf 819740897981153308))) (node (node (node (lf 1302667) (lf 8265096202707324796972) (lf 1302667) (lf 1302667)) (node (lf 99517816152213) (lf 1035937872572366920) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (lf 94567328596012)) (node (node (lf 100615985504407) (lf 1008905279691817012) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362584112) (lf 1117018066544001114) (lf 4362584112) (lf 4362584112)) (node (lf 15503777959) (lf 6272559594774731063308) (lf 15503777959) (lf 15503777959)) (lf 136354743804004)) (node (node (lf 11476983971) (lf 8855464076158700388406) (lf 11476983971) (lf 11476983971)) (node (lf 43985364631560) (lf 1130525561388253192) (lf 43985364631560) (lf 43985364631560)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947)) (lf 8265042148516679974936)) (node (node (lf 1417261) (lf 7822320312737077985344) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130517866685792292) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 8781505953182282924068) (lf 3293443) (lf 3293443)) (lf 1116998271173656604))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1117004868243521564) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26391299309604) (lf 900825487046672448) (lf 26391299309604) (lf 26391299309604)) (node (lf 7584096337) (lf 1130512369261789222) (lf 7584096337) (lf 7584096337)) (node (lf 3211543) (lf 8781505954281794551846) (lf 3211543) (lf 3211543))) (node (node (lf 1695879) (lf 954857687458938924) (lf 1695879) (lf 1695879)) (node (lf 1098977826827436180) (lf 136352864485448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 50033282596890) (lf 675614713043927048) (lf 50033282596890) (lf 50033282596890)) (lf 136350985707564)) (node (node (lf 6715326495144419672198) (lf 8855464075059188760628) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 141300197744825) (lf 1080983764853407834) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712081639) (lf 5682272791614206427148) (lf 16712081639) (lf 16712081639)) (lf 136355549077616)) (node (node (lf 1351717) (lf 1117019163639726134) (lf 1351717) (lf 1351717)) (node (lf 1646791) (lf 1130494775330652172) (lf 1646791) (lf 1646791)) (node (lf 679987) (lf 882787994900365334) (lf 679987) (lf 679987)) (lf 1117002668951797784))) (node (node (node (lf 7158066364012550996100) (lf 8855446047466539712540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 8486511185782886891584) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1130514568956166192) (lf 14698586323) (lf 14698586323)) (node (lf 3260715) (lf 7231979457584931782704) (lf 3260715) (lf 3260715))) (node (node (lf 1543675923) (lf 94566456573996) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8486529206778466173004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 909801896485847048) (lf 1843297) (lf 1843297)) (lf 123154631229498)) (node (node (lf 1270046982634954770) (lf 954863182198292534) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 13624729795) (lf 1080987064327864416) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 855785093665898508) (lf 58830516477995) (lf 58830516477995)) (lf 6715389545532692463640)) (node (node (lf 125906229502117) (lf 136352327270458) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 137998775877654) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 8191246163922941165590) (lf 1728691) (lf 1728691)) (lf 8486484142194890063896))) (node (node (node (lf 1122439) (lf 810742499382820908) (lf 1122439) (lf 1122439)) (node (lf 12953460911) (lf 8412634141893413404744) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 1130525565012131902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 909835988728627270) (lf 3219847) (lf 3219847))) (node (node (lf 46732801155093) (lf 7527172400960118521908) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 8412724220483030745172) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 7305703361494888349704) (lf 15369789603) (lf 15369789603)) (lf 1035937874518523976)) (node (node (lf 17594132365324) (lf 7822320307239519846454) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840344261) (lf 136355548889194) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324327) (lf 6493947549655459119124) (lf 69826438324327) (lf 69826438324327)) (lf 1116991673835356184)) (node (node (lf 1368229) (lf 1008922871206674490) (lf 1368229) (lf 1368229)) (node (lf 114912724082885) (lf 1130507970409906202) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039993) (lf 855780690384781344) (lf 2039993) (lf 2039993)) (lf 136349643259928))) (node (node (node (lf 5167620109) (lf 864785694911365164) (lf 5167620109) (lf 5167620109)) (node (lf 12148170915) (lf 981894678385999944) (lf 12148170915) (lf 12148170915)) (node (lf 1843401) (lf 630578716770140168) (lf 1843401) (lf 1843401)) (node (lf 774704907143184412) (lf 8781587032269226901566) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 117110136283269) (lf 8855392017465150701620) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 116556689129556) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365607) (lf 7305793433487435923464) (lf 61029808365607) (lf 61029808365607)) (lf 136353670029396)) (node (node (lf 4362346521) (lf 1117009268034928694) (lf 4362346521) (lf 4362346521)) (node (lf 13490512067) (lf 1130500272620437512) (lf 13490512067) (lf 13490512067)) (node (lf 16175194321) (lf 855785094202769428) (lf 16175194321) (lf 16175194321)) (lf 83571339903000)) (node (node (lf 1515657) (lf 136354743484474) (lf 1515657) (lf 1515657)) (node (lf 14027448519) (lf 138001997414432) (lf 14027448519) (lf 14027448519)) (node (lf 17249018097) (lf 936856480001851424) (lf 17249018097) (lf 17249018097)) (lf 819740902544556060)))) (node (node (node (node (lf 1335429) (lf 8855392004271011168284) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 8265096213702441074752) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1130534359494672422) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326231) (lf 855785095679164458) (lf 3326231) (lf 3326231))) (node (node (lf 927837191354269830) (lf 8855419034664868462636) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 4353710854812276670486) (lf 136352864649288) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1126021967331803290) (lf 7305586267904576503816) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 100064886734902)) (node (node (lf 18143619768329) (lf 8855473082258443518004) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231119024) (lf 136354072608858) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892553) (lf 7010456379322219577356) (lf 1892553) (lf 1892553)) (lf 702645108646051864)) (node (node (lf 12148056227) (lf 100064014712886) (lf 12148056227) (lf 12148056227)) (node (lf 1712329) (lf 1130507969470382092) (lf 1712329) (lf 1712329)) (node (lf 2007267) (lf 828753600967917590) (lf 2007267) (lf 2007267)) (lf 8412634115505134338072))) (node (node (node (lf 4630814725) (lf 1117019161894895644) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 1026926275271098432) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 138001461477438) (lf 1728707) (lf 1728707)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511))) (node (node (lf 10134659219) (lf 819754095341912116) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 1117019165116121164) (lf 12416639157) (lf 12416639157)) (node (lf 53332622835744) (lf 828752500516749320) (lf 53332622835744) (lf 53332622835744)) (lf 9329164346)) (node (node (lf 120407060603027) (lf 100062672142390) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 1117019166726733924) (lf 15235375299) (lf 15235375299)) (node (lf 58830449360938) (lf 1071957875780075532) (lf 58830449360938) (lf 58830449360938)) (lf 8412490000317058220056)) (node (node (lf 1368103) (lf 1008916274136809530) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 1103489670912180246) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 855768595756744730) (lf 2007253) (lf 2007253)) (lf 981868290106933272))) (node (node (node (lf 1122313) (lf 1116992774689177644) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 1117004871196311624) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827015) (lf 1103503967784779846) (lf 1827015) (lf 1827015)) (node (lf 819738704393715736) (lf 936859785516154954) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 117108257235091) (lf 8855337974269622157364) (lf 117108257235091) (lf 117108257235091)) (node (lf 9150449853405433594008) (lf 1117015867118059604) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069)) (lf 109960223506504)) (node (node (lf 10537353356) (lf 8855337975369133785142) (lf 10537353356) (lf 10537353356)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 7305604288900155785236) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 7379517368183718068248)) (node (node (lf 12416508041) (lf 116556688949306) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871693) (lf 1130517866014703642) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105589) (lf 936845484885409824) (lf 2105589) (lf 2105589)) (lf 8043591149838238384156))) (node (node (node (lf 112711552835717) (lf 900814490588217388) (lf 112711552835717) (lf 112711552835717)) (node (lf 819754100241744018) (lf 1117015866312753224) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1646745) (lf 7305541231908302716936) (lf 1646745) (lf 1646745)) (lf 981870490002604060)) (node (node (lf 7822230218758660702340) (lf 8486484157588052852788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565935550638) (lf 8412724223781565628506) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911075) (lf 7674737322161552801800) (lf 16040911075) (lf 16040911075)) (lf 119856096428122)) (node (node (lf 1335331) (lf 8486484158687564480566) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1103489669972656136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177937) (lf 1071957876316946452) (lf 16175177937) (lf 16175177937)) (lf 8412580072309605793816)) (node (node (lf 1342104577746755618) (lf 136354877718586) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14966972619) (lf 138004682096672) (lf 14966972619) (lf 14966972619)) (node (lf 17248952513) (lf 999907975236206624) (lf 17248952513) (lf 17248952513)) (lf 136349911302172)))) (node (node (node (node (lf 1335431) (lf 8412697168098940895260) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 954868682575216704) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1130512369530224682) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326235) (lf 7231979454286396899370) (lf 3326235) (lf 3326235))) (node (node (lf 663565) (lf 8855464070661142249516) (lf 663565) (lf 663565)) (node (lf 105015777091735) (lf 954875278302806092) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 7674539163777948139528) (lf 69825498701915) (lf 69825498701915)) (lf 981884783653765174)) (node (node (lf 10268893333) (lf 136351522308148) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 1026943868799320160) (lf 1597507) (lf 1597507)) (node (lf 1876169) (lf 765688905285763084) (lf 1876169) (lf 1876169)) (lf 8043483061248158040088)) (node (node (lf 125906229436579) (lf 900825483422728250) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1130525561656688652) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 936849887629803542) (lf 2023651) (lf 2023651)) (lf 8265096191712208519192))) (node (node (node (lf 13221568645) (lf 136349911859228) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 8855473088855513284672) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 134704134553680) (lf 1744981) (lf 1744981)) (node (lf 3342667) (lf 909831590682116158) (lf 3342667) (lf 3342667))) (node (node (lf 10403111059) (lf 136351521914932) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719513) (lf 1080976069211586636) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821457) (lf 7231871349203642138632) (lf 17248821457) (lf 17248821457)) (lf 918844284206678088)) (node (node (lf 981871590588432522) (lf 7379562420672666271798) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 125352782151780) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 7674755338759085572108) (lf 15906676941) (lf 15906676941)) (lf 774702707247513624)) (node (node (lf 12282290339) (lf 1080973869248479290) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 1130525562327777302) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040055) (lf 882806692369694746) (lf 2040055) (lf 2040055)) (lf 1117015863091527704))) (node (node (node (lf 13490135177) (lf 94565114003500) (lf 13490135177) (lf 13490135177)) (node (lf 3691421747) (lf 8486457146985404858440) (lf 3691421747) (lf 3691421747)) (node (lf 1630359) (lf 1130525565817438282) (lf 1630359) (lf 1630359)) (node (lf 981868290979348504) (lf 7453367415764194721854) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 99516339658901) (lf 918833287144243252) (lf 99516339658901) (lf 99516339658901)) (node (lf 34088820293674) (lf 1117018066141347924) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778552356) (lf 936849886690279432) (lf 6778552356) (lf 6778552356)) (lf 1008918476045942860)) (node (node (lf 12819095707) (lf 8486421108292781178934) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1130485978969063432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974385) (lf 855765297221861396) (lf 1974385) (lf 1974385)) (lf 819738703521300504)) (node (node (lf 11879620745) (lf 119853881704506) (lf 11879620745) (lf 11879620745)) (node (lf 130305886822541) (lf 137999849668640) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975227999) (lf 111063023042592) (lf 69826975227999) (lf 69826975227999)) (lf 8855247889082935050268))) (node (node (node (lf 918828891447050372) (lf 7822338316140471222316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140413874196) (lf 8855464086054305038408) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101239449) (lf 6493920521460625080328) (lf 15101239449) (lf 15101239449)) (lf 136349911932956)) (node (node (lf 152833727062034) (lf 981883683269722164) (lf 152833727062034) (lf 152833727062034)) (node (lf 105015575691422) (lf 8486529214475047567450) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911047) (lf 8781587002582412951560) (lf 16040911047) (lf 16040911047)) (lf 136354475335776)) (node (node (lf 11476967587) (lf 8412724203990356328502) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1130514566271811592) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174948529) (lf 7674728321559367811092) (lf 16174948529) (lf 16174948529)) (lf 864774699795087384)) (node (node (lf 95669055742090) (lf 8456585274) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 138001058660388) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 1071957877390688292) (lf 3219847) (lf 3219847)) (lf 8412580074508629049372)))) (node (node (node (node (lf 1597579) (lf 1117012564825030684) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 8855419045659984740416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653896) (lf 1130534359763107882) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3260711) (lf 855785096081817648) (lf 3260711) (lf 3260711))) (node (node (lf 401441) (lf 1117019162968637484) (lf 401441) (lf 401441)) (node (lf 135802505322647) (lf 8412697194487219961932) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321375) (lf 101164196823048) (lf 15101321375) (lf 15101321375)) (lf 100064887291958)) (node (node (lf 12416393365) (lf 136351522471988) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 1035951068054077536) (lf 13356277955) (lf 13356277955)) (node (lf 2040009) (lf 882782497342226444) (lf 2040009) (lf 2040009)) (lf 702645111867277336)) (node (node (lf 12148056197) (lf 1026926274868150330) (lf 12148056197) (lf 12148056197)) (node (lf 1486237360156401730) (lf 1103489670777962516) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2056403) (lf 7305793441184017317910) (lf 2056403) (lf 2056403)) (lf 1117009266021662744))) (node (node (node (lf 11074183301) (lf 8486313016404165951532) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 105561572851776) (lf 7583834161) (lf 7583834161)) (node (lf 5704810516) (lf 1130511271360757822) (lf 5704810516) (lf 5704810516)) (node (lf 3285391) (lf 909834889216999492) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 8486367063997741006900) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 981901274113589332) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181475939) (lf 7231889363602151653384) (lf 7181475939) (lf 7181475939)) (lf 981894679258415176)) (node (node (lf 15944730714125) (lf 8486367065097252634678) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 1080990361923174502) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 693635708623208468) (lf 1957999) (lf 1957999)) (lf 8412526029114077249560)) (node (node (lf 8486322024707295297670) (lf 1035940071326974010) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43985633099844) (lf 1130494776270176282) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023607) (lf 101166075904032) (lf 2023607) (lf 2023607)) (lf 1117018062114816024))) (node (node (node (lf 1400971) (lf 8043645201829859950636) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 954873080621727816) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 1130534363252768862) (lf 1843413) (lf 1843413)) (node (lf 1080947482513244184) (lf 8191246185913173721150) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 117110136316053) (lf 8265096207105371308084) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 1117019165652992084) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7305766411889671651336) (lf 15906676933) (lf 15906676933)) (lf 1008922873824018516)) (node (node (lf 14966841503) (lf 8043735279319965663286) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1130493675550572552) (lf 1630279) (lf 1630279)) (node (lf 62129789599792) (lf 828759098391920660) (lf 62129789599792) (lf 62129789599792)) (lf 981868287690752024)) (node (node (lf 1351817) (lf 1026943867054456890) (lf 1351817) (lf 1351817)) (node (lf 1062963875027697804) (lf 16443179040) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826908110942) (lf 882809985133166624) (lf 69826908110942) (lf 69826908110942)) (lf 7084369465202851627036))) (node (node (node (lf 1433739) (lf 8412670155297269645356) (lf 1433739) (lf 1433739)) (node (lf 101716973625493) (lf 8855473093253559795784) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 7305577260705321746440) (lf 52232909840411) (lf 52232909840411)) (lf 981879286095626284)) (node (node (lf 10671562903) (lf 8855446060660679245876) (lf 10671562903) (lf 10671562903)) (node (lf 4362584096) (lf 1026940570264436826) (lf 4362584096) (lf 4362584096)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080990363466727526)) (node (node (lf 12013854883) (lf 1117018064128081974) (lf 12013854883) (lf 12013854883)) (node (lf 43985364615176) (lf 1130534357481406472) (lf 43985364615176) (lf 43985364615176)) (node (lf 974931) (lf 8191291198819703324692) (lf 974931) (lf 974931)) (lf 8412616101106624823320)) (node (node (lf 26941055131685) (lf 8412616123096857378880) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1130496976098770982) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163)) (lf 864776898818342940))))) (node (node (node (node (node (lf 1106053) (lf 8043735265026314502172) (lf 1106053) (lf 1106053)) (node (lf 26391299309580) (lf 7822338327135587500096) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912858317001) (lf 1130514568285077542) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227927) (lf 7305793449980110340134) (lf 3227927) (lf 3227927))) (node (node (lf 1433759) (lf 8265123224305089069100) (lf 1433759) (lf 1433759)) (node (lf 1098979476296204436) (lf 109959619362888) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245001371) (lf 6493929528659879837704) (lf 122610245001371) (lf 122610245001371)) (lf 1080962875944468532)) (node (node (lf 1253401) (lf 1117018063993864244) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 136354072445018) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175128777) (lf 6125012663782550487052) (lf 16175128777) (lf 16175128777)) (lf 136355549110384)) (node (node (lf 55528894341157) (lf 1035927978309894198) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 64877763379250) (lf 936831191234117654) (lf 64877763379250) (lf 64877763379250)) (lf 900803496814116888))) (node (node (node (lf 1089541) (lf 1117015863359963164) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 8855446067257749012544) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1130517867491098672) (lf 14295916739) (lf 14295916739)) (node (lf 3309867) (lf 7674701315354766327856) (lf 3309867) (lf 3309867))) (node (node (lf 1812127763) (lf 1117024660526858284) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1117018065604477004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 936823494652723208) (lf 53332689952801) (lf 53332689952801)) (lf 9329000506)) (node (node (lf 1270064574820999186) (lf 981884780365168694) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 14161600707) (lf 136354475262048) (lf 14161600707) (lf 14161600707)) (node (lf 60480320979018) (lf 882806691430170636) (lf 60480320979018) (lf 60480320979018)) (lf 774702702684110872)) (node (node (lf 125905692565637) (lf 105561572507706) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 1130496975025029142) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 747682203089240090) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981868288764755992))) (node (node (node (lf 1237127) (lf 819749694074175532) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 8486421118188385828936) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827027) (lf 1130514570298343492) (lf 1827027) (lf 1827027)) (node (lf 702645114081869848) (lf 936857586492899398) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 46732801187861) (lf 8412616116499787612212) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 8486511196778003169364) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 7453277314084833198088) (lf 15504007363) (lf 15504007363)) (lf 109960223342664)) (node (node (lf 86322065875085) (lf 8412616117599299239990) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 131949851967594) (lf 125908377215173) (lf 125908377215173)) (node (lf 1648379043718709350) (lf 828747003763834900) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 810731504266543128)) (node (node (lf 12416589991) (lf 1026937269984591930) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323595) (lf 1130511268944838682) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056411) (lf 882802288551657504) (lf 2056411) (lf 2056411)) (lf 1117024659184680984))) (node (node (node (lf 42334217805837) (lf 7527172396562072010796) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 8412724213885960978504) (lf 12148170899) (lf 12148170899)) (node (lf 2040033) (lf 6493884492663606050824) (lf 2040033) (lf 2040033)) (node (lf 819740903416971292) (lf 8781587035567761784900) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 6641530511650192507012) (lf 1117009267900710964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115691372719) (lf 1117024663211212884) (lf 106115691372719) (lf 106115691372719)) (node (lf 65428391780391) (lf 7453367386077380771848) (lf 65428391780391) (lf 65428391780391)) (lf 136353670062164)) (node (node (lf 6509830169) (lf 954863185017077814) (lf 6509830169) (lf 6509830169)) (node (lf 13893165251) (lf 134702523547656) (lf 13893165251) (lf 13893165251)) (node (lf 16175194289) (lf 891813891221798932) (lf 16175194289) (lf 16175194289)) (lf 7379562404179991855128)) (node (node (lf 828759099600830600) (lf 125352782102586) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966989007) (lf 138002265882656) (lf 14966989007) (lf 14966989007)) (node (lf 17249018081) (lf 999906875724562464) (lf 17249018081) (lf 17249018081)) (lf 864776894657544220)))) (node (node (node (node (lf 1597573) (lf 1117009266290098204) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 8486457142587358347328) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579145) (lf 1130500274902138922) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195163) (lf 882806693443436586) (lf 3195163) (lf 3195163))) (node (node (lf 106505) (lf 1117012565898772524) (lf 106505) (lf 106505)) (node (lf 105015777091763) (lf 8043735291414593568844) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 7674521149379438624776) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 864791193341919286)) (node (node (lf 18143619751945) (lf 1117019163505508404) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441922744) (lf 8486529217773582450784) (lf 140750441922744) (lf 140750441922744)) (node (lf 16712081637) (lf 7231817308207136849932) (lf 16712081637) (lf 16712081637)) (lf 7084252369413516525592)) (node (node (lf 15369281699) (lf 1117024661197946934) (lf 15369281699) (lf 15369281699)) (node (lf 14027399305) (lf 1130512367516958732) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 855785094336987158) (lf 2007251) (lf 2007251)) (lf 8855355973274968883224))) (node (node (node (lf 9463472261) (lf 1035913684658733084) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 8855464081656258527296) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 134703329247300) (lf 1728659) (lf 1728659)) (node (lf 3342663) (lf 7674737344151785357360) (lf 3342663) (lf 3342663))) (node (node (lf 10403094675) (lf 1116992775226048564) (lf 10403094675) (lf 10403094675)) (node (lf 101717107974297) (lf 1035940072937799756) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510215200) (lf 7231862342004387381256) (lf 6510215200) (lf 6510215200)) (lf 900825487650652224)) (node (node (lf 711654513434574986) (lf 1080963973643714614) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 1035953267077333092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 7231979437793722482700) (lf 16175177957) (lf 16175177957)) (lf 8486276976612030644248)) (node (node (lf 161631833481250) (lf 1026930672914726970) (lf 161631833481250) (lf 161631833481250)) (node (lf 981896882577490058) (lf 1130512368188047382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 882790193923620890) (lf 2007221) (lf 2007221)) (lf 8412724187497681911832))) (node (node (node (lf 4899151881) (lf 819749698637578284) (lf 4899151881) (lf 4899151881)) (node (lf 16174817457) (lf 918844283602698312) (lf 16174817457) (lf 16174817457)) (node (lf 2023647) (lf 1130525565549002822) (lf 2023647) (lf 2023647)) (node (lf 83572212318232) (lf 999913478834339920) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 99516339626131) (lf 1117002670830846004) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115739) (lf 1008922873220038740) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778798148) (lf 882806691161735176) (lf 6778798148) (lf 6778798148)) (lf 954875280248963148)) (node (node (lf 86321998758028) (lf 1117002670965063734) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436039342) (lf 7674539170375017906196) (lf 131957436039342) (lf 131957436039342)) (lf 7822239225953552613400)) (node (node (lf 1515687) (lf 1008926169741606970) (lf 1515687) (lf 1515687)) (node (lf 130306155323589) (lf 1130525562596212762) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105581) (lf 104465953177632) (lf 2105581) (lf 2105581)) (lf 8412526031313100505116))) (node (node (node (lf 112711552966797) (lf 8855337969871575646252) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1008916276150272072) (lf 1482805) (lf 1482805)) (node (lf 2039961) (lf 5682263782215928414216) (lf 2039961) (lf 2039961)) (lf 1008892087766876188)) (node (node (lf 7822230220957885309060) (lf 981883681927544884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565935550622) (lf 8855446081551400173658) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007367) (lf 8191246156226359771144) (lf 15504007367) (lf 15504007367)) (lf 136354072715354)) (node (node (lf 2617548835) (lf 8855419040162426601526) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 16175177905) (lf 7231979442191768993812) (lf 16175177905) (lf 16175177905)) (lf 8486367048604578218008)) (node (node (lf 1342130966025822242) (lf 126452293746746) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 936859778536783904) (lf 17248821441) (lf 17248821441)) (lf 85770363158556)))) (node (node (node (node (lf 1597575) (lf 8486484144393913319452) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 8265123235300205346880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118984) (lf 1130514568553513002) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3195173) (lf 7674701312056231444522) (lf 3195173) (lf 3195173))) (node (node (lf 270345) (lf 1117018063456993324) (lf 270345) (lf 270345)) (node (lf 105015642841239) (lf 8855392030659290234956) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321435) (lf 738665108095631368) (lf 15101321435) (lf 15101321435)) (lf 1008906381418037302)) (node (node (lf 101715094462601) (lf 98964503085108) (lf 101715094462601) (lf 101715094462601)) (node (lf 4765294659) (lf 1035951066711900256) (lf 4765294659) (lf 4765294659)) (node (lf 16712081609) (lf 792710503452639244) (lf 16712081609) (lf 16712081609)) (lf 8264843990133075312664)) (node (node (lf 12148121765) (lf 954868679756480570) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 1130534357749841932) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 999900282413105174) (lf 2023635) (lf 2023635)) (lf 8412670144302153367576))) (node (node (node (lf 10000375941) (lf 7379508371979579588652) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 1117019164310814784) (lf 4362477613) (lf 4362477613)) (node (lf 5704925252) (lf 138002669437008) (lf 5704925252) (lf 5704925252)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 7379562419573154644020) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 136353133084748) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 7305658325498614562824) (lf 140752589668560) (lf 140752589668560)) (lf 918844284475113544)) (node (node (lf 1286173) (lf 7822284278442500816950) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1117024664284954724) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 5682272796012252938260) (lf 15906676909) (lf 15906676909)) (lf 7379508360984463310872)) (node (node (lf 12282355879) (lf 136352864206906) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 1130534358420930582) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 891813891624452122) (lf 16712130743) (lf 16712130743)) (lf 8486529178191163850776))) (node (node (node (lf 900803497552822404) (lf 136350985044012) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959857203) (lf 954873079279550536) (lf 3959857203) (lf 3959857203)) (node (lf 2023575) (lf 1130534361910591562) (lf 2023575) (lf 2023575)) (node (lf 1008889888475185176) (lf 7674728344649111994430) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 117108525703317) (lf 8855355988668131672116) (lf 117108525703317) (lf 117108525703317)) (node (lf 34088820293658) (lf 1026937271729553492) (lf 34088820293658) (lf 34088820293658)) (node (lf 15906676963) (lf 999900281473581064) (lf 15906676963) (lf 15906676963)) (lf 1026932874287022156)) (node (node (lf 14966579355) (lf 918834386655871030) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 1130488177992351752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856716849) (lf 882786895388737556) (lf 62129856716849) (lf 62129856716849)) (lf 864774695634288664)) (node (node (lf 1450149) (lf 1080983764853276730) (lf 1450149) (lf 1450149)) (node (lf 1062963875027697860) (lf 138000118136864) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826975227967) (lf 114361557975072) (lf 69826975227967) (lf 69826975227967)) (lf 1116991674103791644))) (node (node (node (lf 918828892453707914) (lf 1117004869317263404) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3557064724) (lf 1117018065336041544) (lf 3557064724) (lf 3557064724)) (node (lf 15101141145) (lf 828743704423596040) (lf 15101141145) (lf 15101141145)) (lf 136349911965724)) (node (node (lf 152835740327954) (lf 8412724202890844700724) (lf 152835740327954) (lf 152835740327954)) (node (lf 1581121) (lf 1026940568922259546) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 5682263784414951669772) (lf 16040911015) (lf 16040911015)) (lf 1080989263955099748)) (node (node (lf 12013838499) (lf 1117015865104793654) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 1103496267042521096) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419117745) (lf 8191237155624174780436) (lf 141303419117745) (lf 141303419117745)) (lf 7527172385566955733016)) (node (node (lf 94569476931722) (lf 136355548889146) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125297862) (lf 1130507971080994852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3252619) (lf 7231979450987862016036) (lf 3252619) (lf 3252619)) (lf 8486367050803601473564)))) (node (node (node (node (lf 1335443) (lf 981870489130188828) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 1117012567240949824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 134702523875376) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 882806693846089776) (lf 3309863) (lf 3309863))) (node (node (lf 663585) (lf 1035922480751755308) (lf 663585) (lf 663585)) (node (lf 7010591510958326464662) (lf 1117012568046256204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070927) (lf 855758700152094728) (lf 14967070927) (lf 14967070927)) (lf 109960491499578)) (node (node (lf 828746454143238280) (lf 864791188308705334) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 1080987063388291168) (lf 13624713411) (lf 13624713411)) (node (lf 1117024664420122824) (lf 891789696731185164) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 8855139800492854706200)) (node (node (lf 15369412773) (lf 1035933474257109050) (lf 15369412773) (lf 15369412773)) (node (lf 1486246156249423938) (lf 1130514567077117972) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2056371) (lf 7674728322658879438870) (lf 2056371) (lf 2056371)) (lf 954846692342661144))) (node (node (node (lf 13221666949) (lf 810742498040643628) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 1117024661869035584) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 1130512370872401982) (lf 14295916741) (lf 14295916741)) (node (lf 3342703) (lf 936856486981271620) (lf 3342703) (lf 3342703))) (node (node (lf 29139004465171) (lf 864790091615698996) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184565) (lf 8855419056655101018196) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181492323) (lf 7674611221371986198536) (lf 7181492323) (lf 7181492323)) (lf 1008916276754251848)) (node (node (lf 18143888187405) (lf 864791191127326774) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 136354877751398) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 6051225691885624573972) (lf 62129856929895) (lf 62129856929895)) (lf 8486313005409049673752)) (node (node (lf 11879637157) (lf 112157300195386) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099788) (lf 1130496975293464602) (lf 43985633099788) (lf 43985633099788)) (node (lf 2040055) (lf 936838887815544864) (lf 2040055) (lf 2040055)) (lf 1026904286380720152))) (node (node (node (lf 1663115) (lf 864785693569187884) (lf 1663115) (lf 1663115)) (node (lf 3959840803) (lf 8412697192288196706376) (lf 3959840803) (lf 3959840803)) (node (lf 1745097) (lf 5460866824533992112136) (lf 1745097) (lf 1745097)) (node (lf 136349643497496) (lf 8781541996272953114686) (lf 136349643497496) (lf 136349643497496))) (node (node (lf 99516339626117) (lf 8412670159695316156468) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356244535) (lf 1035944470984310868) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369543845) (lf 7674701293364533772296) (lf 15369543845) (lf 15369543845)) (lf 1008922874092453972)) (node (node (lf 35736342732825) (lf 8265096208204882935862) (lf 35736342732825) (lf 35736342732825)) (node (lf 179225227747394) (lf 1130494775062216712) (lf 179225227747394) (lf 179225227747394)) (node (lf 7583957040) (lf 7231916391796985692180) (lf 7583957040) (lf 7583957040)) (lf 1026904284635545624)) (node (node (lf 12416589961) (lf 1035951066443415610) (lf 12416589961) (lf 12416589961)) (node (lf 1062962225558880396) (lf 16845832224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826908110910) (lf 936853181466918944) (lf 69826908110910) (lf 69826908110910)) (lf 8264961085922410414108))) (node (node (node (lf 1695883) (lf 8486457131592242069548) (lf 1695883) (lf 1695883)) (node (lf 1098979476296319140) (lf 1117019164847685704) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 50033349713947) (lf 7674512142180183867400) (lf 50033349713947) (lf 50033349713947)) (lf 1008900883859898412)) (node (node (lf 12282175639) (lf 1117015864970575924) (lf 12282175639) (lf 12282175639)) (node (lf 35738289045536) (lf 1035947768177016922) (lf 35738289045536) (lf 35738289045536)) (node (lf 16175128805) (lf 828743704692031500) (lf 16175128805) (lf 16175128805)) (lf 136354877988966)) (node (node (lf 15235080355) (lf 1026920779055136822) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 1130485979237498892) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 693636808134836246) (lf 974899) (lf 974899)) (lf 8486403077401597247512)) (node (node (lf 26941055131661) (lf 900825485704495168) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 1130500274633703462) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 828759099599880230) (lf 3211529) (lf 3211529)) (lf 8265042150715703230492))))) (node (node (node (node (node (lf 1138821) (lf 8412670146501176623132) (lf 1138821) (lf 1138821)) (node (lf 24741830492172) (lf 8855355995265201438784) (lf 24741830492172) (lf 24741830492172)) (node (lf 123709085573325) (lf 1130517866820010022) (lf 123709085573325) (lf 123709085573325)) (node (lf 3277079) (lf 7674728331454972461094) (lf 3277079) (lf 3277079))) (node (node (lf 1695903) (lf 8486484153190006341676) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1117024662405906504) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 828744803935240200) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 136351522545716)) (node (node (lf 18143619768341) (lf 1026919679543509044) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197695665) (lf 119855224012890) (lf 141300197695665) (lf 141300197695665)) (node (lf 1974503) (lf 6272586616372495335436) (lf 1974503) (lf 1974503)) (lf 16644137086)) (node (node (lf 10773132750418740527108) (lf 1080963973644107830) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646789) (lf 1130500272888872972) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 828752501456273430) (lf 2023669) (lf 2023669)) (lf 7822338305145354944536))) (node (node (node (lf 2483101701) (lf 1117018062383251484) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1117015865775882304) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1130525564072607792) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 8781505959779352690736) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 136350985601068) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 1026932873683042380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510329936) (lf 999873890375434248) (lf 6510329936) (lf 6510329936)) (lf 131950724382778)) (node (node (lf 1270064576834265106) (lf 1026920777309962294) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15235342531) (lf 1035953265735155812) (lf 15235342531) (lf 15235342531)) (node (lf 60480320978986) (lf 909828289194442764) (lf 60480320978986) (lf 60480320978986)) (lf 8043555118842196099096)) (node (node (lf 125906229436549) (lf 918844280247222330) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 1130500273559961622) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040053) (lf 765696601867157530) (lf 2040053) (lf 2040053)) (lf 8855419023669752184856))) (node (node (node (lf 1368199) (lf 7084369473998944649260) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 918844282260521032) (lf 12953460909) (lf 12953460909)) (node (lf 1728711) (lf 1130514570432561222) (lf 1728711) (lf 1728711)) (node (lf 774702707851493400) (lf 999907981276201030) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 83417800140907063963435012) (lf 8486403092794760036404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184537) (lf 1008922871877861460) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007331) (lf 7674638242969750470664) (lf 15504007331) (lf 15504007331)) (lf 1080973870792310856)) (node (node (lf 86321998758028) (lf 8486403093894271664182) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111478853765) (lf 16644030570) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957436235982) (lf 7010456383720266088468) (lf 131957436235982) (lf 131957436235982)) (lf 819738698957897752)) (node (node (lf 11879637129) (lf 1080980466318344250) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 1130512368456482842) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105595) (lf 891809487940616224) (lf 2105595) (lf 2105595)) (lf 136349643423768))) (node (node (node (lf 95118293049477) (lf 8412616112101741101100) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1008916274808094792) (lf 12282388643) (lf 12282388643)) (node (lf 1843353) (lf 828739306377019400) (lf 1843353) (lf 1843353)) (node (lf 900805696709787676) (lf 8781650085962545086532) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 7822122132367603810436) (lf 954862085505450036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115691372703) (lf 1080980467258097748) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 7674728314962298044424) (lf 61029808136231) (lf 61029808136231)) (lf 1008926172627337306)) (node (node (lf 53330676293657) (lf 8265123229802647207990) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486173379) (lf 138001058430984) (lf 127007486173379) (lf 127007486173379)) (node (lf 141303419363537) (lf 936849887495585812) (lf 141303419363537) (lf 141303419363537)) (lf 7822284261949826400280)) (node (node (lf 1400875) (lf 126450951569466) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 138002668584992) (lf 16040730831) (lf 16040730831)) (node (lf 17249018049) (lf 1071964470836232224) (lf 17249018049) (lf 17249018049)) (lf 981870486714007580)))) (node (node (node (node (lf 1138823) (lf 954848891365916700) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 8855392024062220468288) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 138001058709546) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244315) (lf 936849888971980842) (lf 3244315) (lf 3244315))) (node (node (lf 270349) (lf 8412724198492798189612) (lf 270349) (lf 270349)) (node (lf 101717107957911) (lf 8265096220299510841420) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 693629111553441800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 900819990092513334)) (node (node (lf 84122774184073) (lf 1035926878798266420) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922736) (lf 1026943867457142880) (lf 140750441922736) (lf 140750441922736)) (node (lf 1974501) (lf 7305604284502109274124) (lf 1974501) (lf 1974501)) (lf 7379400274593406222360)) (node (node (lf 99517413499043) (lf 1080963974583681078) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399305) (lf 1130514566540247052) (lf 14027399305) (lf 14027399305)) (node (lf 2007219) (lf 882806692101259286) (lf 2007219) (lf 2007219)) (lf 1117004867975086104))) (node (node (node (lf 10000343173) (lf 136349911695388) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 1117018064799170624) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 134703463465030) (lf 14698569923) (lf 14698569923)) (node (lf 3195211) (lf 882809992917844030) (lf 3195211) (lf 3195211))) (node (node (lf 12013707411) (lf 900818886352912436) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 136353132920908) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321425) (lf 7674584199774221926408) (lf 15101321425) (lf 15101321425)) (lf 136352327852096)) (node (node (lf 981871590655615114) (lf 136351656132662) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 1080989262411546724) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 7674701295563557027852) (lf 16175177933) (lf 16175177933)) (lf 8855211858086892765208)) (node (node (lf 161635054706722) (lf 1035937872303685690) (lf 161635054706722) (lf 161635054706722)) (node (lf 981897982089117834) (lf 1130514567211335702) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800679) (lf 891797393312579610) (lf 8523800679) (lf 8523800679)) (lf 8486511163792654336024))) (node (node (node (lf 1188989885655097348) (lf 864785690750566444) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1080969475564880044) (lf 8043735289215570313288) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1826967) (lf 1130534361642156102) (lf 1826967) (lf 1826967)) (node (lf 918817895927611416) (lf 1071971072872398928) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 117108525670547) (lf 900818889976905780) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 8486529211176512684116) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778798116) (lf 891813890416492552) (lf 6778798116) (lf 6778798116)) (lf 954875280517398604)) (node (node (lf 10537304204) (lf 900819989488533558) (lf 10537304204) (lf 10537304204)) (node (lf 125908377182341) (lf 1130484879457419272) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080995317645164718) (lf 765693303332274196) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 8412535036313332006936)) (node (node (lf 1368201) (lf 1026940568519524410) (lf 1368201) (lf 1368201)) (node (lf 114912724033677) (lf 1130534358689366042) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007277) (lf 107764488110112) (lf 2007277) (lf 2007277)) (lf 8486313007608072929308))) (node (node (node (lf 774704907278172292) (lf 1117002670293975084) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557179428) (lf 8486529204579442917448) (lf 3557179428) (lf 3557179428)) (node (lf 15101239497) (lf 666607513789169672) (lf 15101239497) (lf 15101239497)) (lf 85771235967004)) (node (node (lf 1237015) (lf 8855419039062914973748) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 1117015867520712794) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007335) (lf 7674755336560062316552) (lf 15504007335) (lf 15504007335)) (lf 1026943869403299936)) (node (node (lf 2885984291) (lf 1117012566569861174) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1103490769484300296) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057660081) (lf 7674701299961603538964) (lf 132507057660081) (lf 132507057660081)) (lf 8855301930079440338968)) (node (node (lf 1342130966965346338) (lf 131948912394298) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14966972615) (lf 1130500274499485732) (lf 14966972615) (lf 14966972615)) (node (lf 1157561459784024256) (lf 999913472794427424) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 7379562406379015110684)))) (node (node (node (node (lf 1204363) (lf 981870487788011548) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907620) (lf 8486484164185122619456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670284) (lf 1130517867088445482) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211559) (lf 8781505956480817807402) (lf 3211559) (lf 3211559))) (node (node (lf 401417) (lf 1035922479409578028) (lf 401417) (lf 401417)) (node (lf 100617327796375) (lf 1117009269511323724) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 747672307484590088) (lf 123710025195727) (lf 123710025195727)) (lf 136351656763446)) (node (node (lf 10268893321) (lf 1117024661063729204) (lf 10268893321) (lf 10268893321)) (node (lf 5033730115) (lf 8855473106447699329120) (lf 5033730115) (lf 5033730115)) (node (lf 2040049) (lf 101164465258508) (lf 2040049) (lf 2040049)) (lf 8412417942723020161048)) (node (node (lf 11611185285) (lf 981890277923356730) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 137998641659924) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1071957876451164182) (lf 2023603) (lf 2023603)) (lf 8486457120597125791768))) (node (node (node (lf 11074117765) (lf 8043591158634331406380) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 1035933475868033088) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704925204) (lf 138003608961118) (lf 5704925204) (lf 5704925204)) (node (lf 3211631) (lf 1071961177267748926) (lf 3211631) (lf 3211631))) (node (node (lf 12013756563) (lf 8043645206227906461748) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 8412697198885266473044) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 7674593206973476683784) (lf 1859683) (lf 1859683)) (lf 954873081494143048)) (node (node (lf 18143888236565) (lf 8043645207327418089526) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1080989263351119972) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 828744804740546580) (lf 15906480301) (lf 15906480301)) (lf 7822230218754297856024)) (node (node (lf 15503581351) (lf 109959619084346) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 137999044313114) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 936849887898239002) (lf 2023655) (lf 2023655)) (lf 1026904285038542872))) (node (node (node (lf 1155211) (lf 94566456180780) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 8855392028460266979400) (lf 3557187619) (lf 3557187619)) (node (lf 14966907031) (lf 1130525566220091472) (lf 14966907031) (lf 14966907031)) (node (lf 1008889888743620632) (lf 8781532989073698357310) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 99516071190661) (lf 1117004869854134324) (lf 99516071190661) (lf 99516071190661)) (node (lf 34088820228122) (lf 1035944469642133588) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369789637) (lf 1071957875511640072) (lf 15369789637) (lf 15369789637)) (lf 136353133158476)) (node (node (lf 12819095703) (lf 1117004869988352054) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 134699301470216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584202832) (lf 891794094777696276) (lf 7584202832) (lf 7584202832)) (lf 900803493190123544)) (node (node (lf 12416491657) (lf 136354072313914) (lf 12416491657) (lf 12416491657)) (node (lf 936861435992506508) (lf 134701985955872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826975096895) (lf 122058139484192) (lf 69826975096895) (lf 69826975096895)) (lf 810733703289798684))) (node (node (node (lf 7527046286980775231620) (lf 8043735273822407524396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 1026930674659786824) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867118911640) (lf 7010429355525432049672) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 85771236130844)) (node (node (lf 10268893331) (lf 8486511179185817124916) (lf 10268893331) (lf 10268893331)) (node (lf 35738356162593) (lf 8855464095949909688410) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577781959) (lf 666609712812425228) (lf 16577781959) (lf 16577781959)) (lf 136354743771236)) (node (node (lf 15235063971) (lf 1026920777712959542) (lf 15235063971) (lf 15235063971)) (node (lf 43985364631620) (lf 1130517864806744072) (lf 43985364631620) (lf 43985364631620)) (node (lf 9445818464107209818288) (lf 7674737328758622568468) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7822320290746845429784)) (node (node (lf 95668988559498) (lf 16644030522) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 1130514568150859812) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 7674701308757696561188) (lf 3260675) (lf 3260675)) (lf 8855301932278463594524)))) (node (node (node (node (lf 1597587) (lf 8412724189696705167388) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 981890280339488832) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 138001058758704) (lf 6107603027) (lf 6107603027)) (node (lf 3326247) (lf 909828291610361904) (lf 3326247) (lf 3326247))) (node (node (lf 663601) (lf 1080958476085968940) (lf 663601) (lf 663601)) (node (lf 9076653869361651925158) (lf 8412724216084984234060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070879) (lf 882780298318970888) (lf 14967070879) (lf 14967070879)) (lf 119855827861562)) (node (node (lf 1269787) (lf 900819985864540214) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 136354475098208) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 936825693675978764) (lf 61030076801099) (lf 61030076801099)) (lf 1116978479695626264)) (node (node (lf 15369281669) (lf 105560230330426) (lf 15369281669) (lf 15369281669)) (node (lf 1486246157188948034) (lf 1130534358286712852) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1859795) (lf 8781532967083465801750) (lf 1859795) (lf 1859795)) (lf 8265123213309972791320))) (node (node (node (lf 13221798021) (lf 8855247897879028072492) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 136352327778368) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 1130514569895690302) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 999906881764573252) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 8855301945472603127860) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 1117012568583127124) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 828759097586614280) (lf 15504023779) (lf 15504023779)) (lf 1008916277022687304)) (node (node (lf 17594132414484) (lf 1116998272918487094) (lf 17594132414484) (lf 17594132414484)) (node (lf 125907840311491) (lf 1117024664419172454) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574827) (lf 6125012668180596998164) (lf 69826572574827) (lf 69826572574827)) (lf 810731502924365848)) (node (node (lf 12416508069) (lf 136353132675130) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 1130500273828397082) (lf 42336164282380) (lf 42336164282380)) (node (lf 2105593) (lf 101166210138144) (lf 2105593) (lf 2105593)) (lf 1117019161626460184))) (node (node (node (lf 1155085) (lf 8855301941074556616748) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 8855419050058031251528) (lf 3959840787) (lf 3959840787)) (node (lf 2040021) (lf 5534653800828964536328) (lf 2040021) (lf 2040021)) (node (lf 136349643530264) (lf 8781560010671462629438) (lf 136349643530264) (lf 136349643530264))) (node (node (lf 117108525670533) (lf 8486457135990288580660) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 1080980466318524500) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074083391570215076) (lf 8191210127429340741640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1026937272333533268)) (node (node (lf 53328528777241) (lf 8486457137089800208438) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468229558448218178) (lf 1130496974085505032) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16175194349) (lf 7305703368091958116372) (lf 16175194349) (lf 16175194349)) (lf 83569997725720)) (node (node (lf 1515697) (lf 136354475016250) (lf 1515697) (lf 1515697)) (node (lf 1062963875027648652) (lf 138001460477984) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826907979838) (lf 1071961172301299744) (lf 69826907979838) (lf 69826907979838)) (lf 8486322014807327686684))) (node (node (node (lf 1302663) (lf 8855392013067104190508) (lf 1302663) (lf 1302663)) (node (lf 1098979476296319124) (lf 1035937873914544200) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51683154083914) (lf 8191020976244990836744) (lf 51683154083914) (lf 51683154083914)) (lf 94567328989228)) (node (node (lf 12282159251) (lf 1008905281033994292) (lf 12282159251) (lf 12282159251)) (node (lf 4362469408) (lf 1117019166055645274) (lf 4362469408) (lf 4362469408)) (node (lf 15504023753) (lf 7010429357724455305228) (lf 15504023753) (lf 15504023753)) (lf 126452897923174)) (node (node (lf 12013887651) (lf 1035927976967716918) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 1130488178260787212) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 6272586621870053474326) (lf 811091) (lf 811091)) (lf 900803495471939608)) (node (node (lf 24741897609229) (lf 8855337980866691924032) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 138001058676774) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178773) (lf 936849888703545382) (lf 3178773) (lf 3178773)) (lf 1117002669220233244))))))
set_option maxRecDepth 524288 in
private def p27658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c1e79181531dce3c1c1774f238462088c1054f0782a63b1478885890b3a1644783824d04860c04179827f054606e4488854912123c862a08ed29dcf054c2e38233041608c47734f1b84b60b8c16a4f0587ce158c2a64f01977a14845e44e839d062d5275ecf050466171c7808f051e3608cc10582310b3a16442e382a302ae3af278fc3f109e6154278dc2330416171c1888f1585d606e475a429382ae0a4c1794f11815a3b6a761c0791d853c167828eea9e1b0bcc15982ee9e0b08c45548f03810e3bce2a885070a993116022815718893bae119820a988b0a4c0814c0384aa09ba5fbc5c5182a3a646094b3b821203c2583c5c516e63a645b84aa985de227615882f2905320a47834889863a0f7a414c09701223bac76a8b4a8c73021c17946378b8a017474c83ab171a0f1c62445f38be63c1a105cf070be6082a2fac2c3056e0baa2f9c09b012e0b460f18b5884172fbc7818bef04160b42271cc0509ce311a168cf0717de0b442718c05013e0244272cc071daa2e0a271c5f305a23c1c31b8ed309ce311c76984e71e0e138c76a80911719138e783809f18910b460ab8ec50be62fbc76982d11776139c2298bc685a33c1c5f782d101362f4a168ced30bea14842f982db09ca138c414863908fa177c2c282d113e518e62e28638905317cc76985f50a42171423d8639960e15045818517160917d62fa8f068c3300dc03745f39e0e2fbc2f9889c8beb026c5ea420b80b608a40f9820b02ae17242e381db03c6085c1148ebc8be7055c2f984571d8a3b4c7838bef0bea18dc29081ed1776186460441ed82e23c340f686170c86188230cced317de3c1c2f981570bea18dc29081e70b92171423d8889042e07640ed8ef28beb08e422b8ec50c6e14842a286390bea18644148f0d181120a62e28aa90a0e20a457e4aa98b8a2c0c414cf0d08f62eea31bc5c51d323c722f9ced31e0e2fbc2e485c70b32164427d8f151e223c6c02b882903f207ec11c8aa90aee143c76a85f30a4207a46238bf7135e00dc0ed807316e60f3c1b88c448be729e42a28b270c6e18e42f985f50c5e18647868c03180a0c641ce833309a52aa67828b3a90533c6c7888bef02ae3b147698f0710522eec0b88f0d0c2e17cc31081ed0a422f2476a8899813e2f2a414c5c91e22079c44c82171e0e20a40ed8eea9053172478881e71132085c0c181991e363c545f785910b3213ec7698f071daa20a40ed809716e520a62e2852114f2279c57e8b270242134c414833300da2aa244ccf1b1e222fbc2c8859909f63c1c76985c90b8e225c44c85210aee3b5478ec09b17c93c6e783809101362e02788cbef1e0e227644e820b1e213b9622081488417016c11481f304163b9244ec1570b8e227411482ef05e60a4c188489d9e2a055c7628f070b92043c0ed8217113a015c016806e9e3327b429f89e6821f011478b8055021e052278bc02d005e053244ec0911709226644b889d0a7e226278acf0707223c4a76ac3e11da93c4e04d809716b13c4604b8b5e8417015c0ab822903e60bcc105829303c93c3e30e86350c5505ae0b581f69e1b05c40d74f0b813a2f6276ac0570b8a3b52783cf071df53c2604a8bd89e0f078c60f4f0583d227a2781c5c70b3a16441518f0186220baa77fc01d03ed3b1602c8ec497df2fbc77f8c1f039e3bca77fc1cb1df6024477ecb81012a2d2a77dcbd9012a2d8a77cce9918993bde2908c309deb01741f0808a9de7025c5b34bef83862fba775c09f012e2dda5f7c22d0b8e3bac7798bef01362f42779cef317b202545b181cb183d3bce769822d00ae3bc477a815302b6021c2e4821703f6015c2e2809b013e3bcc5f38ed517c93bd60e68c0e8c2318ec3084ef38b8a1484444809b176e11ec5f44ef182f207da777c3011ddb0a441754eeb85e60bbc14883109dd308b41514ee785e60bbc15883109dcb1724770c219043a016c1148ee09dc70874770c17303ed3b4e7698c38825f01640974edf8b8e0bac76ec2f304460c4275fc59d0b22011402382a31d7d3b4e5f58ed31852077404a8b7a9db7054c75b4ed9835a3b5e303863b0c353b2e02d8eca9dab0f1c1d54e9180ba3a42769c09b17d53b463048171035a17ee2fd861c9d9f12ec2924ecd9d321162762c5c51d893b2e11481f29d9301647624ec782e206b2762c0b302653b0e01a806e9d83313c74c8c549d7f01fc04082f29d7b0c441774ebb8b5e177275cc19d1d2d3ade2e282ed80b204ca175c2ed010a0baa75ac2310aa205f604382ee82f705ec0be85a49d6703f41514eb1824204fa756c5ad1d593abe11982f89d5b098413f4eab9d26008a754c5b10bbd3a9e05d82709d4b058417d4ea39d421692122c2450115157e2af85d09d43007400f84c89d3f089c0f84e9d8a660d241ea4e9b84f202bc0724e9980ba0fa419183ae9d2f16b415c827c89ef13b427b85a49d2b01f404180229d2705d40bb85a49d230fac1d74e8f8a5e14dc4494e8d871a0152745c3f301153a2605580e69d0f0f9420c4e85844a153a741cb7308f62de2740c5ed0ba10e16021838500a939fe215842d0b46163413e8e7d834e064c0114e7b8b3616342e84e79872e11fa73bc59b0b1a39d629b85d089070e5c2414e73884a109c0114e71846e1572737c25b05ba0b4a736c179044e06ea735c237040539a61fd83ff1541) (q (ReplayFast.packedGroup 6 0x2645f38ed517ca05ac1138bd50ad22fac29085c517be0a4c167831713a62f841ca83cf13790a4e04a808d170202645f38ed517ca05ac1138bd50ad22fac290809717b22f7c44b82cf17d205645d180a5052606f45e84293804e05bc14981ee97672ecc23d8bae9d83316c23d85c51d813c565fb847b18313c1e220811308ed3be60b58227172e3bc60148f01179d20762e285d908f62072773c5910b361162763ced5187d2ef617b82cf109d15a65de816b810e02140b5854d012a025c04c8bd90ad22f9a5dccef918a5225e2e2889717bd18d629089d282d705ac0ab8635172e02142e28095012e023404c8bb717be2fa45f58bd917022f9c1048ed517aa225e5f282cf0a4211ec4e9416b82d62ee231ac16b02b22ee20b5c095112e3b1c0b58f2c8c3b021c042856482d702545cb8bb702d62f74180809717b105ae44b809505d60a1c0b546098c3a18d430480f49d8f2e5c5db828902d7029407a86070c76186c0b549718b8a25c416e82e113b124de2e28937143e0b8c4cb4e97812a2fa25cbcb97112e02540e68bdc984314845fac09517a92f1604a8bea977b021c0428ba989ea15425cbcec51772012c5cb80951e262f620b5c08500f23b1c0d6816b17a92e5e5d48085012a02345c08f2b04122e5c5ea810901463b1c76b80f092e317144b882df12492ea65d48ec5177302545d14ba982a60a2479640f3814603ca5d3cc2105122e9a5d0c22304b92e6611a899e8c4b18d43124a3b844a15324c5c089083124f60b98218915702ac622462d8c4e18b2104c057041207ca451c2250acb15942a64897812a2f4a42ecc0d059e3082113c05b044d214e05280f09093054c3afc22305dd19fe57983971545186675b80ad029d17d616f82f88b13015c1078618844f05e411381f68527189400186350bf106fe2b4854c818f095413840298052031c1498589037e2f7c04d8c2084bf073461541d783c62da20dfcec50b8e075c3af85f50b3a16442e482a7054206d477881bf0562085c33f41d78bea16742c885c905ea19fc11a82a7054206d477881d6846b0bd412f823513e51d7e18786308d4b095416c467f90a6228c16f885c8c63097c4cf45f58b92016c02b82190cfd16265db80c701362efa149c0c70b123af45df41d7837e085a063c0290b3a16440638f2303ae0a4c762839d02a62aa417782a3048e09340dc889f0a923c8444b42938052031c14982eb06022f02149c02903ae031c7918293048e0934765889f177a07245dd81ed09c217d2149c029018e3c8c2ce859105de055c14981df05450a4e5db81c7012a2d520ebc0c71e4616742c888a3048e0bac177815703be072415140c7818e16742c881d717860a4c123825f03be3c1a300c1df053d0a4e0eb8bc3018e16742c888a305be0b8c42e884905623c1a12fc25f05ba0b8c51d425f93160b7c49e41d783be3b14063859d0b220a840eb82471146097c42441d78b3a164415080c703ae24f451d825f85c630aa0ebc59d0b220a840638c2b05be0b744c540c78b3a16444f98853048e08f44cf80c717ea3b140ef82a10d49031e177815304bd00a62ce8591005227cc06381d71e460a4c762839d02a62aa417782a3049a06e44f789e70beb1524790429383ae031c014825f97822edc79185f503ba0a4c300875e83af031c01481d717e908d6170892a83af27cc2ce85911d8a077c150892b175218c44cf40c7805227cc2ce8591018e075c76288ab046a30845cc825f133d2e662e3830e846b22ac11a899f058a27c212fc2e104be24aa455cec513e616742c885c706160a844cf86a5925618c61708c2a83af2f045df8029018e2f0c35289f303f217142e38631010a02240eb8bb903f608045de8b7f03ea08ac0058bcf00e617645e684a1113227bc11b830f133d22662e385c9081e15da0ebcbbf03ae025c5aa463180521a940fc81f3177a07ec0ec8bb8818f07e47658f230b122ef45e085f50526031c3af8bb70c032e840858b548bff055c15145899e46054c7738aa9183d0e76791825d82a60bca014c59d0b2200a416d860105b2097412d8255073a3b142ff82df0b1218c40df8f25054e24f2318cec50b3a16442e38b988b1316742c885891e4a3a5c15088aa8b1316242ce88bd127a0aac13e439d83f217145de805b03ea07cc005802102e605e4044821f075e2ee45dd8bbf179208040d68b7f0c3a01cc31a83b10c620e7418b8bc5079e2262783c1c9053d18063008f0703b22f02783cbb903f62efc5fac1df1781180616d860105c60b7451d8ba90b8e077c1874ba98b8e0c32300cec505b617fc16f8ec50b3a16442e3860117330a84186893c8c83124c25446019d8a180449e82c5131118062ce859104bd17fe2ce859113160a8412fc1cd054d00a62c4859d0b220b5416b825f04b60954014898b122a0aac13f827d0bfe3c4476282a08bff16742c88bc31e463c9c177815705463c540de8bee80533ca40148f0716aa2f04063c1dd03ae2efc0fd8bb8805307e45e18b691d8a2ea47978b8b1e562e645ef81071d8a2ea47958b9901e2180430386410c7617fc30d80c71d8e00a460081c117e93cbe0ff81fd17ea074c6104f299e523cb604a8bde9d8b054476240c780b217147958b99018e04d4098800900dd3cae02c85c5015a05140984f299e0e02545db4f2797823c9615882b91155) (ReplayFast.packedGroup 6 0xb3c34f85c7096a171423d8001139a190c31481170eb605945f18be7063210041ae40a7988202745ef40018c42183423d85c5059e276400080a703dd1a7e0508b59013a2dda2ebc0a116be077460742fd83c22da2149c287014224dc74181dd186205ae23d8c36800300040b88127180a11ec60440a1852602840b58095013227cc75f4293852600a417e8227189e2e5c75f81bf17ea148476942fd814216742c882fd1d8a3afc1d7c84917420c0415142fd812a0a4c5db413398022ed2078cc23181a148461440a19d7e0a4c014816b0b8a2bf40508bc31da60164099801f01e2148461f83af07c2313a078c0a105fa087c60840a195fa05ac37480a1044e08842eb8b8100ba3a5a050c6e9052605ac2e2869f0142017474c83af178e007c09940a18d3e2bf43748293005205ac2e2859d0b221bfc02c8ec50266175c15380a1015a087c078898f103a2e0c60a498f976a306c60582891da22cea078c21f0b8a01640b58133015a0284762829300522f145c18bf7177230145d78b9d02e217641448109126203c40f48607109a18ec120861b131e14f40d84b838526308401446ff852605ac5e38b810092016c10f808a8d3f1ba42e2816b0d3e12842578c4e8d3f1ba4149816b0b8a1a7c02e83af003e3adc0468c4f1daa2dfa34fc59115fa0d6c374859b0d3e16442cc835b09f60a4c0b58bcf17762f345c085d909ce016c10f86ff0115175e2e285d697030a4c77846e983920a4c04c8b8b011201f4014816b0b8a1ba45c08b91026600740fb8b830a422e7c74c8c4318912e7e62783e3188d2e465e583e3178d2e2e044807d052600a40b585c507ca2ea41f58bcb18a204cc290801d03ee305a374c59106b60264044829302d6166c5c58c430dd12e2e1498afd011201f4014816b0b8a16742c88b9f1d8a04cc153801d03ee02545c58beb0a422f925c5c5910b320d6c27d8c1917222e2a5cfc29300522f3c7808209011a2dfa59dcbb5173e2cec6054c018a422e9259dc28916752e4660d84e717f52e2e60d8bfb174a1764144898495fb06fc62746e997961a7e76284588baf01640998011011506fe1f381be85fb0a4c0b585c51786304402c8eff02650a4e04a809717b20a4c04a85d68527025c04a8bd903923c240b58293012e023404c8f05172202542e2869f17163b4c02b8ed5187e14843748afd07c6022c12182fd14312bf66008ed30b8a16642c884fb187a139c57e469f82d617141498f09059e1a8434f80991e0a025c0468b911e32022c2ce859118253c662e289d913a616642c883e309f627442a18ef89e13025c784808d012a3c9a609c2430c0224da5c8c5c50b3216446128c4118b22e441678bd113a6276462b85210a8631444e88e9907d6304c27d4f05989e0f9c0df8ebf812e3c22627c099012e30940ef8c3492e30bdc4cb493792e224da5dcc5c5177131362ec84e71601304e7828c5097a3171416785d913b12e065c08c5907c6313a5c1cc1707c6304a5c0c3e707e231224dec3f307ce315a40ec52117a118d62e28c4d1832316c74c82cf0c6a314a2ebc16b04460bbc1808bdc837f08940df4523849607ca054c1391039029e09385230bae02a405385848c5f18a4321862e875701741d543ef97f608245c1429382d60a4c1f78095012e023404c8bdf17b22e0411182ef00ae2f9c18083e5137927ce1118f2493d317144e0c05d075d26f675f808a8c6f154c4f985410c6d26ee18c835c8c6f3c644f444e58b92017c1da83db137a27042a189ba87df0a4c0b5859d0b220b6c04a8097011a02645ec8f27059e2e0402b84e507de3a5c31b8be517c62f4c22b88a3054e2e8c5f58f2d85123ca6290892a87df0f941f78c4889cb025404680991702015c04b8bd91e4e0b3c0b584e51d2e3ca476a8be69d2f011c74b44e585260fac2724f2986b616642c888a309f62f945f58bd30a420e52793cbd504122e025c8cb910412305a790cc1b04122e52272c099011a025c14983e507e62ea46288c251722082460b82cf0a4207241ad85990b2213946034f0580ba17141d780151d2f08840454be185ee267a5e8c44b188d17562ea8584845f0fcc1174ba987ca0fcc62c49e7895e1282117c22f175115a61f988a285270a4c74b44e589f60e5627389e68413087c104429397a20a4c1ca82211e410e56023805d02d6025c04c808b07c20724612429385262f445f08f2709ca025c0468099072a088c78244e58b8a02242c88e990b3213ec167808d013218dc2b485d913da139c2724f2797a205ac04a80991e4b2f9c621c05d0b8a0f8462183ae9df3077c61c429397a20a4c77c821f1e43025c04c8f059e4a3b546124ef981323c82149cbd100ba05ac04b808d01320a4c0fb801301160f84612820917213bbe62a85990b2213ec27189ec97c32f847778225012e309a777cf0517c2026462b4be19dde2f84112847b1df23b54792c097011a2e1a790c08d05253be6112809718453bbe5f082250132025c6124bbd971e08640fe8bbc9d8f016c0454c43802a022a5f0cbd107da3bca5e8c47b172d2efe1f1808a972f02545f2416b810a021c5cb8097011a02640b58bbf16fe2f2c76a81bf1df1225e2b984188ad32e5476a8c58872b310c6208b8b08f63b1a149cc19170a305c23d8ed5182905ae04b809502d62f641498eef17b90a4e04a808d1702))) (q (q (ReplayFast.packedGroup 6 0x2d52054c033070900060008c2b00c302840eb4025859e02a2000c0010266048c04280790b8e0004187802501420454248815900c207cc14980f116b2078c5ee40f1813616742c882a7126e11f45fe8c29174e03c411a8e79059a2484498806d0a7e150c496850703590b3649b812105be15a4036895881e324dc23e82cd0c6101862ce8591054e171c18780f101362f4c5ea8beb17460a2403040f181e221745cc41158b8e0004187802501420bf45b18bd9185204546134123800204cc00080250246026c5ee80a105a10b3628f891d059a250217ec5c700020c3c01282fd014217145bd8b591d062de417b85d9143d048e2e3830f014217145b18bd91852045461384e5005a048c5ec83e5013a3092272c08f170d0a4e02d85c91dc607ca08ac5c50b3a164423d85d9052624dc50f82a7022a058c3d5445781422dec5af8b590a420b3c5f041339e3a308a012c001026608ac781805b045607dc009808b07ce0092099c133010e02147794133800204cc22b44e380863a3222bcc15059e02845b98c230b8a171c1878be505ee0d7401683ef07e6048e250804302450fbe2e28997134a02845b9804318a6124c091899886bb305461185c9177904ce09983e70b8a279c2e38001061e0e041ae82fd85fa11ec04d8be886bb0d746134381814217145af8b6316b23a0c167897086bb11ec17ec1e3052716742c885c7053e0c2c49b413380020092091c46708c60152012c025184a026c5f34025813e3c2a000c001004a1874778820916fe023c5db4025826600940508b7303ba30c2012c02504120784087c0a116b2029e0478b4a804b16742c880a7054e0fbc01240a98a422e62053c3ef02460d6c000808500f20564053816b0702043c149800b005a07dc054429380fe03ec02a40a98b8a02a416782930c6a2f443f3845717d50a4e23d8ec117d22e4c29081390fd102a660d8b8517aa02a460c416b81422dec7418b7916b22f445af8209029602a45a540a7800205641f7812306b6171c2e484e3014e0bf410483db02960774186829302d50bf617e835d17d2027462b435d88f62f441ae40a78b3a164405344e38b8e12d405085c516f63a0c5bc8b7716b217642528af087df1874000416b926e05ac090856885fb171c25a85c5182e2f5478a8c19094a259c57882e3139907be2e384b5014217147418b7916ee2d6425289cc82d717144958925072e2482091c1230267028417e41238b22000404388a30b3213ec04280790b3a04cc6028c5509c6048c04388a318aa138c2c8859909f617140ac8c530bb23bbc58082cf024230544168209029504ce0008087114616442cc84fb0b3a04cc1538ef9004a079c104814b02d607bc5e9808f07dd07be1448ba3011e2df20b5c0a102d607845ae416b83c205aa0d6c5c5125225ac09087de82d702845b88b4b16b2139c09c87de804b078401241338b22000404388a30b3a171c0ac81ef03ba0a7c186816b126d048e1538baf051224a44bf8985059e0b7c29f8c151276148c4c04061859e3ca2012c0a116be0b3c2eb400181420bf4000805b043e07dc009820900c22efc0f0802480c304cc000805b043e07dc00982090b3a164403082a70baa0e640d685c904120f6c02d821f03ee004c09185910b3213ec0f386050c0e13940ee8bfe89cb17241ed828917622df45d683b509ca139c1718aac8c0f08240f386070c1a0fbc3048c068c0f1714303896a8c1b139c6248b8d0c130ed44aa854312b1181e4bf839712a5181662c80931e4117560308ee6859b0b342ea4123804a0e640f740618b22000402d821f03ee007400982090b3a048c1cc8061004915a63f187d905be1f6a1ccc3e50115048e099800100b6087c0fb812303df16442cc84fb014217145ae8b7b16e23a0c6268b788267000402d821f03ee02842c8859b03de0fcc1f8813307322d52099c00103de0fc41f9805b043e07dc05085910b3604cc5b48399824611620f7c05b043e07dc0098ec6826706fc000805b043e07dc1048025024604cc0d6cc5101262e3a099c5690b2216741538209037e016c10f81f3026611ec12389368267315c0498b9282470074009859d0b2201860ee829f022e040a012c0a116ee024c5a54001814200040f78ef1035a183417e859d0b220a9c1678025180a2ebc62a8171014a0a24498892b0a8618240d84025859e16742c882a70b8a009403089d3026614841448c0a80c30094225847b17660a246044025859e17143458925125604cc2908399014a302c0b880f50c0e181431d863f0bee188c307800303d6048c012806103f204d40378b948c1b028417e859103de166427d81ad1de2167400082a7059e18346028baf18aa138c14489288c1b06b40f78ef10b3a164400082a70c19186e3ec82e10fc9183616781e10baf02845ae8b531e5a2dea0d6c1ef1de200040508b5f18222fec5d280a5051203d4303863b0c36074c5f6816d035907be11280011e3e16442cd856908b100062eb800103de3bc222bc13917290d7662d85c706b90e56121808a86bb12d41ae8c5883df07840f7435d8b8a0b3c5e889cd094a2faa0f7c0a10b8a16642c88b5d16d22dcc5bd82cf0a42274c741845709f60e545b840a783ba0a7a000c1bf00022f2c04e8bb68003228c0df85d707e60fc405381ef00022fa404e89bc83df314404e8be48003) (ReplayFast.packedGroup 6 0x121a031c0630d6204d402b8017000e016c02c82c30572197c0728689017e33d469e81ff1a811ac609a8057002e001c02d80590586074415c865f01ca1a2405f8cf51a8607f46a0406385861a0c02b805b0d62197c341813500ae005c003805b00b207440ca821901ca1a2429b80bf0db2018c67a4b8797460a2469a8d7d027a340a358c24704290fbe3588b8d170e005c03c810307de2e92275c4eb0b490fbe236867504b60b5409086ed00ba016421483ef0e0e12447544ba5802e01e4081846d0d312e8e02b80591b4a34fc09e8d048d632e1c00b8079020611b434c82e30e0d1a6e02b805b00b2341c6d3813d1a811a36358869b05be1a325d0c4bf0b492e7e0f48526973b12ec2674b7d80ae01645bdcb7d16f6354c09d8d188d630b7417186b096fb2df46d54b9980ae01646d48d09027a35125cbc41907b52e5624984809727017402c8b918852121a5c7c5ad0ba12e3602b805902952e2e02b805902992e1e00b8079020611b43544b85827a04dc6884b838466156a5c0c41f086d2dfe1fb855c96fb351c09e8d0a96f704dc09c8cfe8d43124c3504b79807201ca5bbc5431d752dce0f482d2830305fc0c085a4873f0c641b0862f073d0df618d837c96e3254c4e04b6d8122026c6314b6982da061a5b3c2bb16c7035c1424031806201525afc541150d1b5625d84d08d672d7c35983350da92d7e19b83310d812d7611b82f896b700ec0754b59816e0bb20f5c16f03fe07aa5aac4c50b721692556c3e915590ba60a9822905d12d4e0f4853f1c2d2d3e11182f2969712e42674b3b848e0c42583c0d304fd2c060ca827c95fb179c2e840ed815a04b2074c0ed001203a2578c53f0bb92ab6191836a955317142e843598bc617421a8c351001a0d6250fc03907920c741a94a1984a609ba4f9c5a108ad279e2c084cc93b3108c22149d383460a0a4e6c06d029d26f61a48442934b16ec22c49a18b760a824cfc19d050926662f485d0931f0d2422b49818b7603f4150497f8bd6093418841dd8b5207724b8c1670959259e06f844292b3130c260802292ab108c23e4953885212224a0c5870ba124de0708282926303140a0492b85860c42492c5ab0ba12486123830a923b0ff41de48ab897614aa451c22904b9222601c807090bb0eac44489c090a700b40384849893a20b6214847c903b0544059812c8fd314dc1ee47e5816e04b23efc429092a11f2374c12d025e02e423e468b811210520e5c1cb0dd21a2a3ecc06d02951d6e26485a48dff0c9c19285a4835b0a2476c81ac8dd302540ef8dd28d3f0f8c1b5468b839607840ef8cd08c870784668463f84c209f21bec37d06d518f60228157011515d60ac81028adf15d42b785d08c7712e426846378112104a31ac5c308ed0e66111815b073118c60ad86308c67039c07680af04f90a6e18f8356852b0a6c14a85a48c6308c4745462986ae14cc1ed462787c6104a311c5710ad61742310c25505a5084e10985d086070c0c2e8461d80420d5230ac25b05a9183e74981a88c1b0c6c1b5460982ae181e05581028c0b0c6c1be83568bf313741ab432186360d5a18fc321063e1692152c33307f60eea14ec29d0b2e0a922fbcf0f06bd17ce05280f48be301245df45d781423a0a2eac3fd077515a6313863c8a3f190c28f45658c861852001c5f90005148e2fb80028a3f17c400144e59e462aa226fc05b1d3d123e2998e8e891b00ec74d407780ae01da039c05700e50a062d68280850716b414143a980ba0ea21d6c05d075906ee02381ba83ef016c0fb41f180b607c20f9c05b03e507d602d81f489131714244448b8b8a122a243c5c5091911f62e2848686d701241b54103808a040a02ac04300a901c602b807080df015c037407580ae01d222bc5a909bd110e2d5844284ff16b413f42858b5a0a1213ec5ad04f904b602c812c8263016409843ef8b8a123a012c39300490ebe0508b06822304444554385808e39b21c0c0a116f10d760508b7685fb02845b942f781422dc2168c0a116d90b360508b5e852702845ae425f81422d6a11ac0a116b108be0508b52844302845a7420981422d520f7c0a116d1077629985d08397072c0ee8cc5012a37220eec1cb012e026c65141cb8396078c70f41d78a6e085a0e5c1e30136374a0dfc53707a906b6144885282d71284214848c804b00042ce8591004a3b141d7410f8c4e18ca012c1e101e20774012800104460c04177815b04660b6c05085c51d060be450c4025804a08240ee810e804b07740508b5f0a4200945bd4001800205ac60f809b17b905ae00085f2824702847898b62822b01640aa839881e302845b340a79dee30e2000c00103c2047c01480a116e62d640128b7b0a422d7c10480a6804b06fc34f4001814200040128b5503962f02012c02504be0002012c5c7004a0c3c0008227014203c45b98c2317ca30541ae82f7059e00b44d2899f07de08bc62a853f0a862684283899c81e3000401285c7061e073c11380a116c60e041178456804b000405081230002028408a80f10002071c0508b7b0d3e15cc050822716be0b3c29085c713de18dc0e281b9061a0092078c001044203c41f9856481e3000405080f10247071c5b440f1800202840788115838e2dca078c00101e2071c0b540f18002089c0df81c701422d7c16781ee800300045e080a103c6)) (q (ReplayFast.packedGroup 6 0x14cc32c465b809202546f4464f98162ff460c84af0962025460f46478102001400985330a5a14d4327865b00e6191c0f883fb1a6238640ff8dfa983f02841b68049002a00146108c2508820d5c1a9811b183d30966ea83731ba130866f083731bc53066050836d009200540028095183237946108c2388820d5c60f83529843046c6eb4c198966306260fc533180930666f783731bd5305e0858de29827143c20c4c0b981601246098c159aee0124021809918f5304e0248c0b1af212bc5fecbfd07021bca606c4210885302e605837106da30346098bfb008608845e04c1386e6359c0ef8c11812e3582606c36d18160dc41b98bfb0086088422d8c0d1af635d42598c08981b116c5fd8043044212bc6b98bd509621742605cc0b08ca0e02605cbfd008631fc0218b4d04420db4379845b095e12c463e86e118132f542e84c078086020c20c8573013631ca602c011000a2e3c0754c0183be331a5ffc10b0cb92ff620084a697f7005400285ab0b520d5c5cd4bf79b1e042c6e74bf59c8a2fb61b88e3c8bf3005400285f897d72fac6d7813b1a392fae09e81371a1d26f621089bc890b12142504be98a6e01b41ef4be58236110423b4be389ce1bf25f0c31907352f7e20f84348d031a0434381850ded2f3e5e78c6f18ba04e46364bcf979e318c09d8c8e979f04f409b8c608deb0054002852f09b60d52377cbd9199d1b8602486e106e60dd46b846e18092010c63d836f18f11b6e0228043179d0e0622f85c300860054002851117be146c1ab83810d7a1b6c5f086ee8703146c00a8005070214441ab85c30dc2145c20186c68dc30ffc28b80430dc21bd45f0c33519992f7e04c838097b30dcc1ba8e3897ab005400284db06ad2f4e29a85d093cf030c21d46558b5e15042ed43818caa11a44f38380979f2f2c5e78c75008a010c5e8c107190d2f3e0228bcb179b010c64d4bcb9796042c0868d36979735440848d80978f32340838c7c93cf020c03f84a10b8617142d38083177e279a5e2c10b1bad1a4e04186928703010c1c084690b4e170c7268bc181062efe31184188cab11b432a4bb985c23aa25dbc10b021a34e25dac049008a010c6c88ccf021637425ccc535034627ce4f9827c93cf01140218d9319a6042c6ea4655894e195246ec16d035d201e01680548f9b3a541b546ed87e20daa093c47b024d1bae215832b0b491b9e057800b04c603922b4c14501d915161d1884882e314840b881af03da187c11c85690a891b76036853707b51b4e36986dd0e2e030c40346dd817e03143ca46d38e761f3406088dc8da31084367c5bb0b491afe19a86bb8976133235bc2ad1d591a9e214847d155a116234ec333099919c6338857f0a491a6e76982310a911a460a58149006a01ca33dc4b9099919e603283c08cef279c138467584ca03441414671892611fa337c53d097a1492336c53700da0862335c2e105f519a618582330ab1199633281ca8ccf015c02d85350346086a332c05700b6091c0ca82148cc7065414241cb83961aa40e5806308ca145c33c86a70d4601f428d869d08320ffc02b805b1a52383c0fe81ff1c4207546f841cb83961194331462980ba015c00d80070c520f5a331c1cb171a1994031807d00f601e402d86830cea198c5be870505e61c1c2a68bb30e01198e36c80650cc607a4380466380ae016c69041cb83961a0c33287010e0e192612d83d985c62dca0e5c45f172611a434881cb0dba1afc37386d3059f107c19884348397018c23481cb059e117c00d80070d220d4c03e841317260f643248bb9176e1b42324cbb70d750f6635b86cf07f2129a167c45f0396179c031807d059e19b423483d9083215cc18843d9894e199c02e80570036001c1ff83f90ce219a4286852f06ae0f62167cbb50cca0fbc03d8079002e001c23680e705e60b3a0e5cb9300c60fbc37686490dd601740e58017000e11ec22f846d01ce2e64331866f0c891926335845f0cee198c090846d0c9119de23681e9002e001c073869b0cda124c33b466b802e001c33d845f08da039c33546ed8bce169c376805700b205342e88bc1177d2f0e1fd85569783018c03d80790ada0bcc1854bbf8bce1bb42d385d100fa017402b851b0a2214e420c869108820f5a5dec05d00b2122a5ddc3ff0aad2ed603d80190d3314240dd469587fa129a348c05d00ae1a441c5838707ad1a4603e805d00ae006c003869106ae0f5c1ee86938ad61062348c07d00ba015c299850d172d199634c8bb50cca2e4c349466588be1a543328bb70d212ee61fc83311c792ede02b8059029a02ec5c046958d2a005c0038059026a048422f846d0d22192c073815f018234ea5dac4650d312ece1718b5297530cdc2664b878a5a174233ecd511a8a04e467e46498cc6192402c867d02be36a2031c2c500c52df62978ba8859f1a6c5be82cf170d2ec61298baf817e09c25d6c25304e119be02d80590cde07a46bf8d41020e369a5c3c05700b22e1c5be4ba980ba015c20783da8cd719ac37581e90d37016c34d8ba9027204ec6a74ba98d36015c02d8cf9026e344a376c07b00f2017417980008d63017402c86b080c71aa40318ba90cea04845c986ec97531a6412d805700b20ae43448ea702992e9e25d81e9072e14aa5d2c41f018610da031c05700b2018c0a586749747060c60146b18846) (ReplayFast.packedGroup 6 0x188a08dc59f0885004e00984db04f6046c110836d0dbe010c2e08c0718dd1b8660684768443020c13d836d0236106426d804301e22d94311411b89b6088402480430236333c666836f19a5046e11084db04f6004c02480430b862fec08d8ceb094a1bca08dc22109b61b8408d85c306da004c2488049008a09ec23b843f08b216dc6088bfb008e010c5f1836f094a32cc67484e70de12f8e0238043196e2f8c6794c11810602042a84bfb8092010c5e6cc9f194a0dbc65046cd99820dbc663427b89b608840098049008609ec5e68ca10086327c02186cd03be3262366cbfb09661b7c366836d17ff17445fec0430dbe10f45b64bfb86de010c6524bcd84f6136c5e6427b89b608841b68049008609ec0788b65199e33341b78cd3011e2f946334659808601246678083010218b41b084e109ce196466b4bf5813a33aa5f2c4b3087a174213dc45b04f510f62e6808307a22ff420a427b8026124411084db04f6173425a8043087a31e45a683d1011e317221ec11b0026124411084db04f6173425a86df06da010c5f2843d07a2023c6344be58236004c008800501ce124413d85cd096a01fc5a683d1078a052c3ef82ec97ab010c5b6808f18c92d361b68083082a14b40b846fb86de323213dc0130922308c11084db0d9a1b7c2e884b30dc2004408d800508b603ac13d8457169a1bec0b84b4d80860274673417186da05c237dc0130442136c36686df0ba212cc37080110236001422d80e70bd217b4040804317d2093c04e809b198d1b8602186e118f91b7e2488049008a3b9a366c043002200142d685ab169a046c07546598ac6153a2fcc0450086023c62f45c18236170226dc5f909b6012460f464788b6039a2fcc4db0092077c04b80951b8d136e02684da8b83020c32c841889b70dcc1b8822106da020c02484db17ea170420c8573012e38722e0c4670ca1136e1b6822106e20dcc26d811b08ce191a26dc36d04420dc41b985f90b821b3420784da8d9b191c366809703be38aa366c0a10cb31b34311464781422fec5e08d728b830db4110837106e6020c32884191ae608841b8808306da004c32884190922308c05086470b811946232865c8c8f1b3402480450b6e116421f811b00220014075865104ee308c2db8439083a16922fcc37306e208841b680830092191c2fc811b08ce104c5fa4647810635cc20a8573012e35722fcc37306e20284110836d008a10f471e8d9d0b862ffc6f145c18b860dcc1b880451b3a0db428e81d908ae305c32344db86e60dc41108445812a378a21ec6cd01061962110c36d002a0014222835308c200141b68015088a0d5426d85f90b86010c1a98441044210f42e0864f0026124404180810092011422d8459082616dc2dd8bd505963054287854f17ca31f46398c810dbe155437d4be586e630425eac01309220124022836d002a00142228353087a11642cb844106aa137414146df808e010c63884e7190111160098491009201147738bd5088217e408d8005002a0db41ab85c317ca111461885e90dbe17042808c3701060204021854f17c633cc04e8ca8986f011c0218cb7013a325a618c0950b822f5422085f906da170c5f286df1853077c1b980971b952f565ea832f06f617e45ea81df011a30a41e78c109853025c67d4c15860e17425eac5c106e6010c04e8c6e8b8301245ea85c11829309e0f48e6e89d315042744c23809201142cf859308b117061b685f90092010c17b8441023611142e0832f08761b8a609c54105c23aea5eac36d17aa012402182f70c9e1bd460c4bd586da17e4021804905ee2f54021804918f6020c20c80970ae6357a5eac11b17ca170422245f986da193c0418015000a17e437a8bd506ae304c02180f1183312cc2e846df8966119c36f4bd58bf20db4220804318ea020c04b845b112e356a2fcc049008617e42208c751aca0dcc6b345f9808617e466980951ba917e60098c2306da0014021849100920114008837318ea17e464d84a517aa119c60c80ea97ab010c0788bd50c9e17442df86f29847010c0248ccf183f02546e84c1984fa302e2d18c098b2e1162602c18504e91bd604183cd0dea10525fec00500e62dd629885d08d67010c3598efa8c9f005400285ab0b520d5a009cbfd0086193c00984af19aa329c021809b03be332232cc6230829111622086de8027193c021801319e20274653401398162ff4327865906da010c258801306de111408d847301e22d946048ccc888b010c00a8005088a03c46118ccc8dbf1b7c60244458086111436f809d193d1b7e2208bd48d9b004400285ad0d99111604f81df08891b362d580ea8d67020c0238043002a27a432dc02505f911160218efb16c21742009c64f0086302c5fe8cd308b6010c08d8b7506ba12c41b68011000a03ac2e88277092a11342228bd50b4a339c26a801302e31acc36683330dbd004e26a8047008632dc0418081002a004c29b852f138213240f8854d19de138465e8cf303be05c466346598086193c0248ced088a193c0218049199e170c5fe8ced0962302c08d8b6f05ee0db4008800508b6113407586e30ba209dc5ea85a519c6135419a86f68c9f2ff4605864f08b619622b5c0830ad60f1420a465986e20dd4050836d01060124022865b095e12cc7238da31bd6312c08d810b0ca217443118335082a)))) (q (q (ReplayFast.packedGroup 6 0x34d629f85569a630e4c33745798a7e14942bc85dc9a4302ec0a443bd87fa01941de4d1d8a82156268cc3fd0ab934562a08d13846e1562688c31d0759343e08184589a17124c2ef4887830a221a683c18519e134164488c9912e9340e2dc84c70b4933fe5d6897499f700d40374cf986960f7a678c27319e2134267ac03d06a933ce2db85a499e30cbc05d844299df11843dd4ced807e33ae01d844299c70b8417c4cc9866e0cd45234cc58a8616bc2ed440d881a2fa20a1c06502851d160608744997b23945708881193e2b4a654c5b90545329e0c28b6c887b093421e4ca38a2e244a650c03700ed327e0c28b9c9933061450c441d883a10da5d0c5b71741321625e85430a49081e03282068d1f004c3474c838466085a640c4bb175131fe19584c898fb0f841f6857698f70f841d44c7987f212b21f4c32307d20ea2639c199042d31c62078c0698df0f8420c4c6d82c205743d64c6b93820f841ef4c6982be12b2633c15f09511dae3b587f298cb060c26949678696259a631c2b1053931862d58aa898bf004c36546ad80261ab262dc08702053166176814a988702140438c4298af02ec0634c55823e1a92629c01f001a03aa628c54315e517962d385e50ba1313e2158022989b092410e4c4b8b620b842ee4c498b6e13ea623c0c5018d310e0fb80211381310616d85dc987f1bac4e04c3d8b86326a5abc24716ad2b7e56f854115ad29ee29f854314f50b1e163830c962f14fc2a18b16987314fc2a18ad8986f03140618720986314fc2a1890a985310b42d24c17885a03fc4d24c11963e124c58243598b4e0d62603c5e909692e5620f8b9495fb169c57e4c018a7a2b725ffc2df13c52ff6123821c97f715ac5404bf5818a2eb21a6c34d17cb069422b4be39ac635ac2ec8d6897ab16041384bc1906203145724bbf8a823aea5d5c0c504e12dd606180c50e292db6062827496d70cd436a4b69980627c25abc19904391dae0af876a96a3031421d4b4d80261b2253fc3ff095904fe0b0813e933f058451e4583886e160c13846f582c212b2274c5af09d11bc6199867a8ce314fc33846d18b561b4236fc02716d10e260aa83888d9b0ae44cf412f8b8a04c400f812f010e27040a980008d67010c78986b28d6f034c35b469387560ea4211831d088519660c282068ca311642d182a28c9f0fcc31ac15b0941185e19b86d48bf315ac53f853d150915ae2a0853f14f1152656d83371555151e211848889bf055407644db8b4a0c7c242c4c7004510f62f5857687370c5c1d9839a82f305e426f4401830207da1c4c3eb09090d4e0598c4485ef17a45ba42218a8e02242a441718aca185a079c03900dd023e019838900a9005627381ae802701140218013044200540478c8306da0dc40b88045008608bc0418bbf06e601146c2408f812a010c0098045002a03cc0478c8d0802170c379408f808601145a8822f05ed0056009822106da0054047837102e212cc0228043045e174437a80951b0505c6022864f1755023e00a80450086004c1178b51183201140218c8316a208bc1b6843d0bf1005602280130086136c64680f303be027c6424013802a004c04780f301760db431a801302e204241a94171811e005400980f306da010c2b5810702e2194432c84b3095e329c5ab81df17fe326232cc013011e15ac0838bfa8ca302ec1b686358b861b822b5c08f002a03cc009836d06a618d405d8c0c86a70054328408f802a03cc00985c3011e041c32e408f81e6170c0478015002619740b8836d00860424652865903be15aa0b8c0430469023e04e822106e603cc02181df0d99005623380f30de205c400a808f08da1004379408f86a6077c02f8043011e15ae5b68c9886a72f8c1b6804306a6196463181df16990d4e0218ca50136300200ac17106da0054002856b08c20d4a2b5cbc102e20db42b586f100861a4c65286cd813e3262349c17107921bc45ea456b87861b7a0b8c6f117821b34349856b02e20db40418be508252d3604d8c648b1b16342c3845882e315ac00a808313d211cc5b58be502e216a45a68c1897cb0f1c5ea4b6b8086026c660456b86da010c5ab856b002a020c4f48c19177d1a4e0798be30de21b345e0836d01062f945b584130d260f725b5cbe3095e12cc2398b6b0ba20db40218bd519322ff46534b6b8086173c2d48b6b07ba05c25f2c36d00862fd45f28b6196ae026c5b04bf586da020c021841917ea026c5b0862297eb010c5ab862297c7020403f8f0d00011b3611086f100862f04366809b17f52f060ef80f28de303cc110836d01420dc426d80950de2196404b81df1b891bc607981df012a023404b8d148dbf020c00a8005082611cc1a946598c9e1b7a26dc22101e6025461440f3802602ec36d84db008603cc669860b813a326a079c04309b6011c65882210de2333418a80f30cb2182a5b7c09b197d03ce02184db002601140798c868de3010c26d836d01e22d9436f8c67011e326a36fc6f501060f3c20985c19332105226dc095012e370404a808d04420dc41b6808309b615cc20a8d17079e373a26dc049012a309213dc23705fd0886024827b1ba208840ef8dc68443025c11042f786da2f0213dc0950443012402182f706da2dbc6508221013a33ac0478be518d50886021804919420db45fa80830832010c0248b6f05ee) (q (ReplayFast.packedGroup 6 0xd403b4f3f9e7e008a12bc25704e136b601680729b5300dc0394d4b93d20c740004d0985c6096c1694a3787e63f3a09ec13d1b5234224d4c0ad016212224cec2ab0c7d04f609e8d08927728dc4ce82e31275269e0f489a7072e26a2115c22b03ed346e15883089a1b343409d81371a353436686813d1b5934066a58d009fa307841884d4b9aae04e46a54d099a2e04dc6844da9827636a27e7c2310a993f362d58e809f9700740724125814a04927e4c18103e10d7e097820886330c641af4fc7810e10527e2c0650e613f0e0968fbf80123efa7e0c15502593efe00f83549f7b008400f826b063d208628d88068feb208438c81670fe93eee01780ea9f730c746c14fb78b9a085a7dac80703c93ece29882169f63036c1424faf807e06a27d6cf390046032413f4fab81c23ab27cbcaf105b63e5a7d4c19d1f4919a616d86689f4f0acc18442a985523ab27d2c2a90c7d3e6625d8f99099d3e8e12585eb061d3e862e28b8e9f3f00fc7ad4d95878e105a291c3170056148a5e2cd95178a335200ac16d00291bce12a82d48d7b1af43794f9d8b42164c1514f9b9962139c66746bd802611a435e4f999cf2060c0f382169f2f08cc1854f958a6a046c22b42c78bce0b1a7c9c06d0fd1263e2f684b4869b14dc1a645f78a66263a00ac4e70bee00527c8c11301653e3e01780549f1b107c0608436847f087410d823f03ed3e2e04280870a993e2602b805d07b93e1e556869f07a93e1607f82a29e7f03ec79f41c5838a0a9a150c5a10b260a827c1c41f08713e0624a82ec8e8f0b7c3a34f7f82b60bba7bec47d090e21240aa808a9e670d3c7994f7b829e052c0568b5a9ef300f40754f4d9e9a28fa7bbc42b06593dd60468cca9ba716ec6e942418436087412081f69e8f069c7a34f7383d21a927b4c14f029603347b4420383d2080a5e8c49512a52f2e5e58c9b17a231d275ecebd1df53dc61a483de85af079c08f82d69edf07ec17c4f6d868210942214f6b83f61882614c5b718513da602c80229eb701747ad484585c20b7c4224f6785be0b527b2cefb1d7a00027b1c49112a53c2e0958f0a8d9f10a436746198ba218640a5416b82d6122a7b0c21f03e105ce0b981f48167054405981029ebf054c1764f5d8d66052c0a780591ea602b4788803d00023d6e18e80229eb30eb4260831d08ad0b3e5748a8b156a0b3c5854f578bd6092c10b830f1eab08a40fb4f439e8621027a9c021003a17141768edb010e27a64f480009bd716a471585a91e7e37aa7a8c40f00e53d3e11885509e833d044534f4d93ee0b744c84e2d85be0bea715c2610d9d331e6638e2b06e238b2612cc2519353a56218812b1d2a3d2e6c184869d2b11f424483a902563a527a4c129091131f663e83aa9e8f39f479c8f469e6b16e407d85a49e433c8479a4f47819a09fa48fc2df123d3d1618d8f389e8722cc0f489129e832d1c0f489f69e7f16ec6144f3d819a008a79cc26304ca008a799c3411e6503ee1338f3881ef03dc08e80fb05d93cee22a84490b4903de07b811c9e7309a40114f379d6a0002799c0e11e653cd64d182e3127d3cce33a828304c6008a798c9f10a8627aa797c3f907813cb607082849e5316ec21682690b493c9e2f08ebb15fe124c58c4eb38b763aca792c0d305091d8e16e8762932b332c6b1810d1b9924d64ca82e312693c8617082df125d0e7e23d839e9e3f04044d24f1d85be0b4a559ca8907f22aca057c0af0162169278cc5c31c793c5616f8bbe9e1710c424448d591aa0fe44654d9d83aa09f26cdc0171e1532266ce8c8906e6366a789c1b305453c3e15c897e9e1b3bbc13e4f01866e3c02785c00701d62e2a784c8a5030a245a782c1c305453c0e15e830c9e030cd45254eff8a7a3b1a77cc4070115375e25e852698b7375c62d4ef78bd609141884ef38b6e1694242c4c509093bc619e84429d3f061413a826f0176160474f84429ddf062c0cd80229dcf0b0c4bf4ee38a5e0f7a76cc42b098a33ca769c42b16a93b462d88d0a9d8f2e742ac81fb1cf1292619b8335149136be28b8aec964701a40a74b17962e36bc5914ec588be2382335c1670cd53b061fe84ac9577030c2c14a4f957614fc5dd851b149d3afe28d89f89d4f08dc17f4e9f865e134274dc53f1cf11a6634c81e49d2f177c2be82709d1f0f2c0a54e8d830a3a2e1378581099d3a0e1ff84a69cf312ec2934405880a022a736c0c3175938e618f83549c3f14e42e84e1d8292052c70cc03501d537ee04384129bd710ac73e4de582ce1c9a6f0c2bf160d0aee15d8b069baf0fac1d54dd3885616926e5c2cf155d37260b384a89b8f2b9c2498abc9b8b00e40a64dc187f225c26d7c53d163536ae06182709b4f030c13a4da5846e14fc2ac4da38b9a0c426c8c3e9090d363e58f8b2112ea353c5924d219a4209c26c1c3eb075135fe1fe8d349afb0ed42ad42ff82ce0bfa6bdc11f1a4135e606187829aef0cc44f34483883e120a6bac33f08ad35ce2d885dc9ae314fc5dd4d6983aa0c226b2c50f0bdd2e5e02b805d00fa2e5a6b0c4c3031a115a6afc3fd07fe230a6aec4bd0a7a149a6a9c4931a9f14fc6a3c5b10bb5074618681d1061d35161fd83c098b73a641d58c5b08b131ae63583dc9a870cb40114d418d2a2aba69fc3970ce134f61fe85569a77124c2534d39872e321269bc2211c9d) (ReplayFast.packedGroup 6 0x38ae7338de7094a39923f1c2df05ba1f8a6d5c2551b5524b60638bad1259365658c8b1f198a2c92681c1c9044e0852679c8d7017e200a4cfc7b10ede058438e47fd9642267c41847ef8e1e1fbc0b387fc851b0a341754847826e38b240ec44f103a254a422c845108d328e16f86f296ff165c2c7859d0b46100205bc0b7026124562d58cf292270e947fb48c9803a2322488c5eb2039242629b8fa092030afc7fc48f984963eca476c3e11b290e361c6901282a3054476448e18a623d5a469c4291ef9090629882409193002474a48bd8b5a38aa367c5c50d9d20f61338d028fa300ec75543c980720c741e48354860b0c142e846ef8dde391239fc0df019e121206ac0d512251bd61f489548a2b08cc5bf40d5a08223e406a88d30dea0ff41fc851512211bd682088f911da40dc45e45038a62249206ac7d111c2146c46490410dea23e447688bd0a0624441ff89711ce21cfc06a883c8a071444480851b1192140c48484b91d8a13323e8c5111202146c4648435866a10d42bf84cc8deb145c48887d111da22f482088f90dea0ffc28d88c891db244c28d846d0e7e179c2d3904b1946410447c88c908be23848278ec5120214cc2e885c5122a23b4249903ea09f410447c8ca312220ffc1bd84ad021a10ea825d04f0922412a827c91511a6410447c8ca312220ff48278d3b11d9413e4698913208223e46518911105a0e4c234845f1192238419885d4970f16a45c34ec5866a3b1228ac515119141362e18dd4a097328c81fc911209640fc484504b8caa2452824c5371249120620f8b811af61202823c2b117fd411625f85f6a08705747164c638372318a820c465122540fe2848912a07b0fdc25a4bd38b522f4a81dc5311d0140e608f8bd0a06f11b425681670e7d40d629a824718e540ce8198b3f0a862d0a819c53f0a822cf2800cb41169214f45a34dd9a002332a6cbcdd91b2e042c66b50318a660e9419f83dc8533055c14c86069e93127c7a4502f8bda2e3a816c5410aad408622090209fff00f47ff50279ff61bfa6c5cdbf1b16042c658463f83ca06ee11681ba855f0abc31f50258b7e174277bc4b9175137ae1308dea946f0b8c42a489d8a86375a1f9c3f30462056c0a59027204a28dc02c889d1ded40ae1f9854c9493292452b8333152940a61c5841a9a87037c2208d42a04b4094814850b169940a62849024a04f08c47bf502587e63d3a811c80b09923a8400580e49e07179c7814f4580923d12096c12d0262055423e5021807a314c1ab48df80160074073473d81ba0334242429b807a0a6a38cc71911be0304062873c91bf1e5c05f88dea03f0b741718a02989f07a46ae40b18162313a80ec53118c1406e4ac81a313c936e66f683b71a3d34ce6f68db9027234ca80cc03500e1405e5558ab51826255a80ac02103e9404e08c8f8ea0230afc7924c518a5e266257acafb18a22bd2626c531032e3132807cf3905050d2e1a58442855b3e9401d82a88503098415680d70501260613082ad1301403613082ad1d653f6e0ca899c9e4714dc10e480b803e003407247d39016030406187d29017202c05f88e291b33c8c40280bf11b13c8e06080c30f953b5e452889107fa21d267ec831017e245a67bc5cd061531966c98d670212334a62ec15505d92ffe2f6830c8cb314c429b841484e709540c28f7303d2196409d827296f314f42ab49ed9e460bba4f2c53508ad266e2f58b8e930b0cbc1c98f9292fb0cbc632493b865e060c36a49398342038c141475580de0f723a9c3c91a211d1e3a3875305c20b8c3aa43c7878e01cc0068c7a92530f245bc455f8ac2157a2a5c4f30a95249e24489c089e313c404a8cf689e313c462e41b183623b5c2f941ed83f607b2278c1e319f913ae27884ea90c709f4756803b01cd19f62108fda84b314c41248258827b04f433e485797fe28ba427c93b13da0b744c2484792fa28c416e89e4908b211449c82e31335211617082df124d1dce49d82e105be24a2223c451088e16923b1c763108e213c17188628ec7211442682dd10ad1d4e3a387630ee51d1e3a387529e9b3c847a64c3794221fe406288c090131d143ce47d781f626823e7cbf719991d262a48b2a8033006410d41ad82da06b238cc7191012030c3e747478e8e1d223a2cc370e8a1f5a805c4a102d6022a48fc2e1123d272e4b289cb05ba284a804c1671c59401e005802106ad40160b08eb099e71084679500381c22e2a7fec53306923e225abc53516ad0066003801920051ac603d807905e63ff2007c6b1001e015c00d8017000e00640738f6901d5400e12481a882d7171403e807900ba01640b550019b9a042c6c64d018212358a5f5cbeb1a013ff60318ffc9fff11041ab4ffd80ae016c0e582471242173410c40638562018a7fdc021003e09aa7fcc1951e490d66298835882370d2408d85f69fef007c2178fc1890e3f0423e40d581aa27327fac3a3092e11f25f2c535069e2f927f9c07104353fc626181910bed09660ca8216817b096405e82709fdf1ecc1fe878e9fd73fac4724fed89f614727f5c33711ad3fa61e383e108293f9e0c28b4a9fcb06ec0f24fe3904a03145654fe18e8606143dd4fdf901a030c3ea4fdd8f7e030c4864fdb88b211743764fd98b620b8c2ee4fd7858a24827eac2331f31137e24384df08f91876005861c9fa7))) (q (q (ReplayFast.packedGroup 6 0x6744ce50558562414e12386c6a0a314d4740504f833e063401146878a6a1a1a825c4c109863da220bc089082d4106067844281f30acc17380f905391ebe3fa815d02c21eba611c34f12b11c0e38184c1184540fe34f83d6a06f3a84057472b8e2e1e2c032872a8cff19fc59350339d423ca2817c181042d407e0048072a037108422c500f8a8e0fac7fb500b82521a427a4c4291e913f0e4ec8fc30a8d3fde21184de9feb16ac2e284230b493f560178442852f168c14b84589ed3038c7b44fbd9b26042c6694fad8026053a7cfc39312a93dbe0ad808a9ed303440114497892e11f47fa898f074e31ea7b1c0cf00453d7e06780049eb70b9c045428183360a027a3c42b1bd13cf603383549e730b0c3634f3585c63b42754c2db1f4536a60a782f718a236a2213d003084d107e20f894d151626d479c8a610c2b0b8c75484911e6a185279cc9b505c616c422d8d0b14d53cd608f85469dd317b4187441f883e2a2c4a689b505c616c44dbcf1b1327047c7b185de8b0b14fc1c0441f9516296453a894d136a29842d8825b083e161425d8a829267247c499891f203e264a48fc9b705ba247c4a74d839dd2360a799c18103e93c8e0b081429e1b300c4da4ef985862482693c4211bd1349611e808a8773076410a43b7876e0ee41da83b31a490ee671d83b91a4d0ede6948e4b076e38f277acf5f061d145628a8be89de73ef41aa4eef82ae1162757c0b302913a160708f569cff201c0a74e7d82a61af425a83d1029539ce46f8282800b00147fb442f800a10ba6e9c0051ba51f4600287d0884f00142134189800a06223f1c0050fc51cfe002873e9a8700146a14e07800a403a6f5c005203502c600280b0890b00142424de9800a3bca39ec0050e7937260028ef49b7700147cf47d7800a1f5a6c5c0051e69256600289589b0f00148054395800a0e526c0c0051f59234e00288d29af700147ad4c5f800a3da2625c0051e8d308e0028dea976b001479c4b4d800a3cca4cdc0051df103ee00280fa880b001420248bd800a3bba26dc00509b518c60028630873300141cc4115800a0452122c00504891c0e0028e7c8dfb001473f408b800a022a011c00500451bde0028e728dc707542bb46d78a121df2365c3370ee91af67e384b48d7314dc57e46af96b2052234bc24700fd19ce6bd86f28cbb16b473a438b8a6e01b410d43819faa1562041c18313390126236877a808f29647808a74808b0014786404385860c22009c00501ba3cf2002c00508ca004c002838109221af40218049008a16cc22c84290d72124c365404388d2001200ac3711c0d00160028387169900161c581df0716001432e81d5008a010c6c38cab021636ea002c04700862d3432e836d008a1abc0028d8b002a2ed2002cb4d0086142c00280451b2d0016002838b049a020c742465d8ce6197200ac315002919ce2358b4c871719cc1c58b4c8d0f068c10e46818a6640ba339cb4d000a1c0c34388bd05621a5c61186f713361a0428586fd0972312c22e86e317521b5c5f48bf50ce5312e37b850b0dfa0cbc33d4c238a262d324cdcb4d0e06001445e82b10d2e286434348bd808e010c0f285130a16060c37b8b4b0df91c0e289850b0dee1bf400282b9008e010c0f2818316951b6e2f589248d9314bc49246c78bda0c42359c6b305051b1607086b3126d1b0e64d8cd5094a334a356c52f1335100e1b88de8810307a473c401181c2110a002c00508d2100c00280810d5a19740b380108807001400884ad000a11a428c84030e051ace2d184428d1f14d4492400580261b242e18004883b0e4c3ef42f185ba3dbc7374081800a004c23582c90d9101fe0368f228023118c35e4005800a1b0c347846b0cb900160088005020a01fc040843301d61b6a040c6c30d1e1174371407f8db602ec0228043008e362c362868f0d5a1acc040807f0dc61b1c35e81671b0237242488c23083a22f434b82f105123762363c4630d851b1622e86c38d1e2d32360c0e10886168c13f46af808a010c3e7468f8d5a1a3c022804700260a7416d80430a22146c28486c10d862d2c0c18eaf03c91a3e28b868f0a361ab435780130d8e312c29f86c48d5f146c62f468f8a361a3a356c6ad08d21aba6e2c03d1b892dfe0e18fec845308a45bf4fdf9fbe155a68fcb0f03d2276a09bc137027604e46ac413789e204dc68f501d95f2124c588500180ca13c27fcc07905dd3fde73984429e7f0cdc1e04dd39ba63cfa218cb1116722cd4598867115f110be218842f004534066808cca963b2c5c58e4aa382f23b2c14f4a9182a61f923f6ca4515220cd455147db810e106230dc61b0fb61fb27efc3b30a493e860c28c029efb22944538bbf11351d063e9871d018a1d025f0c157020502de3f280b700fe244c79c49bba0664002317cbe10c5e26ea7abc2ab1d59109e2d18425084e3bbc49b40f387b603cc1ea4ee990161a4a764c19913c93b1606387ea9d5716bc6854aeb8a222baa5bcc3ff16f13a5619a867a936f247c4db4e678302085246cc3e70831203e0908f1a9013015c10a47458e8a202440780bf11cd1fee09086148fc701ec07d88d88c371f6c30d41898312065c01147db8fc61f6c3fd48d98b763ba43eb47db85c61f6a39cc8d90f22031439c4e659cca3f7c06080bf11c939963cd871f018a1d0a67eccfd0f89) (ReplayFast.packedGroup 6 0x36ee6dd909f833a14726ddc2b904fa079413181ba97c319945f08f0f08360ae46dd828504fe1b340cd8351083e2ed484ec3690ddd36ee33285ad1b7600ec13c818b20fb02c46f480c908ed36ee2db82b904fa07942d181b709f20c2423b811308b2056c84d4be19e1e0ae483e86cd0a3a0a140cd86650316070c13f82650b42165c1428461181a36ec82e8309176a09945f0909ca0fb3c3c15c907d04c609e40f2909f037706ec184509f9e1e41f415c80e30cca2ed420d850106d2107c22086eea0fb034407186651d72349c28e4e598c723c0a714c5b7090a13ea6aad07d1e8935262e28e990b22166c2578ed508b202cc0a54d0d9dd23bec65a8eea848b15bc122898e8deb112c37a4c5b98b6007c1d647b98f720cd43cc4245893612641224cdb89da111a5f5cbeb19b60dc41ba8e5897d7395466c83731ca12f3e5f58bcf06e234342788d5502723522614cc291e8e008a6abc37506e638a26aacd5506e2355a1abc01f06ad42762cb907b06d2193c80d509b9f4a0bca73ec15b1cf92d3680180e11699426666188a098b31f6c20d801f074a3fa462c5097950e292c1fe8a6aa12b37ec2f847798f021dd41fe877899b7336c1b78cdc8f1b41f402e831d13891e263c687b107f61e22644c3a701151bee5a3882f13e2203c582463f991218fc37d4c8b876e2aba5fdc6ef083d1bee37d8c8a94f729ec5fd49c5976a27123c6c3f907fe1e32185c5e70a120c2a3a5c7570e963f643c242bd857a179c1885093807a0d5a848c3510ddd023604680951a2d3e567ca8dd499672b841988aae818303044c44015802a32ca3fdc82f13e21fec582508f87be0eaa846c63305093826299833f13e538161118fc705e5378660c899b0a7136861f184189987220435f88948d0f0a1406b834d00e21a1a659ccb3196d32d61188de0996732cc1b78cb4802b00541ba83731c09005600a8e08998333041b78cc294f717e453d4ce5997633a42908ce48c7f0dd41b88da0861718fc185508b9d7a0c2a5f6c3ff0ab92f66018805501c60a12377c6ef17b22fb4669508988822d3619e8b4ca10f393c72585211c1d41fe1a4841aa0ef14cc492505f8b420cb2825c5a1098a131c4e2cf6904fd21ee4e281e910f541063e38b2502be20ca53dca7b15113fc60f488809faf0fe45584bd997b20dbc666494b9512252c4d9864910d918e604486389f6b21e4561808113853e561ba8dce9d1309f413f803b1d113db64dd8fd89ec7137482f827c973300f47ff801f01cd03065708a83018210d459840c1968e20bc57087c3018227c421d880f06622c1455785c50d011dae5cc84410ed5068e5cc81a31c6741fc1424bfb97f62a12705c5c517a531ae4ac80fb0da113d67058e330a4213d471b411b9ffa0d24820400582363ff41a485331eda31ac01b80051fe201ba6f5c4231bd60c742434eab96aa12146c54e0780fe0e2c10f8400908f328c42380c681b301c412040cb9ffa046c2fb80cb01b225621a6c34d0cce068c5cc827d01ae3aaa6bac05b00ae086a1a6c1a30a6e0a0c1a685a11ae90d360d186670506381c2d0834c803314c402d805700320862639c23318e53d2e4ac8ec89e2f0cbc4ec4ef180f6093a4e9c34913b11dae33381a30ed6274c7b6834f17693aae19f8bb4969b2d3413f4deb88463d2c2a3497d92fa3cb225fc4bf122935860ae87f68fe71b0480183410fe5351608d85f718db037c067895892bf2fa46bd86dc8a2b145403f495d92ba257c4b28eab12b52cce5978b2718262cca52ac0651a891f4e56b8a930de229523a0c7410fa61e62411c2490a62208a213c5ad133100462138010927314d40cc89e51f2a358426080df1ec5064e0ce81929047085c10e83851f69207e2fb8ffd2096046a3fbc7f702ce208a3b5c675103e27942d089388e2f1c5c636876b14412d362d19076852f165c14b4193969a400c0c94d438bce3f5a464c01f119110962128ef0805b3c5c097802d005e053a625c43f1a85152e1f8854a90c7098443144df8852137a40fc6671bd51fce62590668e2f1fcc38b8167103d42161fd8e70a0ff00f43194b4da0062d32681c035005e340c0f2507b8b6e168483f8bb4a01f14dc0ca86631602098c11e863300d60ea610e81f7043508f61c5807f03ef08f40fb41af8b4609dc83d40ed9fee0ea404380ed201d05c60b881aea1070cd419987869f87021c7e14e398b5a24e471c49b9866a0ccc4dc406980d201024bec97d0d8142064cd84b49ff301ec7fc507f86d213ea5c9c5c5172610a46f445b984c216e415581b9054616b407f8ed3117941f60cd803d050941ee7789076a0f33da445e8284a0ef098c7b4834b17693e5e29f8f970ab1007615f8bb50039069e7c5902b1a1d00766c0801d0089064e07086c50886069c0c95075898a3dda834c49520d141ce0958bd0841f083c0394b6783362d9a838c2471e7141be29f8b2ca0db0f9c2a6484f999602546e647738ee6213a820c59f20822562835d0670336062c83250699e9210a47858d0ea0cf09f414280dd176941960098bb504fd39ce1318e72a0c70cc421d419383261bda7cfc4911f3d418609082d8a0230674808505f8682098c7b44d278b56349a82ec42108fa121c7fa849f0fc937867c582f29b5316b46f080d3202216746d4505b8c92278282cc0af01cd10be217847ca0af)) (q (ReplayFast.packedGroup 6 0xdc00e82b91f561adc7d289f308ed0aee28b8476834329e45408bbf150900de00e82b9006e1b1c5ff84670342167476f827d093606f44c78d490cb5068600e803705722ffc36385ed171a16b474082451cfa007415c80370d8e2ffc1118467171a41ac0d0801f0856022c75c810309320d9460441a1803a0ae401b86c717fe088c233845b171a41ac00f842b0116040c24c8365131e11644cd8dc90b260d447bb40378572007401b859d057609fc070847713e609f2060c05d00ae0edc35a40378cca00dc00e8901018200da0c7d067031e068483240c1803a0ae48358195048e0084796830a806f00dc28880370d9a007415c80370fe6034c23b40378572030401b85eb062100de00e82b9006e09fc06e80cd0182072c15e80f68b131bac1eb853881ef16b428e8f4720d500de0e5801d057216240698f25023a053c227803702922ed407b882d074a01ca2c4c58901820af423b43898b42165c2d18f7708b20e240a4430b861611da2c4c26304ca165c06081cb003a0ae407086c10f1a35540a480b32036055417688490572072c00e86c11aaa117c79685a10b2e2dfc15c8fcf061103060ea80c08a9f34046c644ed89da224a2a5c97313b62c3c4478bb3162513b62a58978894b29242f88333066a0ffc632878681830934060448f86660cd443940c18572007413e81cb1e5a3c94833828508ee098c7b0825101ba08cc2848243018236846aa83650646112c229854f11a63c0c16d85b9094a01cc57e85890c7a123c1ff8f18891f123c276854b0d02339435f8bf70f311a063e08b451606199e2498bc48c7b2fb43dc8bc5091e13b42a583351b8d162631e8589111e347c706463d8c7a223c68f8b0f162e384231ec335138621e45b98ac6894b0f5c31e86671b9e3c643c484a51789199e5f684ed1492152c449463d87ae18f42f885898b1219ec58a463d87ae0edc54f45f186660cd454740c18572007413e85971e5a3c9414284770b4603022dcca7b0ab2252c5404589962e1afc7da454b966e416c59744ed92f2261c35f8960891f227c43f86bf091d0306781860908b2056c276401d857200742f680c12116030415c859d1b39030615c801d0d8e030400e82b908b6119c2dd82611f4a3a240de82a281830ae400e86c7049a00742f682b90622075400e82b90d8e091c00e8467003a152c22d82430bda03043408e05096a126c84d40c1803a0ae416d827d04a2119420f80c121322dcc4e486bf13c5152e15c8bff003b0ae4078801c874f07a43f543218b8a17240008d4b211d009600082fd1d7a06f4012401d8572007423685b308be0c847d2826117f50c8600e8517003a16cc19083a7103a1a9c24f84ed8a960af21d3c2b9003a117c23683a70d7213b44f98e3289db0ae400e83a71cb2106433285b3057a3c0c12181d5169e18f4142827d1d86056c2d18ecd07ad0c86284801d9e1e0c8400e90570a390c86283801d074e3ea47d281830b72015c02e807d08320f5c19784d30df1007600e86ad074d0a665958b77167106de4138af913c6203c4bd40f38ff6262200ec0f31b760e9c14c801d05720da40db828504fe099445e41b7803a03cc15c85ad034e00ec13c818b09da30a20d3c4f903c903ce00e81a7074e0ae46d0832101e60a1413f858904ca35541eb8323117903ce1d381a7003a368419080f3036d0c86003805700ba072c1eb8667064106de5568243048e33ec0db819d03360c841eb87db0be106de55682b904fa06dc6aa903e81e70ae46ce801d06d2069c5da8b6708ed007678781a70cca03cc1d3847716ce007484f81b687eb0fd404541b78572382428e40f38a0e069c1d382b9036e062c0cd86e104fe16845da8195030614042db81d516fe1bfc46c8cb519ee03ca37fc9130a020e4c2188b9d0df71bec4c446e18b5a09e483e41b78b6e0ae4142827d0b46099423b80d71ec61b840f28309036e2f82370c243039240ac7144299903e072a0d3c1a7074e1ab42108461057216b4332908908a21b840688c2505321f4413c86fe984b0da4850481f8a6e2e5a0d3c3a70d5a069c84f8299903e14720d3c461074e0ae433290890dc2034407186ad084216b46f48279034e07240db85b706120a6480d8be182b60bca0d3c5b70cca108423081e51c52090c0d343a785720e9c7d282610b762f84236845f17f73a247824be1874e3c3c82b851d20ae3e940c185b90e022e7437c454b969e3c0a1d3c54b074e27ce0ea82bc8a970ae41d38f0f08be11b473985110616091c2a546fd8c0e11622a5c53915f90e9e7878be117f60e9c2a581d5155a199415c828504fa355428e89f30b9a137c18682db059e26ec793454b97c207542108bfb074e2ab45f0824700ea090c3328f0f08360ae42d6827d0b2e35542a58fc9191626ec8438df31c2234ac0ff8ed6874f0e9c5fd8be1048619941198f0f0572075428e86fd184a425c2ae8a86984b0ae413e859708ee0a147b1902b083626ec612809519ad3d8e0898458874f2fec5f08f0f0572108423082430cca075428e828504fa3d8c07185970b422ed47bb8c5b074e2074045849f20352fee5f08f0f05722fec33283692142090c0ea81c90a960a1413e907b01ae11da850d04b122a0994131907897f73c3c850841b057214041a88bfaa1432f840ea82b91e1e106c14284410a022fea5f0cf0f17c2) (ReplayFast.packedGroup 6 0x1d1c3c48ddd0aba267a09cc2eb1bb20edc4228773086a12e44e584e9152904c6229822108360bac37782b8816f00943318b0104c63da412286b50ed6110422f8b010b3a004c20f85ef0a3a19741b48206804b0094098828504fe076c0cd82650316060c23b8511002604e405b816b00de0aec15e8bcb02061f6c11a42bd85d61d1c15e8b7b0e421c6c38586490e1108d615d847705d6114c0818f8b0d32142411a82b994f624cc71b423585d6105c296832f09a61c5c1c184ec827311dc28882bb00260bac1a88077027212941af41398836004c17580b308a6040c20b8f8b126614245bd8a7b0fde377a098c025026200bc0ed863282630094098819b00de16b400984770a22039c2d9813920b21424750413180260aec23b851102620d7c46f81f50b6609f471986330b4600d411a82b91d0e368422c435f85d624cc6ec874b0f021dfc29f8784857314243874235857611dc175841b0e1a08d43a387891bee34bc70a8e550e5607fc247423588361c3437783e905d637641db88450ec6142421a8773152a3bfc549413191be004c744860704f202141c44025802604c415c818b0336271400f802504fe109412880770a2e0c8411a8dfb020609145e54235802606740ed823517950c863a387310ec22dcc3e14235830602cc2a440258572066c0378131002616b40128f8f0c4604e617581ef06be08d477e81390c35009615c818b033627140ed844104f206742d687270dde0c8c1938025088d0ae6098828504fa038c5da824504fa165c28b82850882143c2d0859d087e038c05d80130b5a188c037841f05d63b8c37f878d1bb22fac3c787c70f760da422586f50de218f2098c71d03b61c740c5819b138a007c37b819d00260c8415c8425179601dc09889d91af63f0215cc71d033a15542db82b88aab1c7413c819d0316066c37b82b90b5a412c2f84321938a007c0c182eb0b5a040c22f855508aa021c3ed8ec30bde3c1c13c83210b12174238ec2450e391bfe3b18f210dfd1f060e7907a8e3b0a14220827d0b46165c131867520f2168400982eb0e3a17dc2808511083608844dd878d0f8224cc84b8e348f830bac6cb87470f12398a3c6c81d08a6316c196471d8e3a1c9e22f841e8e3b0a1413e85a308821684393871d05711dd6044824e8e4f106c6d085b908311c76220909c8e1f0f5c55686ee8e1b106c17589331bb21dd43bb87790ef60cdc72a46b5832a141c41144a588362f2c3a387891caa34bc252872a8d4f3e5464d4699810a093a098c74705d604c415e8b7b0e1a1c3c38e87891ce115564e2842500ee106c0598bd90a93114c175845f083e213c296c417065e134c422441785d62f3c30d8bea880b1ebc3b643f5849e3f921c4c24f0d310e0e6e18ddf0aaa377215cc45f0a39081e20d86ee82d7244c0b580228027004c235801c83972c2c0e58ae883771a0400040138376004a0e5cf8d106506ee231801c8027007428c82b9002609fc13281bb032a0aa40e5819b176a067400e8363040e0e0c1fa8103070e0e221fac5970b46056c7774383857235a40dd42078a3611741b185a10b46060c1fa82db1522142c18589bb1efa0e1c7bb83930706244c2448207092217847a043f58a36142c18589bb0ab208cc18440139e1e00740dd818b0026105c2a482e50a16065417385bb01c2146c13c819d05721a0478282db003a16b422784531e7631fc2648221003614b420283f48a5b1c0c4dd852d1ef91a0611081d50415152600985bb037609e415c843183860a7a20bc013037609e415c85bb0d4e2fea009cf0f03761ad4393868108623d242e2819b032a072c0c580b101c2004c13c819d003a0ae42d68469061626ec20b8b9108fa0514226830906220c7c16d85cd1efa0f74296c52d1d8e0a6220bc9bb04420c2c2e286eb074a0c74226879906120b6c1798f7d082e38ac29682991dfe1522296c52d155d18d629e906e886306ec0cd81950396062c05886b5002600741b187270d0206740c182b90612182431c84310c6a11642c9878c886311a41c984310f732e745a58b3c8f332b2c5508b111dee2c623c6c3871eed1e1e30486390c6a1162393c50b00391c9637f88a6840f081c5a08b3915d23bdc55a472395a22e0457b4207977e081a381cab1166a2cfc77b8ae4840f2aac103882a8dff20cc820814315691b8619b8ae48d9b25745628ed115711ad634082b9062206ec0ce86a70336039c2e385ad0d6a26a422690590376067400e850b1d411ad618885e703061bec356cb9d036d1a9e22e801c8d0307540dd46679e923224469466595fe2e0456d463d95fe1efc3338b18836f06dc59c461990622b945848f8d0f8917c607885a48b730e8419641bb803a0e440dd452d95c22cf477b8b3087071bec76784308377007428c801d057209f47d282630706079428581ba87073e9400e82470a1608cc28d89bb0ab20c2e4528b4313ea26343248b48855b165c2d182ac857b1c8c39287290e4e3cd439942ad87061162122c03100aa00bc142401d85720072108c52d08ad00de2008214803b00740ed8036841f39a47eb8d8e806f00748098284803b16b415c801d006e3e9415682bd171a17b43638bff05ce0b9410885c90c32083c045899b0932263a108cbff05ca0b9c3638b8d055203347d285ad1d021c0c1228211011612646f0898e857b))))) (q (q (q (ReplayFast.packedGroup 6 0x34e103801305d60d34000800f065a17bc5c78221087e0f4c24780d3029d123e007832d169a2e34835833908ed10fe0078b8d20ea41aa1a6c32d069a145c007832d069a16b421f8b070b3a157a21fc00f065a0174835831d0d820d3420bc51908ed0e162b08b8e869b003c02e906b074a007c1108f8b070a142400982eb1e9a17bc1a68b8e870b0bb4747434d8b3a07bc0ed827c865b0cb428b8207065b004c1a6832d05d600042d6855e865b0cb4235800f065a3c94808838508c20d421c3c225049d0cb61a6800f171a41ac20b8b01032a168c2d08f2d065a0e1c23b44378876258a20bc01305d60d3400085ad0abe088428580130bde0bac1a68001001e16b423b81931c3d0d36007834d01a6240402e906b001a0e26039814e870b106c20f81db0ddd0d361a685190a1608821a6c00f00ba41ac18e86c108ee0aec103c509044107de5738c0115c503265378a7314ee251460989fa804f294c52b8a5b13f2304c4a1400f801e03240138207032a0d3429a8ff31602098c0fb8686830f337c72d83731cc103666708e5706ea398a013c00f08da009a027cae50a7e2ba2013c00f08ce0324331800f032a009c1248259044e04640f240278192009c580859d002617bc32e4027801e03240ca8fb11602098c0fc801305d6081c082826d01b23d341c4836d00a6105c4dd82211bf23384013804f0bfa15940c386df02de380c1c28e16882f003c00982eb019206547d88b0104c6081c06c8f4d0a160e261a8841f08360e241c1c2dd07062b4a1c4ce551cd21ff46ed43219e9a035a167cb9d09a6133c0d0833509722b5a15cc9e3166a28bc59c8f1516550a665ce84d319921f4a11ac9cb126a0b7c17089228193003c23380c8840f066c5b1416b92662114103877281e713345248bbf046a2ea43f640c9819211b400740d793c625ec598825b059d0326007846b01ae066c0ce818b0306004c15c800f083e3d3406480f302d6244c00b8d8081e703cc0db8b6b15962ba44b18abf1e6a2722064c0130572035c0c1819d083e3d34064832105322cc2190c2dd06172d2c36a8b3c8193141c00980d7033a107c15c819b0316060c175800f1e9a0c2c0fa8389064209fc064816b0d5a03ca190cf4d04a20994190438986a2106c7348e551c2a32cc16e887b07070cc419a8aa485bb0ccc19a8a96834f1a0c0f486a881af003c23580d6827f192459840d784fa098c128800f050a035c06480130572069c287841f1e9a0c8409f42cf93c62dcc44a40e781ce220209fc00f0572004c142827d0b4616740d3850f083e3d3408c825101760bac2d68351059e04fc08f8d9105b904fe16a89df0fd604fc4d142dd8c462faa167c013050a0ae40d38f4d01760b3c07985071e4e150c33241a7801e0a1408c827d04c6165c2d180d70192004c1758f4d034e0c2c1c1816b0a02382416e87cd1ec50e0e20d8e3506bf39a484b41a7801e0ae414280c901ae09f413180131e9a0944175841f034e0c860b582bd8df606dc66186bf01cd069e142811904fa098c06b801306a2106c5f5851d06d2069c7788d808573118400740518f861d843e2873116a61f1a007c00f08c6003c28d8050855b15fc25c8437046b1b3456e41a382be0574513405180a2066c0ce81950346003c009850b03b6060c1568235099e12e43df42358e8e08d2156c2eb055a2f2c059806f132a04f430d42ad84f23a2415e4051801e146c0d1908d04fa014400982b9055a124415e87510ee22ee43e342b9801e146c0d1908d050a00d473982b9189a004c28583210b5a09f42cb85a3050a068c8468035001e39cc15c859d0c0e021401b82330a36313400985ef0a26142c1af89090f321c0c2ae83fd202e28221afc013001e068c14280bb1ce6423415c8035189a142c28d8f4d0c32072c5df8664846b0bac11a42b980a2004c285851b0a320ae430382bd06431efc3a887710f8e304c3e242dd8572128404483f4857b0bac7a68dd8857302141fa42358e2e37320f8c7b302c21dc20d1c45d001f091400740b794f638da03cc32d090a1472007c00f00f2001c00b801305d6191c05b40e795c22dcc4e4407980f2039c00784650cc606547198b010b3a068c35a8013001e07c432e841f1e9a0bac09c8dd9089e1af430341f1883e0bac25981f1083e114c37740e7801e1194073827f04ca0a140c5819b004616842cb859d0b46067403c800f002616b420f82b908a6040c11a835118a23e2c5bf42b984fe09445e58320846b02cc2298bd1065a01bc20b8c19078a316a073c0e708ca003a103c4b9099a1bc419a89b912a20b7450240e780260bac073850f0a020884098cf4d137638da073c0791732004c20f807905d6003c09880e703e33d346ec81398f861e6c35f87ba81cf237c00982eb01663a2422786070156207413c8c71010a021c34c80e703e20fd40f2800d16e23d3427a86fa826301e420f81310026107c05d82eb1e9a37643cd90630f1d04c600982eb0b5a3a2422986070b3a3d345f586231f8d01e622d800e804b0dc46e8400f802600947fc8245016e003c1f7807d00f212840988dd9178a1a3435186a10d5504c632586570cc2193479a8652816f0fbc02b805917961d1c5bd8644804b00943318195016e18cc01a82450d6a403c20d81a31c66004c17584770a1204c41af86ef06b62ab468182330272) (q (ReplayFast.packedGroup 6 0x1f640e8455187d01ee03d807d01a504fe7e081318df61aec0db40f7954a2cd444a9085145d032663783dc80f334447dc8fc30d25009e06489be801f01e428c8013001e009c2d6807908ca3d341758da90bd203dc2978c5116fa103c554800103de41ac1d0880710b903de009802708ca03dc0ce841f1e9a116c1758351070638ba07bc00f004e01e42f4827d0b3a2e1c7968517002616b47a68c5113320bdc12882eb0642039c28c827d0b5a167428b8f2d06a23c04311856d1caa027c7114025993600946e74079804e119403c822100260bac09840d38a9a034a03cc00f00f209fc066827d0336062c280802708ca004c28581db01ee006c0b540f785d603dc077cf4d03dd01e60138467004e1194280850b083e003c22d807920d61c0437286bf0df101e603c8013004e1194280850b083e003c22d826504c6168412885a305d616dc00d800d06d238a43e08b7f03560a1405d813f047a3d3416e80ef08b2376424887510f86353c3e240ef9e9a0b7417580ef016615d40a582451eee0cbc1e781930516061a16ecb4713ee2dcc453428b8ba63d341458436848b0c741e38bea827f119420f83510dde12bc7e386fc80f3142c28085b7004e003c279824500f2119c834407988ce003400d846504ca16742d185b708b604fc16e84590962126c5c782ed02960f4c1e5807885bb09947c58102848b098c835800702d7015c62f413f86a20cac1f683aa804f003c013834c81a7016c17587010d061aa438387051e9a2d4a064ca0912ae21d46138aae816f36b40a74027804e034c00982eb001e16b428c85170a0e143c20f80b7019205ac197831d063604fc0008623048a064c11a867b11362cf45a08649130509160ed8f25011d05ae013816b0a5e003c01080c90026034c28c81f5016e143c28b841f0a0e0bac2d686c1027e091416e83351876188c1ea83231ca22fac07984e7039e380216ecae115b6150c57442459cae385c19a820682d7003c01380c90026034c28c80b70a1e145c20f850705d616b40b5831d06360d440008f2d0c46076c0c9897d16722cac2a18b30846b3cc44fb41939cba398c1b98ce082d71b0409f82dd0cf603ce35d8b3c8193141c1c240b78026145c7a64027804e003c01080d302d6405405b801305d6064c19c833f0192034c013800f032602dc19c8b4d01e6004c1758e3714f610d40fb419381e6009c007802101a605ac05b801305d6064c1b6851b06c626ec72e90151c2e3d041d882351cbe18bc23c8f26846b0e94793420795c23fc44e44193801e009c01080d302d6405405b801305d6064c2888207019313b42a580c907fe155c31a8a2b166625da103c0f300260bac71780f3040e034c00780b706ca08d400982eb01a629ec20c8ddf013a398a11ac6c100260bac19a8e3703ef07dc61c8ade840f004c175800f0d82008401380d302d603cc80a80b70326144400f8207065609f4583818303b60b3c276854b01922fac1ff87db020637643db8d350f79081e00780d3016e03cc00982eb18b20cb45f58a7b091d03ce05b80131e9a1444103832f01e5081e009800f1e9a146c4998511108a02dc3608235066a03ca0b5c195047903ce422867b0ee502de1b48013001e034c01385091e9a1404285841f05d602dc5a6850b0a12003400f801b1c5211dc0e18f24816f13147bb850b001a007c00d8c5917d6073c7144027804e0d8c00780d3004e0c6c360836900260bac19281930a220ca40b580b7040e240412286630a221b0420d844b08fa03cc53b8a6514e2290c5398d3f14b903ce05d80d915ea2e0407942ad8cfe2c9c5968b290ce22c32079cacf15aa150456840b78026003c013832506361b04069820706d2064c28883291202198c05d824502d60bac225847d016e106c17580d9086a0ab407981f68653003c013820706d2004c0c985110a720bac00085ad204907f66b78c7706ea35b2013c01301a60bac013851b0a1604c2013c01305d60ca400080d3001e16b40fe81930a22009c1a880e10b7e198c70f402786520cac58080268657168c82f4027801e034c0fe81930b7e1b04288841b0026008417585ad03ea14e4554816b004e0cb45f5402785d6106c53d83f51cc6395c70b8027019233241d989a710c9064e28e8193202211da0fec509098a07f42808351076a070c79643298656146c19443f5926610fa194c32b0a22003c18e86c100260fd458086631202165c122841b06520c7462d8f490c0e1bbc386443f85d629ec01380c91d9e395c19b8a4687eb0cac28885390042106c284800f063a1b0400982eb0b5a16fc55483ab02d60cb40448beb07ea060c16780c886570c74195800f01a610fc0098f4d05d6142c4dd83912052123e67080991cc510fe0098f4d05d6106c0fe89bb1cba398c72b836f212d0ed6006801f003638a2196c00f03b63c9412241fd8d8214042db8b7f1e4a11da069c01305d6003c0698207000207f45c6906b06360cb42978b8f0ace0f520fec00f03fa0d365c6906a83fb003c069820706361b041a68517004208ac12c801306c63d34010822b063600341f882eb0a1e107c1c18e531c260da42a8862700e6089472a8d2d1c460ed40fe8874870b0654480851910450d36069832d86d20882103c05d064641aa069c01305d60cb41a6800101a614bc1c2413f93c62ce44bd813f1129) (ReplayFast.packedGroup 6 0x3c297899d04c20aac009840f0bd206aa037c0691d0a0042034c01105560184034850f027e065400882ab0b7602c2034c0610022058c071899d038600442dd800f0a5e09841558fdb002616b414f82a31ff2040403780d1211227b4204807d07b90186009813f030606743dc82b8801f16b4034800f1fb6415c06d85170a7201842df8aa880c3004c034800f04c2018435b899d1eae036c2da90571d0a11a423285170176060c0e18299053e0b6c06e80e7177e1c8a06ec2ad15e5036e034800f00c226740c581831eae02ec82b8e850d6e098400985ad01b6146411e40db808e09140cd84768163070c06e406180c21714034800f04c216b4098826501b640cc0b88eb3036606d4058417184c216b446f8186826301a400785bb00c2171413085ad041e058a041c0791f7e3f02030c08308d601a400785bb00c205c406e408380d2003c0d781a3010601a400781af00c216ec13085ad01ba0abc4318e89038206f48198ebd1341037600782611d120a8a041c1af00c2011c034800f0106091206dd057001d018622e845f00d2003c06d80131fb63ab405d90570262116c06e81f10e4a018414084b904c609fa140c9eb10563ac457f427f9506292c69c8a60808f0e0c0234245861604c211ec2b9047a091213ec85716710996756800e84c71a745508803137e401454e42598dc22ac2122c4d10afe12e421c8ada847b2d2c3a4420f81da1bac7fb41fd976e2f1a0f8c7710e621e3c38f8f230f65072e45086bb1129050e2548aa081bb21843fc8a0901ba050a0dbc7890ef106be82b801081a33ab406880e31f5606bc19e806f1dc506be130804483571b8c75a8430834706544ce419b8d9e31fc3ef4195831616b44c0900d01fa06d40de81c11d7a047481980b18b76098400985ad0502260407e8ff91efe374c0588023064e11620c3c6cf18fe137a0b8c1c3027d036e06d8eac82c73d5c008413f933a0042034c2ab0021009e01c838880230044287802680c3059c0ae8824804f004c007802705823d32013c13f00260bac008800f004e14c40304027804e01a40b182fa80c301842134027801e0afc160806900221d843a887bb0e62141c01387be80d3004400782c1002624fc4d1825b02e201a412c41718026003c1608a2f10c2268c51f8011147212ec0f485270a86141c51a413f801e0b040098f4d002204fc12c81e7001e0b04009817113be25d47378a2682e3003c1608011027e09640f3801302e224fc51f8d09134504fe00782c100263d3400782c100260044283813f13be25d45138b111632009c448413f827e05c60b482fa827f24fc51f89a30b62342c4db8a1c8273068c06e8167104904c65988aa516562ce469c8af881cf29dc5538b130f7a370451840dd8ee2068c3fc40d9979a0146610837508050046008805081af079c6ae40cd9506292c1cb8a6080f7079c6eb40118a020042034c1e705a5004600880518026003c16089bb05d63d3411081df03c6389c04b8ce0804f0bc45a540118a16003c160851d001e078c008802701ae003c15f81df03b20734028828308b60d442d0859717162c8c7a284fb1f1641a435740518b5a09dc07080dd019a424c00d831d1eca3d1a008c0d70026003c028819503f2004427082c104da077c0e6807f05d6107c7a6838319b237d470086df02da05c2028c0d7004e01ec0098011001e0afc16085ad03b20734141859d00a230640a783d10a7101462d682830b4616742cb8f331e9a107c1758b8b17d613cc02880d900d241ea06ccf4d083e0bac1c180e680f7035c06680dd001e09dc00982c1004e16b40e680d905d601ec7a681ef0e7a30642db8b9319b614e41e8814b09f63e2c17640d984ee16b4175841f1e9a07bc0c340d781ae116c01340d78026003c16081d90262107c1758027057e3d340f782830b46094406b813901b20e0c1a880e79ada33640868dda81b312cc2d681ab0cba0af206bc013001e0b0415f802703b2073409882830b42107c06b8c490a7603645e88f8b0fc903667a680d9033604fa06cc7bb15a62be47c6882681af003c00982c1057e0764098828304ca098c128841f1e9a13cc229836901b20d44302803901ae14dc1d440d9883e3d3417580d903fa03dc06b80e7070633640848d9881cf14dc31483df00d6008a06bc0e7086a035a0cdc19b039504c6007802700260b0415f845b026106ae60c84af078a11f2098c2770b5a2e64175841f1e9a07bc66d8beb0966306409c81311f8e0e0c3038cd91bb6042c6cc41318cba0f1426f8131036e0af437d81cb066a15f402785dc8337177421a85b112c504fe3e38d730ea103de3e187c50a7e1f1a013c00f0582009c28e40ef83e21c7a013c00f03c6003c1608013057e076401384770bde0bac07b80ef0cb903de03d81af0506108417585ad04ee0344071807b1e9a07bc6f44027801e0b0415f84770836003c0ec81df0582004c15f8027027e03843629003126e165c146841f1e9a03dc7a2819380ce053a07bceaf2036124410780f70136389209fc027001e0764160801305d6107c7a68675083610840c986b3065e01e409f41938b6e07bc2d682771c72061e66d8bea804f003c0ec80130582009c49b859d0b5a17bc70f40f7993a02646ee40278bde14e4630841f0df603dc35d8333004d05ae3bb86cb0ef5034e3e186bb0f75))) (q (q (ReplayFast.packedGroup 6 0x3ce2a980f2811f03cc59e808f15b6146459586bf14f9023e04780f381e6260c7b68b40811f03cc15485eb049614c4488808f18fa0db41948b1886db16ac74080010c723d3c105408f8552092c2f580f3130641242cd8b4105c60ca458c851908e62264047829f01e213940f7432981e6260c1548b4105c616c44888d0b15fd0aa644d80f313062cf44f5825b16e60b8c5a040f38552226c4f5832901e61adc486825504e202ec0a4811f1ee62cf2154c9eb065203cc35b890d04aa091c6908fa7023e0b6c16a40f385ee03cc06389ea82a30ac459d40f3968202ec1548fdd15b60ca422e8a7d06da2c640798aff0f7e124c25484a7020e0fe41ff814f02922aac59f880702a217ac11786c881e70db458c80bb05523f7456d89d9065e03cc55583d500be11747978a7c87ab02ec0a7832881e702ec1548fdd15b62764197834901e62caa1b6c0bb05523f7422d8ada8653003c48689eb04aa20ac1388329017e0db21ccc2211c210db623087be86332f5429342f7801e2432163c46900390a262d484570b9216920eac5010441074e26e8350838f003c06a41ad810e104c17b8fc682b30f947b7409d88823de204cc00b1f950146161824d00a20db404c809d03c20f5464d409d83c2025404e82c3049a01441b68cd301330f9404c8bff08310146161824d00a202645ff846b1d0d02665c6839880a3014404c82c303c2326a028c099058601440f0844b199d014604c82c304860934815805103c2335c27381c919610146161805101320c6431585fb013a334c0e381d31bfe23746f840f98c62015c1f9405181320144161864281330b0c04a83d480a30b0c123824d00ba0fac1ca815b02aa05645ff82c7029624a447681ad039203e42358051099e075404c8d9283ab075404a8dbe83ab0a244a640518896025402841ad83c20934161805d07d60e540ad815502b22ffc0a588ed039204140ea84df190e06b404e8c8e835b027464e81ad192d137e65b8cdd191a06b464941d5858601741f58395049a056c0aa8bff029623b466981d5013a3252268c02301f63c4a267c0991c6912c61db86d8864b0c944204385950e0e144d9846d0f02007446584b1018d0e162328a6908da1e044ff8167070a0bea21dc2db1a850e164d9851114e62a2416f89ff003a232c236878108be295c0618ba5180a10ec52f886d070a2922258c0c308be295a252cb5f14f9128605f815f1d61123e003805485431f5460187ea834b2a2c50082df136906460d28191004507162c985a1038a0a8223bca37109510fe3e382e30ec110e653e8a8b0a862a0a21bc14f029602b47dd41b3820a1fd40d9815f144510c63fb815f1ac22892034c03f00d110be02b805d07b510ae6688cd508f63242213c53f0af2178423d8ca2882f14f41c0440f98aa2e421fac18507e910260c2863a880717b40ee43f5801e22b21efc73103d21d821eac0991ba90d5e00483568213356465281091b090f2e1348ea2876b3f8439843a18e821d142a08718811f01540478fd4834f069c38043899fde1f1209bc1371b6204dc5c28d4c86cf0d9c2dc43858b8a1ae21c1c4d71e510d8e0c4821485bb16ec16e428b8bce0a2a03ac0750e61010e2f685db0bba124416d84b500860fdc5c140758f1e03a4732807520021c7a1afcb471e82375c5a04353984604fa1a6c4d7027d0cb60d48faf19d50cae41780c515c10ca656d80c510550c9644080c50f910c8629f8bc286171aec4c285248193032420d42f18f9202fc39842e79af2233216ec2691f090b3e448873102be1f22160c0df1b8a110a15fc2e706190ace13480ab05650af61af8b211fae2a1a15cc3ff20590ace0dc8ca8855f30c406a405b80b6015c10c42ad8b3a163c73a40ed80ce03b2155d02b16fd0a7e04280870aa10a6e5ce80d48533016c4044297842e089c0f2428580da2734142814a851b3b74186428b848e24aa142c0ad1ef10a0e0ec8bfc850316444a0427f8ce6031a088c11106a605220e6c5b708b2167c0e68c4884cb04845ca42638c3a3eba122d019075108f60dc84c884631e2c3ca83310ef505ae841816a8037006c333420f93da021c17581b91e9e2fbc0e38eed01e107c601d8d0283830fac6c141bd819e312a0ddc00f0c1d06ce17a87ae835f173473e40e7826a1ce2041c42308de036c04180e68357228c0a541a38a7e3f7a0d0c393123906762a08bc283370cdc1998a5a832b08c418740c18dde03020c5c4f9052d061e6bd842e82fb166422b4171811205f20b1c2b3062104fe2cf8c6d088504c61a7834118d503b606f814e81cf036c4ec40e39852008c2d1836908b10376123820a81b7202c07640d18bd22aa2058c31f002501f63d483970f1d01165528af9072e2cc2009ce930eb5004605d800593a60012007c0110556098400781b90b6e0a7c0098ff9001e09842d680130b6e0aac0dc829f195204044f68ed301fe0112037c0390885009e013814e80d300e41d4400f8b5a003c28882c10b6601a422f801308ca2e34835801104c23d5c157846900de003435b80550a2e3f6c0c1842b03860a8c14f810108a60b6c340829505de12dc04484190dde29ec0d082cf0a4e26b40f4886680df145c14d831d037501a6007846d027e01a400785b3058202c2034c45f001d01866638d571981003e034806f00221adc2dd8061082e) (ReplayFast.packedGroup 6 0xf600d845b08361184134826704c216842ce88070dde00f401a806713b20c1201ec05708c210842d5802300e23ddc22180f907da0e2c31a829c803709a413385a10b3a16ec21085ab007a01a402b802302620c6c19d801b08be054412382b10b9a17ac1848229052a0b9410b82ab1815006e134859d00d2015c098801b0a2e116c01e826700460cec19e832f0a0e0aa433d807985420122021c2a9046a1a942a6401b88b600f4133826900d2015c011846106760cf402f832f04c2094400d845f057a0f042fe8802803700f4133826900d2015c011831b0842006c7a48f1f18ba3b9200dc069007a099c134805700460cf42ce813108b60c6c19d85a10b7601e4176845f0086006c24881b50a3a0af427d853b02590a865178b11154a3704677412d8aae129c5904079807a099c134806900ae008c19d84610b3a04c41309021029101a622d803d08ba117c220814f04ce09a46bd85a10b7641741308421025a01a40c182a103b204f2034c32f0752090429b83cd0aa900f6197826904ce16842dd842117ca116c035803d007e0d1c01c80690482117c1e6814f00f241740968555857a04dc4018825106215542ea406b884214dc035834b00760ea2190cb1f164a2a84590832114d5062e133826900460da40c58e288c6b113c4a983ab037903e62dd829501f21162319c26f119918c631584ab140226d45359009151518ae06c809b00c118a61348c5d1e3e0bb2182ca61095623344da8a6b09421ffa0e2c305038904e612485ee81df04e4077438385620aca08cc119001e11040744119856e007c2358fff023216a407883828c433994138461d9806174a30dc3ff18d118660f39060835706ac10a460f8166181c081901f028d0f361e6841a8bff19a42ee45fd8f1e2ebc46b45fb801e245a2f8cd9f19d2042c6f342ad855a1d9a2f4cb171629174e2e9875d0ec211a422f84ab086a1d622e9c5110ec10b2e00782ca8b830ad407845b99fce165e2888048895712ac3bf458f89261782255c7830f0a12ac2f382c50a12145c3be83850b5e3e5a255c7850f0612ac2d786d689571e143b284ab070a14fc2ee82df0ead131628b83848957145c3c144a5841641da1b3c23b19c50b1e163856485cf17142554187898a0d9a071c5b701c5010e5de81868023165c02485110022143c22d89b51516296412a838504da09c41738501055212942d78f1500862802008c50f070a2a2c4da8a8304aa14fc2dc87ff1756168c1388a590022163a2dcc50f070a2a0c545853f136a155c15e81150a0221bc2d6cc4f0551168e4238a008b2f0124288894c835b06b46e4404994ea145c2cb89fb003a23144d6825504e2165c4fd801d118a29d42d18a51018601222d1c45f14e9165e2cb89ac8b370ac44904597870a29d453b82df14e214fc2848ebb14dd165647e81a38b3603542ca859711ea12ec47f853f07021aec29b81a311a1167e47e859f0a1223da2cfc8fd11fe22e428b88fb1e2a15fa2cdc51711f516562ca859b11f6035447b859711ea3bfc41c459b8a1223f22cbc51111f9165628b88fc87673b3c2ab83b30999163e158850108360af469b457f93be146c2bf45898b86359a2bfc9df0a2215fa28ac515139a0cbc05d86768aff277c4ed89ab0a12277422f8e95050115ee1a88f188aeb1cc442080c311010fd61fa884a8adb02fc4124567900e052a2b2c74308be1d0c28d87350ace159439d45678a221d0a2b2c4350e6d158629080d48abf2a0c0668c8515151556417881b072e200a03ec07d0f85154600788cc8a9b03542a1891a8a97130422b44e791ae246c27388f08a931e3c7e2871e8a7b215445382df10c10bde2d48ba08227044c17b43f587ea25ea296c4a71b290a2629f828889f3228c10c4437900e10da27ac5a920a113b616d904689cf34e406a438b806a02b40a280e4829b01b40a6838a89bf008400681a8899f3e6c66b428195960a0450585170a1214442678ac285032b2c14082f509ce137c56444e78a2e2b2a26fca0b13863c5456644cf958a2b3456484df10f2133c56544df801e3f9c46d44cf958a15042d78c411a850a6e745829a884f109c6df44b387c612cc2e0862689670f4432c8072886311e44e04427812a026c65881e11bf9104e00780e4880b116c074431d8722201a185c31d16e10bde055809c855b1e4c0b08710851312ec18542818a122b120f9c1f3011227a206ec5090a2e350c11080dc829b05340f38c54843f10c44cf41b383661012107c2df084d082e29a859b0b2216642ce85c50a02143c0cc8221051204a40008753032308740f081df01e104a62ce859101ba082c4f682eb041e077c2ff41158a6a16a403681151cea39dc15682810b323d740cc8288822b0bdc08a85c7139a1f64056805900da16a40948191067e40c47c986eb18862d62094c50f139a1f64056841300fe087c08a85c70b5210a420041158fb201642ca82f7033201fc10f84b3025204541d18d24822b1b7408a847c8967143c17b87d9139a02b4209c2ed010e310c36e84b3082512ae6218eb688271b747c9834308310fce2ec84aa87d717bc82442a9855227aa1eacc0303060be4310823303ce3eca1b6cc5713990bde0cc838a85532d0417b808f146a0b7c13f82a8865315ec68542a99056023c4238a3481e70cd44f3408f93d603cc59f850f011d)) (q (ReplayFast.packedGroup 6 0x79c7fd822b1e9a3b640218e3680d324941738000806700cc034801f00d601be48885eb04963bd2035c421088601a418d8341084a003400f845d0066007422f80130a3a118405985ab0b6e406c0aa8eb71de501a622e80330842110c22f845b08c2004c4e6819306aa143c20d80b300aa0af4280808f00b612ac3e387b305721f1202dc1fd021100ce009845d00b6004c22f846105960bac7a68c2b00d22734019406988be116c6b2868e8067004c175845f08c20b2c210844308ba0d5405280331eea348a02dc45f08c20b2c22d842108860cbc0598425029e017c4038bcb09561e3c79787b2807b24f410e4037925a245a00dc97b16222be459c8f3513c5004e22e8012803317ac2814013806e07642d584210b76006400d8037007a118401880b100b61b447498c7f1f26117c009832703b6070c28e862305461bbc22789550abe0aa202dc03d08c200dc00d80190b7610842d5805b0da202c400790230885016e0ec8031806203c201ec037032e00dc01e81b900d100f601e806b0a6e00642d58d27085e016c2b7845b172d01ae21080190b5600f45aa85bb006e118400d8355088601ac3e88b8d082501ae00c845b0372118422f80cf070616ec07f82a705b601ba034c1d905b900f601b81db03b203c201bc46108ba01a401e801b084200dc2e48443032201ac1e4800113da04a42838f8a80d71724123821d100e048a01bc069007a006c00c85bb084216ac5aa806b0b9a14dc2218355007201c4123859b05ca00da038c03d0842110c00c801b065e1b4425b845b08be133403c406b80d2006436884ef084216ac5aa803d0036117c2dd8d7500d6086c10b82470112029403882db0c01029679e84428113006436884ef0b7610842d58c0d0696136c0ef82dc80e3116c037c0ef05f6289c5008c79141101ae6ba806900321b4427784210b5620f40358d2700de3d542dd860080df00f4210806f043901ae2dd80ff1eaa0a9a034c019007a006c22f84210a3a14c41248217043a201c03480f108860ac41e480011e6e04a2034c5bb084216ac368818109920c7c221403d8036117c03485310a3a06e4035801b00d214dc21080190b9216ac5aa845b08be33d403886d10a6213ac01e802f03c6123c1598e28807b106c04481df048e030439f803c81130a640f2873f056200f2035c01b00d2117c03540718b56108400c801b00d2172422f84f700d714c428e406980d6006c00c85bb084216ac03886d1014a01a40bd823c80d3029403880e300d20064368801b099210842d584f680d3038c03485bb00320a9c03886d1014a10842d584c703020dac10b8089010e071417740e380d216ec00c82a700e21b447ce80a508b6006c22f84210b56406c0ad85d1060617bc076818101c503b628384c8814b006403886d100d216ec2d58021064e406c2e880a51f3a0a9c181815b1eaa038e3af8fb6814b16ac038801900d21b4422d845f0ba2089c7db81c5027101c603480550882116c143825f05a208bc015807100420c4c1d48f2b041217cc05286030a3e05b40b78293044e0b32038c0f10b8a108403880e31d2200040ad84e481c703c42e285bb0842116433e8e9900023bac148865b1df501c611780f10b8a16ec14384e100e2116474c800105223c44149820902da06c2038c5c50b3216ec2258e9100020a4432784fa80d3110422d810101fe006c00c85bb084216ac03480df089e036c03885c51fea2e4c23e854718fe15a40c0821a81b72fa47c9807f07c2225a038c06901be015403881df01fe01a406f842108a601540388c451aea006c22f801901b620a400040db8b563aac492851d0ae20aa4315855e80e303fc6ba801b08be006421085ab01e23aac28e8249052d01a6034806b801600d41d4406981fe104a00dc20b08b6006c22f8bd30562359200dc20b0a6a117c210819900360d3c22d850f17a6110c01a8bfd0bdd006e00c820b0da2130429a81991aea31ac07f89a105ba2f4c0e4819909863d547db40198b42006c764845f08ba0062020c6a7004a18dc84a401980361084221846100d202ec00c826104ce09a400d806b07d2010422d825103e200d41248da1076e09c446b40698176098413382690036006403585a104a216742d580e5171a1bd4229844b01c601a2035c5371f1201ac2308c0d004603941918f928083006c134826704c216742dd84210b560adc0ec804100d6303470380e48083077c0ec8299056e0ac400c801b04c2094421080410a0e110c05d86f500d30aa413884e68083116c28e836901f603b401ec321057a03bc25640198036116c01e8019051e0ac40ef81e303b2302c24880410a62106c315838506421a5452540418b76108401e84610036116c2ce85ab042e100431b8630807b118400d826904ce09842d084210a6e3e240358c0d004603947bb87d9074a18a200cc4610036116c134826704c21684128859d0b7610842d5803d0a6209240208807052e201c00c818303123ddc0348637035901061248531048208640c181db080218dc034403d8036116c13385a10b76108420d851d037213ec115803d0082110c13385a10b7614740dc84fb0456118400d826904c2094421080e5171a052c0de862907da3d2469282150306076c034c6ef0c650106230801b08b609a41308007001a065c1b181e10dde010406f80db0609) (ReplayFast.packedGroup 6 0x34e5d58abe81632c2c058851b14c502c6585846d16161eac22f851115f6003c47980f315810226279851c81072adc55f85e7058a142455c8fe7167621da03ac45b0bf62b9403a80c308ce00da03ecbad131901d6231801d122e27d44c785ed0e0a116c5728b81161220b47a4895307c2047c08786f280e320c4417853f106500de01080710f8a00dc1c487c31a6a1f1a038c0b1006f00dc3e180710ee21f1c03a85eb00fa1eec27e82a9097a150c25283df0a4d01f60078565006e01c43b880750ba6095429785eb0f8612ec03e8e7b1a0e33c43988183049601fa03ec7c3001e159401b80710ee201d42e982550e3e09cc3988c031222092c0c187a90c32075a03ac7c3001e15943e280f700ea1eec64f85570d763b3c39883f7020101d607b87c5006e1f0c0388771001e159432f834900ea045409f87310bee174c1ef817304aa2dcc21f87510a020ac41cc40758f8600843d98037001e159400280bb08ba12ac13a8b79030641141544037801e022403a87c307be174c0078565006e0e4c3cd86a5023e2e443d4847b090101d60388771006e01d408a807d206a079c071407580ea01b401b83930fd20cbc0694075804201d43e287bb006e1e6c3e1878f071201f419b808301c71d8401b8393001e103c2b240838a420f04048855a80eb1eec0388771049600dc1c9879b0f8632043c7806d00fe24ec3f4403780ea079c3e180830f8a143c01b408380ea079c3e188ab1aba01e43dd407580e21dc403a879b0042020c0c188f901c61eec12381d7042a1e3c1c4805f1e7d038e0388771206a01d2041c075010601c481a8770810701c43b880750f76091c3e1879b001e159430b878f04ea19b473240758f860f7c3e1800f01c60ed429584bd00f100de45587ba8043003c01b80a50042116c03a4021806e020c03e87a90f1e029438f80ed00e21dc407c81090f76008429887c508ba0a9425540219f9a04bc2e9812104122f2442983ad004208fa084c53508de13d47ac859905fa2f9402a40f9814a003c044c5651cca031c3b04083814a00dc0388771001e171404487c50a1e020c1da89112076146473280e906a2011c5cd408381121f1428787bb001e029401b878f0f86185c041879a81131f1c2e287c300e21dc42f6853f01f22f4c04487ba81f340e405280370a921cc43c7871f001e159449881410f3602ec211844308de0cbc52a84aa814b00dc03887710bda03e40528e0b11921cc480581090846125c00785650e621f0c03887710cbe174c12a8b73021f0b6c1ca830e8213003c2b287c31c3a047c7b985d2814b03e428787c5006e02943e140f988b603e405d87bb006e1e3c3cd8337021201c43b88037001e03e462984950fbe31ec4c741099f061ea207cc7c3006e1e3c0a4811f01f200643cd810909061ea2084c0710ee200dc076849508521f7c4c7849718f6118c20a802111c103e60a4811f0f86003c2b287311ee61d8201bc0ed00e21dc40078565006e1a5c398810901f21eea084c0710ee203b42f685a903ba14cc55485990f5217dc22b879b065e2f7a080c393065e06fa07ccfa10ba503b60c180e3801e18742b240c184aa1882058c50f0f761e3c28382a90a321bc42554037801e00dc007845b1cc9029603e866f00f101c603887c6812714dc2c2408f9d9e3e7c2ed4089883a3b3a038c0710ec101e628082a880e3003c2b28071108e1c7a038c2df001e09fc2b2406f840a35f4294406591ae1f54032884080d70f4c0a5814f015a0272034cca700910166061828080870b947ad40418a8217fa01bc565018e174a012c0111199008e0098025004500ce67f85948047008c00c845b08c203ba011c0231a2e00cc22e845b083616ac5ee86228067024c6ea40238026008c012c4610595008e22d801908ba004c2308853111203bc20f86a70c4e009200cc0230292116c22e802308420b0401980e1019e02ec22f801300820bac00c80430a6e14d4358851d1a4e094415e803704e2035469a891a8083010402185cd048e0c3a021c0330046108416080e1019e004c02c8069048e010a034c6b10909016622e80330032110422f80130d6201c2021c013084216ac2db891504d605d481740418882116c22e84610046108416080550066038422f80130b560b2c7a68e2f199601041ba83711c6a38c431383e308a2112c81389271f2501062558a01151629ac335894c8067008c230845d0026108422d84410b8a16442b380330f0e00043ec8c5a80670b4410485c5026a0d6c229844b1d320ebc11785d71f260494313861306ba043c1cd402388be008c01980e1028a033c06f80bb00b2118422e8013084216ac02180690b6e121403c805501e2245413581750302381c10d8535083e3bcc22d806f00821bbc12383e9076e00dc0358a0906ce2ad203cc01300660514021806900f20bac0448f4d1855022602c803301be033c24285b701c2051400984210b56245413581751ccd01e61848da309f101a6011805908ba01a4038406f88b6008c019814508ba01ba038c9390a3901be20d8537019101a622080328087118400982cb0066051412383b908c2004c1658033028a091c451830f0b9a0a0a011c249006614c40a280cf007a0864037801305d201a423085e30596171c17480df019e016401180e1023e16ac021406b927e1d440b389748087)))) (q (q (ReplayFast.packedGroup 6 0x275c0ce81a38a1e2be20cec88d02e7003c7d088f082cb223400788f102ca2be458285010552313c4eb4165830a300c4eb40978112025c4b7881b001e0824478412f801e23c4746888c812f0224007809711e103ce15c80b081db144c002819d00f1027e2898004812f206c4b78bf5157d0226232846d0a360014007845f0112068c408828116a20cd4575408988be146c002800f012e02243e5815f14fe05cc47740898a36001404f880501e6022204fc51b000a057c04f81730c3603b204fc51b000a29fc0b980f31579025e058845f0a36001428482bb0f460ae43d340898a22204a040c09f02ca12b2020c041012e02240f1811703e1010610d81a50922020404b80410b96173c1c8812f0aee12bc28380810082172c2e7857707ee169c296412f8102025c2c385a7025d086e22581a5834a025c1c7800507ee012c2c6835b06f1069604b81e3034907c604b8041100e30740488b88825f073c097419f85022dd42ca40818102078c04b408180823074040819e81130e4404b4081812e0e3c1f3809703e2010460e85a90b4e10540ed80890a3a2fc461781cf09c2109c04888dd0102187c18a862d06c107c62b181a5808230740cfc09f1865066e28c8004831b142c002414d88d6001204bc09700822d8204bc041012e02545eb404f809e2b82044c5a90b4e0dfc0444081985a0f3c5c4404993ee27d429f89f0808307840ef8b65012a2f6a016c53700da0e9419c83dc800b086c002402585be124c23f8d0b0b1e15f42b082d2800b00940168005033e294c55d846d095500b6012800f000a1424463400589c207c453d8385000a066c81640118836393a002c041004a001400884ab01ba00942d380810bce2aa4058801d119e2494024401185160092002c00508da0092002ca0300220014255814d05d6247c0f7802d00a905360208011129e003c467825314062a1404080250bca29b40a685e3070a357413781e70306320c17f414d804a02042d38aa9124a02c4024cba514b50016002814d00910016002800f119d001654280250a1a0e142708a7b044200444a78801097a094c5d68527175602ec05f81e714b612ac337800508e20e4c526841b14da0b241fe908680230a1c00788cf0022053654280410102009428b8417070901060d28049029a01047f38870808301040128517070a150411d8558829b010400788cf106a009428b8d1507090106012814d0bce00740c688cf0b5e0b1428b80410709086e22f8024831b05340128173070a063443885410aae066e04f8558831b16e4012414d90b20694024800f1fce22d2040c0250b9202041ac83850a6a053400788cf01aa14fc29b88c303360122040c081029a003c45a88af106a233c16f81f116ba0e120a6c21b031a05340c68081043a216464f89fc843b0094262818d043a009428488691e2a214210ecd13030a300c29f89b0831b172401283590a6e0e1410e818d148e299c28485f91a7906361148537149a009422f846d031a12aa114c4bb043a00942e48359070a14dc29f822914823b3c2848a45198a13a4249862e845300942e48359070a089629f819b89760eca0c6ca5b0336279a040c5cd010200941628b3a8103063400e808101a908762328024810306940248081031a252464c886a84370694024419f8a1200920c6c18d033d07c628b8024831b0634012801d0b9a0b140d28049119e327c59d8870834b1444012418d804a165c040818d003a00942848947118e16c464f8af1087621a20c6c5cd004a16bc1628f96810317340a880250a2201240cf818d0a1215ac15a85cd0bfe16bc53c8869010226ba0cfc4c5004906360128597003a233c0a6ca85193e21c2087c10f0b2903364038f8f029d01a616f827e804b154403487ff004a26d40d2827e80f717dc1a4819f031a3d7c8274069936a2a2c2d18025803a23340a687ff03e221bc03d8a5900d2132c0628bad004a253203dc07b070a07c4437801d119a05343ff821b009200944a68bad1762286405d80370306032c2398a4b057a29ac1de86791e2e0332012c01d050e009210dc01d119a07c4746886e83e307c45414209975a02fc0d841f1829a1ffc03d8385003a23344da8c4714b22a2c29f8fd9002625320d8c461006d05364da807b070a0074466814d10de06c454181b5989e01e20d8c1b110dd0536541801d119a095403d8385036a09c460180bb030605340e2841f0562006409641c58a0240d406bc0d7055106d600e88cd136a17b454181b5037a054443741bd84aa13b45b941b5950626d403d8385129a2a2c0d6c5b105c62bc203dc1ad10de003c03d88cc835b003c0d688cc83633e8402441ad8a1e01240c28f0c80f72a0c4da85311806060c1248507042e0aa421c807a832f0cac13841958ada16520c9cb351e122d2a0c8cec50fa906264f1818511650606112819480a301444954063861e0c34031839482f70fcc2ab4173858a25fa0a2ca11028a142450641459426284475f8145141e15040b98465142105ce0a28135141d051628b8a1082830a044f3859e827f082c27a403180622fca09cc5331ee104d65dd8280825f162c2d48fec825b106c1a882bd008e38f2092caaf10ea07a44df411d9796047401b410f9abe2352084c46d058d040642d8de5110903e644388ea81ef14443d040ed8a222bda071c50911d5) (q (ReplayFast.packedGroup 6 0x73428e401b803609cc00d81ad017e28bc01380210482119c5d28036817f209c12081a108b6006e0c78037162206b45178b3904ce02fc013901d08ba001400d84a705620ffc4bf8b34817f09040c780bf006d06864f18c4715a5063e4f1824104aa063c2358b39203a001458881ad145e3a0c7738b34831f063c4138461034106b612082f504fa278c13f8b39108e209a05fc827017e09420d0cbab15a5063e013800f120a278c13e827e804f003c01340458a5e17ac0804027808a009c022889505ea06f459c897b001e24141298b3107b2278a022c18f001e01120c7c5c50df201b40f98537031e0074071802d060e00f601e8fac831f273405d826081c70074016818e808b241455281ad0852278c0228b1102662cd412382c30612368c16d86f301c6047c02f81a1090d06b601b890500322b4c0618250826717ac124402793c62c4444a89050df20954013813316622dcc16d82b10a8a0c247a48394826725ec4828255112a2ce41ec8b30808b278c02281ad1671011604185ed166a08bc298824b049231f40228132837b28bc82a81bc84d316745518c0e837b28bc0078895120a2cc40de89e2835b2cc40d6905512f503f67b58c02804f009c59c897b0b620b8c2518f1b1326006a013c0fd0f76099c134842108ba009c22140fd8d6e241415b80c70176053c6d680fd023909ce22d8ad284d302ec07080c71209099e569800f15762412130c90504a3031c4f142498a6208aa120c00f120908fe007891a847b26244f882e3168d08ee71f8e3b08f636ca0b9c1731ef507b665d8ce503da32b2040c0811a310106020903684730104259423580820f2a117c0412075034602080d084570104554422980823cea10ec0412065086e0208c50843301046f442138082111a104c0411b1507ce0208e7483a3010479440af808202ba0ddc041187d06760208c14833701047404193808215ba0b9c041042505960208622825f010474941018082174207cc0410b4903ce079827481ef246c59c88a7193e2d1a079cbad07e9039e06a89051e8622aa06ec00f0aae064a058c04119da06ea041c0410bda14dc4e68e7500da1f647a98f1103a20ea2010c0e701060084079408382ca020c1d880e70336001422f80dd07f203dc20d80b109960ccc2bd40b181ce117c041819b000a02c41988511156d02c607b80e708be020c1d8819b058a02c206ec16501ce117c06e80830336007400285951aee0a0206ec0e708da0374073845f0f2103760b280830762039c0cd800508660cc406e82c5057602c628883510161037623680e68163059404183b10336001420d8e3d07f20fec576408381ce11940ce80f70202039c236808303e602c2041c0e70a121444236817305b603e405880e70a22020c06e86b881f303e44b6812f12d505ce073819b01f200146a180b103e6020c4b4843512b5020e0cd801d02e639b404141f3833600143d3879f1ae21e920d1c6ef000904060ce80e70336001454684350201067622f80e682e703e40b988a88203144454d402786a2110401340f981ce003c284851102022bcc47589d1033a03e4601419d833a039c15a85e71675040605880e7033a0ad428b85110bce003c0808af711de2cec7f3888a8203066c00780e70a22117c2368465000a040447489cf156e36ac3d0419d8042039c079c5171436067450b819b000a11940798a1482970d041a780fa8043003c01040e382960b5c10c40218042039c071802101ce145c47780b1177e008416f88b082e720dc06a8649116104d629f80d48203150433d833502690086073846d02e63a34073816503e636bc0d181650202008400c817303e60a0406189e704ea0cdc0c18515153107ce0808021003202c407380f703e6293c55e41f39576068a080c16505ea040444280e708d2001453f8517111507c616f83d4834702c401080690ba505ce0b980b1004201a44e7419d8a12039a0cdc51b01cd05ce28880e682cb119407340f78a2e039e0b280e7153a03dc57c802103360cdc0b9419b81ee2be435d8b0482e7006455f40f78a1e2c2405880e701da2a72073c0e71612068c4eb802102e622341b680f682e705cc4eb40e78042039c57c811503360cfc058853306862c1429f888d0aa6275c0f4819d0a02088434d81f31835067600280410a7e06747408a1d05be2dcc0d2c57d0bb9066e0588b050a7e00840738af9022a22340cd84b7173e275a0cdc9d701ce2be429984570306066a0cecaef07fe08e42ae412f977e02c2073c0b10042039c097419b801e300c478417b896e133207bc00f11e1039e1448b0481130fec00240218042119c0444097866a066a010c0970112008407b80970112008423880970f2202240108713001e15945a8851b01a70cd4002409782f6025c00788f1020a034c00780e7012e160c55f417b88b60222069c81b012f1194044c0890a2e025a044c089143a275c00788f1033a206a04bc1a5012e27540448a1b1032058471680b0812f025c0448a1d0112003c04b89970fe222dc12a8bab08be051204bc1a5012e1f9c05882df01a6206a04bc16103e202c417d809707fe05ea0f8c161016238b44eb41a5801e1654044857f142a20440cec8470161034e40b853f0bba16bc2848814812f146c00240898112059404b800f11e2206c4eb82550026034a0b2c1651612) (ReplayFast.packedGroup 6 0x17b40aa8299043612640314299971a0ac4363829589320e5210dc5ed00a2003c0c980bb029200540a7845b073a02cc2328037043636b4257805b08c60a540618a9701122b9214ac9170112235a10dc4650bda014401b800f002a116c2ba81930806006c0b081850186300c4e44203804e06b41018048832702ec0a4819302aa3e040c980bb029217b41268311029e005477482950436407a14ac15509c9064e05d8149002a053c6038f51078e002414a81931db6000214acc070176053c00a8c711b5a0f1c7b28164840334a471082011be1041e6c981071ba90a4e726847b1b6d0a460908022851f16dc21083e507c61184687428b8596110408e428388ee229a12ec09304ba3ba20dec84105e206f213fc49102a109f61a2907e83db235c746887482c304d40f640bf826a3b1a032c0bf180e02fc287801b004a058403288d707ee104410383c0817f00940b088d702ba230448d88410faa245c5df82a904fa19e422d88d711ca3fac05f84ff003509f62f6903c82c3057446085ed0d1231c425a83f7080e0584456804304fa08cc68d427d8aba245a0b0c91b0b6204d42ee415d804a21040ae891716ba058448d415d9236057417d816185be22ca0aec02502c2143c00d827d00ca235c3ea815d0aca11d410383c107ee301a13ec16104fa245c13f87d502ba119c2b2427f804a09ec420427d98e205860b088b284e705a40a841618faa16540b08e2d123500161bb800484cf0dec002426586de0012130c3710009094e1b9800484a30dd4002404d809a0012125c3ff0009092623c83aa848311e41764021891200820e2c487004106fe1d18020832f1274010418d893e00820b5c495004105a62148020827f171401040d18a220712049c0150d21023e265816a804b023c48b88b3012614c4013854d0552009401080d11236023c48b8121118216540b48e2c804b246c04789170242230416f813f0b2a0ca4012413f811e245c09f801b08b6239428286bf0009024e04789170242230409f801b1236024c01088b3004e0b7c2ee8ecf0afa178423d8f668127009c04789170242230409f801b123622cc16f8ecf0bba0e4c0cb408f827e006c48d85530126009c09a818d055216bc33d8241011e3faa0cbc5e10afa12440cb82d4831b06fc0c642418a6e0e020dfc91b0aa604d409f801b004e3b3c1c98bc30d7634d446b832f07ee06fa049c027123604fc010801b0a7e3b3c1cb809311ad04fe28789170a0204fc48d80270552235c12082490b2a34c43ef424987fa40b2120cd390041082e50f8f4a820317bc080413f9236082c09f88c1022a119c3ea8037208622ca105c50f122e009c10581c51181082e287820b05ea17bc0ee423d9d060012117c13503f207b67a18027045e009c7a1850103d908e6280801a845f04d46eb82a8845b0ac44bf422b9d3e006a106c8d71fce21d2103c333000907b673c801a839b170c6e841c784aa094c49741bd908206ee5d6884a835f235c0c28874832f047c245408387620e4c1cb80211fee020a0b1c50f003504ce35d802682572e740134129a1220012090cfa30bd614c4090850f0036092c298853b1f32009a090c129020103f60958020813f141c154402781fa027c00c809f004e28e45a3882f13e20b7c752845b163d027e570809f001e0354195858281fb22844f8802714722d1c16f82f9001e03f406a409f838e2d1c0138a3913e20b7c0dd402d9d1a006a013c027163e118c0994027805a0084013882f026627c45a3845d04ca2b82013c1c7005a027c00a8b1f168e30440138b4313e20db46a0402793e200b4010809f168e17ac287824b003604844178015004e140c0f98b1f15c22abc19b800f01aa279c79a803702c62622090c1c7005a00844f88121013d04ce01681330bd60014010809f004e140c0f98dcb15c104860908ea90de504ce4f8801d01aa095409981af163e116c0cb41af826627c401681ae82672d0c002802d013e2d1c00a8b1f18223a0a016c1cd005a003c0de80d4805b27c404f8701026607b4016801c83db027c1b680d48267027c0998b43039a005458f8ae113e22abc1fe800f01aa07b402f83c11e7e006c28980be83db315c0a741cd813e27c45a380130c2a262204fc00f01aa228404f801b030a2da204fc50f1686027c11e81cd168d027e2878b43168e027c16d81cd977e01e204fd0470a1e2c7c5a38b430a020aa415c809e837b0cac06389f0837709fc4f841af80422d1c417800f01aa099425081b115c106b645288a10a7e229a0d5c24d13761404007824d026a013c00d85830186053601b8435029904d648d8135122d004615e8010833b14cc19f854a81c7116c556836508323a7201ecf0b004100b6013853700da038c016819d007906862458020831f0fa44d24173845600820a8c47d0041048e2a3802081b310d400240bf86620012052c325040e3d0c06283a70655020e6f589d880c3035442088b3036a245a013c0270b8e078c59d402781e2009c00082471051009e1808122802b04fc00c905320e2091c7748111058a17b40a8800f01062e34231800506a210dc052804705a208bc0cd8173035e06ac033820d004e3f3c20a808b0be2263c11689bb0896113400a84e1189238a4030863f01b216840859073037607b2013c00f086e0d44162804705a212644c7823907ce))) (q (q (ReplayFast.packedGroup 6 0xac4008800f0842110c07280ff05ba073c0ea89bb1b2d01962e4817c8023007c00985bb05620044017caa302fe07d2008c01f05621174021850f08b6004c00581d50a0226ec7088e410022069c08d805500f6038c0398cd68017010c289808108b6010c1a78065006a002c29980c919f1002e22d8013008600d4017800b03ea0d3c00f841b057a0ac40bd8e0f07d20edc092406580ca010a040c50f008501de0138cf30106321200fc0430026007c22d846100ee00d406f808101f20fdc09c819681f303bc28780fa80ef010c00f8065869e303200fc043003e26f422d808100ca143c15e841b08c22e2c2108443006e01dc02a835d03fa03fc09840778086007c22d806517161084221814b137a020428782bd083616ec5f3834d01f10196021800f0102118400f845b137a03bc287803708360af46ac8cf3032a3b0467e401f808614040098065019e061c03b84610232116c0778043015a03fc00f8081001e10840c581c50286112c34f818f032f143c15e418f9bde37b423d8db0828703bc60b84910a1e106c15e8de31b72050a0c5c4210382063a0c3c065019e04640218461006e020400985330eaa14041c980430a66009c22d801f05523e1c60b8491020332144198c671649019623080810086003c072850f00ca3ff42998d4508b6060c0ec8031020105ee71e8cd304c23912032c0430a1e02ec22d801308c200dc007806502f623042ca891702ce3b020bdc0c710aa15fc4d18ea713e902062898043801e117c22d801b010202ec009804308c200dc0c3817b0b29061e602889110c2215480488a682bf30140af40e7912230142ca4043803616ec009842108b6065c22e8043056225fc20d82bd186a38f40588207035d010e158845d0102404c078804501ce2e34021819708ba02042dd8013084203c4058851d0842037c06780f10e7e08640dc8209031607940c38a3a8087072c21080e7032e113c22e808101be033c2dd8b8d056225fc268851d030e010c63141af835e37c20e5c0e7032e113c22e808108c200dc06f801b0176015415887cf0377081c032c06511ad065e2208080832706ec15440e788c2020422d80370026108407380bb1082057e063885481f712b40cb889081cf064c11587d51236057c6338641092205441c980e6810303ec22f845b0102064e00d85951f4215fa040c45f0102006c07d842108c200dc1168e9f02f7246c4599009118103ee22f80130842110c19781ca8103064c22d8013003616ec210845d08c2110c0078037065e077c42086831122092c10188551806099c04080a1035e259c21280fb02f603e2101c03718d21f220efc00f00260584210822a8327004c00d8421114a003c0c941dd9f42006a0cdc19b055106ee33d801a834b279c01b419b804e26ec6eb4197944e09ec59041939d3e245a076c00f11810176076801a80af015c02e84b0804305a40b58020831b003c012416b831a065c6c3415595622a844ab8d531569033620d82bd013f0a4c725409388ce018a032c0c7137d018e2328075013e018c00780930bda077c032409388ca066c2328075001e029400082b112fe024c4dd8221080a35aa049c00f000209d406388550a02062203ac063013e263c1fb86c70562029400784650bda009c049807502aa102c0668d0d03ba03de69a80f682ab024c04f80630d8e0ac4774898f0c72118c20a409380c61b1c1588ee9013e263c6388093073a0592052c4650bda02942cd82db001e00940908001018e09c44fb804903490296232800f0336009204fc465001e027c0aa8024813f119404f82b1014a05ac287801b000230140dd416b88ca0294287801b0326003c46b8841004e05ac5d388b282ab1194031809f0562055424880010bda264474b81df85b60c3a0c9c09f0922018c0078465000217b40c980151dd20b6c0ad84e5008a077407b85e1026a031c0244193813e0ac4007846502d6066c3ea891b032622b2052c465013e0ac4052800f115a066e00080a68327203c45940a5801e11942488155123604d46a3409f8d8e018e232803700c6029422d8247049a003c0008501013e009c0b0801b018e06144e48617137d05560008bac814b119400085ed014a116c24d84b503be093401b830d1f1606ac0ab8d97071a35aa09dc0d30035047609a81ad030a080a052c243001e11942f680a52102003c23280a50529029e0e38270814b000434480c70d51027e44088411b562152031c45b00c5023e720807384c23922031c24d08ca26ec11082a900c601cc154824d0002031c4fa865513ed01ce248824d0466003c23280010ab22d2403a8ebb01d20b6c0ef8be280c709341198465001e246c68e89168053023c118400188ca116c000800f1cca41c4014802702c20294287801b1cf2003c2a6809e80530004007802900c6000406287eb08b6003c7329071064a009c052889d05523e8411c406392360314419402988b600040078e6520e22394406802904662724039813b00c501ce000800f08b6399483883251ee6009a031c325014a0812014c00f08b6000479c8e64800302ec0a780150bda018c25a8193029200040cd83d108c611942338dad00e63fa43458fc7001200a4307811d03be0972014c14905620474120844902a1000608f859100523b540008153073a0b94272826920da029a031c0bb0292) (ReplayFast.packedGroup 6 0x311c4d14057801e015c4e488e500ca2204039c50f03b901960f88ae880c30cdc0b1405b865e0454206813a80af143c04b801a808b311c4184035986e031a019c1b5003500be2898088805b027c11d82510855008e04f842b04a600767238db508f6390a009c26504a2333a008c1850471002e24881a0800b117c009800b08ba007401280050306004400cce8b0035002e22f846108b6004c00c800508ba002c16580ef17ba008c0ed81651936019412982511ba2373c229828a8027116c230801303b20012009c00508420044007845f03b603c40098507055200b4058852f006e25fc26f845d00163d341758ccb005e110422a854e805f3e1c71782611c6100b622f800b00260044002800f12fe006c22e8263041a3d3417582071c5d004e007846108be0014008801b08ba1084196817702ea004c1978c0d013200b40268045193e009a016c32f000a015c0ec801108ba117c61a89150a39004e002801108be060c01a4005801e00bc019845f005a006400780250026001422e800b08c200dc02d8cfd00f9016e125819519fd00b622f845d000a004c007802f006600b4026c8a504962242016c011001e117c22e8005002600bc019802d008b16541258916806711cc031402f88c200ba011c01108be008c22d83ea805f117c0058033003200ba019c45f0022004c002801b08ba002c22d803304963c2448b8c0313e900d6269801a8027118400780350bd600141fb800b049a004c297843d0a0e0c3c14f818105e500d6005845f000a11747a682eb0a0e0b2c01b8035100e078469180911c3500d6665804d04a2094c0438e2f06fa38c2002c00f08c2001401a845f001600be1658f4d05d6116c0778dcc800b118401a8005005e14dc22d805a805f117c01a800b005e116c60680bb008a016e008845f0016006c030829a805f018c0178035000a0f3c197801108be002c5fe801b00c2134a01ac005005e117c008801b08ba002c210801908c2259c01a805b00af004422f801908ba002c22d8c0d0fb6033c20c828f055226ec06e404d9b9a332c6ec810d0c0e358a01ac0370a5e015401a86db05963d34175804d199500d612f857300e63af40f7401388be0044148801b08ba004c10381ec805f1184007845f0022015c031802f006a01ec090807680f7117c008801b0016018601b81bd030a018203bc45f0022006c00580270d760cbc60680bb008a06f407980bf1e1101160538024806b04ac00d402f88be00d400780110032015c22e800b005e00dc210807717f2078c0228caf00f637dc141822f038e09ba03dcdbd0222042c6c4407792ce006c02a835d004e011407b8f0880e70fd400d8283030a0624171891a805f00d402b800f08be004400d800b186a37c40178019008a3c240398e3500ee0a0a039cecb1c1e009c69a8f40805f00bc05d845f001e015c031800b00e501de0c2822e80e700dc05380618b2a31a43ea405b865e04ca02bc00b08be0b2c0304035801e001622d8005017600ba019cd050b2900be008845f0842110c197801f8266006a002c01108be118400f801b08ba002c01780e700661aec0c9815f09c222b442088b304b60f0425384d303fe00141dd839f05b100ce4ab88d7193221d2017c01108be006c22e81ba803f117c01b801100361174005801908b6007c67982070265007e0128033175a31a43f040138a0e064a008c45f08ba004422d89bd0a1e0af420d800b0842110c23084dd006e007c03282cb0032004c40381e104023754448816710c1007e22f801108c200dc22e845b137a143c15e841b0016007c00c8149016e02cc02d401f88ba0044230845f0016007c210844308b626f4287841b057a078c28082a9003a00dc02d80b3111204dc41980770321007e22f801108c200dc210844309ba117422d89bd0a1e0af420d8013100e07846ea8b5704020b3a009cd6719a604346ea40118a1e11840088013091a007c1a4845f08ba108426c81db03b203c410982f7055208844dd81c3005d004e00f83491ffa117c23080110076117408d805503b203c400982a900f6070c0718221137600be04784ce803f117c22e802f08b60af420d801f019e0384008800b006a015c61a84d903b6413c0bd8ffb042500d60ec8010805f1374008401f8022007c650846108be02ec22e800b08b6106c15e8065003a00ba00fc1990023143c008801f08ba117c01a85330692032c22d90450bee067401b82a90b263e1c013901b092201cc74e8393020101ce22e845b1d0d00d622d845f006a002c008845d08360af42308065859603bc6ea406185d63d3471a403588be00d40d8404383ce066a01ac45d020a117c005801d0022026405d802f1fa614d4122402f96ae029c030401181c202ec22f80190016009c28082a9097a029c008401f8882002c055845d08be116c2308f91089e181c0918087003e16842fb821113ca1a4412480cd0dce09dc135401f80ca08a426a800b07de02ac032822912b200d4230860709863e442278123010e13042188f6906a6117422d80bb07ba37ec287845f004e117400582bd032234cc04181548027002c21085b7097e02bc097827904d500460138841116615345cf400b80861444230804300160d241a2801f0b76004c03182b1045a00bc13e82bd1c1e30d40d3813109ae0742005c043001600dc00f822d0a02)) (q (ReplayFast.packedGroup 6 0x6dc014844519cd00b6000801f000a013428883510bce0c440228037083614241868223057e17040d18047155a14e4027802d0085014620d80511796014e22981a280a3106c00281b7005238f2027c0010b6a14e40218241017208d2026c0010a3600042f38311061a003c0028049086e0724026813f0b820e7432d86390292314c218404d800214442f385090092001403185b3001e366c1868311044601440a9804d009e09040b54051801e00140a480411c39013e00085e7061a0c441118153011601341208169037e0542026c0010bce0c340a9821d051901262368000808f112c0ac81a2808b3b9c00f800500ea0aea021c0010bce05ca01ec511000100de2328000803f146c00040198002146c002800f08ca165400c824b003e00dc29788e30a66240c06986bb01a900de000800f08ca146c00c8517021d007e000851b001e11942ca80190496001428885171206238c06980010bce2f7c0b94019800211b4232851b0a2e0b1401b801915fa000200cc001003e0b142f3830d02ae0b6c01e8243048e08cc28485170a22113c224800f08ca16542ae800f0d0a242c48c808b0b5e342c00c8150807b00041628da2806b0004236851b100e145c2328034806f17240788c35100e00d605480c8803f000400f81090a3611942d985e70a2e0b145c68311061a07840e48223005e05643ed8da10ca20bca019c0911c4100be000904d0b863ef2013c49302d1007e0008109058a0004236800f000a03a428d8465179620840f08da3003e02a428b80c8803f00040838588803b00042d98491092611645568150803701642ca4019837e14e2008c01104750056007821f01d23542008c42b04c20072005c5090001000e28b8001800a003c000800b0aa605840c680018006007c0008855002a002c4e48027048e034400d89f700223a6c0c181e7042a075c02f89bf00323cfa00fc01f002300044e4801116da1faa00fc001002a15fc005826d031207e4289801e802b024c001400184aa00541388011000600047f14015802209b40608033001600540178880806700540058011188e1f24017cc03030a11ac00d801f849600ca00ac01f08d6006c00585530496036402785568023002c0018011002a00bc2bf86a913ee00d408a8b570032019c69d84a702d212440a8803d0a26082a01ac011005e27244fb8003002a15fc005801b006a26fc00c84a7092200dc249839304e500de19b85d4806b004401789c90006091c03f8183006a369c01b4035848e14dc03682c31dc20c22017c01106da2e8c01780110006005412380350586014c6d18296806b002c2a980371b560a040278d3d152d00be008800b0aa6000c00a801f008e0d4415e841b0aba026c6f1401f8006002c06880268023000c00885ed00c63ce402884b5046606ac1fb855b001500460088033004e00bc00f800b0aa600440da804c806714040058553055226ec816835e805f007c005857f13ee092c25680270a7e026c2ad401f8a26004200cc57f07fa26fa008c0190036061442a88811b560532005c0110a1e002c00880030242003c65e400b80221464287800a802317ec4fa8ae5008a27d4008801f06da17ea00fc01f003627d400789171e12300a00fc0111692045428082a9003e009a008cab115ca009c017801b0c2e00440078f088023003c0088ae5005e006c12c8003122e279c05280370a160b0c09640119562009c572802f0036185c0c18b4904b2000c15489bb0022375c007824705b6079c48b8fb71df20692017c027000600bc81a8501008500be5a48079003f229444e81e913e9004615489bb1d75000e00f8011000617ec5e080c713e9002e06c801a80070044001800f00c9000e00f8011005e000c005800f0269002e11f803500220b7c2f08491001e0572001c027001600cc29f80028067311c4fb4003818a09d401982df17562d4405e8257063216040158525062e148c00186110c4a07ac2be8931024e176a019c5dd0afa2eaa005c02710661fac03882df1946083c2bc85e1023e0e4c005402f95d2272400781450022203442388e48023007c02b8011005e2ba455a89f7147e01244538027046e016c037800f023a00ca024c9f7001e246c6018183009208cc0138c81003614d428080d7042d01264fb800f1236031c05d8c0303061c1c0a7814900be019c08f86a5004e120c07e8c81003614d44ac8457065e156429083be805f003c013805d002200bc46b8069137d00be017801b044a015a017c0570a7e01740248011005e235c4df887504aa14d478e81e718e61562017c53f005e155a02ec01100ae051450489a3001e23046d58037004e14fc2ab8d7f011211d4513404980920044504805701da268c601818500b901260138da500ad009606984cc8023003c024801106da0092008c027001e012402b801f00c207a40b0807300ee28fc0088e6a80ef01dc25d823880ef012402b853f173d01ce2d6802680c3009c00f81ad00ae01244538861001e2104107853d02d215e41c9827f0bc1016e01381e91e8217d44304049803e015c02d88550092344c4d1405b822a006c4fb80570512009a02bc01f1692007c2fd801f147a01a44fa4035801e22ca00fc0350a1e007a01ac00f00ae23044d1803500ae01cc430814500b60184504407380ae003c46080731345019646081450ff2) (ReplayFast.packedGroup 6 0x6600dc005800103b6000c00e8049003e0014007800718ea0044001801f0012368400e801f0012112c001822100350026000801f000a00340d1800909ba0d5a006c01d1936000c00f898b000e106c4e680128013003c0d181d309ba00fc803895f0351001e0248009003e00040c18031000a003c6298b5b0076005c0e880ff085a1f5c3f18021134a056c0334001803a008c00680f10006012400f800f0002001c02381a30032106c4c581f3002701845b740118022067c1d0824b19ae23640144007803a008c63a8001195603c400680030092007c002800f007a00d40f98007002607240bc8cbf197207ec41d805b01861cb2009c0230006007c00481e5008201dc03a841900e60a742278014800f008c0068003003a001c0f28077099d001e00e8023195600340018049000a003c0e48cbf02f232e40fd80070e5e21fc061883e800f003c0028049000e40b439988831576210a003c049003e0014009824b000e1ca2011c049000a003c00481cf05ba3eec00f880703c200940a78022804b356c04884f08047000c0088049003e0014007819f07420112010c01f064e1a7c376844b0006007400d400d803a008c00680211955008e225845300120f8c1f88079053a073c00ac01d003e33543618cd71996176400a40218012007c229801d00920a1c007860d009a0dac189800d199a321c63a802b014603d4301851f02da05bc21382271971003600f836b001a012402a401d8006007400f8da1003a007c01482510042000c00f8aad08960014139822117be07dc7204021803e00a4128801d155a114c00280490042000c0db803d0c0a01fc01c8023002219ec12587ac8047003c03583da804302840258049003e003c0238bca803b007c60f82530052000c20d804b011a02541e7801880371b0c03e8cd68013000c01e801b00920024005801d020602d40788ea10451007600d80490166113c229801f006e002404280870fb6068c010830b0045002600d81170166003c021831d003e001401b814700220024014824b027a0072004c01f0fb6138c004807a803b003c2ca82810e2a39b43ee401b807a012400d8003003e00940058037003a015c02e802f00bd007600d8025000a00dc00f8003004e002c01687b1003a2ee2016c01b003e00940028367004f1d3c06c874c803700dc00f80050036009c0368280804f009c012801f0016059c00e84a88037009c00f8025001616c4170801b003a177a00dc00f006e001400d4027803e00dc002800b00de009c038802d00c5009e002806f006e0094001801f0016014c00e8059010201440328e8d0972013c5d4802700d1020600f823c80b308f40084053801e016415780458496155a00dc59500362eb201ac41b025100960408045006e007c00a8003004a2cdc1258970804b00dc00f8003006a014c02280150102059c0828025000a020c0138089109a25940698408811332647368882804f00140134083800a003c07487451aa100d600a841b006a00a2013c037001e009a040c01f010201243de40818092001406c879c804b007c029800f120e12e40078005004a239a029c01f0016014c03fc00500921e5c06c87b480b70a0456c887d049600a40f9841a80a7002c0078b2d121e001403f8adc808b002c0078005003e0124037804500b6014c02b807f81a6279a022c00500de00b40224011801e0014024801080db03644b9402780da0a147bd80da803b009c00e407d802a17a42a08b1c800f003c003407b8092040a003c007028101e6003817080ef001c1c34075800e1a62039c0070ebd01c60038a2280df001c0a24069800e281a033c00705dd01960038a2c80c7001c5104061800e093a02fc0070edd0176003876880b7001c45d4059800e22fa02bc0070ed9014e0038a2880a3001c519404f800e217a022c007146100062df80008083001c3ba40338b860002014c0010a360004236800108ca00040038dd5000a00a46b3800f008a00cc15680411c7a034c28886d280830cbc00080070a22142438b867b036500ce6ea80291cfe025466940298002003c61a80471c7a16f401980450a221424556800500520f5c0208e18809b0dac0028c528067003c61a80470066068a023c09d204200042de84d7015d01166ea801f001e0114669810d1f7a359c0898052808b000408284690067201c69481e10065010e05580051f7500d61258ab2803300042e181cd187a09846e74015800a000428882811626034c00085090cf62c6a008c0070e820052003c001058a0124000851b0022144428b8005000e003c07480351ace010c1258019138e278406986bb13dd006601a80c70031010e0028035006e00642c18280806b000428d8517000a00dc0058007001e067c38c87450e8200be125902c802300040088005006e11b415d4011806e1064003841b002200bc1e183cf0fb60f9437481a1011a10aa017c011079a00d2008c0010bce3f446d087db0836001c01783c51d0e0042017c0c90fb6001c47684191d0e0f8c008c6e900220682016c0d30cf5001e00085e70622091c00085e706220784000846d0002001c022801f009a00dc00780050a220d4402880eb015a1a42003c001008a007c02680370836179c1868005000e0124288835100a200b430480430f9e00bc128860a808700141a880370836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27658 : (runProg 6 (evenMask 217) (s27658,get4 s27658 0) p27658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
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
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s27658 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5001 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5596 u60 60),Z1088,Z1088⟩,⟨(R u8 Z2048 8),Z6416,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3422,Z7597,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z328 71),(R Z5275 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1338,(R Z5702 u117 117),Z1338,Z1338⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6747,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4246 u60 60)⟩,⟨⟨(R u107 Z538 107),(R Z5404 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1637,(R Z5831 u127 127),Z1637,Z1637⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6894,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5500,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R Z6044 u80 80),Z1851,Z1851⟩,⟨(R u57 Z2946 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4846⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5037,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),Z5632,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6500,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3519,(R Z7692 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z387,(R (R Z5308 u60 60) u117 117),Z387,Z387⟩,⟨Z1390,(R Z5736 u60 60),Z1390,Z1390⟩,⟨(R Z2451 u127 127),(R Z6786 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4392 u93 93)⟩,⟨⟨Z609,(R Z5420 u93 93),Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5850 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩,(R Z4750 u127 127)⟩,⟨⟨Z907,(R Z5518 u93 93),Z907,Z907⟩,⟨Z1898,Z6172,Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4877⟩⟩,⟨⟨⟨Z87,(R Z5206 u60 60),Z87,Z87⟩,⟨Z1212,Z5656,Z1212,Z1212⟩,⟨(R u108 Z2177 108),Z6584,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3866,(R Z7747 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z453,(R Z5350 u60 60),Z453,Z453⟩,⟨(R u84 Z1435 84),(R Z5767 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2541 121),Z6831,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4490⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5442 u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1746,(R (R Z5868 u60 60) u127 127),Z1746,Z1746⟩,⟨Z2830,Z7056,Z2830,Z2830⟩,Z4796⟩,⟨⟨(R u84 Z999 84),(R (R Z5541 u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6256 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u108 Z3116 108),(R (R Z7434 u28 28) u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u8 Z259 8),(R Z5245 u60 60),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u121 Z1265 121),(R Z5685 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6715,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R Z4048 u127 127),Z7788,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩,⟨⟨Z485,(R Z5378 u117 117),Z485,Z485⟩,⟨Z1560,(R (R Z5784 u60 60) u117 117),Z1560,Z1560⟩,⟨Z2613,Z6855,Z2613,Z2613⟩,Z4578⟩,⟨⟨Z774,Z5470,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5986,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u116 Z2909 116),Z7123,(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R Z4824 u60 60) u93 93)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5574 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2007 71),(R Z6320 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7461 u80 80),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,(R Z4964 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z5606 u60 60),Z1105,Z1105⟩,⟨Z2059,Z6440,Z2059,Z2059⟩,⟨Z3428,Z7613,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z332 71),(R Z5288 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5706 u127 127),Z1358,Z1358⟩,⟨(R Z2344 u110 110),Z6756,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z4308 u60 60)⟩,⟨⟨Z548,(R Z5408 u117 117),Z548,Z548⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5835 u60 60),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6922 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4736⟩,⟨⟨(R u84 Z891 84),(R (R Z5504 u60 60) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 Z1860 116),(R Z6062 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2950 121),Z7210,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4852⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5047 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1169 71),Z5638,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6532,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3644,Z7705,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z405 1),Z5319,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1421,(R Z5743 u117 117),Z1421,Z1421⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6792 u80 80),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z629,(R Z5426 u93 93),Z629,Z629⟩,⟨(R u65 Z1703 65),Z5854,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6996 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4777⟩,⟨⟨Z915,(R Z5524 u93 93),Z915,Z915⟩,⟨(R Z1920 u117 117),Z6200,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4881 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5218 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1221 84),Z5660,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6636,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3984,(R Z7753 u28 28),Z3984,Z3984⟩⟩,⟨⟨Z469,(R Z5359 u117 117),Z469,Z469⟩,⟨(R u84 Z1440 84),Z5771,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2556 u117 117),Z6836,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4506 u60 60)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5450 u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1755,(R (R Z5872 u60 60) u127 127),Z1755,Z1755⟩,⟨(R (R Z2873 u117 117) u127 127),Z7060,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4800⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5549 u60 60) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1957,Z6272,Z1957,Z1957⟩,⟨(R u126 Z3197 126),(R Z7438 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4935 u60 60)⟩⟩,⟨⟨⟨Z291,Z5253,Z291,Z291⟩,⟨(R u121 Z1277 121),Z5690,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6723,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z4080⟩,⟨⟨Z489,Z5391,Z489,Z489⟩,⟨(R Z1600 u93 93),(R (R Z5788 u60 60) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6862,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4634 u117 117)⟩,⟨⟨(R u8 Z778 8),Z5482,(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R u107 Z1805 107),Z5996,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2914,(R Z7134 u28 28),Z2914,Z2914⟩,Z4831⟩,⟨⟨Z1032,(R Z5578 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z6340 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3304 126),(R Z7469 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5029,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z5615 u60 60),Z1115,Z1115⟩,⟨Z2073,Z6460,Z2073,Z2073⟩,⟨Z3446,(R Z7651 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5296 u60 60),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1372,Z5712,Z1372,Z1372⟩,⟨Z2401,(R Z6769 u28 28),Z2401,Z2401⟩,Z4332⟩,⟨⟨Z575,(R Z5412 u117 117),Z575,Z575⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5841 u60 60),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6927,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4741⟩,⟨⟨Z897,(R (R Z5508 u60 60) u127 127),Z897,Z897⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6084,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2954 121),(R Z7250 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5054 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R Z5642 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z6548 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3668,(R Z7734 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z422 65),(R Z5332 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),(R Z5750 u60 60),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2486 108),(R Z6808 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R Z4468 u127 127)⟩,⟨⟨(R Z650 u93 93),(R (R Z5430 u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1723,(R (R Z5858 u60 60) u117 117),Z1723,Z1723⟩,⟨(R u126 Z2813 126),Z7011,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4782 u60 60)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5528 u93 93) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1924,Z6216,Z1924,Z1924⟩,⟨(R u57 Z3031 57),(R Z7302 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4886⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5223 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1235,Z5666,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6656,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z4010,Z7769,Z4010,Z4010⟩⟩,⟨⟨Z476,Z5366,Z476,Z476⟩,⟨Z1464,Z5776,Z1464,Z1464⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6842 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4524⟩,⟨⟨(R u71 Z742 71),Z5454,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,Z5962,Z1759,Z1759⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4811 u60 60)⟩,⟨⟨(R u84 Z1007 84),(R Z5561 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1966,(R Z6296 u80 80),Z1966,Z1966⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5257 u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5694 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),Z6735,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z4112⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5395 u60 60),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1604 u127 127),(R Z5822 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2644 116),Z6875,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4654⟩,⟨⟨(R u1 Z823 1),(R Z5487 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R u116 Z2921 116),Z7145,(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4836 u60 60)⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R Z6362 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7526 u28 28),Z3319,Z3319⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5033,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),(R Z5628 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u72 72),Z6484,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z5304,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1384,Z5725,Z1384,Z1384⟩,⟨(R u107 Z2432 107),(R Z6782 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z4364 u60 60)⟩,⟨⟨(R u108 Z587 108),(R Z5416 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1672 1),(R Z5845 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6937 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4746⟩,⟨⟨(R u84 Z903 84),(R Z5514 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,Z6136,Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z7257,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4865⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5201,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1198 8),(R (R Z5648 u60 60) u117 117),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6568 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3821,(R Z7741 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z431 65),Z5345,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1431 84),Z5763,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),(R Z6819 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4482⟩,⟨⟨Z654,Z5437,Z654,Z654⟩,⟨Z1739,(R (R Z5862 u60 60) u127 127),Z1739,Z1739⟩,⟨(R Z2821 u117 117),Z7048,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4791⟩,⟨⟨(R u84 Z952 84),(R Z5532 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,Z6240,Z1937,Z1937⟩,⟨(R u121 Z3059 121),Z7383,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4891⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5235,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5670 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2241 107),Z6688,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z4026,Z7777,Z4026,Z4026⟩⟩,⟨⟨Z481,Z5374,Z481,Z481⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5780,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2590 116),Z6848,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4548 u60 60)⟩,⟨⟨(R u71 Z749 71),(R Z5463 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,(R Z5972 u80 80),Z1764,Z1764⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7077 u80 80),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4816 u93 93)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5565 u93 93) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1973,(R Z6308 u80 80),Z1973,Z1973⟩,⟨Z3231,(R (R Z7452 u28 28) u80 80),Z3231,Z3231⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5270,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1322,(R Z5698 u117 117),Z1322,Z1322⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,(R Z4200 u93 93)⟩,⟨⟨Z525,(R Z5399 u117 117),Z525,Z525⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5826 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2649 116),Z6889,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4688 u60 60)⟩,⟨⟨(R u65 Z849 65),Z5496,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z6020,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4842⟩,⟨⟨Z1076,Z5588,Z1076,Z1076⟩,⟨Z2041,Z6384,Z2041,Z2041⟩,⟨Z3325,Z7538,Z3325,Z3325⟩,(R Z4989 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5010 u60 60),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5597 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u8 Z2050 8),Z6424,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z3424,Z7604,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z329 71),(R Z5276 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1339 u94 94),(R (R Z5703 u60 60) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6749 u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4248 u60 60)⟩,⟨⟨Z540,Z5405,Z540,Z540⟩,⟨Z1639,(R Z5832 u117 117),Z1639,Z1639⟩,⟨(R u116 Z2697 116),Z6901,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4722 u60 60)⟩,⟨⟨Z864,(R Z5501 u60 60),Z864,Z864⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6052,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2947 57),(R Z7194 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4847 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5039,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),Z5633,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6512,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3522,Z7697,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5309 u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5738,Z1391,Z1391⟩,⟨Z2454,(R Z6787 u80 80),Z2454,Z2454⟩,(R Z4396 u93 93)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5421 u93 93),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5851 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,(R Z6992 u28 28),Z2738,Z2738⟩,Z4769⟩,⟨⟨Z908,(R (R Z5519 u60 60) u93 93),Z908,Z908⟩,⟨Z1899,(R Z6176 u80 80),Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7275,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5207 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1213 84),Z5657,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2187 u110 110),Z6592,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3868,(R Z7748 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z456,Z5352,Z456,Z456⟩,⟨(R u84 Z1437 84),Z5768,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2542 121),Z6832,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4494⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5444,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1750,(R (R Z5869 u60 60) u117 117),Z1750,Z1750⟩,⟨Z2836,Z7057,Z2836,Z2836⟩,(R Z4797 u60 60)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5544 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1951,Z6260,Z1951,Z1951⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7435 u80 80),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R (R Z4899 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z5246 u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u121 Z1270 121),(R Z5686 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6716 u80 80),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z4056,Z7790,Z4056,Z4056⟩⟩,⟨⟨Z486,Z5379,Z486,Z486⟩,⟨Z1566,(R (R Z5785 u117 117) u127 127),Z1566,Z1566⟩,⟨Z2626,Z6856,Z2626,Z2626⟩,(R Z4582 u60 60)⟩,⟨⟨(R u8 Z775 8),(R Z5471 u60 60),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R u107 Z1793 107),Z5988,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2910 116),(R Z7128 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5575 u60 60) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2010 71),(R Z6324 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3301 126),(R Z7463 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5610,Z1108,Z1108⟩,⟨Z2067,Z6448,Z2067,Z2067⟩,⟨Z3430,(R Z7643 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z5289,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1367 u155 155),(R (R Z5707 u60 60) u127 127),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R Z2345 u110 110),Z6757,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z4316 u93 93)⟩,⟨⟨Z551,Z5409,Z551,Z551⟩,⟨(R Z1654 u94 94),(R (R Z5837 u60 60) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6923,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4737 u93 93)⟩,⟨⟨(R u84 Z892 84),(R (R Z5505 u117 117) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6068,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2951 121),(R Z7217 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4853⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5049 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),(R Z5639 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6536 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3649,Z7707,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z415 65),(R Z5323 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1422 84),(R Z5745 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6796 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z632,(R (R Z5427 u93 93) u117 117),Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z5855 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7000 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4778⟩,⟨⟨Z917,(R Z5525 u93 93),Z917,Z917⟩,⟨(R Z1921 u117 117),Z6202,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7298 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4882 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5220 u60 60),Z141,Z141⟩,⟨Z1223,(R Z5661 u60 60),Z1223,Z1223⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6642,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3992,(R Z7754 u28 28),Z3992,Z3992⟩⟩,⟨⟨Z470,Z5360,Z470,Z470⟩,⟨Z1443,(R Z5772 u60 60),Z1443,Z1443⟩,⟨Z2560,(R Z6839 u28 28),Z2560,Z2560⟩,(R Z4510 u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5451,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R Z2874 u117 117),Z7061,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4801⟩,⟨⟨(R u84 Z1004 84),(R (R Z5550 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1960,Z6276,Z1960,Z1960⟩,⟨(R u126 Z3200 126),(R Z7439 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4944⟩⟩,⟨⟨⟨Z292,(R Z5254 u117 117),Z292,Z292⟩,⟨(R Z1282 u93 93),(R Z5691 u60 60),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6724,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z4092⟩,⟨⟨Z490,Z5392,Z490,Z490⟩,⟨(R (R Z1601 u93 93) u127 127),Z5817,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2640 116),Z6864,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4636 u117 117)⟩,⟨⟨Z811,Z5483,Z811,Z811⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨(R u116 Z2916 116),(R Z7136 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4832⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5579 u60 60) u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u71 Z2018 71),(R Z6348 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3305 126),(R Z7471 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R Z4977 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R Z5616 u127 127),Z1121,Z1121⟩,⟨(R Z2078 u72 72),Z6468,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3449,Z7652,Z3449,Z3449⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z5300,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1373,(R Z5713 u117 117),Z1373,Z1373⟩,⟨Z2404,Z6774,Z2404,Z2404⟩,Z4340⟩,⟨⟨(R u108 Z576 108),(R (R Z5413 u60 60) u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1659,(R Z5842 u127 127),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6934 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4743⟩,⟨⟨Z899,(R Z5509 u93 93),Z899,Z899⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z7252 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5056 u60 60) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5644,Z1182,Z1182⟩,⟨Z2136,(R Z6550 u28 28),Z2136,Z2136⟩,⟨Z3670,(R Z7735 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5338 u60 60) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1426,(R Z5751 u127 127),Z1426,Z1426⟩,⟨(R u108 Z2497 108),Z6810,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z4470⟩,⟨⟨(R Z651 u93 93),Z5431,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,(R (R Z5859 u117 117) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z7022,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z5529 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,Z6224,Z1925,Z1925⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7354 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4887 u60 60)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5231 u93 93) u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u57 Z1239 57),Z5667,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6664,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z4020,Z7770,Z4020,Z4020⟩⟩,⟨⟨Z478,(R Z5369 u117 117),Z478,Z478⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5777 u60 60),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6843 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4528⟩,⟨⟨(R u71 Z745 71),Z5459,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,Z5964,Z1760,Z1760⟩,⟨Z2878,(R Z7073 u80 80),Z2878,Z2878⟩,(R Z4812 u127 127)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1969,(R Z6300 u80 80),Z1969,Z1969⟩,⟨Z3228,(R (R Z7447 u28 28) u80 80),Z3228,Z3228⟩,Z4949⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5258,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5695,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2281 108),Z6737,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z4114 u60 60)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5396 u127 127),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5823,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2645 116),Z6877,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4666 u60 60)⟩,⟨⟨(R u65 Z843 65),Z5488,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨(R u116 Z2923 116),Z7147,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4837 u127 127)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z6364 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,(R Z7530 u28 28),Z3320,Z3320⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5034 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),Z5629,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2082 u72 72),Z6492,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z3503,(R Z7688 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5305 u60 60),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1386,Z5726,Z1386,Z1386⟩,⟨(R u107 Z2434 107),(R (R Z6783 u28 28) u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u108 Z588 108),(R (R Z5417 u60 60) u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1689 65),(R Z5846 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6938 u80 80),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R Z4747 u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z5515 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6138,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2959 121),Z7265,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4866 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1202 8),(R (R Z5649 u117 117) u127 127),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6572,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3823,(R Z7742 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z440,Z5347,Z440,Z440⟩,⟨Z1432,(R Z5764 u117 117),Z1432,Z1432⟩,⟨(R u57 Z2512 57),Z6821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4484⟩,⟨⟨Z657,Z5438,Z657,Z657⟩,⟨Z1740,(R Z5863 u117 117),Z1740,Z1740⟩,⟨Z2825,(R Z7053 u80 80),Z2825,Z2825⟩,Z4793⟩,⟨⟨Z969,(R Z5537 u93 93),Z969,Z969⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6244,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7401 u28 28) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4892 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5239,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5671 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6708,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z4038,Z7779,Z4038,Z4038⟩⟩,⟨⟨Z482,Z5375,Z482,Z482⟩,⟨Z1553,(R Z5781 u60 60),Z1553,Z1553⟩,⟨(R u116 Z2598 116),Z6849,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4562⟩,⟨⟨(R u71 Z751 71),Z5465,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7118 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4818 u93 93)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5566 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1974 u110 110),(R (R Z6310 u28 28) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7453 u80 80),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,Z4953⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5271,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1328,Z5699,Z1328,Z1328⟩,⟨Z2310,Z6741,Z2310,Z2310⟩,Z4224⟩,⟨⟨(R u107 Z526 107),Z5400,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5827 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z6890,Z2665,Z2665⟩,Z4698⟩,⟨⟨(R u65 Z851 65),(R Z5497 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z6028,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R u57 Z2940 57),Z7164,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4843⟩,⟨⟨Z1077,Z5592,Z1077,Z1077⟩,⟨Z2042,Z6404,Z2042,Z2042⟩,⟨Z3326,Z7541,Z3326,Z3326⟩,(R Z4990 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5013,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5598,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2057,Z6428,Z2057,Z2057⟩,⟨Z3425,Z7605,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z330 71),Z5285,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1340 u94 94),(R (R Z5704 u117 117) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2336,Z6753,Z2336,Z2336⟩,Z4304⟩,⟨⟨Z546,(R Z5406 u60 60),Z546,Z546⟩,⟨Z1641,(R (R Z5833 u60 60) u117 117),Z1641,Z1641⟩,⟨(R u116 Z2698 116),Z6919,(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4724 u60 60)⟩,⟨⟨Z882,(R Z5502 u127 127),Z882,Z882⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7197 u80 80),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4848 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5040 u60 60),Z35,Z35⟩,⟨(R u71 Z1165 71),Z5635,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z6516,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3524,Z7700,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z398 1),(R Z5310 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5741 u60 60),Z1392,Z1392⟩,⟨Z2463,(R Z6788 u80 80),Z2463,Z2463⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5423 u93 93),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z5852 u60 60) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6993 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4770 u93 93)⟩,⟨⟨Z909,(R (R Z5520 u93 93) u127 127),Z909,Z909⟩,⟨Z1902,Z6188,Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z7294 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,Z5658,Z1217,Z1217⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6608,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3976,(R Z7749 u28 28),Z3976,Z3976⟩⟩,⟨⟨Z459,Z5357,Z459,Z459⟩,⟨(R u84 Z1438 84),Z5769,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2547 121),Z6833,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4498 u117 117)⟩,⟨⟨Z683,Z5448,Z683,Z683⟩,⟨Z1752,(R (R Z5870 u117 117) u127 127),Z1752,Z1752⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z7058 u28 28),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4798 u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z5545 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1953,Z6264,Z1953,Z1953⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7436 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4901 u60 60)⟩⟩,⟨⟨⟨Z267,Z5247,Z267,Z267⟩,⟨(R u121 Z1271 121),Z5687,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6720,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z4064,Z7811,Z4064,Z4064⟩⟩,⟨⟨Z487,(R Z5380 u60 60),Z487,Z487⟩,⟨Z1584,(R Z5786 u60 60),Z1584,Z1584⟩,⟨Z2631,Z6857,Z2631,Z2631⟩,(R Z4584 u60 60)⟩,⟨⟨(R u8 Z776 8),(R Z5472 u127 127),(R u8 Z776 8),(R u8 Z776 8)⟩,⟨(R u107 Z1802 107),(R Z5990 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2911 116),(R Z7130 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4826⟩,⟨⟨(R u84 Z1017 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2012 71),(R Z6328 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3302 126),(R Z7465 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5019 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,Z5612,Z1112,Z1112⟩,⟨Z2068,Z6452,Z2068,Z2068⟩,⟨Z3443,(R Z7644 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5290 u60 60),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1368,Z5709,Z1368,Z1368⟩,⟨(R Z2346 u110 110),Z6759,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4320⟩,⟨⟨Z557,(R Z5410 u60 60),Z557,Z557⟩,⟨(R (R Z1655 u80 80) u94 94),Z5838,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2703 116),Z6924,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4738⟩,⟨⟨(R u84 Z894 84),(R Z5506 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 Z1862 108),Z6076,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2952 121),(R Z7248 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4856⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5050 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),Z5640,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6538 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3651,Z7713,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z418 65),(R Z5325 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1423,(R Z5746 u127 127),Z1423,Z1423⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6798,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z4422⟩,⟨⟨(R Z646 u93 93),(R Z5428 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1706,(R Z5856 u127 127),Z1706,Z1706⟩,⟨(R u126 Z2809 126),Z7001,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4779⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5526 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1922 u117 117),Z6208,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7299 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4883⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5221 u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1226 84),(R Z5662 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6644,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3996 u93 93),(R Z7760 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z472,(R Z5361 u60 60),Z472,Z472⟩,⟨Z1459,(R Z5773 u127 127),Z1459,Z1459⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6840 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4514⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5452 u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R (R Z2875 u117 117) u127 127),Z7063,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4803⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5559 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1962,Z6284,Z1962,Z1962⟩,⟨(R u126 Z3201 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4946⟩⟩,⟨⟨⟨Z293,Z5255,Z293,Z293⟩,⟨Z1288,(R Z5692 u127 127),Z1288,Z1288⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6732,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z4096⟩,⟨⟨Z492,(R Z5393 u117 117),Z492,Z492⟩,⟨(R (R Z1602 u93 93) u127 127),Z5820,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2642 116),Z6866,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4644 u60 60)⟩,⟨⟨(R u1 Z814 1),Z5485,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨(R u116 Z2917 116),Z7137,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4833⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5580 u93 93) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),(R Z7474 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4978 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5031,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u94 94),Z5625,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u72 72),Z6472,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z3489,Z7655,Z3489,Z3489⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5301 u60 60),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1379,Z5714,Z1379,Z1379⟩,⟨(R u107 Z2428 107),(R Z6779 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4344⟩,⟨⟨Z580,(R (R Z5414 u117 117) u127 127),Z580,Z580⟩,⟨(R u1 Z1663 1),(R Z5843 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2709 116),(R Z6935 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z4744⟩,⟨⟨(R u84 Z901 84),(R Z5511 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z6100,Z1876,Z1876⟩,⟨(R u121 Z2956 121),(R Z7254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5196,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1196 8),(R Z5645 u60 60),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6552 u28 28),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3756,(R Z7736 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z427 65),Z5340,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5752 u60 60) u127 127),Z1427,Z1427⟩,⟨(R (R Z2504 u80 80) u110 110),Z6811,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z4472⟩,⟨⟨Z652,Z5433,Z652,Z652⟩,⟨Z1726,(R Z5860 u60 60),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z7037,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4787⟩,⟨⟨(R u84 Z948 84),(R (R Z5530 u60 60) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,Z6232,Z1928,Z1928⟩,⟨(R u121 Z3048 121),(R Z7355 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4889⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5233 u60 60) u93 93),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 Z1242 57),(R Z5668 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6672,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z4022,Z7771,Z4022,Z4022⟩⟩,⟨⟨Z479,Z5370,Z479,Z479⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5778 u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2587 116),(R Z6845 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z4530⟩,⟨⟨(R u71 Z746 71),(R Z5460 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨Z2888,(R Z7074 u80 80),Z2888,Z2888⟩,(R Z4813 u93 93)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5563 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1971 u110 110),(R Z6304 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3229,(R (R Z7448 u28 28) u80 80),Z3229,Z3229⟩,(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5266 u60 60),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5696 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2286 108),(R Z6738 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R Z4116 u60 60)⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z5397,(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1606,(R Z5824 u117 117),Z1606,Z1606⟩,⟨(R u116 Z2646 116),Z6885,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4682⟩,⟨⟨(R u65 Z845 65),(R Z5492 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6010,Z1831,Z1831⟩,⟨Z2924,Z7149,Z2924,Z2924⟩,Z4838⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5584 u60 60) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2024,Z6368,Z2024,Z2024⟩,⟨Z3322,Z7531,Z3322,Z3322⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5035 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),(R Z5630 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6494 u28 28),Z2083,Z2083⟩,⟨Z3505,(R Z7689 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5306 u127 127),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1388,(R Z5730 u60 60),Z1388,Z1388⟩,⟨(R u107 Z2438 107),(R Z6784 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4376 u93 93)⟩,⟨⟨(R Z593 u80 80),(R Z5418 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5847 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2713 116),(R Z6939 u80 80),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4748⟩,⟨⟨(R u84 Z905 84),(R Z5516 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6148,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2960 121),Z7267,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5204 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1209 84),(R Z5650 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2164 108),Z6576,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3825,(R Z7743 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z446,(R Z5348 u117 117),Z446,Z446⟩,⟨Z1433,Z5765,Z1433,Z1433⟩,⟨(R u57 Z2518 57),Z6824,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4486⟩,⟨⟨Z663,(R Z5439 u117 117),Z663,Z663⟩,⟨Z1743,(R (R Z5864 u60 60) u117 117),Z1743,Z1743⟩,⟨Z2826,Z7054,Z2826,Z2826⟩,Z4794⟩,⟨⟨(R u84 Z997 84),(R (R Z5538 u93 93) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6248,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7406 u80 80),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1253 57),Z5681,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6713,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z4042 u60 60),Z7781,(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩,⟨⟨Z483,Z5376,Z483,Z483⟩,⟨Z1554,(R Z5782 u127 127),Z1554,Z1554⟩,⟨(R u116 Z2602 116),Z6851,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4564⟩,⟨⟨Z770,Z5466,Z770,Z770⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5980,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7120,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4820 u93 93)⟩,⟨⟨(R u84 Z1013 84),(R Z5567 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1975 u110 110),(R (R Z6312 u28 28) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7456 u80 80),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,Z4959⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5272,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1336 u94 94),(R Z5700 u60 60),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2313,Z6743,Z2313,Z2313⟩,Z4228⟩,⟨⟨(R u107 Z529 107),(R Z5401 u60 60),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5828 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2693 116),(R Z6891 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4702 u60 60)⟩,⟨⟨(R u65 Z853 65),(R Z5498 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),Z6036,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2941 57),(R Z7173 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4844⟩,⟨⟨Z1079,(R Z5594 u117 117),Z1079,Z1079⟩,⟨Z2044,Z6408,Z2044,Z2044⟩,⟨Z3352,(R Z7578 u28 28),Z3352,Z3352⟩,Z4995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5015,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5605,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2058,Z6432,Z2058,Z2058⟩,⟨Z3427,Z7607,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z331 71),Z5287,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5705 u60 60),Z1341,Z1341⟩,⟨(R Z2342 u110 110),(R Z6754 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z4306 u60 60)⟩,⟨⟨Z547,(R Z5407 u127 127),Z547,Z547⟩,⟨Z1650,(R (R Z5834 u117 117) u127 127),Z1650,Z1650⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6920,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R (R Z4732 u60 60) u127 127)⟩,⟨⟨(R Z885 u20 20),(R Z5503 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6060,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2949 121),(R Z7205 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4849⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5045 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R Z5636 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6524,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3613,Z7704,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5312 u60 60) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1393,(R Z5742 u127 127),Z1393,Z1393⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z6790 u80 80),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4412 u93 93)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5425 u93 93),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u65 Z1701 65),(R Z5853 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6995 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4776⟩,⟨⟨Z910,(R Z5521 u93 93),Z910,Z910⟩,⟨Z1908,Z6192,Z1908,Z1908⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7295 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5209,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5659 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6632,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3982,(R Z7751 u28 28),Z3982,Z3982⟩⟩,⟨⟨Z461,Z5358,Z461,Z461⟩,⟨Z1439,(R Z5770 u117 117),Z1439,Z1439⟩,⟨(R u121 Z2548 121),Z6834,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4502⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5449,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1753,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1753,Z1753⟩,⟨(R (R Z2872 u117 117) u127 127),Z7059,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4799 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R Z5548 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,Z6268,Z1954,Z1954⟩,⟨(R u126 Z3195 126),(R Z7437 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4903 u60 60) u127 127)⟩⟩,⟨⟨⟨Z290,Z5252,Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z5689 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6721 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z4076,Z7816,Z4076,Z4076⟩⟩,⟨⟨Z488,(R Z5381 u127 127),Z488,Z488⟩,⟨Z1585,(R Z5787 u127 127),Z1585,Z1585⟩,⟨Z2632,Z6858,Z2632,Z2632⟩,Z4624⟩,⟨⟨Z777,Z5481,Z777,Z777⟩,⟨Z1803,(R Z5992 u28 28),Z1803,Z1803⟩,⟨Z2912,(R Z7132 u28 28),Z2912,Z2912⟩,Z4828⟩,⟨⟨Z1023,(R (R Z5577 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z6332 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3303 126),(R Z7467 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5020 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5614,Z1114,Z1114⟩,⟨Z2070,(R Z6456 u28 28),Z2070,Z2070⟩,⟨Z3445,(R Z7647 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z5292,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1370,Z5710,Z1370,Z1370⟩,⟨Z2347,(R Z6764 u80 80),Z2347,Z2347⟩,Z4322⟩,⟨⟨Z574,(R Z5411 u127 127),Z574,Z574⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5839 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6925,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4739⟩,⟨⟨Z895,(R Z5507 u127 127),Z895,Z895⟩,⟨(R u116 Z1863 116),Z6080,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2953 121),(R Z7249 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4857 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5052 u60 60) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R Z5641 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z6542 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3663,(R Z7733 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z421 65),(R Z5328 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1424,(R (R Z5748 u60 60) u117 117),Z1424,Z1424⟩,⟨(R u108 Z2485 108),Z6801,(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z4462 u60 60)⟩,⟨⟨(R Z649 u93 93),(R (R Z5429 u60 60) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R Z5857 u117 117),Z1712,Z1712⟩,⟨(R u126 Z2812 126),Z7004,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4781⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5527 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1923 u117 117),Z6212,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3029 57),(R Z7300 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4884⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z5222 u93 93),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R Z1232 u72 72),Z5664,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6652,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z4006,(R Z7762 u28 28),Z4006,Z4006⟩⟩,⟨⟨Z473,(R Z5362 u127 127),Z473,Z473⟩,⟨Z1461,Z5774,Z1461,Z1461⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6841 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4516⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5453 u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1758,Z5960,Z1758,Z1758⟩,⟨(R Z2876 u127 127),(R Z7070 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4807⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5560 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1963,Z6292,Z1963,Z1963⟩,⟨(R u126 Z3204 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4947⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5256 u60 60),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5693,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2279 108),(R Z6733 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z4108 u117 117)⟩,⟨⟨Z493,Z5394,Z493,Z493⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5821 u60 60),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2643 116),Z6869,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4650⟩,⟨⟨(R u1 Z817 1),(R Z5486 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨Z2920,Z7140,Z2920,Z2920⟩,Z4835⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5581 u93 93) u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2021 71),Z6360,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3315 u127 127),(R Z7480 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5032 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u94 94),Z5627,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2080 u72 72),Z6476,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z3500,Z7659,Z3500,Z3500⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5303 u117 117),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1381,(R Z5715 u60 60),Z1381,Z1381⟩,⟨Z2429,(R Z6780 u80 80),Z2429,Z2429⟩,(R Z4362 u60 60)⟩,⟨⟨(R u108 Z581 108),(R Z5415 u60 60),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1666 1),Z5844,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6936 u28 28) u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4745⟩,⟨⟨(R u84 Z902 84),(R Z5513 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,(R Z6112 u80 80),Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z7256 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,(R Z5646 u127 127),Z1197,Z1197⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z6560 u28 28),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3820,(R Z7740 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u65 Z430 65),Z5344,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1428 84),Z5762,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,Z6813,Z2507,Z2507⟩,Z4476⟩,⟨⟨Z653,Z5435,Z653,Z653⟩,⟨Z1729,(R Z5861 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R Z7043 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4789⟩,⟨⟨(R u84 Z950 84),(R (R Z5531 u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z6236 u80 80),Z1931,Z1931⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7357 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5234 u93 93) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),Z5669,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2233 107),Z6680,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z4024,Z7775,Z4024,Z4024⟩⟩,⟨⟨Z480,(R Z5371 u60 60),Z480,Z480⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5779 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2589 116),(R Z6847 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4546 u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z5462 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z5970 u80 80),Z1762,Z1762⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7075 u80 80),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4814 u93 93)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5564 u60 60) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1972 u110 110),(R Z6306 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3230,(R (R Z7450 u28 28) u80 80),Z3230,Z3230⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z298,Z5269,Z298,Z298⟩,⟨Z1317,(R Z5697 u127 127),Z1317,Z1317⟩,⟨(R u108 Z2294 108),Z6739,(R u108 Z2294 108),(R u108 Z2294 108)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u107 Z523 107),Z5398,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1614,Z5825,Z1614,Z1614⟩,⟨(R u116 Z2647 116),(R Z6886 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4686 u60 60)⟩,⟨⟨(R u65 Z847 65),(R Z5495 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6012,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨Z2928,Z7153,Z2928,Z2928⟩,Z4839⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5586 u60 60) u93 93) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨Z3323,Z7534,Z3323,Z3323⟩,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R Z5631 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z6496 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3506,(R Z7691 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5307 u117 117),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨(R u107 Z2440 107),(R Z6785 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z4390 u93 93)⟩,⟨⟨Z599,(R Z5419 u93 93),Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z5848 u60 60) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R Z6941 u80 80),Z2731,Z2731⟩,(R Z4749 u60 60)⟩,⟨⟨(R u84 Z906 84),(R (R Z5517 u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6168,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2961 121),Z7271,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5205,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,(R (R Z5652 u60 60) u127 127),Z1210,Z1210⟩,⟨(R u108 Z2166 108),Z6580,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3854,(R Z7745 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z452,Z5349,Z452,Z452⟩,⟨(R u84 Z1434 84),(R Z5766 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2535 121),(R Z6829 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4488⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5441 u60 60),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1744,(R Z5866 u60 60),Z1744,Z1744⟩,⟨Z2827,Z7055,Z2827,Z2827⟩,(R Z4795 u117 117)⟩,⟨⟨(R u84 Z998 84),(R (R Z5540 u60 60) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6252,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z7413 u28 28) u80 80),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R Z4896 u60 60)⟩⟩,⟨⟨⟨Z247,Z5244,Z247,Z247⟩,⟨(R u57 Z1254 57),Z5684,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6714,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z4044 u60 60),Z7786,(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩,⟨⟨Z484,Z5377,Z484,Z484⟩,⟨Z1557,(R Z5783 u117 117),Z1557,Z1557⟩,⟨Z2611,Z6853,Z2611,Z2611⟩,Z4566⟩,⟨⟨Z771,Z5468,Z771,Z771⟩,⟨(R (R Z1788 u3 3) u39 39),Z5984,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2905 116),Z7121,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5570 u60 60) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1976 u110 110),(R Z6316 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7460 u80 80),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,Z4961⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5274,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1337 u94 94),(R Z5701 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6745,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u107 Z535 107),(R Z5402 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5830 u60 60),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2695 116),Z6892,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4706 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5499 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1850 116),Z6040,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2945 57),Z7176,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4845 u117 117)⟩,⟨⟨Z1082,Z5595,Z1082,Z1082⟩,⟨Z2047,(R Z6412 u28 28),Z2047,Z2047⟩,⟨Z3412,(R Z7592 u28 28),Z3412,Z3412⟩,(R Z5000 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27658 ok27658)
