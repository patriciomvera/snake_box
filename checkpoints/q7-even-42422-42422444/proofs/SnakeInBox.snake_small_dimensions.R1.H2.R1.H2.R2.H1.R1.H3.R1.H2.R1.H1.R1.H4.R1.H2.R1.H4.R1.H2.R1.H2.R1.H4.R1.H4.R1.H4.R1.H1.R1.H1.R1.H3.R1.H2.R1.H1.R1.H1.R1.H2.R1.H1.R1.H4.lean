import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31385 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 1008911880453030032) (lf 1116998268757737500) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11880144581317376901187) (lf 126458467762266) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1153045214430625952) (lf 909815091565248544) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1663115) (lf 100059182235659) (lf 1663115) (lf 1663115)) (node (lf 15637815433) (lf 9150404814656219037748) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 1103509463866605616) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040878283) (lf 13154058308) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 900819989488533558) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 96766418878476) (lf 123709085573321) (lf 123709085573321)) (lf 140754200461544)) (node (node (lf 837756402512576650) (lf 9150503878454858579992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414164371814629418) (lf 123158187999296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 7453232285785140805654) (lf 52232909905947) (lf 52232909905947)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1117012562409111580) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 1117019159881777254) (lf 6778626117) (lf 6778626117)) (node (lf 6778806341) (lf 909817290588504100) (lf 6778806341) (lf 6778806341))) (node (node (lf 253969) (lf 981883684142137396) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 9150449850652492824628) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1103512764549021776) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 127558247841886) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 1008889885857382424) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864788446912544912) (lf 1035927978309894198) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151171) (lf 720658405899026452) (lf 5839151171) (lf 5839151171)) (lf 141303889002688)) (node (node (lf 4228128799) (lf 9150620972045170425880) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 123158724870216) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 8781559988681230073878) (lf 14832853197) (lf 14832853197)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 98967589650476) (lf 11611185285) (lf 11611185285)) (node (lf 14430052547) (lf 134699570364428) (lf 14430052547) (lf 14430052547)) (node (lf 61029942616163) (lf 7674755353052736733222) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1433759) (lf 963872580610506763) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 8486484157588052852788) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 87970057289736) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 1071967769371279434) (lf 1859763) (lf 1859763))) (node (node (lf 963870386419859607) (lf 8043591147639215128600) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1482805) (lf 9150503897146556252218) (lf 1482805) (lf 1482805)) (node (lf 52232775721043) (lf 11408850964) (lf 52232775721043) (lf 52232775721043)) (lf 3211529)) (node (node (lf 14966579351) (lf 918833285130780700) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405487) (lf 8412724216084984234060) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424664121374) (lf 111061009776666) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522869))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (node (lf 15503515811) (lf 8265105209906579554348) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874309) (lf 1103489671851704356) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 11811881008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 1008916274136809479) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 7084387493895012302902) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 7453340364479616499720) (lf 1695947) (lf 1695947)) (lf 7986667575)) (node (node (lf 10738671766) (lf 9150422813661565763608) (lf 10738671766) (lf 10738671766)) (node (lf 11437512780695877238806) (lf 1116994970625966138) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 111056580591636) (lf 53332287348761) (lf 53332287348761)) (lf 3326223)) (node (node (lf 87046200935750735069642768) (lf 100064014286876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 123159664394326) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018337) (lf 747685504979615776) (lf 53332690018337) (lf 53332690018337)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 6644080675) (lf 13422362652) (lf 6644080675) (lf 6644080675)) (node (lf 15235326147) (lf 125359358771296) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 8560289137286418513952) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127554490237064) (lf 8043618184630142189620) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044949476249731208) (lf 16443375696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15973761194) (lf 114362765934666) (lf 15973761194) (lf 15973761194))) (node (node (lf 945853788618670227) (lf 15435874311) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11215908654132681342992) (lf 117659958689846) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 111060070252556) (lf 123709085524113) (lf 123709085524113)) (lf 2007261)) (node (node (lf 8043618172539877081226) (lf 9150548914451132366872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1026926276613275712) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 792716003695263766) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321))) (node (node (node (lf 873787397950750852) (lf 3342687) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 55528894275619) (lf 15033171996) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1103473177297993736) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 96768163708966) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647179) (lf 12080021515) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 8412616116499787612212) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996997) (lf 1103509466953613406) (lf 5167996997) (lf 5167996997)) (node (lf 974899) (lf 882809986475393086) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 1116976278524887064) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 7379562422871689527354) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 10334978068) (lf 14430134419) (lf 14430134419)) (lf 3219847)) (node (node (lf 6375596059) (lf 810742494416699420) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 7010483408616565243930) (lf 53332690034767) (lf 53332690034767)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 8264961094718503436332) (lf 15369281669) (lf 15369281669)) (node (lf 15503909065) (lf 134701985955860) (lf 15503909065) (lf 15503909065)) (node (lf 15638257891) (lf 111062083518506) (lf 15638257891) (lf 15638257891))) (node (node (lf 1187857) (lf 12483387450) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 8412724202890844700724) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 91268592222216) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007269)) (node (node (lf 13745439023113) (lf 9150395792063801491480) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 9150566947541339553850) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038163) (lf 96762929217556) (lf 14967038163) (lf 14967038163)) (lf 3326217)) (node (node (lf 35736342749213) (lf 1035926877187244060) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911309487) (lf 125358016593996) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 7231979445490303877146) (lf 123710025162959) (lf 123710025162959)) (lf 3522871))) (node (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 127005875298467) (lf 123156845821996) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 16443031590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 909823887658270768) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11879456905) (lf 981896874993221643) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 8781559980984648679432) (lf 1958095) (lf 1958095)) (lf 16577781975)) (node (node (lf 1269787) (lf 8043645190834743672856) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 130849266401300) (lf 6510288969) (lf 6510288969)) (lf 3227927)) (node (node (lf 106113677910169) (lf 1026922976333217820) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 9150611998930776129622) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315872) (lf 104464342564896) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1008918473160097820) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 136354475212896) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 111061680865316) (lf 1892579) (lf 1892579))) (node (node (lf 112711552868493) (lf 9329164316) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 9150422829054728552500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 16443621486) (lf 120410416455883) (lf 120410416455883)) (node (lf 827469) (lf 130855440597066) (lf 827469) (lf 827469))) (node (node (lf 1946361877) (lf 16644137080) (lf 1946361877) (lf 1946361877)) (node (lf 1369129474381430800) (lf 8412724203990356328502) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1008921229322190992) (lf 127552744914956) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 69826438225983)) (node (node (lf 18143888187405) (lf 981868290106933272) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 1116998269160849472) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 114359276273686) (lf 122610245066907) (lf 122610245066907)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 1117018059967332380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 1103492968507588616) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 111061815083046) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 98964502642695) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 112162266251316) (lf 3020251173) (lf 3020251173)) (node (lf 5436448781) (lf 9126969352) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 936853182003937342) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 7895981166252251250712) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 8412580091001303466042) (lf 12148170915) (lf 12148170915)) (node (lf 5570600981) (lf 10737680404) (lf 5570600981) (lf 5570600981)) (lf 3293443)) (node (node (lf 10805829787) (lf 1026915279751708700) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 136352864600136) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701911) (lf 91269800181786) (lf 69825498701911) (lf 69825498701911)) (lf 3244337))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 102266124582956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909071) (lf 16442900502) (lf 15503909071) (lf 15503909071)) (node (lf 15638257831) (lf 7453340383171314171946) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957261) (lf 963875879145439243) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 8486529193584326639668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 7453277314084833198088) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 48929945346057) (lf 8264961083723387158552) (lf 48929945346057) (lf 48929945346057)) (node (lf 134153036538034) (lf 9150593969139103825978) (lf 134153036538034) (lf 134153036538034)) (node (lf 16577650839) (lf 13959299092) (lf 16577650839) (lf 16577650839)) (lf 3260685)) (node (node (lf 35736342732825) (lf 837769590141796380) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144299327646) (lf 1035940072937799756) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708973774) (lf 999883785980543002) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3506491))) (node (node (node (lf 900803498022609028) (lf 3506559) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11208532105) (lf 136350985551916) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 1103509463195516966) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257893) (lf 107764890763326) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027202705) (lf 14630469643) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 8265006136212335362102) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 84671790792716) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988264484952)) (node (node (lf 50031738724379) (lf 864774699795087384) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161190) (lf 112163071557696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 693636811892932630) (lf 5973286937) (lf 5973286937)) (lf 3162395)) (node (node (lf 123705863905425) (lf 900825483422728220) (lf 123705863905425) (lf 123705863905425)) (node (lf 1153027620231151792) (lf 136353804124246) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490593) (lf 122056528871456) (lf 141302345490593) (lf 141302345490593)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 14362001436) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 136354743648356) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859747) (lf 127554355527716) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 8043645206227906461748) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1103509465208782916) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291535) (lf 130855843250256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3556941829) (lf 837753097467166744) (lf 3556941829) (lf 3556941829)) (node (lf 12953460909) (lf 8486529194683838267446) (lf 12953460909) (lf 12953460909)) (node (lf 712787) (lf 7453367388276404027404) (lf 712787) (lf 712787)) (lf 1720444884026638398)) (node (node (lf 1279039888305586188) (lf 125354526933016) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 8265105225299742343240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 855766398478565398) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 16643981340) (lf 12148056227) (lf 12148056227)) (node (lf 1026930679425286276) (lf 1103512759717183496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 127554489745446) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695889) (lf 864791188308672523) (lf 1695889) (lf 1695889)) (node (lf 3288702989) (lf 117659824472116) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 82472499068936) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1044942872669519940) (lf 2023651) (lf 2023651))) (node (node (lf 118209782210711) (lf 6862999526919656341528) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8265042167208377647162) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257321074708) (lf 90165859352596) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3514795)) (node (node (lf 10671579287) (lf 819754091852234780) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705583) (lf 117661435084876) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 7453250302382673575962) (lf 69825364451407) (lf 69825364451407)) (lf 3375413))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 864785694911365164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200178888) (lf 1103503965234642976) (lf 126458200178888) (lf 126458200178888)) (node (lf 16040911015) (lf 1044928579018358826) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1035926878798266420) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 114358336749576) (lf 14027448523) (lf 14027448523)) (lf 8523800663)) (node (node (lf 48930482233353) (lf 7896044216647034552344) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 1026922978078392378) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 15972810772) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 53330676293661) (lf 1008906378532012060) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 8412697199984778100822) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 738678305724858400) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277119))) (node (node (node (lf 614411) (lf 837753102903230488) (lf 614411) (lf 614411)) (node (lf 15637733513) (lf 8043600170231632674868) (lf 15637733513) (lf 15637733513)) (node (lf 13490495625) (lf 16443113520) (lf 13490495625) (lf 13490495625)) (node (lf 16712016101) (lf 122058542137406) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 864791192469504054) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 7453205258689818394636) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1153058410315284712)) (node (node (lf 85232590957989897410068490) (lf 9150485864056349065240) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 8412697187890150195264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 720658409657204758) (lf 66526963769369) (lf 66526963769369)) (lf 3293467)) (node (node (lf 1008894837821472912) (lf 1008911876090232860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027620096835744) (lf 123159932829786) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1013431976714698912) (lf 7674701306558673305632) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 105561572507676) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 136354072559706) (lf 1614019) (lf 1614019)) (node (lf 1859683) (lf 8191264183819008819232) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 105557411463179) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 819754096684089396) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455598217) (lf 16443228222) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040681643) (lf 122058944790596) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 7453277316283856453644) (lf 123709085556937) (lf 123709085556937)) (lf 2105589)) (node (node (lf 981871590588432522) (lf 8265105198911463276568) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629402) (lf 9150593972437638709312) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 7453250300183650320406) (lf 52232909840411) (lf 52232909840411)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 119855223881756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 16644030584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806309) (lf 999889283538681892) (lf 6778806309) (lf 6778806309))) (node (node (lf 385041) (lf 1008905281906409524) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 864790092957876276) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 134705073340504) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 130856782774366) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84023517438318590189256710) (lf 1026904284635299864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 10066509844) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 9150593976835685220424) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1044917583902081046) (lf 15101305037) (lf 15101305037)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 810742499382820908) (lf 15369347237) (lf 15369347237)) (node (lf 15503794371) (lf 1103509461450686476) (lf 15503794371) (lf 15503794371)) (node (lf 61029942616103) (lf 909818390100131878) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 981886979388424203) (lf 1695903) (lf 1695903)) (node (lf 103915460059301) (lf 119858847760436) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 7453205256490795139080) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1044949469739286608) (lf 1728691) (lf 1728691))) (node (node (lf 963870386419851410) (lf 8264952076524132401176) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 29140480991253) (lf 918836587021303866) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 909820588183601172) (lf 52232775720983) (lf 52232775720983)) (lf 3227913)) (node (node (lf 14966841503) (lf 981883680853491740) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405471) (lf 123158993305676) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195735) (lf 114359544709146) (lf 123710025195735) (lf 123710025195735)) (lf 3359031))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (node (lf 12282355879) (lf 117659287601196) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1103496268921569316) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 122057602613296) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 13422362631) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7527109351664846848054) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 855758701897170952) (lf 14966972619) (lf 14966972619)) (lf 16712130791)) (node (node (lf 10268885128) (lf 837753102030815256) (lf 10268885128) (lf 10268885128)) (node (lf 11437512784544503480342) (lf 7896107289032050409536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 114355115524116) (lf 66526426882121) (lf 66526426882121)) (lf 3195157)) (node (node (lf 87046201075363972919820304) (lf 864793387331960860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 9150593984532266614870) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 93469226123296) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)))) (node (node (node (node (lf 286731) (lf 3539285) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1117002666804314140) (lf 2886000675) (lf 2886000675)) (node (lf 1663171) (lf 9150612004428334268512) (lf 1663171) (lf 1663171)) (node (lf 1876195) (lf 91270471270436) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 229387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127555161342088) (lf 8264979113515059462196) (lf 127555161342088) (lf 127555161342088)) (node (lf 1663051) (lf 2007128) (lf 1663051) (lf 1663051)) (node (lf 15973564586) (lf 13556711498) (lf 15973564586) (lf 15973564586))) (node (node (lf 29139004465171) (lf 15435874315) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369129474381430828) (lf 119858981978166) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008921229322191048) (lf 114358605185036) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007229)) (node (node (lf 18143888236565) (lf 963853891597418520) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 126456722931776) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 104463671476246) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 123153758814236) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 1103478674856214536) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 7453277330577507614758) (lf 6778560549) (lf 6778560549))) (node (node (lf 385055) (lf 12080734260) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 109963242962996) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1103512766159634536) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 909831584239665214) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 83571339657240) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 7527136375461634375738) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 855768595756695572) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 4228112407) (lf 819749693805658140) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 9150611991234194735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7453205266386399789082) (lf 69825498701915) (lf 69825498701915)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430101699) (lf 2007060) (lf 14430101699) (lf 14430101699)) (node (lf 16040927463) (lf 11409227818) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140957193) (lf 102263037575175) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 123157382692916) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 7453232278088559411208) (lf 1695823) (lf 1695823)) (lf 2007221)) (node (node (lf 48929945346069) (lf 810731504266543128) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347742228) (lf 981886981804605498) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134423) (lf 12751192084) (lf 14430134423) (lf 14430134423)) (lf 3178765)) (node (node (lf 53328528793629) (lf 12080021532) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911309471) (lf 9150611993433217990732) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162911) (lf 7453340374375221149722) (lf 123710025162911) (lf 123710025162911)) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 9150593961442522431532) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 1103489671985922086) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621361843598311496) (lf 8191264192615101841456) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14026940553) (lf 1008918473160097803) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 9395404812) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 32437673631771) (lf 8265006119719660945432) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 9150485886046581620800) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967257) (lf 84672461881366) (lf 8120967257) (lf 8120967257)) (lf 3277079)) (node (node (lf 123705863954585) (lf 12482723868) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 1026938371241181270) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401054597152) (lf 111061412429856) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457347)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 13690830876) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 15033417824) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 114360215797796) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 837764098019508268) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 837768495193604148) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 1103509464806129726) (lf 13893214411) (lf 13893214411)) (node (lf 827437) (lf 13959364688) (lf 827437) (lf 827437))) (node (node (lf 3556974613) (lf 1032203) (lf 3556974613) (lf 3556974613)) (node (lf 1369129474381414416) (lf 123157516910646) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322158224) (lf 7231979437793722482700) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1720444884563640414)) (node (node (lf 1279039888305635348) (lf 123155503644696) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221082) (lf 8412634141893413404744) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 10067050518) (lf 122610245001371) (lf 122610245001371)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 125352782102556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878649893058) (lf 1103496267042521096) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108474179749) (lf 114360350015526) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187979) (lf 98964502642699) (lf 1187979) (lf 1187979)) (node (lf 3020251149) (lf 9150503893848021368884) (lf 3020251149) (lf 3020251149)) (node (lf 5167947789) (lf 909801896485748744) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 8191291221909447508030) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 8264916047727113371672) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 105565599039546) (lf 12148170899) (lf 12148170899)) (node (lf 5973254165) (lf 909815090625380372) (lf 5973254165) (lf 5973254165)) (lf 3318163)) (node (node (lf 10805829783) (lf 11543085084) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211743) (lf 13422805064) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701903) (lf 7453232287984164061210) (lf 69825498701903) (lf 69825498701903)) (lf 3260721))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 837764097147093036) (lf 1368103) (lf 1368103)) (node (lf 117661570236610) (lf 16442982432) (lf 117661570236610) (lf 117661570236610)) (node (lf 16040911075) (lf 855777393594843178) (lf 16040911075) (lf 16040911075))) (node (node (lf 2214731785) (lf 981890277923356683) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123788) (lf 125356405981236) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 104462731952136) (lf 6375989323) (lf 6375989323)) (lf 8121147479)) (node (node (lf 18143619751945) (lf 100065759117336) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152566751396) (lf 1008908579568877626) (lf 134152566751396) (lf 134152566751396)) (node (lf 1108007568553951382) (lf 720916) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 53328528777241) (lf 864791188308672540) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144299262110) (lf 136353133035596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8265145767599913156766) (lf 1044919782925336602) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522875))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 11543756844) (lf 15637733541) (lf 15637733541)) (node (lf 12101532535098593321028) (lf 1103512761730449446) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16712016103) (lf 111063425695806) (lf 16712016103) (lf 16712016103))) (node (node (lf 7674638256168252833928) (lf 14630871130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 8412580088802280210486) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 7010456379322219577356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 206716307161192)) (node (node (lf 50031738740763) (lf 7896107267041817853976) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161174) (lf 9150503900445091135552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 8191048005539336503318) (lf 8120901657) (lf 8120901657)) (lf 3195163)) (node (node (lf 123708011454617) (lf 918839882200645660) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151776) (lf 14362329174) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890896033) (lf 127554087092256) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 1117010363385823260) (lf 12013854883) (lf 12013854883)) (node (lf 5167947843) (lf 15301853284) (lf 5167947843) (lf 5167947843)) (node (lf 1876069) (lf 7231979450987862016036) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 864790088797028363) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102815948431523) (lf 8265006135112823734324) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698537163) (lf 134703731114058) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291503) (lf 14898937944) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83417800140907063963435012) (lf 864774695634042904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 745555) (lf 999876089399148556) (lf 745555) (lf 745555)) (lf 17249018081)) (node (node (lf 1302559) (lf 9150611964845915668504) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 117661166649416) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 8191210135125922136086) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 1032220) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878448541828) (lf 1103473177566429196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099004218327990436) (lf 130853024677926) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302667) (lf 12214255627) (lf 1302667) (lf 1302667)) (node (lf 3020201997) (lf 9150548929844295155764) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301381) (lf 7453160220494521352200) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 8560226109981379395658) (lf 2023635) (lf 2023635))) (node (node (lf 819742003801809042) (lf 7084360455804573614104) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12550824099) (lf 109963645616186) (lf 12550824099) (lf 12550824099)) (node (lf 186922480205844) (lf 11140382740) (lf 186922480205844) (lf 186922480205844)) (lf 3547567)) (node (node (lf 12819095707) (lf 837768490630152220) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 9150548943038434689100) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451359) (lf 765696604954247194) (lf 69825364451359) (lf 69825364451359)) (lf 3391797))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 109962706092076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200178882) (lf 1103509462792863776) (lf 126458200178882) (lf 126458200178882)) (node (lf 16577781927) (lf 1071950177185234986) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 9127526408) (lf 1712335) (lf 1712335)) (lf 8523800631)) (node (node (lf 88520954929289) (lf 8043618169236979400728) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579116744491030) (lf 126456320278586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401625) (lf 909831583300042772) (lf 5973401625) (lf 5973401625)) (lf 3244303)) (node (node (lf 53330676293657) (lf 1026920777309929500) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 119861129461846) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 91270202834976) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309887))) (node (node (node (lf 1155211) (lf 864774695634010119) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 8264961099116549947444) (lf 11879620745) (lf 11879620745)) (node (lf 15638077641) (lf 1103489672657010736) (lf 15638077641) (lf 15638077641)) (node (lf 15638241481) (lf 127556100358206) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632368042000) (lf 91268860657676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1153058410315284712)) (node (node (lf 120407194820755) (lf 900803496814116888) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 7453223278585886048278) (lf 66526426767385) (lf 66526426767385)) (lf 3375389)) (node (node (lf 1008911880453079192) (lf 1026926274868150300) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1597507) (lf 9150593986731289870426) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 855771896036704288) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1008916274136809500) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 14630764634) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 8560226086891635212320) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 119852807454727) (lf 42334217805837) (lf 42334217805837)) (node (lf 127555161342116) (lf 7084387492795500675124) (lf 127555161342116) (lf 127555161342116)) (node (lf 128106595131529) (lf 16443277380) (lf 128106595131529) (lf 128106595131529)) (node (lf 15235375275) (lf 127556503011396) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 112162400469046) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724066449) (lf 104463000387596) (lf 114912724066449) (lf 114912724066449)) (lf 2105565)) (node (node (lf 981886983952621706) (lf 8412679151501408124952) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1414164371814563866) (lf 1008911878103760960) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 765694405930991638) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1026943867054456860) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 1103458883646619656) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047258181) (lf 93469628776486) (lf 7047258181) (lf 7047258181))) (node (node (lf 253963) (lf 1026919677798285323) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 8043681235024925491252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448843) (lf 134705744511064) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 130857453863016) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 1035911484024258584) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 12214845494) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 82469277843476) (lf 14698602707) (lf 14698602707)) (lf 3187075)) (node (node (lf 2080595991) (lf 10201579544) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 1008916276150272072) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1071939182068957206) (lf 1826911) (lf 1826911)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 6863008545114027376684) (lf 12148056197) (lf 12148056197)) (node (lf 14430101705) (lf 134701180551188) (lf 14430101705) (lf 14430101705)) (node (lf 13208400242012188368994) (lf 8191264187117543702566) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 9150566944242804670516) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 8560009900915381501960) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1108019663920054450) (lf 8560289163674697580624) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1253401) (lf 8412526029114077249560) (lf 1253401) (lf 1253401)) (node (lf 169328347856932) (lf 117660227125306) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856315822162) (lf 93464394285076) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3260681)) (node (node (lf 1318945) (lf 1008905279020367900) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 9150593979034708475980) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 10335485978) (lf 123710025195727) (lf 123710025195727)) (lf 3408183))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503581351) (lf 119858310889516) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745221) (lf 134701180977188) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 127555160834096) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 13422362635) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 8264979114614571089974) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (lf 16712130775)) (node (node (lf 87971199107208) (lf 7527136356769936703512) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015642841239) (lf 8043681241621995257920) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106505241) (lf 122052099637268) (lf 48934106505241) (lf 48934106505241)) (lf 3162391)) (node (node (lf 87046201075363972919787536) (lf 918836583665713180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421873) (lf 1008923972731666518) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332287299617) (lf 7453250305681208459296) (lf 53332287299617) (lf 53332287299617)) (lf 3506497)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 109959619084316) (lf 3422871587) (lf 3422871587)) (node (lf 1728707) (lf 1026943868799320160) (lf 1728707) (lf 1728707)) (node (lf 15369789635) (lf 7453232293481722200100) (lf 15369789635) (lf 15369789635))) (node (node (lf 95117487743109) (lf 1138716) (lf 95117487743109) (lf 95117487743109)) (node (lf 127555161325704) (lf 8412553066105004310580) (lf 127555161325704) (lf 127555161325704)) (node (lf 99739700883462732043010058) (lf 16443490398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15168258218) (lf 122059347443786) (lf 15168258218) (lf 15168258218))) (node (node (lf 3556941843) (lf 15436177510) (lf 3556941843) (lf 3556941843)) (node (lf 1369121227842879504) (lf 9150566945342316298294) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8265082710607389065360) (lf 9395961868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1810621)) (node (node (lf 18143888236557) (lf 119856968712216) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 136352327729216) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 107762206408726) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326241))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 1035953265466703900) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 16442785800) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134550210374361710628) (lf 104464745218086) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647199) (lf 1116991671687872519) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 9150485879449511854132) (lf 3288703019) (lf 3288703019)) (node (lf 5167996941) (lf 7453115184498247565320) (lf 5167996941) (lf 5167996941)) (node (lf 679987) (lf 8191264200311683235902) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 6641602569237720039448) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282405043) (lf 8043645209526441345082) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 909811792090447892) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 6375596055) (lf 918828887084204060) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 1026930674659786824) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034719) (lf 720660608680460314) (lf 53332690034719) (lf 53332690034719)) (lf 3178801))) (node (node (node (lf 882795696314450053) (lf 3473779) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 125906229502117) (lf 819749698637578284) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843523) (lf 134704133701652) (lf 15503843523) (lf 15503843523)) (node (lf 131407277777063) (lf 127554758180906) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 900825483422728199) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 9150593965840568942644) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 7453250292487068925960) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 18143619768329) (lf 6863008534118911098904) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995749) (lf 8412724206189379584058) (lf 103915996995749) (lf 103915996995749)) (node (lf 16577716439) (lf 13153894420) (lf 16577716439) (lf 16577716439)) (lf 3195149)) (node (node (lf 53330676293663) (lf 1116991671687872540) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084410014100092207262) (lf 1026932873683042380) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099727) (lf 855768597501820954) (lf 122610245099727) (lf 122610245099727)) (lf 3391803))) (node (node (node (lf 13490069641) (lf 3408255) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981531652258) (lf 125355869110316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 1103496269055787046) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 999895880608448560) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 13690830859) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 837769594705231926) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 909804095509004300) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 50029859676187) (lf 105563317338136) (lf 50029859676187) (lf 50029859676187)) (node (lf 135801968320663) (lf 8265060184905422045248) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288921) (lf 7010456384819777716246) (lf 6510288921) (lf 6510288921)) (lf 3293463)) (node (node (lf 123708011454623) (lf 1116994970222805020) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 126458199326806) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 114359947362336) (lf 123710025212065) (lf 123710025212065)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 1117004865827602460) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1117015861346893920) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 11006574628) (lf 15504007331) (lf 15504007331))) (node (node (lf 774698310208405636) (lf 11543085063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10994520702001000833034) (lf 7379562419573154644020) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410282221763) (lf 1103496271069052996) (lf 120410282221763) (lf 120410282221763)) (node (lf 630829) (lf 122059750096976) (lf 630829) (lf 630829))) (node (node (lf 1946329093) (lf 774702701744455704) (lf 1946329093) (lf 1946329093)) (node (lf 11879702701) (lf 9150593966940080570422) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229187940496) (lf 7453340366678639755276) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1720444884563640382)) (node (node (lf 1279039888305635340) (lf 9150593950447406153752) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844155546) (lf 112163608428616) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410684874907) (lf 127553416003606) (lf 120410684874907) (lf 120410684874907)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608644) (lf 15435874332) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 918844288368394372) (lf 134699301928968) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099005867797004484) (lf 11140792358) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1302673) (lf 98965375664180) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 918833288486420532) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 74772696432648) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 999903577189843006) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 94568200896536) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 9150449853951027707962) (lf 12550856883) (lf 12550856883)) (node (lf 186922882973764) (lf 87966836064276) (lf 186922882973764) (lf 186922882973764)) (lf 3350935)) (node (node (lf 12819112095) (lf 1116987273641295900) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956087) (lf 1117002667207360584) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 747682206444732442) (lf 52232909938767) (lf 52232909938767)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 105564659515436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457663258818) (lf 1103496268653133856) (lf 126457663258818) (lf 126457663258818)) (node (lf 15504007335) (lf 909820589123387434) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473609) (lf 1008911876090232839) (lf 3288473609) (lf 3288473609)) (node (lf 846771849111306380) (lf 1026919679543509044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 107761266884616) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 48930482233365) (lf 819738703521300504) (lf 48930482233365) (lf 48930482233365)) (node (lf 134153036538020) (lf 125356808634426) (lf 134153036538020) (lf 134153036538020)) (node (lf 6510288983) (lf 14898937876) (lf 6510288983) (lf 6510288983)) (lf 3326221)) (node (node (lf 35736342732817) (lf 918834384642424860) (lf 35736342732817) (lf 35736342732817)) (node (lf 864796144030826654) (lf 13691240524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 1071941381092212762) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211583))) (node (node (node (lf 221195) (lf 83572212072472) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 7084369478396991160372) (lf 11879637129) (lf 11879637129)) (node (lf 14027399365) (lf 16443064362) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 114361960628286) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 119855223881739) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 105565330604086) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 7453178237092054122508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 206716307161176)) (node (node (lf 85231410240267290920763402) (lf 8265042148516679974936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986125593821334) (lf 117660629778496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 87970996813846) (lf 66526963769417) (lf 66526963769417)) (lf 3244315)) (node (node (lf 123708011454609) (lf 963875879145439260) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 1117010363788755030) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345375905) (lf 130852622024736) (lf 141302345375905) (lf 141302345375905)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1008926169741606940) (lf 15235080355) (lf 15235080355)) (node (lf 5167980613) (lf 136354877866086) (lf 5167980613) (lf 5167980613)) (node (lf 7047258211) (lf 855774095059959844) (lf 7047258211) (lf 7047258211))) (node (node (lf 918828891447050372) (lf 918833285130780683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234467) (lf 8412580087702768582708) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 134704133767248) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493358686254) (lf 15570108504) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1237015) (lf 900803493189877784) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 1026920779055136822) (lf 106114751766673) (lf 106114751766673)) (node (lf 680003) (lf 1044912086343942156) (lf 680003) (lf 680003)) (lf 17249018049)) (node (node (lf 2214846491) (lf 1026904286380720152) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 9150548940839411433544) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 909809594007109654) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 136347898544156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 16442818572) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1099005867796758692) (lf 7231979452087373643814) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1433739) (lf 864793387331960843) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8265123228703135580212) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8559964864919107715080) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8781587038866296668234) (lf 2023603) (lf 2023603))) (node (node (lf 963857191877664914) (lf 7379508360984463310872) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12550824083) (lf 8265060181606887161914) (lf 12550824083) (lf 12550824083)) (node (lf 186922882859028) (lf 909818389160312852) (lf 186922882859028) (lf 186922882859028)) (lf 3383707)) (node (node (lf 14966579355) (lf 864790088797028380) (lf 14966579355) (lf 14966579355)) (node (lf 96114251522628260181950494) (lf 119860458373196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105784551419033653416149022) (lf 7453277323980437848090) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424565))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 9150485875051465343020) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 1103473179177041956) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 111062486171696) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 1116998268757737479) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 12080627764) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 122054918258696) (lf 14966989007) (lf 14966989007)) (lf 7986798679)) (node (node (lf 87971199107208) (lf 8412553050711841521688) (lf 87971199107208) (lf 87971199107208)) (node (lf 11437512784544503578662) (lf 136351925076026) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 104459510726676) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 53330676293649) (lf 12214255644) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 9150566962934502342742) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 7453232291282698944544) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 1269899) (lf 98965375057948) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 8412535051706494795828) (lf 15637815461) (lf 15637815461)) (node (lf 14027399305) (lf 1103496269726875696) (lf 14027399305) (lf 14027399305)) (node (lf 16712016073) (lf 111063828348996) (lf 16712016073) (lf 16712016073))) (node (node (lf 5570224147) (lf 15033171979) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 7453232280287582666764) (lf 114912858317001) (lf 114912858317001)) (lf 140754200477940)) (node (node (lf 120409073901723) (lf 8265060162915189489688) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 9150566950839874437184) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048137830297584074776) (lf 738672808166719510) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3391773)) (node (node (lf 1008911880453079184) (lf 1035933474257109020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033730115) (lf 125358956118106) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 8191210140623480274976) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260753))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 1026930672914726940) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1117012562812010586) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 1044923081460219936) (lf 6913024067) (lf 6913024067))) (node (node (lf 80999653353768227677749252) (lf 119852807454731) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881714614408) (lf 7527109350565335220276) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035209) (lf 16443326538) (lf 128107132035209) (lf 128107132035209)) (node (lf 15973761226) (lf 130855037943876) (lf 15973761226) (lf 15973761226))) (node (node (lf 14161240211) (lf 1117018061242564708) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 918834387998048310) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 107761535320076) (lf 123709085556881) (lf 123709085556881)) (lf 2105533)) (node (node (lf 981886983751221386) (lf 117657945423896) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414162721943142426) (lf 125357211287616) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 7453277321781414592534) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1035951066443415580) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907571876035) (lf 1103472077786349576) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258149) (lf 7453250308979743342630) (lf 7047258149) (lf 7047258149))) (node (node (lf 385035) (lf 12080021511) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 8265042163909842763828) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 134706147213400) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7453367415764194721854) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279848181766) (lf 10200776728) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 1116992771602710582) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1044917583901540372) (lf 14430134467) (lf 14430134467)) (lf 3195139)) (node (node (lf 4228112411) (lf 1116976278928293912) (lf 4228112411) (lf 4228112411)) (node (lf 864795044787683500) (lf 8486529204579442917448) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 53332690034775) (lf 87971265249306) (lf 53332690034775) (lf 53332690034775)) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 7084369473998944649260) (lf 15369412773) (lf 15369412773)) (node (lf 15503843529) (lf 134701314785300) (lf 15503843529) (lf 15503843529)) (node (lf 13208400238713586335782) (lf 7453277332776530870314) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 927837191354318986) (lf 12482723851) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 103915460059277) (lf 981883683269722164) (lf 103915460059277) (lf 103915460059277)) (node (lf 990904631520952460) (lf 7453223270889304653832) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 1044957166320730200) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 98966247473176) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347856916) (lf 119859250413626) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151126) (lf 11811553300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449)) (node (node (lf 18144022470681) (lf 1026919677798285340) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691372703) (lf 1008918475173527628) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 127553684439066) (lf 123710025195679) (lf 123710025195679)) (lf 3424567))) (node (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (node (lf 15503646887) (lf 8412724198492798189612) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 1103509463061299236) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 7453340386469849055280) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715081) (lf 13422911560) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 8412553067204515938358) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 8191264170624869285896) (lf 1827023) (lf 1827023)) (lf 16712130743)) (node (node (lf 10738671752) (lf 7896071238244798824472) (lf 10738671752) (lf 10738671752)) (node (lf 100617327796375) (lf 8265042170506912530496) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 127550328864788) (lf 66526426882073) (lf 66526426882073)) (lf 3211543)) (node (node (lf 87046201075363972785569808) (lf 981886979388424220) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691323553) (lf 125358687682646) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 7453277327278972731424) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 963882476215304220) (lf 6644097059) (lf 6644097059)) (node (lf 1859779) (lf 126458870415456) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 107763145932836) (lf 15369789603) (lf 15369789603))) (node (node (lf 112709673787525) (lf 8455946251) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 16443572328) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857051963562) (lf 127556905664586) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 29139004497941) (lf 16643981323) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 981884782781349942) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 122055186694156) (lf 941365585509941392) (lf 941365585509941392)) (lf 140753864720572)) (node (node (lf 15944730714125) (lf 9150566928849641881624) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 12885934144) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 111060741341206) (lf 121510733373595) (lf 121510733373595)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 15301640220) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 1103489669972656136) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425509) (lf 107763280150566) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 647215) (lf 1116991672963498036) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8559919828922833928200) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 8781560010671462629438) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985504407) (lf 7379472332187444281368) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550840499) (lf 8265006138411358617658) (lf 12550840499) (lf 12550840499)) (node (lf 5973368853) (lf 84668301131796) (lf 5973368853) (lf 5973368853)) (lf 3260675)) (node (node (lf 6375858207) (lf 1008900880973791260) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 126457259802696) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001999) (lf 90170288537626) (lf 53332690001999) (lf 53332690001999)) (lf 3211569))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 7084387488397454164012) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909059) (lf 134705744510996) (lf 15503909059) (lf 15503909059)) (node (lf 16577798375) (lf 7231979454286396899370) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123812) (lf 1008905281033994292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 96766150443016) (lf 6376005711) (lf 6376005711)) (lf 8523817079)) (node (node (lf 48930482233367) (lf 7084369463003828371480) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098981675319574692) (lf 123157785346106) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038103) (lf 13556596756) (lf 14967038103) (lf 14967038103)) (lf 3244301)) (node (node (lf 18143888220177) (lf 98964502642716) (lf 18143888220177) (lf 18143888220177)) (node (lf 864796144299327662) (lf 126457528238156) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245099679) (lf 8191210137324945391642) (lf 122610245099679) (lf 122610245099679)) (lf 3440955))) (node (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 126455380754476) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 134701315194918) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608659657) (lf 1071953475720118320) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 7527136373262611120182) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 7453160222693544607756) (lf 53331750412365) (lf 53331750412365)) (lf 2039929)) (node (node (lf 50029725442067) (lf 9150449835259330035736) (lf 50029725442067) (lf 50029725442067)) (node (lf 855784546461073558) (lf 8412634137495366893632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 7453178242589612261398) (lf 8120901705) (lf 8120901705)) (lf 3326231)) (node (node (lf 106113677861009) (lf 102263037575196) (lf 106113677861009) (lf 106113677861009)) (node (lf 869299194305052832) (lf 1035945570495938646) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025113761) (lf 10738139168) (lf 123710025113761) (lf 123710025113761)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 112158642372636) (lf 15235063971) (lf 15235063971)) (node (lf 4899512387) (lf 126459138850916) (lf 4899512387) (lf 4899512387)) (node (lf 1859779) (lf 122056797306916) (lf 1859779) (lf 1859779))) (node (node (lf 918813498284261508) (lf 11543085067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 10994520702000933650442) (lf 7527136372163099492404) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980291) (lf 134703328460868) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 810731499300290584) (lf 3557007381) (lf 3557007381)) (node (lf 12953460911) (lf 1008906380545622070) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 855760900920426508) (lf 1728595) (lf 1728595)) (lf 1720444884563509310)) (node (node (lf 1279038238836817932) (lf 1008889887871205400) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 846779546229620890) (lf 9150503904843137646664) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 7453340372176197894166) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 126452293746716) (lf 11611185315) (lf 11611185315)) (node (lf 8412634141899923931268) (lf 1103509461182251016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099005867797004452) (lf 122056931524646) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1433745) (lf 837769590141796363) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 8412679166894570913844) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 1044909887320129544) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 1044939574134636606) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 9150359763266782461976) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 864793391492759610) (lf 12282388643) (lf 12282388643)) (node (lf 186922882973716) (lf 11006148628) (lf 186922882973716) (lf 186922882973716)) (lf 3449251)) (node (node (lf 14966595743) (lf 94566456066076) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705591) (lf 8265105227498765598796) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 93468823470106) (lf 69825364451415) (lf 69825364451415)) (lf 3326257))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 9150449846254446313516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126458200129730) (lf 134700912541728) (lf 126458200129730) (lf 126458200129730)) (node (lf 16577847527) (lf 999892582073565226) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580074636) (lf 126455917625396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 111059801817096) (lf 7449862223) (lf 7449862223)) (lf 8523800679)) (node (node (lf 48929945329673) (lf 7084387477402337886232) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 9150611983537613340730) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 15570108436) (lf 5973401673) (lf 5973401673)) (lf 3162383)) (node (node (lf 53328528777233) (lf 981884780365135900) (lf 53328528777233) (lf 53328528777233)) (node (lf 860289795624386718) (lf 1117004866230616140) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 90170691190816) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244351))) (node (node (node (lf 352267) (lf 810731505138958360) (lf 352267) (lf 352267)) (node (lf 15637815463) (lf 7527091336166825705524) (lf 15637815463) (lf 15637815463)) (node (lf 15638012101) (lf 1103509463463952426) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 12751405118) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 119856096591962) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 9150449851752004452406) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 87970325725196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 206716307046488)) (node (node (lf 85232590831888008332066826) (lf 109961363914776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220062870) (lf 9150548936441364922432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287234073) (lf 7453205264187376533526) (lf 53332287234073) (lf 53332287234073)) (lf 3277083)) (node (node (lf 864779649745617040) (lf 981890277923356700) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1153027620231053472) (lf 8412724223781565628506) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564942032) (lf 7453340377673756033056) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178833)))) (node (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 14630469660) (lf 12013887651) (lf 12013887651)) (node (lf 6778593349) (lf 15436071014) (lf 6778593349) (lf 6778593349)) (node (lf 57731139264549) (lf 7453367401470543560740) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 139275) (lf 981883680853491723) (lf 139275) (lf 139275)) (node (lf 12550774955) (lf 105565196386356) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 1103503968455868496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 15972810840) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447000599) (lf 963853888912588824) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460881) (lf 126456051843126) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 1071933684510818316) (lf 6107619411) (lf 6107619411)) (lf 17248821441)) (node (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 119860189937736) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 8191264178321450680342) (lf 15101305051) (lf 15101305051)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 8412526040109193527340) (lf 12148121765) (lf 12148121765)) (node (lf 13893181635) (lf 1103496267310956556) (lf 13893181635) (lf 13893181635)) (node (lf 1892455) (lf 7453340380972290916390) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 918836583665713163) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 8412697181293080428596) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 7453178234893030866952) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1044946171204403274) (lf 1859795) (lf 1859795))) (node (node (lf 963870386017198226) (lf 7896017195049270280216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 6863008549520194945170) (lf 112162668904506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 91265370996756) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 12819095703) (lf 900818886352863260) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 981896877409255500) (lf 106115691405495) (lf 106115691405495)) (node (lf 105785658228184424664186910) (lf 104463939911706) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3506485))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 112161729380396) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 16443015204) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 114361021104176) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 105561572507659) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1116991672091082804) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 127552476479496) (lf 16040730831) (lf 16040730831)) (lf 7986798647)) (node (node (lf 87971199107208) (lf 102264782405656) (lf 87971199107208) (lf 87971199107208)) (node (lf 11437512784544503578646) (lf 12483280954) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 107758045659156) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 87045020344130017658339344) (lf 1116992771199516700) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 8412724221582542372950) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 7674593220167616217120) (lf 53332690018385) (lf 53332690018385)) (lf 3375425))) (node (node (node (lf 1400971) (lf 100059182235655) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 100067638165556) (lf 15637717129) (lf 15637717129)) (node (lf 15638012041) (lf 134701986283568) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 114362363281476) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403111059) (lf 123153758814219) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 7453250294686092181516) (lf 123709085573325) (lf 123709085573325)) (lf 136905708437736)) (node (node (lf 120409073868947) (lf 112160387203096) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 981890280339488832) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 91269531746326) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 8265006124671624741008) (lf 12885426204) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6644392003) (lf 1026940570264436826) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214564843680) (lf 882793493800976416) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p31385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c091507f86d20f5a83ec46309e541ee02f9079a016079283bc3db13e141d614b800d02e941ce016808aa0e340243d247618ec202c2837c3d9064141b638883bc8eaf02c43ab88630e7e016a835c04f029a048a834d0090ff5419e1568294a0cb1d5c058506388aa117402d484990ce21243575055809e4152830c37d0775417e80487b0a0bb100c229505b81a64166027805ea0af14fc2ee85d0a0ab00c402b5053809e3f52828c3db0621413e2f184f89f7f013c7f188270f3a095400680051f7d3f8e02787470eda3f8a3ecc83f0fb11cb6058872d03c941367ec8774a097209c3d45049834e01d482447ed90a61fb2824c3bb02ea1f6c41387789fd73fac05850478eb202c2822d02507c5410e80581dea083013c065808700b240fe804874ea07b03ec090429186fa0a4281dc51f0b4e161a81cc5a7181940de17983d2a06b01dc1485033875e0f72818c86d0f9b219c3e6502f907e1e9a816c08720571ea44138752a05301ec07182c91f81409e0f98600a04b21643f147358e6a2002398c8270e61408e28d85731f511ce639c88088a2b14542f450218d9e1bca80fc86d102f219c40b485990b621623afc75f01614076408883110e1201643388049e670c9c1a347a18f423ccc1844ff384163e167f98fb28f970f747c287caa0373e541a250198db216c438b5017864e0d1280ac32b076e0e0a434c86b10d23e62809c4df018d404606f8fe6a00f0c9c8034fc9852602c47e487a2a01f218c3d0500d90a61e62805c7892013214c3a14ffb80a63fea803c3451ede0e0a802c86b0f95400e06183d6a0033e543794fff85263ff63d18fdd06193fee01780569ff33e5c3794ff790ca1d327fac07700a6082c3d68ff385261e5c7f8c8650f453fbe02987ac9fdb01ec07280949fd71d5c431874a9fd3033c15a830c9fcf01ec02080948e6b02c439a87608eb71d6c05847958f2a1eb27f2c73306191eb610582568e4b02c43ab87250f5a0c327f1c057000604827f0c08706123f7e3a68fdd90ca1eba7edc08109b2031a3dac7b501613f6642987689faf1da4429875a8f6b1d7479481208e671ccc3da476590c61d92394c0510e513f5602b8faf81623ebc39f4fd3907e1dda7ddcfbb0f293f460d281209f9f0bf41ba4fcd90c61e527e5c8650ee53f2643287589f8f0f9c1e94fc58f0a07827e1c1df01621cb67d787848e5303ec05887570eb21d6c39287290e5a1e143b9876903c205dc2d381229f83011c04a476b8ed620fc3cd4fbf8242015c7dec7651f77218c39f476390ca1d8a7dcc47d00e13ede26d80c69f6b1ccc3ce418580fa06120c4c07d03113ece1058254831303fc0c44fb1861202c43d68faf90c61d5a7d6c0b5016e0f5a7d5c6cf0e2a3b6c3784edf80fa06223e4c1c309ce176a1e8c6cf1dbd0f3e1e880c1079d1cee39d87c89edf3dbc3e5421d843608743624fa98a6e3e9e40486f50e731ce442f473d8e7a21a27d2c06902c93e8e1c186ad0b0d3e8609983749f3f1b4433286f09f3b05c40c94f9b90120c9c39c87bf068d3e6636787169eaf3d5c3e54f97868e3e5642b87bb90ce1eea7c9c8570de93e363658f8c8e6f216439b87e307b91cf639e88550de93e4618183dc9f1f1b742a24f8d865a0d427b1c6e71ec53e2e35683469f131b3c37a4f879e4600a27c2c73d0fbd3e0e40385369f03146c2c34f7f8db61c5a7bec1db07bd3dee1ef835f1ef31f7c3e1c86b0f853dae3638f6a9eef2014433882a9eeb07641ef4f73823a057a3dec7bd07be1cdc3f14f7190d23dbe43587b89edb0c941a34f6b865e0d427b4c5a10e1d3d9e08f835e9ecb1b947b1c71d0dfb1b1c37e484b90961aba7b0c77f100f216c4034f5f902a21ac3bd4f5d903620c43e84f5b90063d6643588149eaf21ac42a4f558e6e1f1c1af4f538a8a3d46401880d90d620327a7c77f1e9b216c3de4f4b8dc2158408f85469e930be41524f478b421264260451590b2216c416450b8a1602e428a46358d9218d27a2c6db076a0d727a1c5571e83146429a4f3f802e009421a4f3d84260b0c1524f3b8a9e15240844efd88163bf279ccbc9179f2f4c3308bce8e031c6c3804f37861a3cd63ca8f3390c61eb2798c39f072d3cbe1d1870e9e5b02e406181f89e57115437484529e5320fc3b5464f88aa1926324864f0d893c9e1ce832f069d3c9605f80289e47085410b86c49e431ba427084549e3f13842294f1d81ce06cc0ad81f69e3713ac0634f198b46131278bc6b90d7e154a78ac4dd1e2706dc2e94f118e3a1c02787c6e30dfd3c3626684f69e17039c0d9815b03f1207e431881e8403168c26441fb840202d40fd4a5794ae0e7c59a4f098d8e1c02783c5ef09ba144a782c0c103f93c0e1f58f0181da0c8277fc2f50d453bf604084e1093d3bee2fa85f30e1d3be636582470c793bde2a986e91de93bb604084051dd93bd626d84750bab100c22a45d18baa030c2e84eeb89b63baa779c1b70bde13742eb4ef189b611f422a4eef81d6120c0384eed896a136424f4eeb88fa144a774c219054920ce43388329dcf168c3874ee58d861aec13383749dc716e42c684d50e253b862808509018d3b7e3798edd8e2a3b6e42a8ed990d621a276bc6d30ace1bd276ac10703053b4e2b5855917c13b4636a86f49d9f0cac1d583809d9b086417b826c9d97169c764c51f0b09) (ReplayFast.packedGroup 6 0x1bfa3a6c07d1da9060e03e8182830301f40c0418780fa061a3a1c6cb1e4d16d62058f1e816302c473943bd8f420a4a058c3bd0eee36040588e5c876705640f040b185be02c41d98db319ea36e46d580730556082c69943b3834e0ecc0298d03199a33fc6f280d5005a0f6c0c68e2b2086015a1d9c07505be389c6658ddd19fa0df406a818d005a0aac2da40b1816236e467f8e27199a350c706818f01aa01d40178ffb0e8221943a680890d2a021a058c1b305be01dc0588d2d1b6632fc67a802f00a6082c06a82ab05261e943d1885310ca1d0c3cc87af1b0e3ecc1848145076604ec0128d82816301dc0d982df034e0df469e820b052e1e9442980b1027605146f340b185be01dc1be820b052e1e8c43287590f4a214c3cc874300a6069c01280f50f2a390c06a80b10f5a132c31f8ced005e418a676c63f099633b401690629c8732cc0c78cac9a7b01dc67e8d3d055603e40c78295205e05d26c0ce5d1b023922720c5e508da41ea71fc617005138ae0ac8e549c1b055c72a4d819b0238c46e0820b00ee0b7c1be82970f4621943d78deb055a0c3a6c0c07705be1ddc1de8e31041636040a28de710a61e9414b837d1b81379e3a18cd71a9e361e06a8ffa9b0306cc09d80171b01360e02980770f4a1e8c42988650e861e643ac805b0f5a02c422e863f099611526c0c0e100f6025c04a81f903ee1c7c2d183a30e1e1acc34647778eee39723eac1b302b604ea3bbc3bd1c621ddc72446f98dca1be23bbc2df00ee082c3bb87d51a0633d46d582ab1a670a4c3d188650f5e0c3a681c20b05be34246f580cf055606343a947a98f5206340c58cec8f5333e40c78d328ea701dc1be82970f52209c3a987950006021a187c2df061d1f566e0820b00ee0b7c1be829701be3f9c15387d499a337ac0c58d4e8fab1e8c43287af05be37ac187c0d9061d1dde105807705be039c0d9815b027603d43bb87d519ea033c15582930f4621943d7830907b207da3eac20b05be1e5468487a7831e353a3cac077034e0df485a81748eef039c78e8f0b1fce1c7c1d183f08ee701dc3c58787107e21943d3877320e91da67ee87a28b6b40b414a43bd8b6a39cc3ca8dbd1c56391c6c38075034e0df407d805305d2082c1ac82970eee1e943d187a910a6219441387690faa1de440a812920c20ef40ba814507b207442db8de71cd6039c0db81f68f2b1e546688d031c9135be0678053040a0ad479b82549a070b7c03b820b1a0635bc677837d052e1e8c43287af0556033c1864d0386b2082c03b805305be340c67a82ab1f09340e1ac820b00ee014c16f837d2165334616f8e271b66360467e8077034e0df407d82ab052a1ea4413877902ea063c69e47958f2a39246e0820b00ee014c16f837d052e1e9442987992126363a40ac1a700a60d6481e47958082037c7138db31b0201dc1be81a70f2a037406c8e411bba390c6688815028a3ee2668c37d01be0b7c706481581f601443d287a910a6209c3b48779024605e429f85430afe39142f78f148f2b389c1be80df05be3f9c70682a71ff90c3e1ed830e8b6b16d4739405f80a6017c22d873f0c7e218c3ca405f80ae017c019845d20ba3a9a3bbc075216d16d66688d831c56389c6658db31b020b7c03b837d009e03540d380fb0eee05e40ba857f0b6a37740a683db102a391468187a50f46214c43287690f0e41ac82b81e49a070354027807705be0a5c00280570e86214c3d89050902b03ec03b8e3f20cd16d62bf80d5009e01dc16f8083038a038470687a50f46214c43287430ed21d642da80b11c8a132c68181230a7e147c78985850bde20547218e4110d611b43bd8059005e06622dac7a310ca1d643d288530ed216d2706c07700f60a5c14a8207054e3f047064e3f8f4a1e8c42988650ed21d6472881228eef03541be807705be1dd43bb8853107e1d0c3d38297000a013c8478d3c9b0742a41748d83197e36f46b780d503563efc0a48d2c9b070ba402980752172069c1748d831c8d334671f90a919a116d606a804f05be02c42da8d030245334671f8ff31c7e01d40d38cd11c56389c6658d8119fa0b7c1be804f05560a543d288530ed240f4681c1511c8533460d3807500a60ba47ff8cd11c8e361c681837d041603ec065802d052e1e943d1885310ca1cac3b487990eb2004c094825b01620fec29f863f0996116a7ffc2e900a601d47ff90b986fa082c859c2970f4a214c3cc8fb29fff0ba40d38d83a166360a728c5b5016138fe71f8e671b9639446708d1505ba01d410580d505563ffa7f9cdb31b7a33d46dc805305d201cc1558ff2a16f05e485ad02f052d42ce66680d51f7e054472a50b18bae1764857c5250b3940be8178776a15b03bc28747db904e1f6a1fbc2e900a6069c83083f71f6542ae382870d07e10fde3cc88530fad0fbe1fb870707dd42a6718879d86b2363a3b8c8630ee11cc600987310f39429e07b814702414296012843aa14701f40de909aa14306cc063509f82560422777c0451ddd095e02982568ebb1d74058509d82c201c27dbc0f11f6d426e07890829fd73fac045509993a20ed44f15097862e031a84ac3db03bd424e1ac8fb2a1230c6c063508f8292015a846c4e9018d422e0fb85faa1130b8c7d947f390ca1fca843c07f05de031a842c0ed03f1420e26e80c6a103153c1ba4fd78162)) (q (ReplayFast.packedGroup 6 0x132c65d80c70382339c26b8feb19d11e76684904105c6082c03b805320220a9c1498ff1208e39cc03d84cb018e082c1719011054e0a4c3d2900d0082025c814879d097a0b8c1408e111d1e39f4314803f0f211e763ce81c11d1a133c744479d8f3a33d2827c319202121e68158e3105c6082c03b805310f23384656837d034e01ec14b87a51fe23f6482388150996428465d48799c620b8c105807700a602848278d1506fa069c14b87a51fe23f648238815099633bc0d9815b1e3a031c43c83eb0729413e171820b20220a9c14987a51fb20c6478e8e73102a363a821c1a7034a365a820c1a7033a37da81ecfd9102940b68088cc3031632ca815c0a105ea1a2a6dcc0cb005a015a158c2b11b713ff61be82e50ee2403c7fe800d052d3ffe1f382f301c60b241904ffd86fa069c0ba4ffb87aa0cd41cb43c38786031a7fac2f30386426a7c2c1c31f091e4610382930f2208ca7f9c1e10f16004a7f5c6a31cbb184434640a1814239727f3c63f08a93f861ab8cf49fbb07840448fd19fee1e1a050c0a11c913f0620484389f6713ac05847eb88f60a2a200c4010fd53e161808f1a9ed7139c2a784589e93182c34640a18142370279ed05920d213ca793d00b03c1379627384528143028471880d9055a37926d9c2af1b65360e8048fd91b060162791c32707013c8625780889e3f136c2294f15868a1eec3f083dc9e2717940f04f1182463ca40094f0f816e02d41e94f078fe23f12775c1551d1534b60e18d2c9dd3048c82681769b0f1a34305861904a134f6201845a8143361c0508e3101aa34f276ac057005a342275ec20b1f9a403c75dc255052e0d5c1bd83cc9b0f361c6f54ea782ea40bc14b4e6b86f605d26c3c0a11c62361c733cd4f02ae3a2a728cf2304a1391e804805a9c8313a42ea4d879c82011c0708d869a6703542368d329b0f082c16d8d4f1c8e361a6f3cde70235391e39f900f1c8e0a4a720ce1101aa0b6c1548db89bcf405c28e84878e5e1ee2050ce310142394469e40b186021a8a050cdeb014238c46f38cd701ba0384058807b0082121c13f8cff028a01c40da883f08fa3902243c0e1028a010403880dd090d390675d86431c823af26f3cde719ad331e6a78d8f02963a2a050ccc7014239460678d088143331c0508dea9c8f0a9c04a40a18142335a722c5ef03f90c2e26d845a814333fc05881b51c62082c16d883f05261e947f8900d0f5e09541ab80a104fe0c2c1ec8e439d1e190c6968e908143082c16d82930f4a3f6441f863f01ba028402980771c86056c6a78d8f1d12384474580f90076048c2a1872b0a7e3a341fd84dd08b5390e02080dd019201c4243c285090e3a22663ce31198e34f61058d09055634f2720c3012119331e6f58e311bce331a715c40308ee10e2713c04701c20b3404a4cc781c2379415382a9198e011c04a4de799fe379a706c02302020d441284ced99ea1dac6764de79c6237961058d3d85b634f26eec0e5097a02626dec403087136e61038031052641c402b4db3806e081c043902b052536ae03b82a9040e0ef26c1c55702453606838805a9a870b6c1038d3d9ffa0a4a204c409080e1b12699c4d109e934b618083d49a0706d40fb486b8f861ee23c8c7910f49219e0c7886a90c70b740678037056a218a1bbc13d0dda0dc2058ce3101620d5c1bb8e3101620d5c4338e4899ff0a9c808486790ce3702435c0f90f29219e10582dd19ea1e5c7f8829706fa39ca1bbce671b7a391c172837d04160a5c3d2900d04a90dbe1b786bd06ed1ca60d4872890cb013c72043bd85b60ef23a9c2e50ea5218e0398fe090b701cc7f548539e42154a3cac2e50f290a4603b829090a3035c83e484f899e413a426c2df20a1212e0399040908b067c8534843833e41aa420c07320e520fe1718ff480b7013c02d4057809e015a02ec04f00b90166027805882eb01d40ba425580a60952045c07301150a4e03b829282ef01d40bb417980ea05e2043c073010d123e03c848e84b7014c12d425980a60962094c0510251048e0288122824b0144092412780a2049a090c0510241123603c848c811301cc044429780ee0a5a14ac07705291be636386f8906f216c425480f90b6203a3e3c85b0f8d1df6433877c8e57214c395483190a620da3c8c8530f211fc643190648e47218c39147e990c61fc23f3c7e90fcd1f4e3f487d28f831fa43e047838fd21e0a417c831105d206e418881a902320c44084809906220223c0c8310f0110064228400906b211441a47ef908a1fba397c86b0e5d1f763ee884290771f7441d48298fba20a2409c7dd102520063ee8800904f209c4204839904e20e23c9c8270f25209641f88248f1720fc3c5472790ca1c9a3c7c8650f1d1abe42886ae908f213c35747eb909a1aba397c8470d5d10063f5840080271cbc009472b8e56004a393c72700251c8e391801299fb0df40d382e5077533d6029908899db03ec0288fd0999b0e747b54ccb80fe3d22380c6c70e011eb63638f0e8f4701fc79e47a18d8e3c423ccc0eb1dd51dde0778f06893f020424f409d80f6027204cc07b013118de364863686a71b2c1a942a580fe0a923acc07f1dd1025e03d8096812b01ec04a409b80f6026a31ec6c90c7918e636486388c771b2431d43518d960d421aac6cb06a90d3e365834e8df71b1c37d46ff8d8e) (ReplayFast.packedGroup 6 0x366e802877a9b2f0a7c3444d8f8c1618da6bdc29f07210e1e19383869aef0c641f84d7380ea01cc6b6c1d90329356e42c86f49a33146c2c54d1580f603840634d038b42167267fc049012d33e667f81a519f133fe67f8d6d035a373a67fc1ab034e06bc6b94cfd81de391267cc1a9034e366a677c1b701de420a422c03500a2033467688450eca1d2a676c191010d33a6308868699cf033c255803910b533962cf85a30306005c04b4ce18082025a66bc5cd0a4a165a2ffc1b901fe06022c8c5910e9917e62ff87050bf133460438fd103c1331e3d0870103f904860d583590241330e292859f0b86165a65fc167027532ee0d881809967100c2a78de48fab034401c84af011517ce0c08185020e165a050c2a91a85017e724805f1cce02842f9805e8f4f00c402d47938c3238fa2fac0c103ed17ce6a78eeb1bd50f3617983208143335c6e080a100be38c40a280ed079a1f541f38d02879b413c78e8cc6852f103c20686c48463168c260405f80be392204fc2310f261db202fcdc100be0f340658d0900be0f34050809f01a637ac06b8e8900aa06d41f382f300f603240fb81fd0be617d40b1879d09fe026c16587a6813f017c1e680d7013e028c7188e891a9e03e401782971ce520561f683eb0e1d0a5e105805306fa0a5c3d29009201a1cac02e8fef07f6117431f879589b611521e6c3cd1b811d4e1ac8794879b017c71880a1079a1d4a3d3cc870e1d0f3640a8cd7079a34240668dea879b0f9c78e8d090f4e0f346c7481599ae028c40a807b05e632cc0df8deb01b63edc7444cb3813e028c6f580db1d1209ec7088d8f041603ec6a7803b19661e9467f82929967082c029900d0e563fbc1fd863f1de120560da83e70416404415382930f4a40341408cf51fde0d5c72147d98fb233f23a9ce310142017c051875310291f563ea8e728ea7334466b87a70ea63c7482787d51a291d4e10587531a12404415382930f4a39cc81e8d8e8ea7338465d835919d9181e28d858489df3eec12a42b1865a0d3a02fce491c620284277805f1b820ac40ce819b05e60b8c10587530c0e33e401680570e7e3f348078cf5052e0d5c1bd83d6995b139c22d46078ea60ac40cd82f305c60f9c3034753856232cc3a980e300f606a40ce82f3195a380c273879c996706740cd82f305c6415439f8ebd07ce37aa159c47708a90ac615882b290f3133c3f842b384160b8c43c829305663422303cebd0e7e3b52158c6071bd60ac46a7479d837e031a3a9cfff1c21181e0da83e701c601ec17987530f39017e6e084ef1c62028402f80e301da181c7394729805a118c25780590e4740fc0444607a0820b8c105837d10f20a5a28ec749100213e2200c1c10275017e2778e3101421ca408e805f034e0b8c105807700a6356c07c802f00ae1cfc7e6900f0e4633d47f782970c0e1b7c1bf851d0d5e1cec1af405f9c6213bc171820b00ee014c02f8879052e0df41bf8d15005a015c39f87411f9a3fdc67a8fef0dbe356c3b8840090f30b8c03b80530f4a3fc4804900d208e015c82c8fef099600cc016845d0c7e175468c405f814238c4277805f0e51106e17a832080bf106c02f8df70562356a433cf7907b90ac6171820b00ee014c07c802f0316015c753873f0e820dfc7e687230ec633d47f786070dbe0ac46f3405f80f60b8c105807700a606cc6ad80f9005e015c39f87f10e46132c1fd80c705ea017c757854f09ae3ab220dc2e3041601dc029837d052e1e947f8902920124034823905500ae41647f784cb0066117431f85d51c3d100607c818f0e4605dc04486070a46106c20047d5841634244338d4e8e530b8c10587d51b2e0df414b87a52012415402b8d7b005a1ca23eac2e320863efc1ac8e728e5340a467744ef9c6202842778dc10e5203a466b47298e52335a3a9c4cb018d1ca63a987288f531d947e247538ea60b8c3d488788ee7182c31a475387ce3c7417187a71b660f343ea47298ee61ca43b98d09037e0bcc03d80c70ea606740d484e71c051d4e0df82f305c6082c02987528e53342403d8cad05e60b8c105807700a632cc3948d77197e330c3af875d20961e2c14981df054e41ba661c1c31b3e030c17984d71fd63682394c07b195a0bcc17180771bd632fc06181c31d1a1ca426b8feb1d2132fe171807700a6031c265879d07b23f0a659ccad05e60b8c105807700a640b43a982a70186070c149883f0f4a3fc431f8fd9208e32cc6cf84d71dfe3682659c0fb02463a342a18e8a995b06740d28d768ee71dcc1f38f1c8f3b0b8c105807700a61d6c3af900d20963aea1e6c1b507ce0bcc171820b034a03ec753837b079a0d5c6764773836a0bcc6c782e30416014c0d28d090ea701dc03d9011018e0a9c2658fc889df38c4171820b00ee014c050875301d2038c07680f1197e33846618cad208233941be818d0ee63a9c14b8ffd03c2000c7f8874b208e13bc04447538ea637023cac053108a1db47da8cf48ea738c410580a10f3a1e543d48cb319c20acc3a94cb385c621e66d9827b1c211f5613d8d7a8f53020c3d4479584161e9c3ca8ce110ce32ca3cace7305c6082c1be8795052e03d43d2900d10f23f843ea4879a15233d240ace7304161e5407c8d4e8f3b028471882e3041601dc029902b10f241043ce8ce1195a0df403d82970f4a3fc47ec9047102a))) (q (q (ReplayFast.packedGroup 6 0x33160b38140997b0aa41874cb78416335a657cd171b9924f608b893d0ade252248ec91d0ade24a2610c6dd0da61b646104aa9933210844bf4a079552045c5034845998a32bc65e8845196d412e08b904aa1031bb48404ba7975642f45d350a7805a429a8e2c76b024d470e10282e904a9338606f8ce0a3830344268885aa37f185401451bd88063c7a246c3fd094612328ddc64b22a5429e06590a700ad46e627185930bad46de30b84970d0d46d6108826ca3670a7c16751b1809202528d7c1f9227207da8bec6050cc245f437951ad8a3614d239ec73d0e2546ae3cb8254a353164c0c151a7833e03647eb51a5896a10d28d1c5a109893c9e0cf80d31e4d467e0c8919ea3430b1404a519f819a02228cec6ed06f13c9e0a68f2700ad466e15a808aa33316f48cbc8290edd1cd639a84f6a32b081412a51938e721bda8c8c6d30de9463e0ec85ea9fdf0b8c7f7518d851e3b3a8c5c8692041462601b885aa30f053c0cf81e4a30b1b548c1d0011ed9442e8858f32a303215c3dd8f6ca2ff19c421c420f841e0834397517d8e5e21528bdc6090c6d45e63dd834a9fab00b47ea51778dee1ce47a151758d9e1c4a8b9c4990d0d145628a86f6a2e30ebc7cc50d7834a435a8b7c7bb068945b63de8f32a2d71b9c8924f15864a3c528b4c4870689417e82f830ca2cf19f437f516599b6053c65c5163a2c605340a98d22a2c734c40a48d74a2c30ed47bf915f87ba45763f388729ea31eec1a34f4b8a32456c7a88f4aa2b7044c8284f7b834a069c7bd5159873e0e4a8abc20505d6095a723c4f31c8e1fea3fac04101be01c23f6c7ed0fe945567928454a2a713a422a507f85fa41fa8a8c4b9229f101424f514d8b0605e2836c1af05da41b2094c1a501f604a28a5c051035a1d7a8a4c0e10129104e20986c499af0b8c12d44918b42124466b4ee9834a03ec0c581471dd1451e6d086f6a28b1a0436251439dc217da8a0c0ef0bf53d7e7af87d0a0c70e6c831513fa27e248e08b8113124544fe4a28111138d3d7e40d8586832b3d7c0ca513d87361c3a89dc6ed0d8944e638f8f2e86170c2c24451378dda154a880c6a70d52440289ac1b5212544ce36786f09fc3182c7a48fe10d0d44c624c84c6a23b182488e4fc38c6e18d40258fc2a25f16ac2c2512d884e10bc014512b80de058a852c017214944a61da83de9cbb020403f8e5ca24f1b8c892c71d0df5448e11f8354a243393468882ab1cc9447e0889104a23b19bc31a50f7817e02cc040807b21ed446e0f983f8a233140c300511780de0592887c08100fe3d2403d8021002a443a423c847101214d288ac6970e29444e6988d29031a33aa888c57302264432887c4c7098a140c21c510d868e442e3e088610de943ee1d190faa2130c940878346a20f0edc1e84f6790ae1eec80b48778a3614da43ac8750222045c43b487590ea044c43e46e18dc23d9a882c5190ab614da881c51b0ada044c880c53721ff0d1c87ec7c1101543ee03d807f05a5438e03f80bf017a02047f5868a9a57438c6954f558daa43ea68bcd5d031e345a6d4cf5510dd34ae6958da88e771cec1af50fb86be1bd439dc73b10c13ab63658eaca1f3202442f8ed0a1ef144c26250f58b56161a879c02d00b240fc42050f18daa0cac1a3886b06bd43be36a832b07563dea876c6970d1543ae37286fca1d320dc43750438746410a873c70d07f143966e28d0d031a37ba695cd2b032233ca871cd05031a37a2870cd531b8a063c68650df8f760aec1a550dd843e088436250db902e20ac2f450d981e21442159c4030565435e07d8fd6a1ab054409350d381c60b0404c50d18dae1c52867c0ed219b06d406350cb81da43260db80c6a18f3a042318e92a18b13a422c50c389b6143a860c2ef057a084e10982a486ff0dfc42450bf808601c25d7c667175d42f63328661175142ee60c869314e121a64348854a173424c063807d072d407e6d08ed086c7407c2c3435b86b61aa41b147ab8fba1eaa85bc65904d942d638d870ea16706d48464175834a03ec0ba50a9a0d213d2853d03f010d424e03f82f9018d423e1c583cea11b0bcc1ea50898e4e1d0283ec7e107bd3f5e0288fd6a0f7012c01450758c2640d637586c4863b0c741d1809105a51da616d83090ed240d2839c2db040e0aa41495071837203fc0a1506f89ce11627e2c4e11f8941ae37386fca0cf038c04c50659e9a1f8a831c3bf066a0e42830c2f307ad415e2758efea0a314642aa8536a0971464825504f8bd220bc438504b8aaa406429b880710dd410e18c83f8a08308fc1a7503d8e3a1c3a816c6cf204540ae2928598a01f10ac31a4fff882a14d27fec2f907a93f8617d87a29f8b102c22a443d8cf21bea219c433003610f27e1c40508693efe2d585e89f6b12646614fa9865e0e5a2c6c5b70b193e0e28c88050a690e161d783849de31a5c3894eeb8dda0dca76ac3a1048e0d5275ec71f0bed3aee03781669d5f0c941da835e9d5b0e843874ea7865a0d4a748c3a106a139ce3e78e679e9a3cca724c6ed02660dca722c29f1e61390e2ac8fa89c7f182c3434e1f8b4212642cb4e118dda04cc2a94e038c1e00a22c4c5ab0b1137de03784889bd7146c6f3cf831031379617c83d29b9f20ac416880510b214dc35386f49b83183c30680289b670e7c3874da1a04a0f7a6cfc117032d) (ReplayFast.packedGroup 6 0x1b6408f91db203b40742a352138d9e484a6add0191ab621ba990c239048a00a298fc6ed1f414c767ac8f80a637037498cc2e10e493e4e36a8f92a62f15cc2ac8982a62b43f429d52f7a5ee1ee2989c421083e2e52988c75d104a16f28b4c32522d14c3e36c851f0b6e0d8c38b504fa09e1c5a986c5ab0b622f6a985d1db1ee24a42984cf7d260f41941a3450589fa1412982c67d0df14c0e2d385e8a603154c27385d6a5ff02e42ec4edd9dba1bd286cd0d901e2031419052fd8cee1be297dced9222918e61238638a5f3149c36252f79eb2161a97ac71d0aaa15a4979d0eb17354bc689686349ffb0e5c7fe8392a20b044c8824f43883a3d0a977c52525814bb627685a50bcd4a862b992a0a5d70c941af52e98daa3e9c8d6519d82664672973c019004e10d281ac6c90c1240d287ac51b21e94b8e124863ca5bf4b8c96f52e58ad615bc2b98974a5c715b42b88ba2962b2c542b48afea3c7094c566c3250daa0d72556d1e3155a15a456651e3a3c615bc55352e18ade2bea96fc9950ad225e28f6c4e30bb12e668f68b989c0f3b0c70385e31d8d4b76969839097332e6496e4f4b8b623d2a5ccc5590ade2e6296ecba30aae2f8a590c6cf0daa1b4459052db8c1e08ec31d52d987520fba96bc393072a01fc96952d580fa01fc1ca4eb38af2157c2ba89729bfb37f42b3857b173137f64ba85631305174e05c85d29bf337e475985e51bf937e62f085df1bf13ac66fd8eb10bc63ad2969c33b067a00a2968c4c701ca144a967c2490c714b3633d8634a5971b2419d860f0d893e2e7c58586a59309f431d52c78cda1bfa962c6eb04ce1824338865ca2bf457c38a51cb8b6e472a961c5b722e948be304922ea583197495fc4e908a5499628f9264a57b19cc37d51278ce6449a3d6c6730f594aee3f083e2a5730adc94852b783b217a295ac1d303252f662d58bd8a567043c0e8927c8c2b1bac30a86c4a56316dc2d58be2a55f13c42f34bdf8b6e2f7a956c6c107214aae307823b0c6d2f4636786d117a14aa619a83c907214a9e36383350dce1b1239bc7370de53c561da8f14a54b15a420f8534a547012c21c4f93864a21247c9528984ce4a22950c11324714a7e0ec927ca53b04444a54ffb83063fec1ca50ffa1fe14f294dc5b10e254a6637383709c0718f431b84311c053e461d48f90a52f0adc1ee52958a3216c42a252938dd60dd280dd01b1da1441687f9104a4e71b44939409d808e0272948c3250689104e2088412a51f15642b58bdea51b4a1c606528b87360cd41df8392a5131bac8e652878ad64a1608b9238a507011c04b52818ad648e293fc4d90bed48e68809238a4fb0ed4918527b822e44049125279851a338416b527782d240aa93ac52d02fe1662939c6610de549c67c5853a97d3302c2aa8be8a4df10847a04ffb83063fea936c33507960e42935cf3124d30e440dd8182a0370c9480d526786320a12906c3a32419489691286f4a4cb16dc2c252638cce2aaa930c6671411497e06183d4a4bb1a9c38b4bd98b622f6292dc7cf1ab71b3c6ad503d874640f292cc3b5203d495e0dd83d28a0b141406350238d9e408a92ac1c507bd42d636390b4a08b411437a50238226408a929c6db076a1c52928c8710e25493e08b924898b33164791524d9ede3c8a925c3af20423d5c79152499e663e548105203a40621ba923c56b0ade2e82243c325090e3db2922cf6d24873dc438a52418856447291fc4150c6948f61b9923b837203fc0c152398dea48de42b87bb100a479291ac0ef0a2548ce80d86f6a4631ef47b6522f8ce218d2916c1d9033148ae33c91f8a3eb0c648fa522987960dca15ec28b057a0a22913c117022624aa912d17910ad488e28d912ea44300a419e921f8a521b1290ec5ab2315390e28c8e42a437431c66d52198222408a90bc56b0a7933166628164a07b1b1c81e5215870e3dbc80b521390d21bd2908c3af1689483e20f8f42a41b0c6416b520b823a151a904c5030bed390e08b8e42a40f19c431b4e438da6390a8c0d1811da13e5e19281171f2e3b42902c431049e18ea6aacd4b1ab21c446aa520390b24082900c117147147fe0d880c6a3fb044c08b8920a3f7090c31d51f9848618f2505c5690ad6282a5d5c5690ad62eaa8fbc2430c6d47d612182d6a3e707640c951f1822e076469a51ef83b22e328f6c5690ad615545ce51eb836207f28f4c31b05ad479e1db901518b340c438a4c5798ae177c2f28c5887eb07141d483f4a3cb3e2c29b4ca38d9e1b545414c5798ae178c65151e38ad215ac55651e18ad615b44a44e4781ae391a668c0cd19a132fe0e08cbe90cb035c43243bd80ee0ef28efc5251c210ece06983b2a33700dc8cd514d83524532898c5a122612ebe3308bae9e43034479051dd81e2430a867c2f3219d33b601a8cec8b1b147c2c6472981a21ca2148c2e50521213e06d884e909b0364426484b805a212a246c4cd091946e60de91b8a35306f48d4519f806a467a887c5a3221d41fe0df907ea16f0bfc85b51db876a3dfa67ec1b719f921060658840a3930cbc8e451d98e3643aa2c8c1bd0b211d6617b8758a3af011c12851d580ea01dc1c351d389d6474617d80c6a39f1ce476b51cd866a0dc2882c1132209472e36c8712a3930e741c851c7868a1ab429a4fbb9f76015a68bc6c306e9335e197839d0725)) (q (ReplayFast.packedGroup 6 0x24aa2f3c4d709a2179a1b0c05100a60d82323c6610c8d1cae3fa82828a433f64395852125c1517e24c8d02a8bb044c7a8527f8b8a49fc2cb545b82660592a2cc37106ea0a2c1e2831f0f39417e06a905f00b5515e17f91b4a8ab14647c9861f2035514e2278eb7263d514626684f4a89f012c12846f98e361be2a26c6e50dfd512e3608636a89309940634d5b8abe356aa23d36b06a143a68748716a88b138c24f54438d861af42a949338ae615ac499544194d615b449b53ab8d964eaa410c5bd02ee3f2c410543f8a26124c263543d851e3c8aa1dc1e928730f1c1f742b187420ac2a1bc3192365481e3059206a86b12742cb54338d2626baa18c70d0bf950be0259384a85b1c6c37d53eb8ab24fac7c44aff8db62bfa6d4c6db1b523dfa009c3fd007e004a7e3c1b51f8d1d5e0278756a857037418684f5285320043db5427805e03e40c580d302ee4eb402c5425835a150c970508381d6070c841542380fe0bdc063542188ea32caa0fc0f9033a05da110c2a504421a1aa0ec5e103460ecaa0dc0ff2351506607284d9096e025c00d849ea82f19ec6c754158cf6504e30591f6a823182c34453fba7f61f82a07ce3506b239daa06cf3321fa4142a05c6d3221550263088d96a80f1b646d49018a80b3dc47995403a3b650068ae937ca7ff0eac9fb53fd89161a1a9fdc7cd27ed40ee0b8903aa7f3045c7b653f7864e0e0a9fac6970e794fce06981df201601629f8c16920294fbe08b853ca7db1b0435c8374a113422402d53eb9f06215a6bdc39f1af54f9e6cb829f2559470e1d28f8c8e63081439891c2a3eb0e8c8fa52098b4648220a3c14727cd46ce1cf91b2a337033c8cd51dd88f64772676c0cd19d94ea62cf93a8a70f0e749c353e98e361bf26c1c14b1b051ed602887b49ef706747bd493d822224f29f3c19f25c14f96231803300b1001602b800504ad435e03a90d69f0f010c7c352bb8572437c95d53e383a23d829f0c10f1e6541061d29040a7bf18d4955912ca7bb045c79953db874a1c3a9ecc14306660d429ebcf9d1e9f3d3c7994da19b421bca9eac327021e44327b0c51b022214dc7b08f9ca7a70bd48655307a60e4df29e8c06f0266058a967c339066e1824221912d259e3ada9e7cd5319b605246c9486990d244ca9e6c5ab1efd218e7308e151a1a218c71a53cb80f6020426353c980fa02042ce53c79f8a1e5426053c5826e4f0e9c08552a78304dc1ba536f9d6e4dba9dfc12b06e94ef60998e110d863baa9ddc3af0f794ee63ba8fd902514ede30493b58dd6099c960409981be02629d9c6c10d720dca9d8c25f04454ebe1ba837304c60f4a9d6cfcb0e814ac62d285fa929b0ebc4a64b1583860f4a2bac5751629183e307823d0c6d2f769588bdd17f54dfe9bf8b909673492c59c52f9866a4c7a610c6ed25f12fbe6108bee9ffb06d47fe53ab865a41d2921c3af2486405a5b1c5590ade2d8a9d4c5c32055459670c8d11055e39328b1c5a50e2d33068b1916519814e9e2e185faa74b1aa438b53a385523c8a90fc6e9243d4e8603e807f072d4e7e7258e6105563432743ce711d061c44743538581024e129cec1c307254e6e1da83af14894e661d78382a72f3adc89d539589ba17629c9c3ab15054bbe35d92eea7234d1c2da513b8a4a44ea9c7d34708a54e36858859aa7170bbc17a8688a7130bbc1524f21837204f201cc0391e414e1e1978350a70b10140144b398ad615bc59c5383818a0a92970c0f702451046208849e95f70dd41b881bf027915d6970857515f51ef63de8344a65302d499445818f9a21242c08382a0930b9482451eda3da1672824c37d20914e0627384549d5f1b6c757537f96c20eac593537d875e0f7a9bdc32d22750dde1bb836ea6f339dc74d87111d3d4dde07d91a695ff4a444358eae95f72bec2b58afe8e771b3c39d8f88a6b71bac75b86c4966b4d6c59a537581ee067c7eb4eb388064daa65fccbf02b937f67598dfca6e70dd49b8c1030d894dbe376921ea6db18dc360834ea6d70cc419980289d6f0cdc75b4ddd8092377252eca5d0ad229aa76ec1c102c93ade19c80288a1b137428649758ae615ac4ba4e598d9e3b726e9ce591d6e0df46e9473d8d9e1cf29b4c2ff04d91a9e3538534966b2cd41db8af6a6cf39d42f28de897bb16c45ee53658dda14a419c86c49f1f147c2db8f8ea6c716949014ba5974a4d8a853c13306dd2e0e66d90a71a192dae361837096cf2d9c5b5856917052d9e2b7856b16cd4d8e5da856918292e962b7856b17494d6692993590e294d8673b8e6107b637ba9afc3ab12c54d762d3898aa6b70ed49acc3af15d54d5e5be85ab17054d563e3886ea6a70ce41b85351836a0f4a9a7d017075e49325f7c6d117dd480e901917487870f041e1534d8266445a9a2d3450ae2156c5ce534b9346156c5f8492f8ade15cc49749318ab215cc4985349868614ea4d3c9a70ae22ed29a3c6e90cb94d164bc855713114d0e36793418da62fca99fc6cf0daa2c9299ec66115ad4cee38d906aa67302dc05a83d4a66f100c22b5335851642fc14246638cc63072756c71f1d594cce2d291daa6634c841a7532f876a0f72996c0d300b54cae8ae871486c71b642db851f06c61c4a994c0b90bb54c9e28384ff018d412607c9048a37f1ba436286138c2646fa5f2c55917c94c9630a8028a647) (ReplayFast.packedGroup 6 0x56402c484f8e9220044274fbd9f7a4162a81c0d70ead5406274845aa99306fc0a1539b81da42829bfc3fd091d4dc613a83eea6bf0bfca64425b84160d6412d876b02514b960809370802318449ad400f801e0044091876b04ad41ee03b82e50eb51026204907aa5bf070409e400d801a09528dac0d700b5444e06e84f88f570b9c14987ab0d393cd679a8258a09b0aa441f4e739ce64fda0bac129209a05d25acc47723752cd697292de924324842b5892896632cdc5bf8f6114052c76349913e94b322bc8894a4f949e29643498af3963a2e241d58b5894b31a4c529ca5315e60edc5984a53876a0ebc5734a4f94a6291c52783b714b1294e9cd8a4d0756294a10ec5490a9a08724b8c94d26be25c24aad1b5051925364a68954965f2cd49bf4af195e20edc59746478c0a191a690c15102ae05646904f31873e3cc2a7fc56b153615ac08b89f8a883280408b8aa0926724cca2049a99d6e3baa496c139226d245648a8111022626a248ac915022e24b2a7ec8af1a6153ee0a68126a9f3036405054f7836604f2a74c07729d153d63b38ff1052143ce06590f2a9e7128ca7987f90fe6123aa79c4a328a153c606b846d09f241a402c529d809252aa798cf3103760e424a7c1eb0bf525364a6894ea44f489c94e89ce87131b141c4868c9bcf146c6f3858495cb0ebc1da8ae48baf175c9c680c6a9df04140c054ed88ea18d28b4c6d522d12416a6a8904a9d7099c1454085810a045c0cc54e78a32156429b4399810201fc03e839507321c34361859c921b146c0888536920b3974482890d29cd3d5e7688f571d9d2436330890c9fa33f448ed54e7a9ce24429c6c0bf0176020403e938ca9cf02fc010865f29ce513422d54e985ca1ed28b3c6e322cd539e371865f0dfd4e861cd93a09ebb3d742c541498292352a983c327260d539637386fea9c701fc03e83351e61538605e80b30641537e0c681e09aef0e8c6bb4fa980fe01f41ce8fa8a9bb3f143ca84c4a9b700942958d0328e2165aa6cc39f05820bcc1cb81bb018d4b5e014817f25ad535e3058025053e0cf46cb8f491e6213940bf849ea9ab01fc0408f48a9a70a7c1cf91b305aa038c04b54d1871e1b12995c3af26564df2085c32902160d1a9fdc3af27f64df2a67c3010d11533627280b0a07f40fc42054a7a94e2b6aa65c0e7217d52e623194b8a99313a4850517d8cc2267a8b7c6c90d96327e99e8ad2906706d4775462d906645bc355862c98fb035c06a8c7c943703dc092420d840a08341a24a078daa40049484925896e0394a3d491f853e418a297ca1b193e53245038c9f123e045c36586c9227e1b1c494891d122e14cc2978449124a181436886f322fa215c1a188330c5952bea5780c6a9931b2c4a34a1b8d8e1b2c2b981130222273248fc91f0ae6286aa5ccc99009652aa64fcc9f2972018ca5585331909531e233846d1929531610294c385ba095a7ddc1171409327e61694b9193e051450385330d921b1c6478c850cfe18fca55864b0ca201240258c9118d230f462f915701963eea64fca070d9200ac017803d186e38ac6174c5798121a445e14c5598ae31542f085e5193d530625e8cfea97f3fdc04454bd84da0a0aa5dc1ab25c152e65038533191e11dc64253e581ae4f9250dc6c70d96286aa5bc07f296b020434654b383d6302e2e585fa97571c2438181eb038617ea55dc28102c5286e55d86c7022e286a52ec6d51b4128b636586c7155a1b2452e822d1756302a503ca2d140d52c60228dbca9571b246de4a07a9561b24365856f140e1b2c9318117141152be2e49142a9531b242b989990cc252a2a56c56b0ae6264aa54c573133d28b6a5484490d8e52b460e86c90d9652bc5688117145952be365933d022e28d2a56d4ab0cc252b43648a2ea95b1b24365811715a552ae3638a390d8e1b2c08b8adaa9531b2c55c8117143126162b98984a94f044c4d154a58e121c0ca51c50903e2180248fc6cb127e045c48f54a18c221a22a4fce391b2a0d6473d549d83624212a4dc6750511415606a9054a933039c0fc536fa6de00a29e9c4eb27a5525e37386faa73b06f49ce44118a4a10420f1c5e303c5525602780d50ebb0b6c3ae54918b5645d280ec6d9203a1c5a3f6c59f0305108e1fe848f0fda108a04cc04101314ba62b592e89ea73d0428c8f52920f0edc1958380915f524445789069e6f0ad40678f36a92715ac80d54918322241aa47c2e904b12dae35d8b6aa91b032c02d521189b611623e5cecf07561f2a8a0c26705093f468ae912899ef45042fb4cf196ea48445f9490799ee062c67848af831e369a44cc907113208b445741e7819a06448cf8fd103cd522e3c587b2810f00b4043548981f6048aa43d0dd054952162718593229d520e0dd838d0be53c9e0168f26a90315fc0c1547f85560b6c184547da1ba332aa3dc4d90a1d51e623a91bca8ef00b402c5475816a030c287547386560e0aa38c1bd030151be0e08140a8db3f2c3c346318c62513a3b4c20705521da2188c2db062151ae25e8ce0a8d312d42874f138dce459a0ffc0e7036607fa758c0db1e2537e66fc8eb09e4303fc790546781ce07faa32c4e10816116a3cfc64322ae1e7c41d8668a8c716c44b3c96703b6076448f496792ce074c4fa5461a8c22e144b881d314055186a308a2b03a2265aa30c1db03b2)))) (q (q (q (ReplayFast.packedGroup 6 0x20bc121863b082a14d43568a9f151e2b7454d927727312a6e2d285c315364abc2f48a9503b226fa54dca8b153645c45674fe18c1618dc7e18fe0abaf045c4fd4f779eee4fbaad3ca2f15a64a1460c528d883a54e2930c1d9260d2bce9468a3294a7294c57951438e0e0e9434891430b8628bc5698c09250e43ac60c51438d221284292870d27920e941cf902b0b2e17fc78b94430aa644dc20584e12b4e1b3479591430d2e28bc5aa8ad318362c6c08b9244a2870e7c2ff8f1702d20e941d1870d0e0e1a2414c95d722864982aebc169036217ec930ca8d145e2e1c5698c09183607649fd4b578d22306a5a6c3af27ed2a365468b4d13d24a1c5ab4fefa4c228ba3b5d473070252243b58feea9930404a645245876e4912abdd57b0b39575608281868a8b147c2db8544aa1f2f7460354df833a537a4b8c0ef12e115e60ed8578a84f0674a1354fb85d2543aa6dc19f29f54a6e36c929a892b1254a6d547f819e51fa323c6d10c8d525603b9494aba7035482c527f8b3e49fa977c6bf25dd55a63599568aba303c4ad452cd81e2106a318c60b2599085e10b8630a8ef032ca3b548d805a52320ffc15b03fd3f1e1798fc6a84b052ca12541f8316507a5f7c6ef17dd573e38d9208831306e40c4537b81ca53026c1c0f71b054dce19c9372a637134498d52ef8a564bba432c15910c9383600b8e0ca68b1b2c9bd4bef8d9e2fba4b9c973268944662d191188c2b0cdc30a55cda3324b828dec5b5237a1312ae5c66124914746343868d09d247424aac955051557260708cfeab8f038404b54df819a537aa44c1a5291104860f483ee801b3f64806800d0241021e1558086886f012420284b9086d51a626c9468ab8b06ec84943e987ca0fa43874d178d76345aab4c6b90d8255a2acbc5a30a0610ac26050258e3a565a663ccc7198915e69be90250af1570e3e3835cab831f34a39520b9a7a122228bc517241654f2adfc1d91fa156f633c86fea2bb457438b52e38cf64b8a8fcc42b0cf647e2abfc67b2afd56ee133836eab731b2477355b78b4636ca4b8c4df12e1473e08891cf29cd56d60e88ed72b6740949be525182e20ebcabe48118db214642a2881124a156c667b850f0bed56be08b8192ab5b30140b88a3aab57301c0b88a3c9fab01cc02780cb1fa956a626f8512ab4f1b1c37284110d89262e2b9898aab4b1a3434395a385f61a8a4b9c56f0ae615644b94fc980ee3f229b3d3671ced56861938348ab3f1694708559d8cf245aaacdcddb1afe0534664559985fa09b2acbc3a1069e1af437e4f799ef20d72acac3351c914d262928e1ea05f20149a4884886870d0c9cc80f91e464e6481790728d4b180c35291150d11564ea9595918d7e517a2bcc5791f11563e6d4886d10e61eec3e687e71e664df477493989ecf3d9c7c4558daa461972ac5c55f232156261d79018ab0f0c7c1fc5585833e0782ac1c1551d61509e0a99426ab03181436e86aeaa53182ca9595152262011c16295289df319ec77c557f885618f2abecf991f4721b43e688171f4555ee0c08187037a165a9bfc4d526fd55e614b84528beb02dc2fa4e038046009c9738e03087155de070809aaaeb01247e046a78d4e1bd289ec71f227955ce07391348ed303641ed837d0ed155c626c849eaadf3f142a586110d8955b62a78e6caad7097c98f5371a6e20dba7d2c1ef1f494eae13183c5214d4d6e09986ed04ce3e847728375214e1adc36083c7089e4c049ad81f300c60592935c39f053e535c9355325865a4eac9925569852e115aab3c1fb1bdd5596365936b0d893e8637482671f42429c09992f90d861adc36085531e1e139c0e1844f018e4d6c17980632aaa0a0a86dc5ab21b6161aab1c68d05aa13948a8556197ba30525d3cba70cc6199c3328c168cc7198c60c555f80de19d4146555d804e0a9417d91b6aab71864a9553df853e0e7c16a52e3a7be4aac6e0912d25c53dc69488f7124a548a60978335245155661d08354aaaf0cb472454b38e0e1c34a5955558086058aaa9c32d263d554673d8e4d06fa371aaa7c6cf1809553608881131389552e08881131395552608881131385551e2b99546a193020427190c8aa8f156c2b68be2aa8b140c1005543977a1a445fe55418b4e2fcaa9fcbf9261a30129e7c39b07e54c5e98b953d0dda3bac2a98335067206f476f5317a62e0dcc3759464a62f0cd419c81869a4726044d14cb9a79e4c5c691815719714c5e0a8814b196126062b5931692fb25f42b58980aa7b1aec3618372aa770e6c0c052998e3a45ac94c827707e154e608b8f9b0a794f6e36593daaa6f3dc47bf553586be150c7bf5533920e4054149902fa05e05daa98c41527d554be0e185d8aa5b0a7c346552b89321a32a94c09501ca3d1aa93c7052a4b13047f684c6aa471b0435c8370aa43090c90350cd899e06bc3f84971860243324a6c94d12e20ed41db8956aa3f03dc398c3590e6121e606d8878975f0e847c64ba7974e2ebc5d8551d8d461394346551b966a354aa8cc49319d1545e063802108a95456305863aaa27192c15991bb0cfe103c31d4b5988062d62809c0f12025544632c86a29a5b0f646964fbd9f7a048a22dc2ff0cb209b422d83570a7e04a2a87c35904a9196e32a865b0d8954364009112aa1741a488955098bbe133ca78501385ea404aa83c0d32a0b) (ReplayFast.packedGroup 6 0x144407280eb0a9e0e941ab82a708923ce40b28b0712fe348442245d795de153c1a1844115de173c1cf843d0dda149438693c90746175c1208eb7275d175e3868aef0b86173c2e691ef05660d0c2eb848919c201b45b945d78e1a2bbc2e185cf0b9a47bc1a18441056610ec02480452bb60b42159c34315de173c2e685c3073e10f4386870b1eee126415f82b3142e13048d18479058e0b34048868b050e0bfc2eb4a17887a149438693c915de170c2e685cf0686126415f82b31dea14143cc8a16856712641594a8d8ada304250bd13104c60b3414342b38e1a0acc23d84c0857f0afc77f868a868710f4292870d07460e7c5778a17215e3f14546864b0cbe0e942d285c327e20c8c38390eb00561c2ca2f94a1051e2c9c1a191eb15664e9c8184b2796ce2ab45d28b39178a15a45cb4a8d887a14941d1839f15de285c38390eb074a170c2d2802b28be3f845938b93151a2f2c5e08bcd16de15a493b4b27964e2f0c2b58bd2a7e33f1438592618c2244ea50bc5cf0dda1c2ca77913b052e18449c04a1593ca27cc4e08a17142a0c9c93053bb883e54e27bbc5250c22517ca77913a96e70b4414c85d695672f2c5e28a1516e62acc5cb841f1eee4ada9d3d23124c31b3c93b910d022e279292dca8724ee2ad21a1c5c306862f5e50a8bc79566045ca024343a0620d0c92d8a868687170c2d283430c122f4437a885510be3b644179171178e4adc50b43438b861694292857f26ca44ecabd83231f86197c8f586f717ae215c42a8861044a1eec3e688051db21f9c31d8347068610549f78a16a4b74a144f25231978e4a1c50b51eb952e2a1c55a8ab3075e21a25ebc32323d62f5c5e28b41142a2dcc0ec93baa3d70c8c9195031952e4a144f9502ba4b62d32564cac9138e076454e4f4f8e16196c1bc4b27a6262ac459f953914252c1e4bf8ab12a9648e45e94aef887a14941cf870d205617fc89b4aeb89ae5732571c52523d607f42e78598959f56cc7c44aaf9e9e56ba4eac60b10a719e48fb471993de4a1c5b046cd822e044c48c443d80560e941cf83a30e1a1c1c21e86cd1666214c5678a8713ca045c94f927d0e322cf2429c7070e1a40c442989d193d6045c5474853969e2d7c4f5929f151d1b3621e86cd073e0e8c386802b074a214c5c789d5076e2a5c4f989d1022e1694a9b8f3293ab1b348fc839f0e1a1b34a908491092a1152429c39f0e1a10f4429853f0afe1b341d589d10b4a29dc2e189d5182529de1d5832b2b1e476a4eac70d073e1b3421e83ab10a627442d2853f054e27548ed886d10de21cc3dd87c70fce578a4eaca3b03b2045c91849d18a4a40ac2cb81690bfe401c2a98f17044a102c2708f2b0c7611dc31b4853887a0eac386839f00560e944e88853156a270455781d90b4a44a481587e102d25702429c39f074a00ac366843d13a21c34292849513aa16942cb91f910a5275656e95bf139527463868707156240c4565443d874a29fc1d1839f074a00ac36692610e0e27544e89287087a2baa4eac3a3073e0e9401586cd24c21c1c4ea89e1250e10f459349d587462bd41d1839f074a00ac93089d50a4a27740ec93fb02d2517a4eacb0715de29dc4ea8b4315c54986386870724c22c1c5778a7713aa2b8c58181170b8617ec0e29306a4c31c343838b132063125466185c30bee140c42946cd80560e941cf83a30e1a1b325a1c11724c12b3e50b8ab516862c1c08b832507560d1c3dc87bb200a1f849ff83df02d207649d48bc6955f476cadf886d155e1f349f893a88e3307149d346cd8d9a2e3c5ea8b250a4a3ed4a2f8c1314762d7c56e816903b2045c9ff8d9b03251b3629286cd16662dc457a83b728be387c0b485a5202a40c47bf46cd8a4a1c642d2902b0b2e05a42ff85531e2e1b3437486e52b960ed456787b92bc12b3e76c90050e2a2b3c34b9173167d572e58d89dd15d229fc58f8b23022e572a38cc71910da1eec3e695df2bc31264af055e3864a0ed4757916107be3d141a38fe5828e036416e876d9fca1db2af0cb0514264fe455855df8a4a16746618169159e2a3c57489eb169e045c94f4acf969a2b3a38cd1db160a2ba41d787170e32126436b869719d22c7aaedc2bf051950165598a1516822dcc5e2926117ad4a3617482e51c4947be18a831b0bad450e29293c90c164e5a79fc99312da07644934ef7982247bc51c48538a4a40ac2ff88528f233b3413682ff282100ae8a1802b0e0e10f6372843c8057450c1cf802b1dee1e445ae856f282a2cea77bc3a5073e1c34383852515b615bc2b58aab15964ea42e185f70bfe3bdc23d87728f2300ac8a184a107461c34383879114722e3408b8c23260e07140ec93a718211e4629283a30e1a1c1c2b58f3f282a1e449234f3f8b4a170c5c08a291826045c54dd40522e11e4693f95b080572a6c1cf802b16ba4a144f5402babb62a6c0158bb1251a28e2015d5db1536450c34884a1073e0e8c38682a70486481c3058fe10cbe0c9c292863b1e7e4b9cabd938500564a1491989ff146a28ec36883af24961cdc16d879086870c9c9cc83432bbb062c9be4343864e0ebc9cc903322e206a41a155dba82a450aaecc4152a714abe87e834895370e9456d9143282a2a6a93bc3af24252b3e80a8a7e9537450c1d2860b09420e7c1d1870d1fc2197c37b885710aa217c3e688051db2)) (q (ReplayFast.packedGroup 6 0xb1c166845b034e15442df87310522395c3668d848e63388c6be86cd8b06134c8cc94888523051429f820705221e947ec94891b2516fe72a8e211b3a081ca7a94888aa314fc0ad8e8b05be069c66d804f01aa3a6c03a858309a64c4222dceb51d56394c0d4858309a616f441188251fb25254a448ce31e3a3662180c3011ced0d0e2c184d30b790c06009817502d200ac1cf83a3277a0c0474d90e10b0600dc4f3430186860c047454379846e0904014430180261c1c0ba802b0e16154418086c11dfa4824ab743018e0e1c344a78cf706010d0e38380130e1a05d44a78cf700563c5c180ce8b04b71c1c7ed840b1dfa482414c86890d421e520bac1751a1a004c2f78def033a17242e585a5028a17741cf83a3054e01ec16580e5018e0b640b08133079e4d84ab680d90612522c0f24037868600dc50141758bde004c2ee817484031bb47e789a882eb05141538def031a067466880351aa505b605e83d2806f0edc4e940138026153c01b4129aa92045c4a04037873e00ac00985cb030a05d41d1870d0e0e00dc78783d31bca07dc180860121ca50643454037873e00ac00985cb030a17241d2816d02ea14fc1d1870d0e161c1c15380370c0207148d780c901ce03840768caf04b634bc6928d4904020b7c69f83590eda04a212dc21d075e045c54c8f611275087608886cd127108063858d2f1a4a35246b18cb519d6069c02882df005a2c9c6b08201238221046b4874f1fb20874205845a84031284257914f1abd00de1cf802b030a3bcc872807b28320b1c16682cb26f60394063803705fe1a2a01bc037040236b46b88dcd1b761d4c6da420180ea062c07c8d791bf638046ec8dff1bc201441fe803b0e6100de69a8d2f1aba34e46a287691a91004e1d2816d02ea00ac29f839f07461c3438382a7160e17dc2fd81c70bea030c0d981b5006e080403a825b1b3232bc02880fb2912506416382cd26f63ca47558e531c3a3aa4103801284b70e8c1cf816d160e1c1c38685f70bf617d40e380c3036606d415383a5005605d401b82011e2e510c4a683570dda0de4a88825b1aca063c68d94190d0d096e015853f0e2235a46d2818f01ee286c68f876728320b1c7e58ec11cb60df48a64201a88637446e68711129a3754376951106f100de01b81111a5d00de38687070bf6071c0d981b5033617dc29f820102e255246ae83af153243ac01b420182223574692820101f62cb40bc83b5277108066b28d250e22160c6b48d610d063bf424b94191a8a140ca6e82e50c7e196412d8d3e82db05d42ee802b0a7e0e941cf83a30e1a1c1c486816d160e17dc2fd81c7038a066c0d981b5288608040878b311a5e35746928d650b7e2d2c2c18877247235844058b611dfa125ca0c87c10dca1be4ae794dd1eda19441bc8aec8b7f0eac0b88129232e16fa100c99112d2258a0b6c90d02ea00ac1d2839f0746172c0c2820102da232c4c88171244e34ba465c1d1021e2dfc0b88d2e82db05b46f7420182da0e7c486817507462cdc4b181d1021e34d20b6c02b073e172c0c285a5121a05d41d283a30e1a1c2c15381c50bea17bc8d783d30192039c07080ed0402232c4b18b4b021e25bc0b68d63196a32bc6758d49005a0b7c6f38b278962133442d496f83261dfc3bd8f4d1eb23e2a100c5ef038a489c6b18ceb27ae54e4258841504022efa486c17500560e941cf83a315462b1c4a593e3152505d61d2839f074605d44e789bb137a24348ec89cc921b1c34383890c838f33dc845417580560e941cf870712de2c9c2d281750752071c90990eb13d9071e593839f074a00ac4b785a5038e49dc38390eb1471071e1d1802b038e249a0bac39f00562c9c1d183a512de249c2e581850a7e2ce42a781749673071c1d78e76964f1c1c385870d07460e7c1d2802b12de249c5838cf70bf607148d781b3036a14fc0ba8b27038f27dc08981c6964f044c983417593c61b346928d5d1a5e0ed40ba496f944627bc4b4d227038d2436567927707730714958417381b205ca0e7cac727c6252a0e3cf9b10ed05ce1c1838102e6081c7f94037964e00dc5be94a714ae23744b781710a3624347b088031016071c0e78f59200a1e0c3e0858b0b0e4fdc6cf95a109a60ee42569188806f2c9c3678b3912d221ec4ab81710a36045c29b880310163b647ac90050f061f042c585871dc64fdc7ce8d9f2b4216ec1dc84ad006e033442d4b39821e48e2593c9f7140226f4811891a960f1c34385870719ee17ec0d891ae95df4e4c5494ab3950a405453a4a8789ae0b840d181d50e4925967a68964942f25941d78a15a74a4e624b2d4411e662a82422cde505a1175e1d59472887b498c56d4343875e0eac4f042b393e215a44fc402b887a0d0c789834315de170c2d2839f00560e941d182b30bae21145eb844917a228544b2856b16d9259632f86f310aa3b644b29171246128562b58b3c92cb2a1c8b88ab4908b2f5c4b28b6d108a2cf24b2c65f23d64a1c50a45d785660d0c57785cf0b8616941cf843d0056149438693c9074a0e8c38585d70c1e2acc4b2844102661bb48a193af2aaa512a4b2c96512fa15cc5eb4965942a2f1c5e886f510ae217c3dd882f142e2cac4b293e1152d2ace88e9035067244b250bc845256e2cf2422d25b24ee48c22ebc2b306862bbc2e685c3087a00ac1d185d719fa) (ReplayFast.packedGroup 6 0xf3c1808d4a838f1b541da8aef16960c9428d8f6d1ff21ee43df865f0e5e2024301861d0a7648fc5294173857e0e94032802b002647640b9839f15d105ce383870d05220ebc1c185a507fe05cc54d89df161a05c40e38b4c82e70ebc1ff85dd02e50ffe53c89b9034a2a020b9c117064e0ebc4eb888110fe277c36791710ae6146c086811910da21bc43988370f761f3440b87e7068a16149be903307fe05ca1c1c7070e1a17ec0e2838314fe045c4ee4383875e4c1c53c89b9150205c47ce86cf0ef63b647ac90050e2a0e0c1c286970d5a0a3c2c5848b0d150a4658789e115060a440b88f330f721efc7ac8781032607142fd85a51f010a5619587bb0f9a0d1ca39817111ed071e3e887d3103621cc92e858682df172c4964065852a071c38390eb02de0afc01583a50746019442285a50df24df40e287528df31f843ef87bb0f9a3b648b88a1714720d0e0b88117158901961d1839f038e52cc1d2802b026605bc0b086f902c6071444883430d82510c2e48065018d23de08b8ac6852b071c3a983a5005605bc49e81c5052a28ea45ac56f1419224644888f7121a22d249ec1c70ea605bc15f88450e0e43ac2d2802b074a0714464c3af260e0f7c3f087df0efa3b647cc8730908b0e7c0e394b302660e8ca2183428e632b147ce89cc852b2b7419383470f7e1e0442241c782de0afc009802b074a0e8c386870710660a5446481c70b4a1cc4495857314791cc649e89910e62252a49ec1d10ae6301c4868ade91930e949134295874a00ac00982bf02de20cc14a94a7119216941d78f9910e61f9c9be8155124e04a40c5957c919705c409448c987461c3438381c6852b05bc15f83a5074600ac00988330e1a1c1c46485a5038f17ec0e38139052923261d7893d119215cc46548c9958a27344a481d1119124f654d893d1252263c0b8851b1ebe2d3249eca9b260e074451c48cb922e06944a048c9875e05c47ce877b1db2401450a48459f3a3012419c70721d505be38390eb073e23240b742d18d821afc09b810885972cfc3488b5485870b2c1a5416f8e1a1c1c0b785cb027217ec14ad443106505be383870d0746211400981c7073e00ac0c282bf074a1c2c153893d043a34a403a88cb1962013c0b786011aa246bc06b846d1e1e03840768d4b19d6351c0d382df005a2c9c6a782d10586350414a87a5201201642a78cb885a3351c02782a705a21a0c98d8d5882df013c03a839f074a24f410e85ef1a6207540e8818d12c2256c675856f02de506416382cd26f6353c6a08d371a9a0ff4103803f2111232e1d2839f0056061410e8d291196255c0208ceb031a34c24abc70d0e0e18040758fb8927b24642b989ec91971c3438580e7235d21161cf83a3296604cc37c83430d82510c3a985c9018e058c032c065081647423a9c13302c11be6386870703e21804075945a8687392498f82fd07a50afe00983430e1a1c1c2fd85f700560e941cf83a30e160a9c5bd82bf160e071c06181b328863c5c42286f90ea6140c46547538ea605c449e8d288df31b9437c829708f619cc3ca484592ae15cc2b88a57108a2ca215fd1d907460e7c1d2802b00260d0c5bd870d0e0e17ec0e282a7057e1d4c4b18a57154251049eb49638ade2ca454a890d82e21fae08b8aae857f00ac1a1870d0e0e17ec904890d02b6112415f45018d4233a215fc7070e1a17dc2fd850119ee00ac4868efd21c6428414c82bf0d164d7c3f5460f8c1e4bc249cc47b29d92436383870d0bee140478b88cb88923bf4ad2484588f61be2412d30516c91da69828b2886870e8c0158b7b0a360d0a2a8c28f0d2e1a221a1c343074a0e8c2d285508ea728042b789f08aa327fc54f81710aa11cc60b8851b25ee3cca366c1710a36116a2a8c587022e399c40c445b9ebe51ca1a1c39f07462cca0d2c1712af9017e049842d2a89004e1a1801329661c1c386805f0bee18042e481f1034a0e8c1cf802b030a04cc0b1855108b516fea9e82fd1a2d154605e80650816080620791d080cb04cc1cf83a3040255540328041270209ac1b78fc71089116e0f883d3018e429c03f890504f2374a100c0bd1d6e08021a1cd5306030e941cf89d0834b004c02f839f00560e941d182a723b20692165ca93022e27ba148ca83022e278212dc04b0c6638aa0d2c70729660f3c3868601038a17dc2d28185034a096c4f18ae1150a3e5c52b425b95d23f445498b611f2e27ba0d2c1c5034a096c1d5901f1b9a500cad5425b834a096c58789e102e2371212dd277075e277c58681711b9906960d28af915ee274c53a86cf064e045c88641a59b8a39dc01b83b702e22dfa0bac0372131017e1cf802b002652cc0c28dc500be398438380130e1a05d42fd81a502b605a40a282cb054e43845c141a58522017c00987070e1a05d44a78cf702d205142ee802b0a7e3c5c67c825b034a0c5426d81450bba14fc063890515763b1c6b38da31d7e160c26995cc8523017c00987070e1a05d44a785fb19ee05142ee802b0a7e0e7c1d183431e2e096c7e381a59cda39a41808d8880bf004c383870d02ea253c2fd8cf702d21774015839f07460a441a18f17034a136c12d913507a60bf402f434382660f3a0d2cd930a7e05140d294890ede20a41a18e9a860306a4366429180261c3438381750bf605142ee802b0a7e0e8c15383012832))) (q (q (ReplayFast.packedGroup 6 0xb346b58db71b5e03dc092803b040e027a08ac233026605741cf802b057e051400986ef074a073455683a3060205cc29f82a71aea369c07b81250ece1d8c3c7811b07520e040b888af15322a941669147022a199c11a8dd6870307341d280130dde2ab41d189bd137e0d0c8a3411b9aea03dc6d38de906de0df41388de31bae0b1c01d94fd02350afeaea8185037639220e7c6f710ae1df44028817235a346487a84150952122c5518ab51ada020c2634129839a00ac1d28381039e04a44e141cf874a004c0e6838107c200ac18086ef0746478422d893b122e0afc0e7445b839a0e94377801307020f848f08301074604444de83ff857e273a1f0d54d12850e069e88232852b15ac55e4233839a05cc1d289b9005629e41d1801314ea29ec0ec830102e215ac28d90db1505082637695d5030a48ec06181bb1e9e11520e6c3a30056073408b89f70a36004c1d294ff04120c041938233044a0a5432f86f707c2215a14ac63d22f618dc20a89fd0c061b4442342338746073408b8013074a53fc1808f67140508260e68173002600ac1d283a329fe045c08995d713f227dc4e9891b0a360e0c9e889f0839b045c0e6856b002608cc0b989d927a247f20e6c301064e004c01582a7039a0a544448a2b075e1b3c56792771f1216e47b3902b033a215c43087cd0b021f9c1c0820920660b6c06c8fc8852b0c040158013039a0afc51d41cd864e22144438a1d14460ebc56792771f1216cc81581cd03ba215c43080f908b605da119c301064e00ac1198295022e04341ff83af159e49dc7c485b320560afc0e681dd10ae218403a8177110a116e3e687e71fa60e043ae903287ff2834511851b070628cc1ff86652a4228da1ffc6f72466215c11283e1900a46b420a95148707199c8c992a486ff0b446e043438cca28d4a908fee857f16ac93b429580263eec119802b06020c9c08b8a1d052a1bdc42b8805235a48cc20a82250c56545451242958cce19945129521144d08ce009856b0ade3eea105c113022e249a0e3cfbf152505ce1cf83a513a2004c1d18173074a53fc01583a302e61b541d281c713ee26f428d901b1f261bd411286230c06215c4fd88051ffe18ea0e3c117153d05ce19586d50a7e0a9c1d581c71da2407c7aa885710aa051c3e687c30ece05cc76741c787560cac36a80130a7e0e94153820b0f9a3b3ca3981c706561b541d5820b0f9a51cc7bd8ecf0dde05540c5892104660d7c3e387e307ba036416d830d0f5e1ecc7e5878b0a66507c97481e08467071407c80770f76014408e81471dd2057c3b3878f00de14cc55692910076081c11987270c46148c817420b87560cac36a87c50fc20d741af83df1fca0f720e3c3df21de1f8c0a594890f8e1d9c0b9c35d1fe20196171820b0525004e015853f074a0e7c1d182a70bba004c15f806523b205cc0e3832b07560e0c1a186d506fe0a5437c87bb0f9a4a447679473040e03e47bd83e107fe29dc41080af2a650ffe1d586f90f764a443e68ecf040e1b5438687070a3614cc81783ff038a17ec2d294f922c10ffe36a83ab265629747e884d70c821eaa14ac7070e1a0d0c1d583cf052a288c45a92270a3614cca5981852b5a116c6e485a508ea17da14ac53f06fe1b541d5829511ee1f143f0885702e22b341ee86f3200e094c181865f044a0a121bfc3ab0e1a1c1c1ff837f139e2b1c0b886cd28e616943e685fb0fc249521bfc65f0daa0eac2ee86f90f9a3b3ca39828f07c2270c2b7851b137e0dfc301861d138e18d47a49411084e10ac272849e87c30cac36a8f7b02e2062caa4932b1fa22bac877434387561c1c38683cf0a7e529ca59818506862b7c56289cd115a1b6c08a81710d9a14cc80a85a50b7616e46e487d30f9a17dc2fd8eed26f621cc3f081c51b9633cc9ac83e1095a033c170885a86870d0c08b8a3c8687529c0a283ab06561b6c398937d27f63f443f087df06861f3476c8a211d9e160414786a48e630eac19585dd038a17ec2d291db22c236a443680d9033e051c3e68fd928e61e241a181e0870705cc15f81c707560cac383870d073e004c03291d9005614fc1d283830e620d1c3dc87bb1db21f0c80287e11d9e51cc8ea95ab0db64c1c9ac91db1d5e40cc26b82e7029e4dda398cadf158a27340b890150fa21f4c3c088730e620ee48ed438382e60afc0e383ab065600ac383870d0026476429f83a5054e1b5414883ff07062b7437c87cd28e620dc0e2937d2656232487787e30b4a04743e385f71e2e0d7422489390c864cf45684837920a0eac195853f0bf618042d285cb1dc223248b08da905b203640a7876d8eda522237cc70d0e0e1f8443683df077245c21ffc6d50756297437981c510ae21542fd87cd1db21694a399171139e05c45634383854e14fc00982bf02e6071c14883830daa0eac19587070e1a0e941ff857b0cce1be441b91710b4a17ec0e2937d21de1f843f187cd0f8e1dac1ae483795aa548456c46f9865621b443787cd0f8e0d743b5835e87ff0a9c29f8013057e05cc0e38291074a2aaa1c1c3a50cca2aaa148c6d507560cac87883470f721eec3e190050fc22b34a3983df07ba0b747bd80fb029e03643b68122838f0afc0b987070e1a0e7c1d291d90746019418083830056071c148438396c22a4493e8f6d038a1ee42fd8ed926650a461d18065073e) (ReplayFast.packedGroup 6 0x26ea501c5a327b5280637990210daa2c024fec69f0d42031a4fcc69f09c233a24fbc5b519d127c61918e48832b06542c549ef860646ca18ac315212127b605b8f0493cf06cc0a049e38172030c0fb44ab8956278c25384a31a0d278e73e84af1a1112ae6858e89095639fa4efc6c32af1275e18f90968e73456c39c958a939b3c841b949c9865e41024e2c5a31321270e40494e6937f0744087916c8be717cc2cd48478c3a1894423418782e2061a4dec7c12b0126ee5d489b98d26296a4c8cb950d222ea24c7c29f255a54b21c6c96f071a517a4b7c4992a561a2c3088fb292d3387c35f85a1093254aca41859a85671db4a1a8028839b0acc0e64965a5ca04f2126c24d26d9258e38f81f307e5256e2d18eac92af044c885494b8ae64a124a1c0fb127925062bf849e927b15fc0bb493b848e505a49cc3252209246e2158630921b034c06a904491ef503c6c948dda2e61afc70f48c98ab23d0245ac2a3072d22be362838f290d22b653686951791228e343868d05f6521a450c6971ee1224637295bc91131b249659220910f15ac2ac8a609083129c420423184623382442c07d23fd22064408d0b01ba3402440c0cf01a2397a43fc7030e160fe243ec7070bf5216e70485e51d8909a623c8045080609e4138826910b6115405f80c51c0609b242dc479008a100c13c82710ca9211600982d68cab45ec21c426988f201141348071008a11e412f840304ce455499b852927023842134c40308f20114a5580b301723adc22a845304d219543d9483796c6155c5bb483382e24c3a412c0bb1f520f4a403c39f07211ece610936e8f5f551c691478f8d8a1db6296852b00511da60da81fc8ec7134427c475d835653a2398c601036e17da38cc60b0a02569237dd52d09ca365a37cc60b23f503ce0f880f28d9b3b4c608855517e11a969438adc8c83507c9d683008c7b186414e86888c6f05447de46239d9a1a220a4c14919a516ee1cf829f05a516ce1d291228b0f06ac1ac91c529f5160603f91d28af300c4723438b83760e2ca774175816a030c289403782ea00dc4f7453b97be3032291cf4725da387a254ced11db6494a22dd3811e2d108e2118e050bbe381a211c5e11c0d0ffe022843a87c314942a943bd974e19fc74e4383a6262f221c0c2f9299d0dfe15583bc86fb552c4938117128d0d0e2a785f6860300bc069815300ad0b960a58e92859b03c428942b38a7e37f45d1856112f1077614f9410839b37f44c48b9d0aee2f8a0b9c6bd0d82197208ac4c52362130204fc6930d22297a015c29d0c324ec2009c833013e28e4009809f005620cc0e681dd073e05cc5a88bfb02e2045c9ee87b90f7e40143c0811482e700ac419809f180620cc04f839f02e605c45ae417383ba045c0e681d9013e00ac419839f2b5e1dfc3bd8f4d100e3d6415990f50e3205ccad042b3a7ba2d2214acf7907bd073e0fd8d30839b004c1d18b8100560e8c0ee809f073e1c1c0e68b7d13ee2cb40e78b79104a15a49dd41cf839a00ac1d18707073e027c5be8b2d13ee077497e8b650ad2576491541cd80260e8c0ee839f0e0e07342b481cf0dca1bec3b481d70cfa0aca0ebc171121a4f742f0931d0f71073e04f801300560e941d182a714ae28040b881cf1f02259440c41cd83ba027c1d283a3054e07344198a5702e228020e6c70721d6146c52b8a0111ba51040e6887727ee0e1c401880b05ca3d643c187c10b0e56bcad085a90b5a075c1038fc8846b43f443b423383a608ca0eec70721d60772119c56d1ec1082654c89bd02e22a120eec3a5013e2b6a0e7d357172107363e787d1100e1e0440d88772b5e17847c041879eda3dbc2eb41738a3621dc7c08d190a7615a42d484a90c5600fc2114115969a47cc60a409f82e6004c1d18b81022a027c0c38f330f724014009802b145207340b88bf8839b2d3460941c7a3363f7c7f44187873e004c5a78173822a027c94041298d523d42092c691167d045604f801300560e941cf83a3022a04945458a85151207642b58dcf038d04961d280131596045401583a50746049454c81d900260a545678ac6824b04541d283a3013e05c409481250ad621dc7ad8f80824b076409241299f3a1dfc403811a824b16ac551411b8ad621da08ac013074a27142b583a5002627141cf89bb074626f429f82a7022a26e41d5832b1da2407c7aa885710c2076c0ee87cd0fce3b3ca3983dd05b61db208ac115074a0e7c4dd83a3137a2b3c4e74115874a004c4e283a3137a07140ed89170266045488b89be822b0e9400983a30056270c04f88771012217c7cf89c92a422b243339133139d027e009802b074a07341d183010e1a027c48288a3114221f42b58171039d027e119801300560e940e683010dde0e7c1d18129155a049404f81fb07c204544658dad03a6076449d4115874a0e8c4de89170af2273a04fc129022a071404f411584660e7c015812500261bbc1d281cd155a0e8c18081151b8a43840b882c71532046c725837d228d04960c38107004a082208dcaa50cce199455f9521158104560e683a500261bbc556802b06020e8c4de89c507fe270a04fc39f005608cc15f8133028a07341d2812900261bbc55681730a7e05740318115013e26fc4e289c30a360e0c1a189c70dee090c42b8805235a10541bf863a813f0a9c457818b058e)) (q (ReplayFast.packedGroup 6 0x14e45d789ca8a73187c29c8567124d14e630f81730a72249a30fc329039605cc3338ab514110ca61948a188bcf044c4ab4329839605cc1948fef0bce272c5448aa08bcf249c2b385388abf1eec19390170c3e212229cc51902261b4c8c88857100a14e49124547a322215c4028aa486532a6c7f741cb82e6198439c8c0f17da1b4c2af81cb133e0ca44c08908865305cc33087391469072e0b986610e72303c5f6873d171624240b98661146a05142af86d312160d5c28c8117155e41445ad8803101620149458ed9101a1e0c4158169032e56bc60f80cd039616c4825929b108e151c17685e706521ed239ec1730cc21ce460786ef174e2fb451a806f0abe1b4c333873c92134cf48e1869314dd1cf60a289091216243239cc1730cce1ce45d0826717362ecc32f873c9303043c4ab496d9572470c3498a6292af189c91247399516255c39c8be1239e264a39cca8b1302255c39c898703a625b44c88baf168a4d0c9ea8ab892db2604ab3473984ce05cc54589810cbe25b44c88baf0e721cf456e47398da6146439c8aaf12bd25b6545898112ae07ec4b68abb14f629da55dd1cf128d25b639c91f112d92a6619a83bf247a4a2a545c6eb120a197c133844300de2a54a75828915320de45458f0102cd2a2e48286eb04ce197c0378a8b0d82111ca2c4aaf864e211a552c6251e81255e32f8267147628a439e8a188c532ae44c38957168914e6314853891cb1a4c4d9457b8d2629ca0b9c6ef11ca05cc2bd8ba7146e29865178999022215cc6a94a378cbe04cc037945b03e607c40f58a3704c60dbc97c9037051528de4828445018d15ee0b988e5146e2ea413589990af6306c51781110dde569c81686cb065a49845fe4a37889205ca135c6ed02660f84482935a82e72f9c0b98999239e28ba0d2c905152a0a5c0144173945e23940b986ef174e2b045c38be7183606945fe85b724a22d54135938715a506963778be7034a1564ad3839d1f190db621284c0834b05cc3778ba7034a1ae41358ad3238629b451b836d225528de3778ba700de197c1458289218254ac34a8f3884d728bc7218be6834b28bc0b986ef174e01bc5f389050cbe156472195a722de0cb45158a370f1e185c530912a82e706945f381731332159c3698a2f13222d549ea8baf15a506960b98999170e28bc0e88be71dae21843f383df0752306cada928916a905ce55788e50e3e07cc55e8b550cbe09ac3758be7145e241460d81a51752099c2b18a950b6a2aec5fe8171154a05cc1b14abb8b3e4bbcabd41a583e61c7c88c8abb17922ff42db81a50d2a0ea453683a307e52abe5c386eb17ce28bc60d8a9b1752099c2b18aaf17fa16dc5529251066a2d52557cbe71536099c51789050cbe4bbc5578e4315a52b06482865f03e601bc0b2812f15823b846fb85f9195a10fc69e4ac1878a0c5c50e4abf83ea0c7c1f74abd877e4f3a55dc59f0c0217ec2e38ee084d70f141358a9907dd05ce34b8172956b07cc75d4aaf8dd6099c54a86cb14564c92552c5b70a3e0dc41ba83a9023a4072550c2670dd6197c1968a7b06e20dd478781bf03ee0f4c81b80c529d63e342ed847d0e0e50c254cc6eb15312a2654d859f04ce1bac32f832d14f60dd45448f0f037e07dc81b94eb1f1a11f438386009537110c13386eb120a197c03794eb05122a541bc81671e022a6617982f52b192a5619c93be9523405c83290328e7b1bac6ad873d0d2e0ea4ac64a8b80de28f2544c26706de1bac1b893530cbe241422184491d6e04f403380c1016a53ac144837906412a061d78e5891cb23946044991877e4a22472c991270e2392486c1d9208a1bd466d885f10c2243482c882f0fce1cfc2f592b71eea0b7c8664a7b8e86470c1ce86cb066a2414375826706ea383414b933094c3241432f806f1456298253cc12b02c529de13386eb0cbe0cb48e1837106ea3c3c2ff81bf03fa40dca75901121c929d614b93b494c328dc095802894bf4dcc57d4a3d920a197c375826729d6197418b831f0d3e28f452bc3c7018d14de28c8117255e14da51ec9050cbe0a2c1b7831f025e031a51bc25f04720a22515c2451d4d1cf62d8855f0e7926464c88c09175e23924c8cc09145e2d545c38c1b03b215ac56748e5945e4a1c56948a1873e4f9a1e0c73b11420e6c1e08905174e26444dd831911c9149e29391be940307d4ac343c193762bf45d98a0110ae1eec450873b13220f04555832513920d121e0c29f063a0e6c19791c91e620ea41e090b907a2124c87649c9844a50da472c29f23665024308868d063a090434f849711c70f0c96e48a18e762bf44e48bb311c62e9c5d48b69087a1a4c52d862711425022471d02110aa218476c87c30fce2ea447288e316d22aac50483b524a6476c3498eaf22520f7426b81ad03aa4c624e4c73b139226ea513c697044a3dc2511c3b7279a16ac0b88fa29443146c98a8f32943b07cc1f743e18b860f824abc57312ad1dae2db851f0ed5286e08f9406942f0edc0b88a0d8c4e401a3b5d0e90c3e4c2a395c3190e56483239dcbb1167628345d98ba915fa0cac1db8a17087a42f4504873b022e3db42b9855921e21ee43e190050ed5285e59d8a0d17662bf419586cf14122aac08b8ff8942b1c7c88d473b876e0cac36786f5221a1cec42b885502261f343e194550ed71dac5664a0d8b66) (q (ReplayFast.packedGroup 6 0x35262da90c50d0d3516a3a8fb69a7f43143474d39a66e280268fc1e91a3d34d6665868c9a5f54743444d2585f60a92691c6890d1602043c94d1f9f1a347a396c0cd0e5934867058cfb055e38925f1cbe30f41347e9ec81629a370ccc0a14b3996720fca002c0d505ba0c243d89009201a001268bd0830bf504fe1d08f8d027d342637583709a0f136c1664cf9851656641f841e581a607925f1c27f2049280667c8a0108de118466a4a0199be118c7424995a17e0d522bbc71f140115962b285770aba26222b2c9950aca2f8a680c205176e530a5f0cd0117c1340e166923507f12f865f08c130b6e54fa680d30d2a8254fa67ec0c5200533e674b8cd908d239fa679c67d0e01338e37192bc87c31bb409983e09843140c6104cb5945e05c45fe4b4d969a57747994caf8ade4a12610cdf70cea51942604c158ab22d12603c55917d52fee9208a8a94bb0eac2eb818b14b90936123806f0cf618e4146824d29c12fde3a3873306252f96544920697bf15bc4bb4bd9851e241a5ebc1d117952f467668282979b17d468a4bcb93fe076c5144b298cf62ca231cc67b0c7128fe2cf8a3e908f18244234bc78dde1cea3b1c0dd0ec5151636c8544810f032c0434b83803e2e0a5bfc45d16fd078e06d81e2931f0e7c4c744958b421252486c71d1aed1836306890c97830d94a644bbf8db254d2290c0fd0a412ede16e8f36974b558c3444ba380a6547a5cec4cd29e52e5e2749512972701eca6c4821835220825c8c02f1b052e0e00c8e0290f3068c43c4b7f88de52e21ccc39925ad078e0d181e296fb19d49674b79a5aa4b7209fc13f06663a424acc5590ae625625bbc09123d12dce227936a96df1ebc74e4b6d884a10b4ab24825817a20925b3c24506a91d0e19786cb1f8209143a14b658c021eba5b1c24306320a32594c503165118e6123863906a52d8660d8661183d2d460378b388c731b041988333225a18e2164c2c920cd2d2e5c3866117152d268be8998967b15cc4a94b39998a06fc0b24b37848a5562598c71f204d2cb638f81f32231261e2ac8573130d2ca62158df6964f15ac5894b19946a19845174b0f82e62c6c3308b1e961b045ca734b0783e6059a581c3a306322852204c40926792c062ac8be695f30c9456c4af78ad62b2a577c32515d12bb616e905e8a772f6429d4aeb8daa1b4458c4ae7a02e4a445734ae18ad62f92320c5830c8126762b9899c841308245594adf8ad62c5a51fc1ed147d238e1cd88e2849b0e94126493f927e0b3a56cc11721fd10262048c0e87831bbc1e04ad18d2a24d2567c69516052b263678714958f46b45614ac58f721f0c7a2417b8eda05ec68149c3a7ba045c4e187be9583167c9ed4abb8daa0c948884aafa50e28ba309c6130cb92a960958a9504e2058a550c9e30bf12a6e05c8320950302442624a7b8c12100c960496d8a5225b20d2ca8f15ba2a0454f417382e6197c3b98d8f048e182c8fb81a5148229ec56b866515362aaa53dc1730cbe1dcc30586c90dd6099c9b9840314f52a6e21584078d2a2ac20d2c40702e6197c9a18d8f044a0694408c1130ae648920d2c1730cbe182c8fb8773080e0694332881102e6197c3b9860b23ee2a6c215878f2a621dca54dc1730cbe1dcc20a93eb173506960d281730cbe1dcc20a8c1f080e4fac5f64811976629cc215869517a91e3e5318695177106960b9865f0ee6363c12492ab0c16101c36489050dd6099c962869708063adc3c781a5131a261c4d285b70ab22042545d4652b2d255e4ab8a88880f101c0b94409a50e28d2203c6ed0d92241432f860b1b1e1dcc51e91f725562a24a178409080e0cd44514a89849208ec0144a7b920a197c90392ab049200a253bc3f30bf63fd43004a75878a0dba288c0b7018a1442533c42926dd0d9e1b38162902b20542fe4a3f8b8e17f251ec6c90c164d9251bc56b0ab22eda4c5c9050cbe44b46e08634930b04bc1e5836e93030f1c097836e92eb3e9c29a496d8dda4f124abc4030c6924fe94182d2924f336c6a981531bdd24362148634921316949fa48478c1a116a415c0b9018607f2405cf8910c21f9c42b87cd075e3d9c9d190328f6b15644c2473d8abe045239cc59f0e1d18a604182d28c3f28fc9438a668a7714ec5fb422184421a2a2f3c6bf0b2d157e05a92fe8a8f3e0c436453987920f2c063443d8bb206f42ce4375898255d4262426b8ab215cc49f41cb8ab2262a0b9c6ef02e6072c1358ba706ea198451b899f254224221bac26b02e619846078a35250e2422135c1cb02e6199c1ba826b08922ecc4bb86cf0cce1bbc2b985e70c510dd61ba81cb02e6199c3778991175e11245d98b3b087a14e44ba86271ecd14e61338905263e514c360806314790dd60e581730cce24141ba84490a710dd637781cb02e6199c1ba8bb314121b3c2a38977130218a22a3c9051f4114e67d0897486eb11240e5c1cb02e619845f685590a8d0ca628c85592322157c42b41cb82e614e44b681cb0a720ca413386eb15761b2c196837106ea06fc3088964839714e40e581730cce1bbc30f8ab50c5310f48e189b88c3f099c3758a95120a197c54d843d0d960cb4515861314e914e60b981cb2686199c1a0861f132214e45cd8ab50c51187e19481730cce14e45cd8a9b130e15cc4c393431301159e2db91708a73390c194c3291432) (ReplayFast.packedGroup 6 0xf3c1aa8437008a0a0c6ae938b1e0204ec6958cd286ab1cec08886111cba18fc1e7804d1c7a404420d883e80c3184472e8415009a4044030835514631d6469343558e7604441e7861108360d54344441b8e760a3c15285f51a56353c47289ff146227a47ab89da86ab106c5cb8284822300dc0888354907f344c41f8e4e8f233694326c247240d023e11f808f04720e941ce864d04651cf624c8e1f02f64e5439e464d869a091411c839d074a1b2c68186110b6a3492119cd611b46185c119408f86a60cc4360823f0e1a35d487b83a5073a0e845ff864d011e113668285cb0d124e2c226408f847e0e946ba870d21ee0d4c5ff864d0d960e7435e86c30d820cc4199879107421c1c671808e8c9b404402280611b4d023e52783cf166a059c4f682a51e0614f4344404d89260134047864d1b53031c9c587c89b4f1c34a1f84c8966b2cd473b4bf597ea1e4a088c111129935d61a9833306621b0435e86c3047e0e741d286cb013e1e466c786712a2a1e446ba85cb008a4e2c1414da5847e0e9404f4da39f8a3584207844b2b49344e7278e1b055e344a691c41b26d20a12682cd830836348c17f828299a7334c6f48d8b1e4e34126cec71b19c53666062925e9b13091ca8a443f888610fa5c2c61716a755745d74b1796a62e141d58b169b0b569406285ca9b0702dc05c86a29afb1b6c38a95c310dd35e603481f102c92ed61e08bb496cf0a845d7474389d21a8a29ec743051910fe205843f2b490d565298b2f1af2199c20f853d1012217c99f86f085f32d9c17c910f06aa511c11c86171a4935e62b78b2e85e319d4037955f05e20a225fac07f017a2fd2692c68d1a4a1a1a6bad515270a228a227c44f12692d865b08c229ac717d47808283051a19d4136423fa70e0d541228247047e0d4436086bd0d861b2c45180811ac52a36a568a8c9ae32d244d142f185e20c826b5c97f0d2226626b4c5a32169359e3488b049ac72ffc04f4a9b818a2a6a5ffc32f26d655745ff4d6188aa454c7e280c50441357e30b85ca9abb030405a83209a4f42dc3444d23864252f2326c0c101860a941908689051a0a0c32686a2889b1d64141423388b24e0c226413f846604fc2274233926a26cc5288a69046629925ffc6c1175e4daa5ccc4950b424e340144b378ad62f0a1d0d387074118e681c8bfe8743010c871863907420d542d98b37288e2e6417c809e8d1f13843474d1d87e209bc1b74cfd888e031a67cd4b70f652fd630b8d231e4a1a8a5eec67d22d52ebe24b868c9733185c343868d05f62e625b9d1ed0b312c86308850117312a3654689a2915b2f4c3488c18829b337c0a68df2813f027c4564a158d2630624cacbdd2ac2543c2d38bf48b970a94697444f8d26266209fc693145e30245aa823317f9048659086f28087010c2e583a10aee265450a827b06a9010e5d785b30b96556413d804321c604fc1d08239270e0d4436186bd0d820ccc9b5844f16e604846658cfd01621a22090c3ef2156048478593011f8a55ea5b9c5cb04f6010c1d08d1d00e23eb41f741498292362a4b6c02512d9172e5d7955916e60e8487185cb06a20ccc198871f027e47641d082472642113c33f8cf88b97438c09f8b7307420d442bb83172ab20ccc9908d5d07ce091c13e93870e3e172c4ad8d268b97476439d8a010866168c2fe85cb20c1357638f83a107e607b46acc44b018d349ea3a90609a0f125c7a44b73827e3d945b94d039cba35125b9cbaf1ab20e8468390e316e63f14681835506a2349c261804707420d441988ed50b6619fc6ae4d039f8a136c77a8d030a261c1407284c69abb549c67c4d079ab20e8468390e306aa0d4481483331a4e130c20593209ab32ebc6ac4d5b9b2239d41ac8e329ab335647b2813e9ab3142c5b993871daa1cec219867f14012dce871813f07420d541a8824516e5349e5b38eb2829b054c0a68d269a9f15c448e4d458c22149e90f8527005134fe7e291531c7d34d68a795a49a3f24bc2b889369a3b532c1aa4cd782c21fd25f1d15704ae0b747374b9984261a3253bd28b077e25e6790836e8e87193414145658b6a1d0a226c5b51a7d0e0e2da90c51c7d07361de8175839a37f42b2413f87420d5409f8175217e09eca6583ef016a02dc5d7938707ad05d609f823f202205d217cc081092e511a0bac3a104f628545f18b9904fe091c2268ba71a3a05d428584331d863ae4257838282eb091c1d0827b142a01a411f8239008625e453b8439080a009430b84c51a9e42ac17c817494ef16d426149798a2602fc26f91b7288d11361d0827b00d208fc11c804321c6511c2da8611089a25e409091d092f30f0c69a465792e60ef20a8ce3502a235fa09fc13f0b6a4314ab48686827f04fc32b87c9851a19441414657847e08e42da86568e87192c67446578c221a342808175a70e0a9209fc3a106aa347c1238d5912e60ef468f8d59175e438c13e826f048e0c5c18f8611027e0f9c0ba81ed13fa4e44674417592e607e40ba8f2d0362335c39d84530806486a09fcd1f1ab22ebc8718317063e04fc1d0865712b61c7c53b8d4507e6167c3e485f88caf091c660874302ea195a3a1c3c112f1195e4b99029048e16d432b84332435195e308824719d21a3426186570e8643020bac1752ba23f6c6744d5984fa1e826a7d3850d19347e1d08d1f02cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ce284806b01e52db603e80810b352d4e2b79176966b2fb45ad940b15ad2c5e34b93fc962b2cfc5588b4d14250916376824495e307cc9a64ae58ce24502568d35325be0dba552c1f30ea5064e0c98117080d0e661cd83bf20c60a8c1cc4a95a35a3012539d1ad168d101e2038a408de3045c88092370de129be5cf84150a36294608b931527f1293e9fc89b294633fe48c1832715d121de43b8ac2945705c456149dfa1c2218a4bfc49922e61684a9695a509d6030c2f9497b873e0a7c5d24979a07e36e24b7d4d300924f7a49dc1bd018d24d66c78671104924c60b381630366050a490cbd50d2a29ca43ec49922e656946c1883f89be0452412d5150c16505c0fb47b5977a1a54532473d89161cf23c8ca411366292c88489348e7b1a5c71f473b8ae62f7a39cc56f0ae625ea32dc71f0e7119362b791ac8c27197c6c745d3816a174a2a9c74d2476154a164c047059117ae2b989208bb70a3c2d9c48b1e9116be525869516091216770860086a72f142aa8bba855b197c3b94247865a29c209fc5032ae10136026813f090a3e3209fc04d23860ab409f90bb048e3624a6a842906a61b049b584310c75159e273920a892309c41b744858e0e41aa156c04d23860ab404f44378b96031469a43ff84be098c2e543a188422f4a1c0c70d10f90cb634a8bd2827f16cc09f82ad848e0ab2168cad112fd09164bc83928293495c58a8598827f0524026832d0d9604fc37582672526184436282450a96297a122c3a104ce1bac365861126e60cb41b8931f104a3a9c9908443047315642b78b9a827f4e1c1ff86cb009a05241c08987065a0ab411c824519f21afc09f816f030a0b441aa43ff809a0ffc04f4381855a08e40268a2b07020d54a5b932116a6027a1c0c12b154a058c35c82710b960e041b742ad9d4e01320a4d387009a05cc0a486f710ae027c21b83ff027e168c51582ac87ff0cb4365849906a608e469286bf0d72517c70f85ff07fe4eca0a4d38702910be627595a4857f13b47a342ad813e201440b82bf17fa32d415642bf902e2014349844d14ca0ab668c91ad09161054a924149809a28ac19683a10d96052437582671a124a4c54a931f037e184436288251e1e0f4c4fe80c50c2619d44ef4149874201340b986f710ae215443088051db21f9c156809f05e210dc25082bf02920be438385af17fa2f9c2b38c1a857f28ac19686cb2aa60afc12f8cf917ea1afc84f42ad809a05cc1d086f710c21f9c42b88050f9a1214248809f05e210dc17c87070b5e28bc5f38a6d1836539c9be903303160ab41c245af813e1a4c2bd8a6326fa483c0e2911913751246026848514560cb404f84950b424e341a9823926421db439e44858742555caa9852504c62c54708444d91ca1a4c0b88a648293215c40b814918122ff4517903b17cd0ffea3e896e829321843f3885f105e215c402814907fe239434992b7228e17ac1f18a630b5e0eb4907942a88771a4c525443796aa1a4c528434d8bae0d34767441b8f6a1a4c49843ff91ca07640a4439d829e0f7a1cbcb1715ca2bc21a6c28f02d2564a199d37d26561f8434b87cd231a5042198c49109325692178ca550d262e1a136c6930cc229ba132c5a50d2e2372126c39107aa0e440dd8396847f261c9a541f79f8a39043434141818a09b2088c2b514e101860228070809b08fc1ce804d022207dc03781630bfe059c0f5870d02820e84126841b074a1c1c0308239048a389c19990a5025a040c2818f1928be17dc24985da83ef08fc026811100de05041d0841b073a0e940fb8239048a0ccc0b38163105604b469e41f7828201820a4c69314d10506026811100de0e84126841b047e0e741d2870d0e0e19d40a0814905e209140b3816303d617fc8718cfd018a099414590c10806112423a843b0bee564c2ed41498e1a1c1ca514141847e05041a68239009a044433a806f0742106c1d2839d0d962c84a17816702c627b478181030cb60a2a0a0c04d0742044411f806f074a0bc4aaf80b7016a3c0422483531a360572088c141074208fc383870d009a106c08881f7074a0e7449d8331047209141a68a4f0666429428185f707fe51bc0a443ff8e0e1c3428185f70e623ed40c28f3a866750bc1aa8d84866301840a0c111074208fc383870d009a106c0fb83a5073a1b2c72e864d066208e4122834d1a8a05020fbc06d1dde07da198c64d0c2208fc72e804d0cea106c1d0839d074a1b2c1a986c30d7a0cc419988a316da10141ff828d1ac6357409d8cc11ad50446026823f0e0e10dc1d0804d047e0e741e783a51276293c73b8933295a2852030c41b009a01842428110886f19f478441f78e6207dc30041418e1a1c1c527814928de05040d985fa82930f3c0a4844e8837013411f8ef907420e741d28a4f079e39dc6a585331ce101860308352822308fc1d2839d074204421aac61917e908ce9c5832082230d4c36083310899023e76e8cc4809b013411f83a5073a3584013823280c308fc1d2839d07421b0419885cb016e4e2c69186230509013611f839d074a1b2c72e804d047209141a68b211a8a16d2026c64d074208fc1ce808f1b3a184472e83a50e1a1c1c36583530d861af4198833311461e445ff8493093257540308063009a3bb408881eb03e236a2088ccbf0bf90186308806114621cec08886110bba) (ReplayFast.packedGroup 6 0x1940b588490a421e92226c17b0daa1bcc43087e710ae1f34503803713fe0f7c1ee80d913d60284767442d841210b44ee8ae9164a1424810442d82f62bd2104c17b0fda328c37988570f9a29fc10488dd151e175c51589ca84132a8c5428ab3041215440b4959085e305ec21686f310ae21843dd87cd0fce0bc43498a4f149a26ac5238b4d14890bc60bd842d0de6215c3e687ed0c3629fc1788209151e11342eb42f18f9a0bc446ec34d151d1e467a384c50c4b024c21c4505a4a609948ed420984122a8a280c5a511b910b636786d515dd05ee026933f02f51026330933d183e2c7c6008b5b142e28d20bdc7ed133a199c3c8861b120a0f0448484090c2205ec216829f13822e7419e92d301260de49ef442d8812199c30d83c1085a1124769442d8dea215c3128627100a2a545638f6714e505ee30885a1071a10b424c84950a0233a4a95829d005205ec4fe850515011026330840892130e8c15383d9094217742d1871f165a140c387837d189a0c6462480dd062650a427d47918f2224243528a3a92132674333861b07822424769844904d91a963528c1292133e2442b869313591e46484857b0fda26742d1913d0cce186c1e08b2d133a199c30d83c10f22215c7c48987089252a2484c57b0fda2674333861b178e140c59685a30cc224244af879110ae21b47c48b3d1d7a0edc8b149098b463ed424c837d130e2cd451f890919d126760268b17164e28c44ce87ed15be27844e48a0695bf168c88791390d6e1acc4e04a31933a4cfc51d8117146127864f08adf0de12c9e4ce8adc962f26742bd4b158d262902577c69314992aee037831907460b3caaf8bd0947f28fc2f9442d812610b489849e5a9222c5c897438d893254b44c786bf0719270614f8d7b0df60c741e1499d809a27044f2902110be20bc42b8817100a1f343dd8abb133a0e8c55b8a071eda089418c91b3059e2f644e84ab793962b0c55b8aca938327044f28abb0fda12648108857100a1eec57786bf0a4a54b42a88ed3151e27448f24aefa042215476c88570f9a1b3ca2f8e1f02d2169480a871724060ea434b88a1169e27ac9438a8e9577277453f8b270de1267681088570f761a4c4ce4ab78ad6046c87a818b1f7d27963f685a313ca44e44ad8b03152f0df462549f3a2e6387c34b93628aa3408442b87cd220e154448349e58fda256c4e0c6932042215c4d6c7bb149626765278a408fdb186c3f6495d853e5024350824c8fdb01343f6464d883e19323f6c3590d221bbc3f68667179e284c4ce83c08fdb0d6407e8225140e359a2f3c32715dd06ee245912e81fb24d407e8bc9009a06ea2e2ced90f862efa284c85710c21eec3e687e7169906ee49a80fd03761bbc58095a6837701340dd42cb90e6494a0ddc7ed0b8a05cc49a80fd0a12027c0dd82cb183517162e286950bcd1fb607e893512ba0d622f3c0fd126a14fc37787ed0bce26b41ac8b1b2b4e045c2b793f905220f043dd8b550fc246cc1818449265e2d824d6c0fd126a29b23f6c0fd126a179c2848117230a2c6a2f3c0fd126a28ba2e2c2b1126a03f45c343a780260e9a07ec04d01f906ee19a81ba81fb1a4407e8bd483774f7ca698e451af646cc5c980170376060c3f686fb0b8a126c2f340fd8d2203f40b989350d9e408434988570f7620144e0833513ca26b24f7cd7b1f2246ca4f2c359138f045c1a5862b24e126b615889f3135a35ec8d983a906061cda4e0c0fd02e6408443087e710ae1f343dd86930d220ac44e08b15152e493c59549c1a04221843f388570f7627cc4f289c120664df4925901701b2350a4a5c57f1df903f6026869112962ac41588b71160a284c4768ba5064a0ed495986270c3a406c7b88f1526162bfc3de91690a860b8426b80fd234d267672184491771252e348804d1ace1b54379885710c21eec3e687e7174a24d404f82b11ace2dc499789ef1629251686f8198856324d4158865f013e0e8c18c92788843099c21042b1928a0ac449a8b3712b925160268509926a0d62210c06f29350d665198ad2856324d45dd893508420d6438f8d77077e25140b982b10a12252c4ce494588420ac45198935254235aa210c04d126a2eec55d8935130e108489f9239128a2adc53e89c721f2447a210cabb130e0df491c8ab9156210849f58adc957724d45dd8b49126a2b4c4cc8abb16352d265d789350cce0f0455a8935175e199c1e08a3308921bbc79c8b1916922c3c210857315f12e8e0378ba28f231eec3498790975f24d45d78bbb9606027a5d7d33f009a0df449a809f0de60c6442b91b30f7620145188bbb175e15cc4a34bbb933228bc569910916352ebe519837d23c92e8e075850e86b324d404f417b802e05ea006c35900192d9e30b8b66947f1c7c51f4b9d8c2e2eba40ac71f10291486028852086531b4c1944b6d809a39424b4c6db248900ee01d8ba2906f0ff45ce417b817605ea159cb6d05650e361c689688e33117441b4423818a1c62174c5a508450036174800c9727038c5c94bad8ade1bc25d2c69117a92e5e3e68f22966f1a4459b89e98de2284a4aecaaf18110b2e81088570f760b2c9ee8a2e92970d0489f924912ba252c4f4495f8d9e2d1c4f5921912bd2bc614f8d971e6227f46974a338d222ac24cec2b115a514265198ad502e64a1c3788c0d133a301c2b78af11759)) (q (ReplayFast.packedGroup 6 0x132c22c42598cfe2e9c73d8e65266a0a347508e9719be0b7c06a8759136a06bc267804f1c9a448403b8fb0839b38d41df83c507b20d5c1f38e6105ba096480687b1039a1fd4a658862839b38d473082dd19b60a0c06a8309054e084c8eb939e82eb3d8c0ba83d906ae15943fa8d0d077a0f141e383bf293237bc06681cd0c7e1bac13383291c6a0abc15383191cc20b741bc42af87b20d5c1528e4b196e40343d8947f1cc209ec1408e151d3a0abc0b98666877b05d41e083bc8acb3d8c0ba856507791f660b983d08acb1bac133899106520f043ec8e4b1996159415e47d987820f1c1338e3519b60f641ab8cf5201a3f343d8873f0fb237bc1808d528fb342140fc80e11cc251fc68643c184ce38d43758329132218fc1ec83571cee56ec1e0948f1e420c649c4879b1b8a1f64725483f8cf25392395c71f07e607b41bb460d8b4240f22dfca0d048655fc18c91f5012616fc395883f05060f4c6e0860c8b7f097c364860b0df24814533435f8b7e0d7a41fc6ed107d28361d191f50aee33fc37c49ef89c617f246ec60b11ba54524f5c6e72859183603180290c1a10a44f0c27f0c75229e8ec824712fa2a94111c5a30d9244f438f860b147a18741ff8b85130e56944538a89066e4b6c11189d705060ddc25a95730c0110de21b8bdd1516091a21bc6c9086d1dae94583bf07363c8468e44278c62505c51e8427151110de3758b7d04ce182452f442f87fe29d42e543998d9218c4a0b860b085e109c215823b25c60e6421b86eb04ce4dca1ccc7af073217443b5443787fe10dc2e5876d01820f1418b90ab0c4e0dba4e6c60b1a5d27262d084992af526d602391488ed7529c3b5417b822e37ac0bd49ad8ce24eda4d5cef11c7d267633886090c1a4ed24c3cb8500522a24218951492fb1bac33892c504ce13a44ab89d7114e29ec3b9495784ce182437586c90ce24dcc4ab8ae492bf182c8b946778cee539249bd569266e18d2485c4e123a1242619a89cd0725237697385ca914f0f1c09c836e8d1f18444fe868f018d21a60b893f68c5318a4ad0822505ae0b3c041828f0332366c79146298f721efc80287811e4606641478628907f0ce49e047ed8172124c41f82208ed726546b246a5866a0efc1cd92988ccf29ac49b81d3136919863518221093e009c6af402b866e00aa313cf2116e5187605c849309fe04522ebc6bf0d86297a2bdc67d2899157e5cd8aab1766412c50445478a8e4a6a2a8c3351af5148e0238fec8a4316d48de84c688b7185c22d4237825e07ac0b2402b846e00aa284ce1f22e654aca2f855f037a1602226c069079910ee70f849905e110b61339292803312647a391311a4a00647f64409a476058a1e9c3372ad505be0f6943882db099c09990a725f23b940b7816d1f410f0613386eb07de56ec9a994f686f33cd41844361802a008421c93ca86bf0f4ca9e434d877e4732194c023066e097c57d42f988724f1a178c2f90d0d0b2e24b802884db337c4bc8d1084cb1494291422989260f0a104c6ef0ae625f20bdc17121e901967d5826510d100de02680650cce186c1e0817b006e198448287ed0dde4cfc114820905960bc4192826d073e0a7c1178b9d044a4a443dc87c306c20ca45b08379067a2572194c2a7064a0ed478a8aff1ee24c2c3de819f0d2e0b8426b80d92812242c392426d84da1a4c532844914c61874313840885e305ec0328037120a1fb499e869302d62902165c0650c3605ec01b89050fda2c3c349816b149508261148065006e1fb424c838d059608241788a3b0d4a3ed47218bf285e309b4674869724a63dc4436822d0f76293a165c7ed006e0e3421d422980ca00dc330890502f61fb45c5869314aa05ae1cf829f045e25745ce8228806f05ac16586d500ca199c30d8bc702f61fb401b834d0c220d7c178842d07560ca4ad68a0c8653285c224832917b510b65a384490c3a189c5a284098a3e45a2178c61122e654ac34b828f08120bc4767440996be0ed472c844918290d7e5998b8f142e0edc5bd91732a561a5c1478c58869b05ec01b816b0596019433087ed0c362d2c5ad8409069a0bc63e78f4d27f10b2e03282f114fd00de0b5806505e20c9436a86670c362f1c0bd87ed006e2c6451d89eb13fe18441658a1f08921dac50c42cb869a0b2c8b942f18cce186c5e38b0f15d211241948b0882d71fb40bd80650cce186c5e38a7f139605ac99e8a9f151e2b7456183ab02e24c3c2248ab882d7126499e8a9f02d62b7467482cb8fa61a5c1654229867a0de2104c693071a29020b5ca9f151e0d3451585d680cb05ec3f6806502d608a41048a07044a08bc2bd420982f601940b582290daa05ec37988550f860c941b0869310c21f9c76c87ed140e089411788e514aa225c104422f873e0a7c8d993df173a01ec04992d316f236645c9422993962b7436a86f310c21f9c42a8ed9162a0a9c54f88a9114e08268ed932f24a62a1c894416b964a05ec0328a7f13ba2bd4810885710c21eec3f3843b022e0d1c1a58323044a27ba032c17b05e20a9c104842d0daa0c948c286f310ae215443087cd1db21f0c3f3844d00ca29745af86d506c24cbc929912923b63d1406c82dd09ae0724463872480cb1b54379885710aa1f0c8c28a07045208bc5998b8f0f9a47543dd9109064a1b541db8551120e4054566835f0c06) (ReplayFast.packedGroup 6 0x16ac3ef8691173e3b642828b94839f12cc5d081cf023a2ea41a0855f1eca2da40ec856520f912ce08e84b316d214dc58189ba8a6f28242598b6900862aac99d8afd064a073c4bb91090f721f0c3708f65173512ce38d84b320d62bf2259ca09096625dc5d992b30af112ce38d92f30a6e1c6c08e86c709662cec6d989ba8a6f04744e244b386f61c6c5d984b30b4a16dc2fb8cf7129e2e7c2f984d928d2249489895b0896728245d991db10e613f42bc41cf823a26ec5d981cf15fa0ed430a41cf8752073c59d811d175215444dc41cf97660ebc7b18b68823b20fc2bc811d11222e6a08ec53f023a2cec2598b69079e2ecc57e83b70656073c4bb8e770b8a1ee43ef8f6d26fa07140b090711b7e062c504411d95fa047429b86e3258d14de18184b316d2013455585370c1a19e4784460d8b4a2ecc382871b174216c42d58b9b173e14947e285968a6f2ecc1da832506ba4c2c12982250cf20a12259c6790f41047657e804d15560c9408e871d1eca0e6c5cd844d14b612cc1128695172a56e45048ba125ea14da259c6791b1d113612181dd8c160a7ca8a897b2a5625ba08ec04d15560c945d986db0c362da41da8f1522be0f7411286970fc61f1c7578f45023a094c3cf81dd039e25dc33c8289050a1134a4f41cf8af215b45d084b31676051430686a516d2076c08981ce8c1b2bf45d9856d1742044c7a58b9b0dca18345b4867922490d7636d835d26aa3dfa306c325076a4c222b6c6790e0112ce5d9832709664cec8ec8afd17360edc370945d0f8912ce1938ba10c4e2da438e8f09022615b433690ff220650347998b9f17361efc3c0861d1412296c0e9860d033212cc5ca462797660ebc4df8a088c3b440c5cf86950c160cc45ca4615875224345b445d7a80256222bcc04d1555159640287bb138d14ee08781d327ad13f63f387c10fa62d32261cbcb03a62f5c5c04379932a00dc1bc853b17d510de3ca8a00884716844bf887c88373914360952c87f33d24211821287ef10aca8a860b248256947a480b909fa130c02391a087d716d4908933709810f0642b8855102e3b644f243998c9643121c0c4cd094621421bfc03300b24f940698dde86f314ec31c4329932e25441da896a8627259c4c14311a0de11649088aa0855f3ff48ac426b8e36280a101c67f174e337c6ab8df302a6268a0e6c2dd1add072e0d9862680cf137c3514005800a027453b8067039607341358436839b47e450641cbab3a19ec5b78173282a0e620b7c67107050276002809d04f209c46c7409d800a019c33d8b6302de05cc6ab959d0cf605cc5b7871f04ce098c48a8bfb104a09bc3b58213013a44820b7c4372b3a0e62033c0052b3a25cc157400580ce0014194831303960f141e38ee100da031c0b783e700da031c77084e70bf105be2658a770bba2f7422e826b07b2529c69d8d471aa20b7406e816f054e0c24a8687b682df351c6a880dd1a760f141ec901119d605bc14283110426080c1bf8d4082df0b741ab827f1ade34da033c1cb062629dc194871f000a2f741ec8d7700ce0a041be836f1e422dac6258d5707824e240118615027a4b7c5b080c31dfe3552033c0670e3e35dc1b7816f027a008c128847f0509072e002832906260de41e381cb13ae132c1f283e706320f147708a770bba2f7422e81cd02e60df46588d511aae09f469b82b1094215e20e6c4cb08ba529c6258d3b1962354469881cd07023304223841a8703312c790836b027a383469494871a6e01d40ce8d4100620b8ca8141cb862629dc145865f06fa072c1fc800486f30f641b78f2106f20e041be83c186ae34ec6a58d2907ee35021c0c71f1aee0dbc53b938900460cdc39592df07d60e021bcc71f1aee0dbc0b7837886270ca4002826304be177422e83d90aca01b413a816f1dc2031c26583c1077e0df4188cd471aa2037488987ff0e660c4c18882a7199635022b2c26717ba0f041df907f1972106c135c17306fa072e6a9895903964924135441ba94e26844b0899b1292262428c8327137a3cca1e0c71f1aee0fe40b983c104ee106c74e43f997ba529c6a98bdd26950f060b9871f1aee2afc131816f21560fc4063839b0eb20f0404d80fd04e6355c890891487831c7c6bb861c877b399470c8dab1c990ca60028bdd0f5e0abe1be8d52839b1aec2eb41758e0a439a081c3571cf639346ab90491b8d001615783c7077a099c0818005063e0a040388017003604f49f693b4800b040c15781750e3e00141e283f90e1a345c3004103877a05d438f800520860abc1e383c50dd60ca41df8ccb1ec6040c18f868e82071c7c82186eb0652099c1fc8283044a09448eb8017027a54ec6608a591252247448c892b1ece245a002c3bd04ce0abc1df81751ec60f640fa83e7000a1fd4a658071002e32ec4b989de800b0abc1e383c502ea07d406383e7077a1bac19482670c7e3d8c1ec828307820a9c0818cb912e6336c73080051c69040e1df83c70e3e3c8409e810324fe25cc6e28d53039a232c10e43c1877e26d41288017197625cc87081cc855f05d438f8f6306ae35dc1e08abd07de0fcc18b870d0c0217ec84d90a3038256ec1b79371198219fc5d387591be6337c6e382af1cf6365472680d301f61d721e0c17503da0ef437582672b764d4c09e43bd9ec6195a1bcc283027a008c00b8250855f))) (q (q (ReplayFast.packedGroup 6 0x2ec081800523b2019c1e383c5022a0e8c2bb80c708a204da08ac04d0176040c0028067078e0f1408a80c708a2019c1e283c70176040c0268005022a031c8ec813786fa111409f4115809a02ec081800500ce0f1c1e2871f013a15dc0fa870d0c0202e437691d9009a4c9c77080eb022a03f414182670405045638587a3022a361c2088b6c822b005c00d818127521984ab88b208207019c04e811521f6027403383c50205045603d807d1f8e296444640bb80ce0f1404e8b030176040e05f808100fe3fac11040bb83e62c0c03383c7078a1c7c04e80bb020605d411081150bfa13ac7c280691fd61a8c109853c822b088426f80c700d2360c590853c820702ec5818067078e0f1404e810320260882081c067078e275c05d81f316060f1404e822109d617e205dc1f30e3e02ec0ba86010206019c1b583c7017607cc43f8365082604ac1b48b03078a13649938ba305062a2404f410380ce0f1c05d81f302ea1c7c1e286011f4a3f6a05dc1f300ce0f1c1e2831f13ae3f6c27185f880cf1c7c04e8abf1aee019c05d896303e6287438683170206053409789d7022a08847ed89ee822b404c27585fc8207013403e801f00fe005403d8081120a535434682512a4609dcaa89165112502ee026800500fe007404080bb027a4ecc3464067957e04540818067027207b409b836f04c613840634137827207b438f81150206019c09b83f109c2275a09fc67f031104de04e85ff275204dc09c81ed0e3e35dc08a810300ce01348ec8abf0e1a064c1318377066e072c7768ef308163bf409f8987278e1a8411c821d294e35544d34239a6f2489c6a9421d8e7224bc58e8d5483971c7c3868342832743247ed85f683132e9c6ab41398e3e35dc08a810300ce2afc1f983ef0e161c3418b814d02723f6c06384e31029053604e836f276656ec1ff4115826607cc9b881648207013400f871f1aee535400a825123b221d48878d3701fa2262033caa50dda1c7c6bb809d00ce1b0c35b86c11145019e38f8d7719861bb48ec8abf013a0f647758371031204e413382630eb2031c7a485c902060fbc85582210fda52bc033957704b219fc5d38881217e0ef2081c26723b2013413b8445174e355caa8821d0205027619a839b077e4e84026809d0222258c00286ed19862a62088c335013a2644026906305420a8c48f928b077e05341f790ab022204541588173032638fc343944f2a4609cc6ab8e850a663a720c9c2b102e60fbcabb81b1038a013434b80671b061a8c2c081f9099605147248bef0de6215476c81cb032639d472f8d0b1d2e06bc16f827f1faa33620c9c2390de6215c3be81690326248211cc4ab289e18cc74784a71a21064e0c98a110b62283a0e5ce951d1a343c38984a717a904561df814d07de247c85581110d4a091a088c09d066a4e844c890630542247c0e586870d72044454c8cef2346038408a41cb80ce360c08a414d8d4a247c94583bf029a08e412381cb24760dbc13b826f1b1e42ea11cc91f0d4a053404e899120ae38fc85d414d829a0e6c19a93a104724e7427389d6847305cc94583bf1d4209f413b80fd06de072c91d414d863e027419a93a1077e053413782392a4626148e8414d8b4a247c94583bf029a06c4a4e8145048a05cc07e84a1039648ec0c1836f002e09dc13a91491c32344415d826c839702744c881ca848b0cd41df928b293a39242d2809d1322247c3528995048e072e2d08111084505362d2831f013a0e6c4c890630542247c1df86a507e61c14088868700ce0454158824682231afc35c8597153102764c89063123e4a2c1df86a506f60f643428683048a1c1438f91b90a0a02741f68111029a027419a93a125160efc1a6414d86ae09dc13a8d8f217605cc07e8ea51cf637cc66f887d035e41b4069923b0fb605347f18d9482230d5c73c8ea31c2e37c40d082ed07761f5c804900d232a38dc13b82751b1e3a8466e81730cc600c4996409d8a0a4a2c19a93a1048a1c7c8dc804d20c60a8448f83bf0d4a0fbc0e5836f1dd602740f788850926126c04d82b1132a385c73181111a1d141619a8991077e14141f781cb1dd651920e5c2450e3e1c1438190630d0a0cd4150928b247644ec2ca849b039607bc4424505866a4e8494583bf04de0d3611c836f130a48ec24d89d6848b0efc1cd83f325160fc419a93a10362275c24d923b262d08e61df839b066a09141a641cf856e0f8a08eca090af204745d881cf01fa2e5434886951752090c52d41cf823a2ec40e783a9022e1414378873b047246145d98afd0d9e27c47fc4505823a2ec40b98afd267e14da148d24d1e65073e5d982910a0a2cec52d811d17621b3c0e78ba90d92045c29b8afd02e64a1c8108ba110ae21842d1913d0f761f9c5b49297069514de08b81cf175204745d891832302197c92382390ee63ed45374505839e2ea4305850515fa045c9ee89690f721a5c802943d0d110a4608e8bb10d9e073c5d488e709662cec2828afd023a2ec419382a7039e2ea436492871386045c5d0910d0b4644e41488b688a0b04745d88173249d12ce30592050d920e7c1c6829f1b2e54b46838b7925a6533472289c11e6225743a68010839f04745d88037176605cc810856510ad0476504811d039e2aac0218b6909662bf48e189ba896712cc5d081d9023a2ea45d995bf2252) (ReplayFast.packedGroup 6 0x2e405a80b71a2a33eca3b873f0eca0f5c6bf9489071636c21ebc00106ca040420081ef267103ce05c80b7016638b41eb8cfb01e6376c07390cb1c520b7c0ac81ab07610566664802d00e60efc064875681e738b40e28159199203a41f78e3502b233240748e2907b60b7c0d083d719f60efc0778e330bca03cc0a783b18a9e35fa079c0730e5a235446680f310f505660d083d719f601cc29f8001077e03bc71980c9009e00b471a85e502b20c04a83873f0e8a1d943f8878b251a0ec4a6f90d51b6235fc1c785fe87af03bc71980df01c603846648e291bb60f6c0d088651c690c062f2815920f2541a000c0ef1c66000418083d718d213442668e3b1c6215242a6914487af063467d8e35082233240708ddb02b203bc71985e529e2000c180853f031a33ec0708ddb0822332471a8001077e03242a78d7f033e18da180c3011c5e38d42088cc9031a33ec0708ddb02b2038c7148001077e02e42018cad08a618fc23b8e392ba61d1c41c8669026e19aa180ce35082233240c68cfb01c2376c0ac80ef1c6617940718e2900020efc20a837f0e8a1d243c588010ec60e0471d8e3108160f5c05681e507b20f6c7169339210216d4656864b091106361f680b30172000405b818d1bb6432c7148411199238d41df80ef1c66123ca3b90f30e920aac4008e251a6638ec3418301099a38c2247c411090f3324228ce35085f055c69d43ed81de12c4719418d882233240168e3500020efc0778e330bca541c0ac87410e8a3fdc3c594df1b6210bc717818d0942129c1f6442f8822332471a802d077e541c3a08ff701de38cc257818c8823037c0738cfb1bb61044209c1911a75104606f8cfb01de38cc2088e2f095e38d40738ddb0bca0efc06480390eaa200427d4411877e0ffe23c811c87db5214718436b81c60a2a000c0ef1c6638dc00083438bbe38d2180c3bf01de38cc06490a92919000671b8001060238c41a18cfb01c60daa1a1ce3700020c047188343199203a41b5ce2905c20b6c1b58e3a868703bc71984cf07da38a4076834287db0efc1eb87fb07cb4024a46434381de38cc26783bf019214746ed802d077e0f92180c0ef1c66133c1a187fb0ff240247fb830087cb541c71a4301877e03bc719830119f6129ca468cc901ce06346ed430181be03846648ddb060234ea1a1c3bf01de38cc06484f3094e33ec07191131c5100060778e331c6e133c0038cfb01be038c0708e2907ae33246ed80ef1c660efc0648343009e1fec3fb900910f2000402c43d7877e03bc8898e32800f03bc7198e37099e0efc0648073000e35fc02881ad0fe21d843fb882909e612842538e311dfa15fc2de806d8a8638d2003c0ef1c6638dc26783bf019202e405b80b3000e376c073939b199238a4016950b00b5001e03980ef1c6638dc26783d70a7e0f943f48879000e01b471884a7091d01b60278cc900da16d21f2c3bf01de38cc064873f0fee13cc25784a71c5e38c42da8e3508f23324016950487af38dc0d1807301de38cc26783bf01920f943f893110fee15fc27984a1094e0f5a1f2c1c5077e03bc0278cc900da17e447043bf81de38cc05c8c6908ba38d4236845f08d633247178e3901d2037c073840316b238a467d8ddb08a638ec2f2853f05c20fb471b83bf0346193c1f2854b00a235fa1f6c0ef1c6638d42368cc908be38bc22e80b90806114c29f80e71bb6179406f8cfb019232cc6bf814f078f067c1e38d3a877f03bc7198e3508be38bc2368cc9008a100c0598eb725a6039c6ed85e501d217e41df83ef072e38b21f2c0ef1c66133c03980c90e6a4c4425084a70afe0f5e77e8e30878f06443d48146877f02d405b80b325a63adc1eb43bd88ce11c47178b591c710eeea108e2e86ef46a46d8436b8d063892077c0ef1c7603ac078828b0c96360a077ce3501de0da671785331a7506368cf8d3a81df51e423a80b908063cac0788e2905c203ac66480e519f600b403980ef1bb638d40ac818d196635fc1b484d51c6212d477685c30a150da60cf80c920a506360758cc901de376c71a81590a7e03c471482e1009e039467d8073019202d471b85e109ae068c7839311031a15fc2a98db0869b376c664834382a634ea19bcc4f0e1d0ac60b9918a84bb49d4a94860b2a560a8c21882b284b30894309410993c617d444290a10211094646493ef157109362618f3e848b480456d423988da391a111d3dd0f723d648028d190bb60e1a110c51b022e121a10ed38b127d086e3bf87811e9a1f940e7834a8407041419f41f5851e16cc2c541cb896a10ca0c9c0d31e0d062689f8037294d05d6597803714a5053672e89fc827f0bfc7668d2e827b164ca22413984ba086c126413782e600da095c57f0ba1001600281158df2182ca0a952103ed001630594d5009a027408a8427282e4b8c002823b067204ac216842e822b53540268137000a28f408a4137826e53544be8382826f182ca6a809d27560f4c4be85ca822b5354971959d00ce01341be951a820703e405dc5831041019e026809d00ce0f141e380bb020600148ec81151f8e275c2e48451026e0df409f8ee10bf104de03383c70206013405d8005022a275c228831907ca0f1438f809d084e229cadc89cd21820ac208ac04d0176040c0028067078a027408a860b084e255c2df8d2f0446084c46e4115809a)) (q (ReplayFast.packedGroup 6 0x34ec0ce95831c660a24a0e8533077638da144c19d1a7603e46bf82891992034c5c885330eea38bc0bb857f1dd90a260e281611a76087e77781e58a6638ba0f1c0d92129067e000807f1f0a38dc69d800312e2137c6ed95c501b2068c6d8818b0b060784a36941e831b34ec00181c1036e06f46bf8ddb1b62062cac24181a7ca41a41c04159807238ba0a8c6bd27d104ee0199506823f12845d140e38006117423c8cc901ae038a043ce25010e38a2035c06b1c650406a3b80cb0e4503ce16c80c681df4dec67d40e3894212e471884cd1e79037e1928ac51ed90326233811c816714fc2a1845309ce38da056d4891afd02ae26d923481170b24144406da19e0a2a035ccc900ab11b471a40399a7600b62998e34800f13442678e3b27a638da001c04d028a0df469d40018002063467d80df069a063467d80df1992000c71b80011bb603bc71983bf109e416a000c0031c6e000405c80b5016e34540768cfb1c5234ec01c8775000e0a9c15580ad1c4a36c40d4821f054a063c07c8e6a800f00e43a780b5016e02e468a8cfb01ce3324016800701de38cc06487d51082022c7178e310942453a01ccd3b016a02dc05c8d1519f6039c66483bf201251dc0ab8e34800f15fc00380391b6201541e38cfa80ab15fc01c8db1000e03840a88dda807303bc71980031c6e133c00080b5020a0e2c0c08e2d071e06bc712803919f6037c07180e1199238a46ed94950bc60f6c3c5834d03c900e60008007020a02d40c0838f1c4a01dc1c58e2d251a000c71b81af00723324073811e807303bc71980031c6e133c1df802d2a05001e0778e33000638dc1a1803919f6000c02a80ab000d01560778e33077e000c71b84cf007233ec02a8ddb01ce33240768e2900d600042de853f00da35fc5e08e2d05be0562035c3e5104501560778e33000638dc2678001019202d42f181a300d638b402a8d7f00da16f4414878d03c2053c71a406d800601b471b406b800638dc0778e33007233ec03581e307b638a40748cc9283a38d2035c0031c6e068c0778e330bc6133c1df80c90f0a1e3440f88010b8213cc38884a71c7638c4341928d000d00e60778e33000638dc2678001019202d406f80e301c233247148ddb009e178c01c80551c5a0fbc1ed82df03c61e1486685f911ad015608081a317820d9429f813b0b7a0514414878d03c100e60778e33000638dc0708ddb0bc6037c0648d7f2b3656143c490090761000e00083bf01de38cc06480030166376c0cf80551c5e01ac664848706fe00cc39f87410e8a1dc47fb878b01e636c4180803927e6078467d85dd01c6174c714857f07b605dc71680fb06d50c060598ddb01e636c40a8c18b1a7503ce02a8e2f077e03bc059806b090e33241bf873f0fd2000471980b5020a060c8d480f2823f104c6ed406b8166376c06f8cfb0826015471780ef1c66037c67d8001000602cc6ed819f00721d2c3b8806b17820e2c9948d7f128636c2035c0ef1c66037c67d80551c5e00e43a8878b01d238a400080030166376c0cf86c10d7a0efc06480b518d238b41f7815107b601ac4fa81df12ca2b446bf811f13a5015602a8e3482a338a46ed8e2d07de41da02ac0551992037c67d80b31bb6104c02a8cc9060203bc71981510166376c0008003033e3ac43c38ff70bca015466480df19f603a471480c919a202241eb84a7080a38c20cfc1a1033e38b41b5cbc11afd0c0606f8cfb006a34ea0a8c0b31bb6000c00086c10d7a02d46348145029e25946bf40558166376c00180ef1c6602e402a848702a235fc0cf8e350bca100c229847707621d143c583b308260dac67d415180aa02cc00180010202059c96f40b38006000436086bd016a31a40738cc902a20c0471780b3017202dc8658e29016a345467d80e719920efc0778e3306ee12842538e31080a04f46d883d7078e212a1ebc001016e02cc15382b50556382c712821500964b4c1524377877e51dc3a08ff7005a03248798089015a0f1c6d84301817202dc05a8d1519f6039c66480ef1c660c046d883770e520f1e0c78d3a86ef02d40738cc90006000436086bd18d205460a2896502a10c0605a80b70172345467d80ef1c6612bc05990cb1c52039c66483bf015a114487940f38afe0dda056c0010d821af436180b718d20a9c15583d6800703bc719853f015a38bc079830119924f9439f87650a9e38d46bf80031c5a52ec69d4377891a38c2180c0f30a7e03bc71980c901be039c67d8ddb0a9e38d46bf85e5078d03ce07980e71bb6153c71a814f1afd03ce664854f02a102b629f80ef1c6603cc05780ad099a38c42a78e351afe0c041f68cc902a20dda1f6ce2d077e03a407384791c520fbc6ed83db16d10dde00086c10d7a1b0c1df80c9017202d405b80b318d233241bb8ddb1a2a432c67d8e29005a18dc82f80fb054e0aac6d883d7915e38921bbccc907621cfc3b28843291203d41bb43b199920efc82d430181de38cc079854f1afe38d42688e3b16b238e429f83bf01920ec4664815107ae000c6ed876f1fb2179440987890afa461c0b98d2c81e738d407983b1199210bc18043b1800202cc022840325a63adc7d6430181e633241d883d71bb60efc0018f290e8a416a001c3d71bb6067c29f8001077e03bc71980c929b6210ca448357000636c484783d906010f5e29f8001077e) (ReplayFast.packedGroup 6 0xd471d8e3500820ef4664845d1c6e07140288e2f011302247774051806a38ec71a8041077a332422e809b1c6e00f471884651c7202b41cc8cfb0a7e153c1648d7e808300d471d809b1c5a068471a8e37007a38c403c8d3b00020104664802f01a6541c0c287410e8a0b7c9468ff70f1638a42c080d1031a33ec2f282c11c6614cc6ee8e2e808300d471d809b1c5a38d471b81c51a76000404a805100824a342c081c102c2087c69d8e371c6a071408440519c6a38dc0e28d3b00a204260438cfb02ee0792028c0511afe38d469d942103c9025671a8d3b01b603347198cfb26f60792020ce37006a38ec275809b1c5a068471a803d1c6201e469d8001208e1d7c3f88ff70e661e140688cfb00f60104084818b012a36c415381bd018e0bd41878e288213068401e8e3100f21fc43c280031e0e078c75885dd1c5238ccae8848306d103460d08d3b000606440438ced03c6077c1538e2907b24b3201ac09b1c5a068471a8e37038a00f471880791a760bb401c8e2f030633ec01a80cd010e03440848185809e0672068cd3b030633ec06680391c5e026c71682ed034238d471b803d1c6201e422e80d11992013c3ad8b91196635fa068c45d030633ec04380391c5e38dc0e28001008a03440384183807238bc71a8e37038a06140cf8cc90116060a0cfc00108da53047194185813638b417681a11c6a00f471880791a760614664804f005e034c0cecfaf2a0d061601c8e2f1c6e07140bb4183a6f638ca0bbc4791966335a08fd23b1b6102b671a84651c7211747168e351c6e07143fa828102c238a41f7854f1ed60f6c3398718813738d469d81e51c6e026c0e280ad0213332477780d1a8420582056ce370386000404d84dd2126389471a803d1c6201e469d800301a602b41de8e3b28f25084173853f26ea35fa056cd3b01364dec67d819101a1026e71a8d3b000638cc2f2809b199200bca78409b810e33ec71a8e330bca036c71b81c50116000403d8f851c76070c01e8e3109ce031c16c82f31c521d8c3ff8837104e38bc34e840308f23f9a045ce3508ba117c3fa8e2f011332cc0b040879a760644044406b887a1742003c0c11c66332406b804f000201b471681ab0516001c843907b1c4900f60358cfb021200f471b848b023d00f60358cfb007a12e40ac403d80d633ec000809b1a7602b4717803d09c6021c6d8806b19f638d40018001054e05dc00d8041008e127c6648e0b0afe119ca138ddb21920b6414c8e25040e0a4c3d2900927ca01640458e3282ef01ac67d8001012d02b603580ad19f5021e0358cfb1c6a020400080871c6605dc71b84e30b2606f4063915105b238bc22f91a9030a005c0828097012a35ec25082a71f0a0bcc71d8e2909a250aa0bbc06b19f6122c08f81099c6a34ec67084b903c9021e0358cfb091612dc0438e3719c2047a043c593283101ae71a8d3b00d6376c0c88177011238dc0438db10b263bb40f2408780d6376c69d8191011238d407c819d0a660a2471787871dda3f2c49e406b8916067c08f8e37036e000486484e3199238d4040840b00d636c42c9874d03060614a0d8017020a0a840b188e3021101ae2058d3b031e14cc043806b1c5d067e71a8d3b03ca102c0408d3b18d20a9423c8045011216d47e2818f1b7a36c45f286090046041429341778916047c69d80351c6a000c00080cd034606442f08fdd0112128423e947a811712dc492847b08fa332406a808b1c51047e71a8e311a7633240178003023e5424719411f9c6a34ec0f2800108ea51a2041ce39010605dc66440838bba0a9c04480831a76000c00084831dde047c690828505de0c841ec81f31bb6079c2508d8f0865047e04484831dde047c02682a7042e0004a348686823f38e448285dd011234ec001800109be06a413d8e290556389434182fb1c62031c0cf81eb1c5a376c1ed811f03cd06a626f85dd054e020c69d8003000234841429087259a51d40f583d90942079c6ed417781a204062388e3481a302240688cc909060472068cd3b006a000c0808695109502260ac8e331a7600d4001808900d603440bb8cc881a30564044806b07fd022671a8e3301a234ec01a8e31094e02243aa8801035215a478641a982b2000c69d80351c6638d471884a70352332406880890eaa200426684f30bbe38dc201847927021eb450541a988da04020d3c4f1023904f622f8e34810f020469d8035000651dc08084a11dfa04f42bf80871b6105de2588100815b000467f406b88ba10147e2806b02ee38d46648045054a10e4719867108d638e2035c45d0b6a14fc7e28405010234ec00180011c6e01ac6d881a70352128425a84b9008a38cc67d8071006a063c068808908721d3c5f28fd9025a02b2035c45d080a00041a6806b28d238ca035c4ed08ba01ac0228434869b11742da853f1f8a13842028081094212d425c8e3319f6034426783011afe01ac07f804517ca10e2180c0731a76000c00080f7035a3f5c97082d90ece22147fb919f1bb506a622e81a7096a01aa0d3c405086a10cc025893482ef11742da80011c6a11b47198eed096a164c9d4850c810f34ec0c780f90e7e1d043b88ff702ee34ec0c780010352069c71b8e2d09c644d48678086859334ec0a387671fee12b48cf42899a76062c71a82890a66332471782a5880a011424191a48513)))) (q (q (q (ReplayFast.packedGroup 6 0x19455c855915a6464442b880524de2ac45968947223e272a032cad300ca2b2c03e8087023a112456b927315a60194565807d010e04742248ad70c0a1b44455885d10aa20d43488ab1006e2b740448573128e0f84561851b0e5e1a4c1918a4100be1104323864504a61a5c8ce863d075200a48c585292b3d02265698065159601f4043811d08922b5c30288570d222ac42d18add0a0621843f38817100a21543688fb515862b1c28d84150e5e0c8c260848b1a3216140b485a50bf23af40e28a9f26fa1a4c5478e451481021e2b7841f0dee215c4028691158e3ed4558407d826e2b4a032c07d01122b4c99e8691156200dc56b927310be20bc42b8817100a2b7404e856b010e105490b8ac70a4a517c03289c9020a0ea4724837c81132b4c56b927310be20bc42b8817100a1a44558856b0bba1bbc56e87210d2629040098087082a2b1c292843b0d663da2043c56b0bba099455b407d8ad62b4c01b81730d221bdc558807d082a217c417856b0c222b7404182651585020e28d83c080fb15ac569803702e61bdc42b88050d222ac456385250c2227cc56e406d8486101a02cc48b1d9216dc56e40558bba272c981903b03b22a3c0888a9e80a3215476c8857102e54a456185b70a3e4b0c39e8584809f1bdc768804982e629fa020c11713b500f664f8ada8073035483980311b0100d64359016805b0ed48af400788ee4cda001c2e910b6381a000c03d1c6200b46ed8001007238bc23a8e330082000c0278cc90002117469d802f007238bc23a8e3301ae01643a48801007a5144718400182b2013c6648403000214fca3c84531c66132c2738e371c6a11b40244001806a38cc01e8e31000e2d6471d84d5009e332471a846d000238dc024c5df00910006027805500a200b46ed8001036e153c0b181f880ab00d4719804f199201545cd4051806a38cc01e8e31000e2d6471d84d50bba013c6648055009100d600084db0a1e00040368cfb28f2136c01e8e31000e2d6471d84d51a76128425d80351afe32cc2a58e370b2e144c2ee811f01f2063c05d4035800201b467d84db007a38c40038b591c76135402880351c6d01460278cc9019634ec0178003035a0c049708db10ece063ca5f4007809e33240008e39000e38cc0288d7f00da33ec0808d3b01ee38e4482804f1992000ca3b873f0eca048ca5d81ad1c5a38dc7fa828a80db12f486140519dea51e426d8e39120a100c69d804f199200bc0168ddb007a38c403c8003000206cc6598101214238dca2682d909a6014471681af00da404c71480d520a501b67168e371c764e3c38886092a462ed2028c4db1c722414027802d00da376a003ce391a76013c664802f007a38c400184cd01ae11bc02c87491002001c6bf8cb309f20d0c71b40078006013c6648e3908de34ec01780d700b21cfc3b2900909da24140168ddb00024b84a4481ad1b6238dc27380071109013e0278e331c6a01f471c846b00a101f671a815908f2100c0168ddb00020114038815b1afe02cc69d80f7007a38c40278e33099a01e40018b5904fe0a0471d8e0b1c520b8406e8fd7014206b40d58e251c6e38b4273913480a30ffc0ac404f88fa00b46ed8c6902b251e477a80451dde056c6de88470ce238e495589050a4e1ddca214049805a376c01e8e311a76000c01780d7030201647178749100213cc020c4a1094e572467d4035805a1ddc6ed402d800201040438cfb009e38bc01684a119fd00b602080351c66178c2d281c5005a17e447d402d806a010471985e301b600f471884d3034601e439a8041010e33ec0278e2f009200b403d80350b4a000463482d900a235fc0418e3b05c201f47144083880639045ac84e9257e1ba432980c70a965594362892d026a19549698215067d01f616c8041010e33ec0278e2f0092000463482ed05ce38b471290d3058212fc1f4832080a334ec02080351c66178c06d803d1c62134c27b87fb1fb2509471a404f805a01040438cfb006a38cc2f1803d1c62134c0d18d3b0006128c0c08cc9027a013420a80db09e61ff43c581e1022e08c4553402d9a7600b4020808719f600d471985e30002038c67f40419a760104016c02d1c5d01060278d7f1a7602240a38fd90f120104001807d014656142ee805108ba00f471882c919f612f4285407d806a013c6bf80891a7603dc01e8e3109a6068c03c800301063f5a027c0410116332404a8db100fa06e471a804f007a38c401a84d3034601e400180010bc2136c0798192812b332469d803d1c62190401a408b808200f4718803509a634ec71a85e10112022c0818db081170114028845d18d201f407f84db080651e477a8f2b0052152c7c3917f1705022629f947880a338d402080350346000c2f0805103c2020e06680ee80a31e1c7fb80831a7600d40d180410bc20144a358cc8810734ec01a81a3008217840288cc919f633b48cf84a109062814041843304fe24d2028c02f2a0e402c1d940419a7606440774035838a00f47188d3b1c6e38d401a84cd09aa38cc71d804100a2332401795070e7e1d9401c8e2f08ea32cc2018d7f0166051a028c1c51c6e00f47188035099a38cc71a8d3b08fa02240f240419c6a000422e83bd1992022471784651c720e648dd854f0036427201ace351c6e071401a8e3b00820ef466480511c66021c0458cfa80a3) (ReplayFast.packedGroup 6 0x40147ac817103ea0e1a0a8c7d3120d048e6cc952e81b70edc19586db0a3216c480c855501b5033653280b78d262ff2054c8671599029e08b834b2a9e4002052c52f18950256325867e80f302dc35084550a1e2d9c5c2407789ba24ea039c6db23cd002e69c811c801302540398857019a22ec039886d10ae025403b86d50de6244c1da925323b61a5c004863f0c8601e4a088ecd00010026039885700ee025476887e10f8a002c00480a9014a029c34e883d1fb2403412b835b0a860e740914079812a01cc42b86d50de61f149398643159a054203ac22501f9016602c926a80e7013403a877d00e607944544077812a065403b8903019a00da03bc095032a01dc47880792042244a03cc04d1152025403a807902e6184c45d822525221ee47ac8d1882a301344524077812a06c445d86d511b600dc48186c900ee0e6c0ca865b11fa15ac37a4077809a054404a81b1006e01d403b8903118e078c49a41b1832a0254066c0cd1225065646d88570f9a065404a86ef1206022446391d50325065602688570f76001445488bb0317035c948415180320252065c29f0966062a04ac1b111b6032c04a88968197013445480cb11fa243c3498151107e240a0a8c8bb111635cc3c087e50efe3d340ec81cf2521032e487869303ad025604a890f00ea01e40398195019623d444788ff1a3220743c18d9f11660e940a883508197065447e890f13aa222c04a81b100ea01cc03b80cb11a623bc0ed83a5073e227c46181df0709076e04a890f1ad2076a065c90f1116065403a807900e601dc0ee81e10d22346428d881d01961e0c4628d9f199a22a20f0c1b103cd077648781b100ea01e40ee88cf1ad20e7c00981e111a21f4440d858c83bb243c0d8807500ee084c40e881b0f061f4c4388385042a0e7c10185b7261e4cec8ed81dc842b243c03a80731ad222fc6cf8ccd1139084e03a80791a31080e1cf80131181065644581b1012a01d403c8073040623d446f81d90a360652101c07500f2080c6b9877b1eb2162404a88f0840706c446d4095922606c404a88da83cf1a4446c4095812a01d403b888b1ae61dec802838503ce23b434888c700b2240a0fcc29f1c8a35ec2c783a9222a1a2a0f3c07500ee02544458d730ef640141c2838d118d025648786c7036201d403980951106235c38d859f1b664f6c45e889b23aa077e3e887811b3d025648781df073e0e3402c809511d61a4447c41df918e01d403b83850fa21e0448781df03ce22a456088fc83cf01d403981e59b3e222a0f1c2252429078648781b1117a233c46b91d504d6226a0efc71b11f9077645c83af116d076e34888e881e703cca9641d78e0219e448141b1833a243a0d5c3c514ad06460c88aca83530d1408f408181020b2a0c4c189034b312c38741a1836e3c6a0cfc4e92b45067638e86fd0d72449c78490eb0cfa35220a0c45708b2009c0a04041808229f20ccc4370239064e026811e83233ccc5a7418f9ae2013401e810f163228e20c6d017169d062e3058689139a360c10e414793c6051a0c2c1730de5060e7a6885925220964379417b83ae05ea0c0d409144e46ca0bbc1db0bad058611a8f6c82b31b549754059a9aa01620a3c1b1179904f6a6a8426827749044ce41378c22116a09ac4670275047e00c8ada82231a7ca8c4109a89a331a081c20517c5040636d833281f3185c21f40f38c220d52077c45d1a3d038e08792b481bb286c356932281b743a443686211f05034636a8f15076a089406840d7844a24d2068c6130e6d03360b99020819705c47ae8384817714e42a840b38b225342056c06f0811016602c81dc8137308c1d78b8c812b167c85a408ba5760662044c09d006d021e36b915e810705c4111407d8e1e1adc1c8406d85760d22032c9fd28110156241895480a316543a6404982e24adc0ec8d6d1a3216a42d683df07c60eb415c8ce6803301540278049126a00641fc4049822a015200cc48b15ba1b3c0278a8f00322b0c4e581711a32206440e88590fa61bcc80a8048809f013c2268054809f01442b989470ade047402780551652101a028c01900aa01440b982ad267e10547d38ac680a3006402a86f710ae218440287e7158e21dc20a837d0ee654540328a9f080e2b740288ab900da0ea41ef81c504fe059a036ca9f1cee0ed4aca8a7e80cb015402786c90e3e0e6c7738406809f0154305801915862b2c57b804f01062b7202cc60b2a5a08f412794d7093a00a200cc055003201b449a401980322b2c24c805900aa257c34b860b2a56168436488ab15ba54a420a84310852151c55c8525272e0cc485786e911121b1486e820280333ed455c8019093201648c888551db201544af86970b422b740d291750b4a097200cc0550932565c5558fb51572257c305952b05f61684364913d2272006410984150c262d4a02cc0550ade2bdcacb811c80ab015403e8a9f15a6019455c85592322215c402926f1562217c41789cb04a2105402c8acb057e463a02ccad300ca2ae42ac919110ae2014907811d1396094420a805524de2ac42818f4680ab2b4c0328ab90ab2464442b880524de2ac401b885f105e205c5618ac70c9a105408e80551596168c2818059098101f60328ab90ab2464403e8acb10aa2034369929515b901f65698065157215648c88857100a01f49078aaa80fb)) (q (ReplayFast.packedGroup 6 0xcc03880270d921b1c01c867f0c7e01dc6158c2700b630bc26d864b0ca230e461494c51a021e5c61287f301ca249428780cf1861016e6138c35004e30ac08e87090d921c2c3638433097a12841b082d7184a016c15a919b09fe141c077874f1756403406394c505fa30a203bc071023a136c03b8c6508ce318482e853f057501de36486c70072009c33f863f0ca2192c26d80d500ee417494e853f0a5e02946244077823a1b2436380390cfe18fc325865101aa119c03f8c6b298a3f3439f807681ab136c0138c7f194e31bc0818d010f2e31043f980e5124a4a742878c9b192e033e250937e807330dc01c8ca480ff009c615846718f500ce03f8032814b311c6808cea80ff009c03887c880ef15c482a405b823a15bc516403989b61c243858703023a029482e853f0a5e0cda019c03300e203c461b8c67004e32046528ef5014a016c0cf803918ed016e0138c371902319c6498ca91956035401882df035e135c0f340338d6652dc0198cef0bde009c385870307e227b2019c02701e2320461b807118ce035477a8c990066316c02d87470e6601dc143405b80b604d403f4077804e320464983db05be1adc3858cbd061e033c63b82a718860bdc3ac80e500ee0e4a078c6c90d8e11ec33f4033806630bc01f8c2680e301c4642804b01d31b2423a8dbc80e31c243858703034a14cc645405d8d921b1c23d8094804f017415280f1004e04740a9814909d241740978c2e804f0a940a4805d257e006c27485b505ea1c24074807102ea009c5d1852105823faa0bacc8900ba0a940a484e920ba054c15f811c82a7054c1408c8e82a703c461641498d660a9402e85b50d0d03c602e811d01e2119c64540f180ba1c2415280f10a424a7464240f180ba1b242198c8500ba047407891dd08c63222078c6c900ba10cc078811c825f119461a40f180fe02962388467193101fe64b8469194900ce019803118c1009e13a828101e201fc02e82a50d661ac43858f1f0b6a136c90880270036197403882f5259a57444b18feb07864e22047c46908c230ca03fc2a5017e0174010845280bb017403f86b3296901760a48277011e01740a982a50e161c0c0b28b3902a601740b2814904fa04bc047845d130202920b2c06f02a504be33a814881a74a3c5f4408f855e052413e82770cea054c037805d08ba0a9404782a50e121ad40b280a5038206e40df812f0b320b0c0ba40a5854a3314052835718a600046168c5f1916034c1558031015e0b8c1758c751922404c3418fb31912321c62a84a50471023e38487030bf6023c11b8484814b1ac435b8371198901760c48153028a052422e82a50d621adc38586c700de09dc13e8c2d0002317c102803100ba1cfc7e6818f19060dc4a7d8c5120e2322c05283930ab22cba0c7c0ed0d660bcc86793510df60f320c4c15303e607a435883e7028a052422e82a50e121adc35a8c8308fe30b413b827d06e2000462f82050062017439f8fcd29f631448388b730ba20b0c64641538d962a5a0a4c18f0d8e052464781b302a6268c0b9818882a730b462987090e161c0c0a981a483670a9438487030d8e11f45b28c8a831f05240c786b10d6e06d40d983730311063e359938b0d8e052464780ed0e121b243858703018e27e40c781a48293052406180b90d66242a0a4c2c90d660524a528233029201bc3848703062a07ac76e894e8293052418a81c3054a1b2435986b5013e14245f041c382920a942ec8c8c82930b2415287090d621adc36386b501820b2c914812f191e0dcc0b981c30292265464642cb816a030416482a50e121b2436386b5059606d486588850b320de40ba42cb859201bc1528b51059505d636486b70e161b1c6418c8d273a05d2165cc830d921adc38586c702ca06e41c98174859301bc16483170e12030c1658ee116610b2e15284470e121ad4a3284e70b2e2f8464642c9863e0c5c385870313ae07a41f9879d02b90b0e36486c706f10afe2308c8483131c24364870b0e061b1c3658188857714bc62242af8d664e2a155c20509de1e9a152c53f01490a4e14c938b05a50a2606b8a0684d716d48e886112ad1033e06782b50611099601b8c0884bb2b2c5d68a248033013400c837d247108d6443869504690926124893484b30cec45a4257806e2bac37a856b181109462598058849f168c61042438f724a4211ec04d003108d651b83528463475c675422393c21dca10fd2c90ee508761ac90170249085e07e82250f760d6480b8b54842b28bc378801882430614090418d831a2b2a101c39f13da20ac44281fd055e0f2c1c94049830a21843f3885f105e215c40b88050f761df4602820315962a8c54989cf116215ac02491ac8407405c16141b18c16535c14f8f490c1e3f0a09dc1b102760cd410142138d2a27a2101c6c90dd60a5c4d6413b8276080c0c288570f76084c49a8225202e2cfa109c203030a215c3dd8935044a405c0d88805168a3d0c08e4203809a04eca908406830b05cc810820326820612101c1850da205cc8108c1f02e61bdc810856f08922eca0fac1e1235500260048f108077002401d41e780121d5a0f2c009234d078e004914a83c3002439341df80121d820eec0090ebd076e0048724814b029464541d789d654ba0e7ccc102ba268a0d8d2c50c121b2437584430cb24dcca6a8be4832b) (ReplayFast.packedGroup 6 0x2fe450f81d90096300c6028be117b61b64027811d0aba17a4827882d0d260ea44078bfd0c16145c953404f8d2619dc5fe40178096300c00b8f130239005e19a8017085a48ec7224017809e1c1422e839f006623cc19a855104a20a7c1e483cb1ff6005c01282f92a85013e025906b1805012e50f804d007b2fe4943804e806700f45fc80670065011601395b6807b00f40ce823d180500f60ce8c03250e287a019c19d0066300c01cc03717f900ce0ce8c03005a00cc01ac0fd044a2c2c503865f28261ed2019c02d16160a2415686130856089408e856f203500b60268ac2801f186401182a306760964a95926880130d5c01b8b8706ae00dc60d86d5076a00d400486f307a2462c6d0885510c2135c0d187c30fce0f7417080d9007900261ab8037009a00e499787e310b23b443e387e10f761f7c36a802d0d2e458401a83b50dde28bc4808033182e047ca04832525663c540858acd02b229b42e2822b044e0bac0d6800f001100e601a83b500723b44254921324b2215417081a309ae03643e1803d807a1a7201cc0450cbe0d5c01b804d006a0ed436a86ef1202305c08f8a6d0c220c9418283070072094c0258697268e2f9c2b185c50f3e090a025c04d0dde047c15b8f70808b0c0c026803506ae00dc3778033182e060408f403d8fba209c0ef81e300a60d6a01ac63f076a1b54377804d006a00b499787e310b21f1c8108643159a00f201ac04d076a1b5401a811d0cca0f448c58da10d361a640d180d906ae00dc3778901023e076c15b8a06806b01341da8357006e1b543778901145e047c95980350de6368442a81c50f86011201ac325076a1b5402586430d361a6456682950f8a07540e487bb0069012e332811d076a434443788730f8e1f9c1ef81c503a20134022c6ef023e26640ac806f1ee500d695c81da8067294c377811f16aa179c0228b1b0dde047c5c38a530d9e00d48af8033015100d63778a53170e047c5aa8b1b0bce00d448086cf060a0c1c01c80331592490c43682a9172d00ce12986ef14a62e1c08f8b55163600d460b86111016197c34b934700662f9c3dc85630f3e2b9a01ccd7d052a0d7426b869d0346209c0ee40358d9e197c01c8303060e012c02e80a1006a2b32022cb1b12022e1c02280710073021c1ee8643007101c6367865f0606012c16d805d1afa0a541ae84d701b2068c0ed405d8cbe094c3218285044a490a025cf23269e1f3c11287c723c60a12022c6cf182e1844022804b1e460a447ab87cf0fa61f343e388730fc22b340ac87151f322efc1ef82dd029603dc02dc4d703c9012e14786890d2e490c8268d7c808b1b3c8af8a910f96458426b82070f5500e63f187c7159900ce08f8be71636179c2e2402f96e2494c5ea4027804e059401740278066322401382a513ee4842019c11d1916117c01c8c84804f009c019802f00de322c3638a8c8067009c0178045191e012c64480331915012e07595a8808b009c08e802f007232142308799191100e601786c92961009e01786c900723224013811d008a1184a588c84808b009c36486c7012a323a013c02f004e11fc6474027804e00e4482802f0e121ac435b870b0e061b1c3008731191617dc07385811f0a06841f88c8300fa0bfc1b88b2f00de0534a544039805e11f402e802f0072321402280e88073323c08e8465191500ce0178b5908fe3214018c45f023900be36386cb023e009c0198c2d18fa012c08e803900621b24141828b044a197c33a800105ba00bc0a290590e7e1d1c7e68733061a2854503825502423e54106402f8d8e1b2c08f87090d921c2c38181a5005e2bb43498922809700e401880270d921b1c22e804b1852016c6178071050e309c33f863f1a024a74612407188ba1b24025805b185e100c951405b8066012c619845f1869012e019804b00b6531c64e405b809611743648433006600c463680390e12100c94e92a329ba30fc631863f1a01012e22e803900621b24231846f009631c46358433253a096c5ac84a1187631740388c728097118c0258b7f04b63212025c03908da117401880270d921b1c143867f18ca18fc236846308ba53143cb8ff7192e1b2421984a123364a746204039804e31e2018c033191200e40138033185a31f4025828d0d921b1c33f845d0cbe009c63c8c5f00b60adc3d38749100200c40138c790d92417c05782e105be13d41e88b5680b71b24363867f18be009c63c845d0f4e1d2440080310d921b1c365811f183208b482f80af0d2213d201ccc2d009600cc013805b18f209cc647803904c62dfc108802718fa01dc15386cb0d921b1c01e82250d662d84697829f051e0b145ae8c3d269e2fdca4640778d8e1b2460c87090d96513c8eb8c8509920e8202dc04b0d663b34a2b86888097012c3288c8e8097009c63c804b05c21964648404b80b600cc025845d04c2099c365802718fa197c3648c89051a01dc418883b0f621d2418691b5291a0a9c017823080ef117431f866b006e19a2025c6c9023a023c2378c951b7a1964219929d009632842508c3f00e2318a02dc0330d92016c08e808f185e10cc94e8dbd0cb21284612804b1872309c038c2e1038d016e61a890500661c2438186c70892111c11f86cd0e625294a2440398d6605cc09f8622806700cc32f8071007100ce019807108f600e6013828c8067))) (q (q (ReplayFast.packedGroup 6 0xa7c72283a902d21f6415886970b4a18f4345848b1a32005c0fc817f01fa0acc1258a330aca284a03ac02b17490176026837b030a215c3dd802b0c3601d410e402b80ba00dc015811d02e6061442b823d044a107c316405d8042438c03f802b01120a7c02e8b9d092604448a9868a81130224276802b023a00dc0c2885d0fde05cc2b7841f08e5022601b802b023a02240c28857100a168407840898056047401b818510ae2014010861b011203c63268016815b131431284c08113125424c879080ff008406a80f100420e8c18c82cf053200dc5bb86ef21c600ac0b9861b2876031c088867f1c32499c146803702e61bbc015861b0cfe18ac1348e84805703dc01b8021020601ec04980ad0056168424c807f0eda02ecabd402b806e03dc081807b00420224112809300564f4421080bb01021e4c01482f1084a03845f0862b1d0502ee0378a78815b008419a8e45071a02b2044c0210206024403d80f7047a00dc0c2885702e618b420a810b066a3914044838d017648ec222833500de093c101815c821700dc0c28857047a45e43dd901706822742081c0f7028a00dc0b9802109420a9c015806f27a209b4081810b00be140c78c8a790101042e2e88be11a1e25e466e4103a262126424091a281ef03dc01b818510ae08f48bc87bb068e1aac35686a90c5640ba07bc20b047903c611e834106fa08f401b818510ae20143dd89c70dde17ac91c40e18a06168c24b836c80ff0a74aad404b830a215476c81730fb23e6490e869701e101262cb8016804300dc0c28857100a1eec11e89c711c9007e3778234803b4d3400ac04b026600540c288551db2007419a8e490752007c7cc85a51e2e05cc97c826303e605b402683e1002e07c40f588610fce215c40281c507be008408e8445284634ba010c64d0ade27ec3788a9c803f012c00a801d066a39241d481f307c2061443087e710ae20140e283df003e047400b864d1711007e9e8804a803b04cc0f981eb06be44dc2f685f1009a0e9c04740158096061442b87bb02661bb40b986ef002a0f4c772842d04ce11241918339066a429c08e81b51f8e15bc00e80631d3a4c0413f8b9901f90076133804d050608940d44015809603dc00a882b003a01fc07080ed0b75007600a89ed0dde012c026818510be20bc42b87bb02661bb40e2935106e60c8c00e8017003e08940c6834500924f445568fbe803f005402589ed26a204cca9e80f7002603f45bb81fd036e384200ec01513da00749a880f70026012c00f80fd16ee1684571401f8dda04cc1b9849106cd007600a89ed26a2429c025401580960f4c07b801504820c6407e8093108900560f7804b002a04cc00e8025135206ac222896c803b012c00a802903d207bc9d58d58802b012c00f8015003a00849e8915481ef0134025818510ae1df40e280f70b4a477c00b810b0206043c2d58acb144a045c4a2410f95e62b52085c18510ae2014349810b0b5626dc52181170235042e349818510ae20143dd8acb138e26ba07bc1c5009603dc9e8811c8207187c4d840f782e615bc28a8acb175a50cc12e404b81ee07cc01b804a81ef00dc0268ad3009a03dc01b8aae81ef00dc0228b11159628949fc87c110c2112412b40f18a02005a077c41d023903ae2ab811c81d3228414f868b063a08a2072c51f25360d8c4368169102e06ec20d408b83a2043c04540d9a576086c91640d7822e39ca06ac5a3014902ce56e89a5164a24e45f94027804e02ca067c0271e5d00460138010819b009c1ba40b7804e1922057c0270f6502a6013913c814f009c1c440a5804e44e2050c027052d02560139074811f009c387406b89ce01aa03fd4e30a72565203ec33500b101e674e807904fe01f203cc07d008a047474e8cdb0c66431c0478027008a01f426d862f00fe0134583816703d63bec85694d502de0e9c9938013054201e4344408f823a011403e8e9d0c66336c86384db00fe48d40b34087822604a4912407f8e7601f4112804d0dde047c99f901b244a044c4a9407d926a011203bc5a1002d01c635486cf0daa0d14541404fa65e16ba022c037008a012e0048b1a808b04742b7804500961b5401b86f510ae1eec9fc8a2e8097010c01b8045008248e2022c03700862b4a01cc16b0df6365c14986a280670c941da87bc805b0ed43dc87bb1db21f848ed83b907bd005e01680cd002e15b4025402d805a005c019871b180500ce0168c03002e00cc02280392a8500ce027802d0066300a025c02d180500ce01c804d158600cc3d68c008067005c99d8033180a0f3c36b8a1f17fa2c2c5a385e70c0a0eac27e91d90d5e21cc5ed8e770a821c5a01cc56d002d00d620f811c805b012c4c6802d006a061450f803910ae15945fe4039806a287c0b9802d01ae029a01ac017007200b401a8a1f250a15bc594811c8097012c950802c8097012c601405da3660e7c14f822f24da0c52025ca1f009e005c016933b180a4acc585403d81b2076a00bc01717f201345618b4700662dec50f81d9180a045c983401797f201345618c050096287c01e8033002e19e45bd832503b20ed43de82251b1d005e5fe804f00960c9450f8017006607641da87bd0d26550c112822f14c9013e0198b7a8097005c585403d809a287c01e8c02802f005c53280b7009e012c4488c02809f005c532803316f6) (ReplayFast.packedGroup 6 0x9e0158193011200f400c802700ba00ca016cf6d0e0e1c34016802080bb012c7b687bb0fc21efc3c087b90f863b6429f808b010e01d4010927d01be0ed436d91db24a63abc0ab81d507ba16e417582b921ae065a013c39b004e1c7c02f8084804f00cc03a8193010a00ac00c80891eda1ee47ac802f0042009c0b0922300ba052a06cc07702761302015c1930682027c04e8033032600ac02b803d00961a4c00480d90146074410d808a81b30cd4376813302da35e477580a10a72111469f402b807a012c017807101b1009e03c80850c1600ac09d8077024a04a48588f4905e21ba40134157805604ec2d289aa803f2c0c00f411982ae3a4a088c0950dba3d4a085c08300790346a8a82d5059e0c6c67f40cf823204d409e40a982d63a22033cf591db21844017804f02ce122c343869725360082030c1150149007e00f819d0079007e026819d023e01840ba806701523ccc1a58225286e035400f40a9809a047c1d181750e3e1ee43df90050f02033c06a811500fe02a4226801e80cf019c0ce804d023e05d406887b9021503460ce8061009a047c0ba871f0216034408a80ce82173db400c40d1a00a0e8c3df87810152007422680d0815321a41fa8f9c80c3067418c80850e3e168c08581ed1816067408581ed01520c7c18c8079014648bc5fd897300c2249a085c19d00ae02a408889d681530c640ce817d0216021432f85a306320c5c05492ab27122732085c17d02ea182c0858d570cf607da0bec19d063201e20bac19d009a027a0b9c113009105ae74a85831b85059e0178ecb009d03762b085b1076a03720b2d3391b32144a011c13b00ee349409e8049004651c200bc169002d057e03b813b027d0476231811c82bb106408e415988ca04720a9c46d02390536238811c829715a408e41498afe3b7a00bc599002d04fe2cd8016827b167400b413b8932005a09cc17d002d04d624e8016825f171c00b41298b9a005a092c5cf002d04862e18016823705fc00b41198a56005a08bc52d002d04562cf80168227149400b41038432040a032ce5d00c9043e2aa8546821b0f9c859410b8c16087a084d4e50211040e12f813881fb0e7c4ae40f7a9aa12ca078c6df04410386185819881a753540d840d18d2200260048c18815f00240e740a38012268a04dc0090135027e0048244812b002460e408980124802043c00906590216004824680ff00244564079801242ea03ac009142901c60048ef680b70024597405780122442027c00917e1012e0048b8c808b00245e9403d801228e2019c00914e100be0048c1080430024611401f80122d0200ec00916b900660048b22802b002429d89a28013002408a8018801300240108a608013006408a8019047a00840048b03002a011455d8225003a276ca498a28803b002400a8019160608f49438264802b013400c8b03047a061404e88570f76005408b9287032100560c28857013a008402680191606043c18c8a29042e007c025801525b100260048021163605cc0268021003e007408e856f0429007e0108a2f02e608f40108b010de1006600f823d003224d411292910f7e1e04019856f023a246c2b5802f145200f401786ef04121a54499403d92363aec0e28bc3010a29a2019c019003e24d4112901b0479007e00c801f055a105401781730dde00cc3df87c110122184353856b0aea292448d8ace8067006400f8613044a0ab420a8173047a0134038834506961ab408b8975003e05cc017856b13b1007e00c8935003200cc0c28857100a1eec017823d044a00f409e8631123610541a286ad003e14d201ec2250066061442b88050f7608f408e856f007a10548e3403d847a00cc01e86cf0032089408e856f244a0464086818510ae021c30588050f7621543b98223043e09cc00091c700a614c420b820f03c207d43a080a305ba015c667403d830a215c40287bb005e006411e860b29aa092401e822504760d143568323015e2b8409d8535082a18c41c1403d926a0062019c03d003100be0198019005e001449a8225047a013c08e856f24f62772027c019005e0014019891b0b5d00ce00c802f126a089403a86cf047a204480d856f023a246c55a82d0805f01d400c823d005e408442b87bb031601d4017902110ae1eec00c823d006624d401e860b04925354112823b068a0c8c057813b0f1e168c48d83ea807b16bc48d811d0ade01e2019c559047a01d4017902110ae2014586853f10aa203400c860b13ba26cc109813b084628d47c78016805f006403a823d02e6184c112802f14aa292c44a8f7101a22bfc019930b09ae0b840d6803c805f08f400c8173005e16bc4ee891b195e0472017c07500320ab420a823d02e6184c11286cf10224fac34a865f2556092480d81830ade1f8c437811d1236262c5b8804f005e03d48948aff26160b8402d4075847a006403a8935044a49ec51d4075803215bc08e891b1241017e2d1808e8033017c00c807480bf08f408b8021145d006604f856f023a006402f806f00421bbc069801502cd017e2b7811d0ab200640108b2d00122c6c037802100be2f9a00cc0190ae6113a03ad2390479017e099801502bd017624583f6806f017c0708eb680574d2400b4011812a0042010c0370d22017403a802100560492010c6cf0042061442a8ed910ae205c01583350aa2)) (q (ReplayFast.packedGroup 6 0x3141008454801f00143d68e93009a00cc4a3800f1aa2052c8fe400f800a00748ec8310801300cc0078008806700cc66c81191aa100ce0198ded1d2605546a84033800a00740198145006e519c0ff81b506de09e4a724037800a00cc1ab814519e627aca6587f504f20a047098d0b0002073472f4033800a051401b91d913ce00cc6c84037803a05140fd403385ca3542017d2d30536201a016c01d153d00ae67980048037013400d4029a3b20012013c7ad0009006e00e837d0035008e33e8004804319e4002401fa5a2142a00ec19d0009006e0fd824d1a6100660028c1f17162fb42d8817701ba1b645ad8b1f0dce525c3838909075245747be40179d3e1784751400f801e4d744cb400f8b6e003a00ac0a1016e4f0a009c0f92a01003e2d58982801304ac74a400580120214026801500120014025800f003a01fc0108013003204040388115023e006c04f804f005a005a009c013009e013400dc00900421b64002800f003a012c1d7807f0c16047c04f82911e660a3c3dc92fb0d11004e0048005001e007403f860b002a004c0899345023e006c08a8017802e023a00dc00f003a012c010802f168600f2002c00900fe0014004801500c200bc0228019003603bc0a58043023e0c9456c803c80370024a0a807e802b064c004801b002a007200dc01b0a360024022807f21c60e8c02c80d300fa032c01e832f003219bc08f80ef14a1006e007801d0326002400ac10b00fd002600a8023001201e401a801f0086035408f801b004e0074015803d15f20062013c0150046002403c801f01aa006c021811f006a54e401e401f809a008c03c800f007a007404d8015001200d408f809f01ae54e4510816901d6006c03b813b027e04840274015802a008c004804f00f2008401380190056007402885a3014a00a404d801e8057027400740298046002409d8077002a013c36c807900ae02942818037001e3c64025801d075e00f401486970e2a21b42b291c3023d00a6345828f058e0b141a78046804f013c01086d90a32015c0138077027600a40528503001e3c64025801d01220cac0158ce90d16025414781512b0100ae195869724a601cc4368169109204fc301812f0b021a32014c13b00ee0084027802f01b6007400780e92a5a263c35f81d70091009e1ab8021004e00bc06d801d001e039434b80e8804f00842d180a5001e016c00e801f906600f200ac04d023e008c03c8013002a006401385a3003e017c007804b003a00f404f8187002d009e010802300f2015c220802f004e0a7c007831d063216ec049844511c5009e0118079002a0064026811f004e0c6400e83b7002600f404f8a230c5201dc089813b038a074c09e80a30bfe445a013c04b007a027c94f40158046009c04e8079003a0354017804d023e00f49ee87bf0f0200a4051801501c601dc089802a805300f404e801d00424d340bd81c500ee044c09d813d02d21faa013c04d0096008c03c8009023e00f42b287e1004e0f7c0e280710a06003c2fc801d024205c406b40278752154404d801c802f044c01e809b0e42035c0908016804700f4014804d023e027c01c80270066007430583270046146c0b881950ef61ee4036819680a300bc027804d023e027ca064047823e027c14840298c1600e40278519008e168c01480510c7600842db805d0d2e472c43688170b0a122c26385230981017601c804f008e00a401085b70c161a1c24586071032203c5fd80eb0a89014601c804f008e00a420a842b01d63d044018f5900a2122c932802080a3013c20a842b01d63d044018ed90072011c0148e3f0d2e472c01040298b46182ca6a813b123601440108e3f0d1a03ac20a842908621b6434b828f1e82200c76c90050e261c542d2815f009205a408b80290546007404d838712b6047a023c04f007200bc023813b1c7e1a5c0288415021e0082028c13b0c1601dc31d80d90a46131a023c6cd0c16246c023841502de18d2023c02f009e169c7a0880300ce044201cd4d501ee013401e801d0072047a011c113004500e601c808300ed00e6305920527ba020c3dc813b200a1a34147829d070e05a4067813d022e00a200dc14b005d004620180ac801f00442dd829f073e003c95493df04f60cd4871801b015e03b4578826f27d9006e00893df001e0cd472280ff048200e2008c05d0036003c19a8e45053e0e7c954926d0aa2438c02e8039020e03fc0088d2f0d724fb402380910a72124c34584df00a202bc0a3820301763394066405184ea09c48d9404799c2571c0574039866a391414f839f255249b4871879301e634bc02880108037024c03f400f8072006c99c805d053e438c004839f00ca46cc49f8047001e2e7496980291c8a03f408d80950c0a4e1c08f803d01e20062032c03900ba40a4117807e8073006c9ef85bb021a42340df827b015d006e14f839f131e228440383950d02139401c829f100e0cec19e88a1131e13941cf839521c601d403281390036024c040401b812e006c4a04065853e201c19e88a1131e13941cf839500ca520477f813b127d01d614f8807067a0e7c1ca898f016a0234a40813525a500e6871839f0b763bfc18d80390d820a7c3468065129604e202ec193068203dc03e802100ae047c1cf829f01ee032ca5080d100961a5c1128f71003100ae0b4813b0279) (q (ReplayFast.packedGroup 6 0x24041800f00220ed400280270296302401a8ef51ce100460a58c12801f0004004800b1cee4d841d583b52ba20b3400a88a116bd003600380010012020c001800516362c4c592814b006a1a4c73b8e8114960ebc0e5898f15d1001e0008009004e001a001c0010012009c001800780524842001c039005e001401e804d001d000600380010052000c0068c13005e0ed4589400d800e00040398005009a003460d8b2515ba0c940a5803515b228ea006c00100e6001c002804d001a00e401e800f805a0c940a5803515b20112006c00100e6069c0038003075201e40058005076a0ebc58d8b0515d21a4c0a58a4b26c209f40384003800201cc0258007004e000c021806d1f8a1154207840d014d000e0008073004e000c7e28455081e5692001c003000200a4276800b000a139c6fc8c0880070004039800300ae1c1400384ed0016009c9b3806d1f8a1754260931302963a02001c00100e600a402b870509da00140138693006a29a462b80031f8a00447384003800201e40398007004e010c036807104fe0082000c00f005600040178007001e13b4006802b0002304c589804d1596264c9598a288003001c007802309da004c00c801d00a21c1c0058027000637e403680b1004a000432180171be90096021807b2b31007600384ed001e0034a37802b00fe004c0058e771bd24d9c6c5814f132500660078023005613b400680270032303a009c01d00260ea4007802300661af40288707000e13b4006802b004e00941c88ecd08f234f414582bd00290096095805b00be019c2d385611d350076009800f09da11e401b4013801e008c01986bb00a21c14015802728ca004c03580488027003c011800709da00340288705004e51942608013075200ac002812b003a0ea402680b31d0e2aa42ad8047076a2c2200ec04d26f202ca007c027266e001c276800b004e003c6f7845920de13a40368e9b0bf24de42f18c12801f001c276800b004e00c422c906f00da17e40124007801e009c01f805d003a001c03484591f8a55a405f80c323a1001e003803a803b002c3a9800f80ea006a005c00f003a002a01dc03b0062054c66a403b9d02047466d400b801e002c032402589d2139c7418e870bbe304a005c00f00c2003c036800b00460014026802502c6013c13f82790002014c73b8d531b26385447b803b02ba0102029c00f0016008c01884db001100960058023004e056c012404f828a003c036800b0046058c13f82790002013c7408d8d1c1e39c410280eb0b0d013e014800b004e001a00ec07500c9003e0058023004e003c0279234801f003c0a2800b0046009c004802101ce056c13f82790002007470a8d93040a116429f80290b0e021473b401d8016009c0118009003a013e0148458803b002c0118031004e008413c800104fe003c0ad806301ce00140428e2b08aa35347388d8d1c1e0fec01d400f803a00a400740218042336c08e85d51d01008601881530baa335200ec00b0046009c22c400b80a6003c02e802700a601e4010800b001a51e400e80e0801702ac005402180de01e401380330d723522002c005004200cc02a802700a61ae403e8635201e013c006801a80ab00840138079126d013e288808100a9006600c899e804b013c02b807500ee115c00ec0251261006600e8018810b00743b44083803a0592040c01d21b1001641f800480ff0074091407d90a6001203dc01d020501e6a26800480ef00741884075a6760012039c57b000901c600e822e80db00746cc4067803a0e5a032c01d1055018600e89e280bf00744a6405da9ca001202dc01d19e10166835800480af43ac00240538e020012028cf090009013e38d800480971b940024047803a2dd2022c01d13fd010e00e83ce807b00745c34039803a2bd2019c6ff000900be00e8b80802b007454d400f803a07ea006c01500090026002801d001e33cc01781fb001200e474a4009800a00746f68043007a003c679857b005e0024019952f0bb239d40cd81bd0382370c6c880fb008a25341bd81790eea1de40068733000209d44268e5e808b0014789800e808700140078f13003a00140078cf30af600bc0198d991cea0ca4a30946309ce3a5201fcf13000900f6002800f19e615ec0178009006d00e6002801d009a00cc0178947001e33cc2bd81fb1bda354418994610b6247f201bc0050cfa15ec3d686ff1e12159c35d94650e0a0122017c005001e005633e857b00de459c90580b901860422007c0050f5a0014749800f1f8a00bc66c80c9029a39fc74b85d5266e030c27386e521d61c140b980a9290214a40968105002900be00e8039000200f4709802f06ae00dc22c84570186366401281431ab500de7e2800f00d2018c01b87430d0e438c3c9812d026d00f60028e93007a09fca26403da66e39fc13f81591d2d00e60028279289a53940a0402f9d26003c0348063006e1d0c74c82eb232a1e6c7948039018600f422b9337004a39fc0ac8e970502397c0178bb71a1500f600280370e863a6417591950f363ca401c80c3017e08140298fc51d1222446de8e7f07fa00fc0fa91d101ea1e4a01cc00f00661164a8b853f0262066c0938d90805f01ec00780691f8a09ac002801d00f601a406384e700c643ac22587051e4a13040b983d3013202a41ea802f029100de7e280bd0182) (ReplayFast.packedGroup 1 0x802b003600040058eba8003009c00180590e0a01d400080091dea136c7e2801e8007000c00680070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31385 : (runProg 6 (evenMask 217) (s31385,get4 s31385 0) p31385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u106 := (R u42 Z2136 42)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31385 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u78 78),(R Z4989 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1680 u35 35),(R (R Z5829 u56 56) u120 120),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R Z2506 u108 108),(R Z7475 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4063 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),Z5325,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1856,Z6526,Z1856,Z1856⟩,⟨(R u117 Z2757 117),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4681 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5453 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,(R (R Z6982 u28 28) u92 92),Z2061,Z2061⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R Z646 u78 78),Z4857,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5635 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,Z7221,Z2308,Z2308⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5034 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u42 Z1729 42),(R Z5868 u127 127),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u54 Z2566 54),(R Z7553 u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z304 7),Z4284,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),Z5350,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6686,Z1924,Z1924⟩,⟨(R u117 Z2864 117),(R (R Z7766 u28 28) u92 92),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z514,(R Z4744 u78 78),Z514,Z514⟩,⟨(R Z1232 u120 120),(R Z5502 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2097 57),(R Z7038 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z713 7),Z4896,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),(R (R Z5690 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),Z7282,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R (R Z5205 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1793 99),(R Z6086 u108 108),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2614,Z7618,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z330 71),Z4387,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,Z5392,Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R (R Z6783 u28 28) u92 92),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),(R Z7839 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z544 u67 67),Z4791,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1288,Z5540,Z1288,Z1288⟩,⟨Z2190,(R (R (R Z7108 u28 28) u74 74) u92 92),Z2190,Z2190⟩,Z3352⟩,⟨⟨(R u71 Z749 71),(R Z4941 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1581,Z5732,Z1581,Z1581⟩,⟨Z2425,(R (R Z7356 u28 28) u92 92),Z2425,Z2425⟩,Z3570⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3864,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z947 84),Z5278,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1830,Z6370,Z1830,Z1830⟩,⟨Z2668,(R (R (R Z7693 u28 28) u92 92) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z4485,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5418,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6850,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),Z4824,(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨(R Z1365 u28 28),(R Z5586 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R (R Z7159 u74 74) u108 108),Z2249,Z2249⟩,Z3390⟩,⟨⟨Z780,(R (R Z4965 u78 78) u127 127),Z780,Z780⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5799 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2461,(R Z7419 u108 108),Z2461,Z2461⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z821 1),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1695 65),(R (R Z5840 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7486,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,(R Z4093 u78 78),Z269,Z269⟩,⟨(R (R u84 Z1020 84) u92 92),Z5332,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1870 u108 108),(R (R Z6550 u28 28) u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7754 u28 28) u92 92),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4697 u56 56) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1203 u20 20),(R (R Z5478 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,(R (R Z6995 u28 28) u92 92),Z2074,Z2074⟩,(R u126 Z3205 126)⟩,⟨⟨Z651,Z4874,Z651,Z651⟩,⟨Z1484,(R Z5642 u127 127),Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7244 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3757,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z873,(R (R (R Z5039 u56 56) u78 78) u120 120),Z873,Z873⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨Z2576,(R (R Z7578 u28 28) u92 92),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4303 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,Z5357,Z1077,Z1077⟩,⟨(R u54 Z1930 54),Z6702,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2941 57),(R Z7772 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,(R Z4749 u78 78),Z519,Z519⟩,⟨(R u57 Z1245 57),Z5509,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R (R (R Z7058 u28 28) u74 74) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3320⟩,⟨⟨(R u7 Z720 7),(R Z4921 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5695 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2403,Z7298,Z2403,Z2403⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z5215,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1799 99),(R Z6126 u74 74),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2642 99),(R (R Z7646 u28 28) u92 92),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨Z334,(R (R Z4412 u56 56) u120 120),Z334,Z334⟩,⟨Z1114,Z5397,Z1114,Z1114⟩,⟨(R Z1976 u118 118),(R (R Z6808 u28 28) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z548,Z4797,Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),Z5564,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2226 99),(R (R Z7124 u74 74) u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3359⟩,⟨⟨Z761,(R Z4947 u78 78),Z761,Z761⟩,⟨Z1590,(R (R Z5740 u56 56) u120 120),Z1590,Z1590⟩,⟨Z2432,Z7362,Z2432,Z2432⟩,Z3579⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3880,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z958,(R (R Z5295 u56 56) u120 120),Z958,Z958⟩,⟨Z1834,(R (R Z6410 u28 28) u92 92),Z1834,Z1834⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7719 u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4523,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5428 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6873,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z3058 121)⟩,⟨⟨Z599,Z4830,Z599,Z599⟩,⟨Z1384,(R (R Z5595 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u42 Z2253 42),(R (R Z7169 u74 74) u108 108),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3425⟩,⟨⟨Z790,(R Z4973 u78 78),Z790,Z790⟩,⟨Z1641,Z5805,Z1641,Z1641⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7444 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5005 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5850 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7525 u28 28) u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z289,(R (R Z4120 u78 78) u127 127),Z289,Z289⟩,⟨Z1044,Z5338,Z1044,Z1044⟩,⟨Z1899,(R (R Z6566 u28 28) u92 92),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7758 u28 28) u92 92),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4724 u56 56) u120 120),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5488,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2080 u120 120),(R (R Z6999 u28 28) u92 92),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3231⟩,⟨⟨Z663,(R Z4882 u127 127),Z663,Z663⟩,⟨(R Z1495 u125 125),(R Z5652 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,(R (R Z7252 u28 28) u92 92),Z2334,Z2334⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z5045 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z6006,Z1757,Z1757⟩,⟨Z2596,(R (R Z7591 u28 28) u92 92),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),(R Z4309 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1083 54),(R (R Z5370 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1940 54),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2949 121),(R Z7787 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z526,Z4775,Z526,Z526⟩,⟨(R u121 Z1270 121),Z5515,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2145 42),(R (R (R Z7072 u28 28) u74 74) u92 92),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3325⟩,⟨⟨(R u71 Z733 71),(R Z4931 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,(R (R Z5705 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2407,(R (R Z7322 u28 28) u92 92),Z2407,Z2407⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R (R Z5232 u56 56) u120 120),Z915,Z915⟩,⟨(R u99 Z1808 99),(R (R Z6194 u28 28) u92 92),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2649 99),Z7654,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z338 7),Z4435,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),Z5403,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),Z6833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z555,Z4806,Z555,Z555⟩,⟨(R (R Z1337 u74 74) u92 92),Z5570,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u99 Z2235 99),(R (R (R Z7132 u28 28) u74 74) u92 92),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3376⟩,⟨⟨Z770,(R Z4952 u78 78),Z770,Z770⟩,⟨(R Z1602 u127 127),(R Z5746 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2448 u127 127),(R Z7392 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3595⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3885,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z999 84),(R (R Z5310 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1838,Z6442,Z1838,Z1838⟩,⟨(R u84 Z2696 84),(R (R Z7733 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4639 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5436,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R Z6922 u28 28) u92 92),Z2041,Z2041⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z609,(R Z4837 u127 127),Z609,Z609⟩,⟨(R Z1389 u92 92),(R (R Z5605 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u42 Z2257 42),(R Z7184 u108 108),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3441⟩,⟨⟨Z802,(R Z4979 u78 78),Z802,Z802⟩,⟨(R Z1654 u92 92),(R (R Z5814 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2490,(R (R Z7450 u28 28) u92 92),Z2490,Z2490⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,(R (R Z5860 u56 56) u120 120),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7529 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨(R u117 Z1053 117),Z5344,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z6622,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2842,(R (R Z7762 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u42 Z460 42),(R Z4737 u78 78),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u84 Z1219 84),Z5494,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7010,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4891 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5673,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),(R Z7261 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u106 106),Z6026,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R (R Z7595 u28 28) u92 92),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1092 54),(R (R Z5387 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1957,(R (R Z6754 u28 28) u92 92),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7813 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z538,Z4785,Z538,Z538⟩,⟨(R u121 Z1277 121),Z5525,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z7091 u74 74) u108 108),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3337⟩,⟨⟨(R u71 Z742 71),(R Z4937 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1568,(R (R Z5722 u56 56) u120 120),Z1568,Z1568⟩,⟨Z2415,Z7337,Z2415,Z2415⟩,Z3563⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨(R Z942 u20 20),(R Z5246 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6338,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2658 99),(R Z7683 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5411 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R Z6843 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z564,Z4817,Z564,Z564⟩,⟨Z1358,(R Z5576 u127 127),Z1358,Z1358⟩,⟨(R u42 Z2245 42),(R (R (R Z7136 u28 28) u74 74) u92 92),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3384⟩,⟨⟨Z774,(R Z4959 u78 78),Z774,Z774⟩,⟨Z1606,Z5790,Z1606,Z1606⟩,⟨(R Z2452 u127 127),(R Z7407 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3996,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),Z5319,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 Z1848 99),(R (R Z6494 u28 28) u92 92),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u84 Z2707 84),(R (R Z7738 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5442 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),Z6940,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3118 u108 108)⟩,⟨⟨Z625,Z4847,Z625,Z625⟩,⟨Z1393,Z5626,Z1393,Z1393⟩,⟨Z2261,(R Z7198 u108 108),Z2261,Z2261⟩,Z3447⟩,⟨⟨(R Z806 u78 78),(R Z4984 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1658 u92 92),(R (R Z5820 u56 56) u120 120),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2502 u108 108),Z7456,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4990 u78 78) u127 127),Z811,Z811⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5835 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2507,Z7476,Z2507,Z2507⟩⟩,⟨⟨Z247,(R Z4071 u78 78),Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5326 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1857,(R (R Z6534 u28 28) u92 92),Z1857,Z1857⟩,⟨(R u117 Z2761 117),(R (R Z7745 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4683 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5457,Z1182,Z1182⟩,⟨Z2067,Z6986,Z2067,Z2067⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z647 u78 78),Z4869,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5636,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z7232,Z2310,Z2310⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z5035 u78 78) u127 127),Z859,Z859⟩,⟨Z1735,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1735,Z1735⟩,⟨(R u54 Z2567 54),(R Z7561 u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z305 7),Z4288,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R Z5351 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,(R Z6690 u108 108),Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7767 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z515,(R Z4745 u78 78),Z515,Z515⟩,⟨Z1235,(R (R Z5506 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u7 Z714 7),(R (R Z4901 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),Z5691,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),(R Z7288 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z5207 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1794 99),Z6094,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2620,(R Z7619 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z4391,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1107,(R (R Z5394 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1973 u118 118),Z6787,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),(R Z7844 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z545 u67 67),Z4792,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1296,(R Z5541 u127 127),Z1296,Z1296⟩,⟨Z2196,(R Z7112 u74 74),Z2196,Z2196⟩,Z3353⟩,⟨⟨(R u71 Z751 71),(R Z4944 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1582,(R (R Z5735 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2428,(R (R Z7357 u28 28) u92 92),Z2428,Z2428⟩,Z3572⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z948 84),(R (R Z5282 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,Z6382,Z1831,Z1831⟩,⟨Z2669,(R (R Z7694 u28 28) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4501 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5420,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6852 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R Z4825 u127 127),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨(R Z1366 u28 28),Z5589,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,(R (R Z7163 u74 74) u108 108),Z2250,Z2250⟩,Z3413⟩,⟨⟨Z782,(R Z4966 u78 78),Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5800,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R Z7424 u28 28) u92 92),Z2463,Z2463⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5000 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5841,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7491 u28 28) u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,(R (R (R Z4111 u56 56) u78 78) u120 120),Z270,Z270⟩,⟨(R (R u84 Z1021 84) u92 92),Z5333,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1871,(R (R (R Z6554 u28 28) u92 92) u108 108),Z1871,Z1871⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R Z7755 u28 28) u92 92) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z446,(R (R Z4699 u56 56) u120 120),Z446,Z446⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5485 u56 56) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2077 u120 120),(R (R Z6996 u28 28) u92 92),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3206 126)⟩,⟨⟨Z653,(R Z4875 u127 127),Z653,Z653⟩,⟨Z1485,(R (R Z5644 u56 56) u120 120),Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7248 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z881,(R (R Z5041 u78 78) u127 127),Z881,Z881⟩,⟨Z1750,Z5986,Z1750,Z1750⟩,⟨(R u54 Z2579 54),Z7582,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4304 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R (R Z5360 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1931,Z6710,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7783 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,(R (R Z4750 u78 78) u127 127),Z522,Z522⟩,⟨(R u57 Z1248 57),Z5510,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z7059 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨(R u7 Z722 7),(R Z4922 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5696,Z1554,Z1554⟩,⟨Z2404,Z7301,Z2404,Z2404⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R (R Z5219 u56 56) u120 120),Z907,Z907⟩,⟨(R u99 Z1802 99),(R (R (R Z6130 u28 28) u74 74) u92 92),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2645 99),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4417 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,(R (R Z5400 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1977,Z6812,Z1977,Z1977⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z550,(R Z4798 u127 127),Z550,Z550⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5565 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2230 99),(R (R (R Z7128 u28 28) u74 74) u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3372⟩,⟨⟨Z762,(R (R (R Z4949 u56 56) u78 78) u120 120),Z762,Z762⟩,⟨Z1591,Z5741,Z1591,Z1591⟩,⟨Z2434,Z7364,Z2434,Z2434⟩,Z3589⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,⟨Z961,Z5296,Z961,Z961⟩,⟨Z1835,Z6418,Z1835,Z1835⟩,⟨(R (R Z2691 u20 20) u56 56),Z7720,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4527,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z602,Z4831,Z602,Z602⟩,⟨Z1386,Z5596,Z1386,Z1386⟩,⟨(R u42 Z2254 42),(R (R Z7178 u28 28) u92 92),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3427⟩,⟨⟨Z791,(R (R (R Z4976 u56 56) u78 78) u120 120),Z791,Z791⟩,⟨Z1646,(R Z5806 u127 127),Z1646,Z1646⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7447 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R (R Z7526 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z4200,Z292,Z292⟩,⟨(R Z1046 u53 53),(R Z5339 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1900 117),Z6594,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5491 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2081 u120 120),Z7001,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4886 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),Z5657,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2336,Z2336⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z5046 u78 78) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u106 106),Z6010,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2602,(R (R Z7592 u28 28) u92 92),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1086 54),Z5371,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u54 Z1943 54),(R Z6742 u74 74),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2951 121),Z7788,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z529,Z4777,Z529,Z529⟩,⟨(R u121 Z1271 121),(R (R Z5518 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2151 42),(R Z7076 u74 74),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3326⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1559,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1559,Z1559⟩,⟨Z2409,Z7326,Z2409,Z2409⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z5234 u127 127),Z917,Z917⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z6310 u28 28) u92 92),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2651 99),(R Z7656 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z339 7),Z4439,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u118 118),(R (R Z5405 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z6839 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z557,(R (R Z4810 u56 56) u120 120),Z557,Z557⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5571 u127 127),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R Z2238 u108 108),(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3378⟩,⟨⟨Z771,(R Z4953 u78 78),Z771,Z771⟩,⟨(R Z1603 u127 127),(R (R Z5750 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2449,(R Z7393 u108 108),Z2449,Z2449⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1839 u35 35),Z6446,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u84 Z2701 84),(R (R Z7735 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z386,(R (R Z4640 u56 56) u120 120),Z386,Z386⟩,⟨(R u71 Z1163 71),Z5437,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6923,Z2052,Z2052⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z615,Z4840,Z615,Z615⟩,⟨(R Z1390 u92 92),Z5606,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 Z2258 42),Z7185,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3443⟩,⟨⟨Z803,(R Z4980 u78 78),Z803,Z803⟩,⟨(R Z1655 u92 92),(R (R (R Z5815 u56 56) u120 120) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2495,(R (R Z7451 u28 28) u92 92),Z2495,Z2495⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5027 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1717 42),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2560,Z7531,Z2560,Z2560⟩⟩,⟨⟨(R Z297 u78 78),Z4263,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1054,Z5345,Z1054,Z1054⟩,⟨(R u117 Z1911 117),(R Z6658 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2843,(R (R (R Z7763 u28 28) u92 92) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z461,(R Z4738 u78 78),Z461,Z461⟩,⟨(R u84 Z1220 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7031 u108 108),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u126 Z3302 126)⟩,⟨⟨Z705,Z4892,Z705,Z705⟩,⟨(R u126 Z1530 126),(R (R Z5677 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z7262,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1763 u106 106),Z6050,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2611 u118 118),(R (R Z7596 u28 28) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4359 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u54 Z1095 54),Z5388,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1961,Z6758,Z1961,Z1961⟩,⟨(R u121 Z2956 121),Z7835,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z540 u67 67),Z4786,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 Z1279 121),(R (R Z5529 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R Z7097 u28 28) u74 74) u92 92),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3339⟩,⟨⟨(R u71 Z745 71),(R Z4938 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,Z5723,Z1574,Z1574⟩,⟨Z2417,(R Z7339 u108 108),Z2417,Z2417⟩,Z3564⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z943,(R (R Z5255 u56 56) u120 120),Z943,Z943⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6342,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2659 99),(R Z7684 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4459 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5415 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z3031 57)⟩,⟨⟨Z577,Z4818,Z577,Z577⟩,⟨(R Z1362 u28 28),(R (R Z5578 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u42 Z2246 42),(R Z7139 u74 74),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3385⟩,⟨⟨Z777,(R Z4960 u78 78),Z777,Z777⟩,⟨Z1614,(R (R Z5793 u56 56) u120 120),Z1614,Z1614⟩,⟨(R Z2453 u127 127),(R (R Z7413 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3997,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z5320,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1850 99),Z6502,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u84 Z2708 84),(R (R Z7739 u28 28) u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4661 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2056 u56 56),(R (R Z6961 u28 28) u92 92),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3119 u92 92)⟩,⟨⟨Z638,(R Z4848 u127 127),Z638,Z638⟩,⟨Z1447,(R (R Z5629 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2262,Z7209,Z2262,Z2262⟩,Z3451⟩,⟨⟨(R Z807 u78 78),(R Z4985 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1659,Z5821,Z1659,Z1659⟩,⟨(R Z2503 u108 108),(R Z7457 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4995 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7481,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,(R Z4089 u78 78),Z267,Z267⟩,⟨(R (R u84 Z1018 84) u92 92),Z5327,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1860,(R (R Z6538 u28 28) u92 92),Z1860,Z1860⟩,⟨(R u117 Z2764 117),(R (R Z7746 u28 28) u92 92),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4684 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R (R Z5461 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2069,(R (R Z6992 u28 28) u92 92),Z2069,Z2069⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z649 u78 78),Z4870,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5637 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7234 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z5036 u78 78),Z864,Z864⟩,⟨Z1739,Z5954,Z1739,Z1739⟩,⟨(R u54 Z2572 54),(R (R Z7568 u28 28) u92 92),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z308 7),Z4291,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,Z5355,Z1070,Z1070⟩,⟨(R u54 Z1927 54),(R Z6694 u108 108),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2939 57),(R (R Z7768 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z517,(R Z4746 u78 78),Z517,Z517⟩,⟨(R u57 Z1239 57),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R (R Z7049 u74 74) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),(R Z5692 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,(R Z7289 u108 108),Z2401,Z2401⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z5208,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1796 99),(R Z6114 u74 74),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2634 u35 35),Z7620,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z5395,Z1108,Z1108⟩,⟨(R Z1974 u118 118),Z6791,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7846,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z546,Z4793,Z546,Z546⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5556 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u35 35),(R (R Z7114 u74 74) u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3355⟩,⟨⟨Z758,(R Z4945 u78 78),Z758,Z758⟩,⟨Z1584,Z5736,Z1584,Z1584⟩,⟨Z2429,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2429,Z2429⟩,Z3574⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u84 Z950 84),(R (R Z5289 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1832,(R Z6386 u108 108),Z1832,Z1832⟩,⟨Z2674,(R (R Z7695 u28 28) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4503 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5424,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4827,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1379,Z5590,Z1379,Z1379⟩,⟨Z2251,(R (R Z7167 u74 74) u108 108),Z2251,Z2251⟩,Z3422⟩,⟨⟨Z783,(R Z4968 u78 78),Z783,Z783⟩,⟨Z1634,(R Z5801 u127 127),Z1634,Z1634⟩,⟨Z2472,Z7428,Z2472,Z2472⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R Z5001 u78 78) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5842 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2541 121),Z7495,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z285,(R (R (R Z4112 u56 56) u78 78) u120 120),Z285,Z285⟩,⟨(R (R u84 Z1022 84) u92 92),Z5334,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1893,(R (R Z6558 u28 28) u92 92),Z1893,Z1893⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7756 u28 28) u92 92),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4700 u56 56) u120 120),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5486,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2078,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2078,Z2078⟩,(R u126 Z3209 126)⟩,⟨⟨Z654,(R (R Z4880 u56 56) u120 120),Z654,Z654⟩,⟨Z1487,(R (R Z5650 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2321 u61 61),(R (R Z7249 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z5042 u78 78),Z882,Z882⟩,⟨Z1751,(R (R Z5990 u28 28) u92 92),Z1751,Z1751⟩,⟨(R Z2584 u58 58),(R (R Z7588 u28 28) u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z4305,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1080 54),Z5361,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u54 Z1934 54),Z6725,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2947 57),Z7784,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,Z4768,Z523,Z523⟩,⟨(R u121 Z1265 121),Z5513,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z7062 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨(R u7 Z723 7),(R Z4926 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,(R Z5697 u127 127),Z1555,Z1555⟩,⟨Z2405,(R Z7303 u108 108),Z2405,Z2405⟩,Z3545⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3839,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z908,(R Z5221 u127 127),Z908,Z908⟩,⟨(R u99 Z1803 99),(R Z6150 u74 74),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2646,(R (R Z7650 u28 28) u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z4421,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,Z5401,Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z6823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨Z551,Z4799,Z551,Z551⟩,⟨Z1319,Z5566,Z1319,Z1319⟩,⟨(R u99 Z2232 99),(R (R (R Z7129 u28 28) u74 74) u92 92),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3373⟩,⟨⟨Z768,(R Z4950 u78 78),Z768,Z768⟩,⟨Z1600,(R Z5742 u127 127),Z1600,Z1600⟩,⟨Z2438,(R Z7366 u108 108),Z2438,Z2438⟩,Z3591⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3882,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z969 u67 67),(R (R Z5300 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1836,Z6430,Z1836,Z1836⟩,⟨Z2694,(R Z7727 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4543 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5430 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z6895 u74 74),Z2030,Z2030⟩,(R u121 Z3060 121)⟩,⟨⟨Z603,(R (R Z4835 u56 56) u120 120),Z603,Z603⟩,⟨Z1387,Z5601,Z1387,Z1387⟩,⟨(R u42 Z2255 42),Z7179,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3428⟩,⟨⟨Z794,(R Z4977 u78 78),Z794,Z794⟩,⟨Z1652,(R (R Z5808 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2484,(R (R Z7448 u28 28) u92 92),Z2484,Z2484⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z5010 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5852 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4241 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1047 u53 53),Z5340,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1902,Z6610,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7760 u28 28) u92 92),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u42 Z458 42),(R Z4734 u78 78),(R u42 Z458 42),(R u42 Z458 42)⟩,⟨(R u84 Z1209 84),Z5492,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2082 u120 120),Z7003,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4887,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R (R Z5660 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2339,(R (R Z7255 u28 28) u92 92),Z2339,Z2339⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z890 u20 20),(R (R (R Z5048 u56 56) u78 78) u120 120),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1760 u106 106),(R Z6014 u108 108),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2607 u118 118),(R (R (R Z7593 u28 28) u92 92) u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4312 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5372 u127 127),Z1088,Z1088⟩,⟨Z1951,(R (R Z6744 u74 74) u108 108),Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R Z7791 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z532,(R (R Z4781 u56 56) u120 120),Z532,Z532⟩,⟨(R u121 Z1274 121),Z5519,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7078 u74 74) u108 108),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3328⟩,⟨⟨(R u71 Z739 71),(R Z4935 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1560,(R Z5707 u127 127),Z1560,Z1560⟩,⟨Z2412,(R Z7328 u108 108),Z2412,Z2412⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R Z938 u20 20),(R (R Z5244 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6330,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2655 99),(R Z7674 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z340 7),Z4441,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u118 118),(R Z5407 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z6840 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z559,(R Z4812 u127 127),Z559,Z559⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R Z5574 u56 56) u120 120),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u42 Z2243 42),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3380⟩,⟨⟨Z772,(R Z4955 u78 78),Z772,Z772⟩,⟨(R Z1604 u127 127),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2450 u127 127),(R Z7394 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z5314,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1845 99),(R (R Z6454 u28 28) u92 92),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u84 Z2702 84),(R (R Z7736 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z387,(R Z4647 u127 127),Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5440 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),Z6926,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z620,Z4842,Z620,Z620⟩,⟨(R Z1391 u92 92),(R (R Z5622 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2259,(R (R Z7192 u28 28) u92 92),Z2259,Z2259⟩,Z3445⟩,⟨⟨Z804,(R Z4982 u78 78),Z804,Z804⟩,⟨Z1656,(R Z5816 u127 127),Z1656,Z1656⟩,⟨Z2500,(R (R Z7452 u28 28) u92 92),Z2500,Z2500⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z5029 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u42 Z1723 42),(R (R Z5866 u56 56) u120 120),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u54 Z2561 54),(R Z7535 u108 108),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z298 u78 78),Z4271,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u117 Z1056 117),Z5346,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z6674 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z7764 u28 28) u92 92) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z493,(R Z4739 u78 78),Z493,Z493⟩,⟨Z1222,(R Z5498 u127 127),Z1222,Z1222⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z7032 u108 108),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z707 7),(R Z4893 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),Z5678,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),(R Z7279 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R Z5056 u78 78) u127 127),Z897,Z897⟩,⟨(R Z1764 u106 106),(R (R Z6062 u28 28) u92 92),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2612 u118 118),Z7597,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5390,Z1103,Z1103⟩,⟨Z1963,Z6762,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7836,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z541 u67 67),Z4787,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1280 121),Z5535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z7101 u74 74),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3341⟩,⟨⟨(R u71 Z746 71),(R Z4939 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1579,(R (R Z5729 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2423,Z7347,Z2423,Z2423⟩,Z3566⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3862,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z944 84),Z5256,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨Z2661,(R (R Z7691 u28 28) u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z344 7),Z4461,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z6845 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4820,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z1363 u28 28),(R (R Z5584 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R (R Z7141 u74 74) u108 108),Z2247,Z2247⟩,Z3386⟩,⟨⟨Z778,(R (R (R Z4963 u56 56) u78 78) u120 120),Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5794,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z7417,Z2454,Z2454⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z5321,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1851 99),Z6514,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u84 Z2712 84),(R (R Z7742 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4663 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R (R Z5451 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z6965,Z2057,Z2057⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z641,Z4852,Z641,Z641⟩,⟨Z1461,Z5630,Z1461,Z1461⟩,⟨Z2267,(R Z7211 u108 108),Z2267,Z2267⟩,Z3452⟩,⟨⟨(R Z808 u78 78),(R Z4986 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5825 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,Z7458,Z2504,Z2504⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z4996 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5837 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z7484 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z268,(R Z4091 u78 78),Z268,Z268⟩,⟨(R u84 Z1019 84),Z5329,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,(R (R Z6546 u28 28) u92 92),Z1863,Z1863⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7747 u28 28) u92 92),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4688,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R Z5463 u127 127),Z1196,Z1196⟩,⟨Z2071,(R (R Z6993 u28 28) u92 92),Z2071,Z2071⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z650 u78 78),(R (R Z4873 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5640 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7242,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R Z5037 u78 78),Z869,Z869⟩,⟨Z1741,Z5974,Z1741,Z1741⟩,⟨(R u54 Z2573 54),Z7572,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4301 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5356,Z1076,Z1076⟩,⟨Z1928,(R Z6698 u108 108),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7770,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z518,(R (R (R Z4748 u56 56) u78 78) u120 120),Z518,Z518⟩,⟨(R u57 Z1242 57),(R Z5508 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z7051 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319⟩,⟨⟨(R u7 Z719 7),(R Z4903 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u78 78),Z5693,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2402,(R (R Z7297 u28 28) u92 92),Z2402,Z2402⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z5209,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1797 99),(R Z6118 u74 74),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2637 u35 35),Z7637,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1110,(R Z5396 u127 127),Z1110,Z1110⟩,⟨(R Z1975 u118 118),Z6800,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7849 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R (R Z4796 u56 56) u120 120),Z547,Z547⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5563 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R (R (R Z7118 u28 28) u74 74) u92 92),Z2212,Z2212⟩,Z3357⟩,⟨⟨Z759,(R Z4946 u78 78),Z759,Z759⟩,⟨Z1585,(R Z5737 u127 127),Z1585,Z1585⟩,⟨Z2431,(R (R Z7360 u28 28) u92 92),Z2431,Z2431⟩,Z3575⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3875,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z952 84),Z5292,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1833,Z6394,Z1833,Z1833⟩,⟨Z2680,Z7699,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4504 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5425,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6871,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),Z4829,(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨Z1381,Z5591,Z1381,Z1381⟩,⟨Z2252,(R (R Z7168 u74 74) u108 108),Z2252,Z2252⟩,Z3424⟩,⟨⟨Z784,(R Z4971 u78 78),Z784,Z784⟩,⟨Z1640,(R (R Z5804 u56 56) u120 120),Z1640,Z1640⟩,⟨(R (R Z2475 u46 46) u64 64),Z7438,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z5003 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5844 u56 56) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2542 121),(R (R Z7523 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z286,(R (R Z4119 u78 78) u127 127),Z286,Z286⟩,⟨Z1023,(R (R Z5337 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R (R Z6562 u28 28) u92 92),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7757 u28 28) u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z452,(R (R Z4723 u56 56) u120 120),Z452,Z452⟩,⟨(R Z1206 u56 56),(R Z5487 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2079 u120 120),(R (R Z6998 u28 28) u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z657,Z4881,Z657,Z657⟩,⟨Z1490,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1490,Z1490⟩,⟨Z2330,(R (R Z7251 u28 28) u92 92),Z2330,Z2330⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R (R (R Z5044 u56 56) u78 78) u120 120),Z884,Z884⟩,⟨Z1754,Z5998,Z1754,Z1754⟩,⟨Z2590,(R (R Z7589 u28 28) u92 92),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z316 7),Z4308,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7786,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z525,Z4772,Z525,Z525⟩,⟨(R u121 Z1268 121),Z5514,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2140 42),(R (R Z7064 u74 74) u108 108),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3323⟩,⟨⟨(R u7 Z725 7),(R Z4930 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R (R Z5699 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2406,(R (R Z7310 u28 28) u92 92),Z2406,Z2406⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5222,Z909,Z909⟩,⟨(R u99 Z1805 99),(R Z6162 u74 74),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2647 99),Z7652,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u118 118),(R Z5402 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z6829 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z553,Z4800,Z553,Z553⟩,⟨(R Z1336 u92 92),(R (R Z5569 u56 56) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u99 Z2233 99),(R (R (R Z7131 u28 28) u74 74) u92 92),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3375⟩,⟨⟨Z769,(R (R Z4951 u78 78) u127 127),Z769,Z769⟩,⟨(R Z1601 u127 127),(R (R Z5744 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2440,Z7367,Z2440,Z2440⟩,Z3593⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z997 84),(R (R Z5304 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1837,(R Z6434 u108 108),Z1837,Z1837⟩,⟨Z2695,(R Z7729 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5432,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,Z6911,Z2032,Z2032⟩,Z3071⟩,⟨⟨Z606,Z4836,Z606,Z606⟩,⟨(R Z1388 u92 92),Z5602,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u42 Z2256 42),Z7182,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3430⟩,⟨⟨Z801,(R (R Z4978 u78 78) u127 127),Z801,Z801⟩,⟨(R Z1653 u92 92),(R Z5810 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2489,(R (R (R Z7449 u28 28) u92 92) u108 108),Z2489,Z2489⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5011 u78 78) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u42 Z1714 42),(R (R Z5854 u56 56) u120 120),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7528 u28 28) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4243 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1049 u53 53),Z5341,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1903 117),(R Z6614 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,(R (R Z7761 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u42 Z459 42),(R Z4735 u78 78),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u84 Z1213 84),(R Z5493 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R Z7005 u108 108),Z2083,Z2083⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4888 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z5661,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z7259,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R (R Z5050 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨(R Z2608 u118 118),(R (R Z7594 u28 28) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4315,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1089 54),Z5384,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1954,(R Z6746 u74 74),Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z7792 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,Z4782,Z535,Z535⟩,⟨(R u121 Z1276 121),(R Z5520 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R Z7085 u28 28) u74 74) u92 92),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3333⟩,⟨⟨(R u71 Z740 71),(R (R Z4936 u78 78) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1566,Z5718,Z1566,Z1566⟩,⟨Z2413,(R (R Z7333 u28 28) u92 92),Z2413,Z2413⟩,Z3551⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z5245,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6334 u108 108),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2656 99),(R Z7682 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u118 118),(R (R Z5409 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z6842 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z561,Z4813,Z561,Z561⟩,⟨Z1341,Z5575,Z1341,Z1341⟩,⟨(R u42 Z2244 42),(R (R (R Z7135 u28 28) u74 74) u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3382⟩,⟨⟨Z773,(R Z4958 u78 78),Z773,Z773⟩,⟨(R Z1605 u127 127),(R Z5752 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z7401 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3988,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),Z5316,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1847 99),Z6486,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2706,(R (R (R Z7737 u28 28) u92 92) u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z389 1),(R Z4648 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5441,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u56 56),(R (R Z6936 u28 28) u92 92),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z621,(R (R Z4846 u56 56) u120 120),Z621,Z621⟩,⟨(R Z1392 u92 92),Z5623,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2260,Z7196,Z2260,Z2260⟩,Z3446⟩,⟨⟨(R Z805 u78 78),(R Z4983 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1657 u92 92),Z5817,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2501 u108 108),Z7455,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1726 42),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2564,Z7540,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z302 7),Z4283,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1058 117),(R (R Z5349 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,Z6678,Z1919,Z1919⟩,⟨(R u117 Z2863 117),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z503,(R Z4742 u78 78),Z503,Z503⟩,⟨(R u84 Z1225 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z7033 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z710 7),(R (R Z4895 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),(R (R Z5684 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z7280,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z5202,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1792 99),Z6082,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2613,Z7599,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z4379,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,Z5391,Z1104,Z1104⟩,⟨Z1968,Z6773,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z7838 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4790,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1282,(R (R Z5539 u56 56) u120 120),Z1282,Z1282⟩,⟨Z2189,(R (R Z7103 u74 74) u108 108),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R u71 Z748 71),(R Z4940 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,(R Z5731 u127 127),Z1580,Z1580⟩,⟨Z2424,(R (R Z7353 u28 28) u92 92),Z2424,Z2424⟩,Z3569⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),(R (R Z5265 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R (R Z6362 u28 28) u92 92),Z1829,Z1829⟩,⟨Z2666,(R (R Z7692 u28 28) u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z361 71),(R Z4467 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5417 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R Z6846 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4823 u56 56) u120 120),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R Z1364 u28 28),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R (R Z7148 u74 74) u108 108),Z2248,Z2248⟩,Z3388⟩,⟨⟨Z779,(R Z4964 u78 78),Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5796,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z7418,Z2459,Z2459⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4061 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),(R (R Z5324 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 Z1854 99),(R Z6518 u108 108),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2713 u120 120),(R (R Z7743 u28 28) u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4671 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6976,Z2058,Z2058⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨Z644,(R (R Z4856 u56 56) u120 120),Z644,Z644⟩,⟨Z1464,(R Z5631 u127 127),Z1464,Z1464⟩,⟨Z2295,(R (R Z7217 u28 28) u92 92),Z2295,Z2295⟩,Z3454⟩,⟨⟨Z809,(R (R (R Z4988 u56 56) u78 78) u120 120),Z809,Z809⟩,⟨(R u1 Z1678 1),(R Z5827 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2505 u108 108),(R Z7464 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31385 ok31385)
