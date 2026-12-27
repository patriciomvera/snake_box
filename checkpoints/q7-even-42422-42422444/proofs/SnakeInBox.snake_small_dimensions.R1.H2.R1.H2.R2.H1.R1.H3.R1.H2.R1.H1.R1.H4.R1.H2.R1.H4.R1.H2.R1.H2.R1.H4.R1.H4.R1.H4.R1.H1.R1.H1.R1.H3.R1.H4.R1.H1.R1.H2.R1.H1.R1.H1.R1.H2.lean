import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 109961632350236) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 134704671424600) (lf 12819292335) (lf 12819292335)) (node (lf 7181459523) (lf 6272640667264605274138) (lf 7181459523) (lf 7181459523))) (node (node (lf 1138699) (lf 123154362793995) (lf 1138699) (lf 1138699)) (node (lf 11745419427) (lf 125356405981236) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 12349145096) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929871) (lf 7305793448880598712356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7674638256168252833928) (lf 12214255627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 7674737324360576057356) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 936856486981271620) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421438472) (lf 1117010364392734806) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 103916265447573) (lf 8855491123045232099428) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 118757188632596) (lf 53332287348809) (lf 53332287348809)) (lf 3408153))) (node (node (node (lf 1204363) (lf 3195229) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 8855491083462813499420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 16443621486) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848296484) (lf 7453367395972985421850) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10537279629) (lf 117656804573208) (lf 10537279629) (lf 10537279629)) (node (lf 828759099600830600) (lf 109963377180726) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 7969930263337716285448) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994799) (lf 7969786164642314584102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 128649974464523) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 123158724870216) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 7969669061156398088212) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905573990584) (lf 108864402407486) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 981871590655615114) (lf 94561892663320) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015777091751) (lf 16442818572) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007638) (lf 828753600967917590) (lf 136354476007638) (lf 136354476007638)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 5903633718300100444168) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 909828290536620064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 10470121500) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 8855446061760190873654) (lf 129204361715875) (lf 129204361715875)) (node (lf 972891882211819656) (lf 6051225687487578062860) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132506990543024) (lf 7969786166841337839658) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 810733704834072708) (lf 1035937874518523976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849709) (lf 125358956118106) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 87970862596116) (lf 132505178546321) (lf 132505178546321)) (node (lf 3285391) (lf 7969903275824812474438) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 13422362648) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 1103489670912180246) (lf 12953526453) (lf 12953526453)) (node (lf 794653) (lf 972878684648833046) (lf 794653) (lf 794653)) (lf 3211569))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 8855464070661142249516) (lf 15369347237) (lf 15369347237)) (node (lf 15369543813) (lf 87970057289736) (lf 15369543813) (lf 15369543813)) (node (lf 1071986469458690218) (lf 8781559994178788212768) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731785) (lf 1026915282369413164) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 981902372551442490) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624713357) (lf 7969741114352389636108) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 909828291610361904) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 15436144742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 882806691967041556) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 4228112411) (lf 6715389547731715719196) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 1103486373316771876) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 111060741341206) (lf 6510288977) (lf 6510288977)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 87045020344130017658339344) (lf 125354795368476) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356162593) (lf 1103512763341062206) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 6494019610548032061466) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 85771235328024) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 136351522422836) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 7453367386077380771848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076833839) (lf 7674737337554715590692) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 1026920777309929483) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 8412679173491640680512) (lf 7449468971) (lf 7449468971)) (node (lf 1712335) (lf 111060070252556) (lf 1712335) (lf 1712335)) (node (lf 16577781975) (lf 936857586492899398) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673615379) (lf 1035951068658057312) (lf 32437673615379) (lf 32437673615379)) (node (lf 9002839869819446395028) (lf 1103473177297993736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 7305604289999667413014) (lf 48934106505241) (lf 48934106505241)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8855247897879028072492) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 7453115184498247565320) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099004218327990436) (lf 7969903251635556663322) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11611119757) (lf 125353386082328) (lf 11611119757) (lf 11611119757)) (node (lf 101166882275464) (lf 125356540198966) (lf 101166882275464) (lf 101166882275464)) (node (lf 119310502125765) (lf 5534689831825006821388) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 7453367402570055188518) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 12885426183) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688749) (lf 131954818023496) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540187664) (lf 6493947549655459119124) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16376496316) (lf 114361960628286) (lf 16376496316) (lf 16376496316))) (node (node (lf 18143888236557) (lf 1008900880973791256) (lf 18143888236557) (lf 18143888236557)) (node (lf 7010591510958326464662) (lf 1103475377126588436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 91269531746326) (lf 1794139) (lf 1794139)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3539307) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 125355869110316) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 7453160220494521352200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 104464342564896) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 1008892087766876188) (lf 1302663) (lf 1302663)) (node (lf 1053936882281627786) (lf 963875879145439290) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12175328513094792527882) (lf 7453178237092054122508) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 972878685991010346) (lf 811091) (lf 811091))) (node (node (lf 47830433718291) (lf 14362402902) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686289) (lf 136354072559706) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 6272640663966070390804) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 118760544075846) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 15033171992) (lf 103914654638221) (lf 103914654638221)) (node (lf 1116998273120780468) (lf 16442900502) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843415) (lf 104463671476246) (lf 1843415) (lf 1843415)) (lf 3391797))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 981883680853540916) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 7305658325498614562824) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 7453232293481722200100) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 819754097556504628) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511117) (lf 1117012562409111610) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513037) (lf 7969759128750899150860) (lf 15906513037) (lf 15906513037)) (node (lf 2007269) (lf 104465416306736) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 15704342539) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282405043) (lf 8412697199984778100822) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419557713788950) (lf 972878684514615316) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211535)) (node (node (lf 12819112095) (lf 8633850931400998748188) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244511) (lf 1103475378334548006) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401054597152) (lf 130851950936086) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 136349911810076) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421881) (lf 1103500669249847366) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 7453250302382673575962) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 100064618266648) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 8855419039062914973748) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 7453376393276635529224) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 111061680865316) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 9150566950839874437184) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 5903633724897170210836) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 972888582535184458) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590831888008332066826) (lf 1117019160485757030) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 16442785800) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 7305631311597431685142) (lf 66526963769369) (lf 66526963769369)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 11543199788) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 6051198663690790535176) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 7453223284083444187168) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 128652189450264) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 136351656640566) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502125705) (lf 7010429357724455305228) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317723713616) (lf 7969885243834116915238) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182728842672787832836) (lf 963875882702389312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62125695672337) (lf 119861129461846) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 6125039689778361270292) (lf 132505178595529) (lf 132505178595529)) (node (lf 1958079) (lf 7969885260326791331908) (lf 1958079) (lf 1958079))) (node (node (lf 1946378253) (lf 12080021528) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361651826838) (lf 1103492969312894996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 93468555034646) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 136350985551916) (lf 55528894275589) (lf 55528894275589)) (node (lf 1459205866317692932) (lf 7305604282303086018568) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1925227) (lf 107762877497376) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 810742494416699403) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 14362001466) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 7305631306099873546252) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 7453376411968333201450) (lf 2023669) (lf 2023669))) (node (node (lf 47832447049751) (lf 14630871130) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833297) (lf 131956428636256) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 828755799856988180) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 118760812511306) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228684) (lf 16107044888) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814629402) (lf 16442933274) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794263) (lf 7969876227838769135638) (lf 1794263) (lf 1794263)) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 91268592222216) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175177957) (lf 93469494558756) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 1080989262411497530) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332376204) (lf 7969786150348663422988) (lf 129756332376204) (lf 129756332376204)) (node (lf 8121147479) (lf 108863462883376) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 16644104312) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 8412724223781565628506) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 107762072190996) (lf 119311441748119) (lf 119311441748119)) (lf 3195157)) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 96111964126363120197550110) (lf 1103478677137915946) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622460577) (lf 6493974574551758274586) (lf 123709622460577) (lf 123709622460577)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 8412724189696705167388) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 1103500669920936016) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542276) (lf 12349292570) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9887652990688889487364) (lf 196615) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589989) (lf 981884780365168694) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 7674755336560062316552) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194319) (lf 7305676356389798494246) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 117656804573242) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 8855464081656258527296) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 14497022040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407060603027) (lf 774704900767711256) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512780695877238806) (lf 1103475376589717516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043081) (lf 7305649325995941199894) (lf 136903762043081) (lf 136903762043081)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 7305577260705321746440) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 7969741125347505913888) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187979) (lf 819740903416971292) (lf 1187979) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 8265123229802647207990) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311039013001) (lf 6051207673089068548108) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507124990160) (lf 7969903258232626429990) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 810733704834072708) (lf 13422911560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124826914795126800) (lf 128657222615126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079633) (lf 7010483405318030360596) (lf 16175079633) (lf 16175079633)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 128649974464536) (lf 1946329101) (lf 1946329101)) (node (lf 136901614297269) (lf 1103469879702585366) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 96767089967126) (lf 120410684874907) (lf 120410684874907)) (lf 3440941))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 8412697176895033917484) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 828750301493461000) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545428901930) (lf 108862389141536) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 11543085063) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458380) (lf 15435874362) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027415749) (lf 7969732107153134878732) (lf 14027415749) (lf 14027415749)) (node (lf 2023651) (lf 7969903260431649685546) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 15033524320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 131956697071716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 7010555462912068419604) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 130855843250256) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1053962166686400536) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 16442982432) (lf 12953559213) (lf 12953559213)) (node (lf 1761487) (lf 7969885235038023893014) (lf 1761487) (lf 1761487)) (lf 3522871))) (node (node (node (lf 9731907717) (lf 3416479) (lf 9731907717) (lf 9731907717)) (node (lf 10847144907794593103878) (lf 109963242962996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 96766150443016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 96768029491236) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 1116991672695062580) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 7453340366678639755276) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 909831590682116158) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233353) (lf 981902375839809622) (lf 48930482233353) (lf 48930482233353)) (node (lf 169328347856932) (lf 8855473103149164445786) (lf 169328347856932) (lf 169328347856932)) (node (lf 118211661586583) (lf 7969903248337021779988) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 1318945) (lf 1053928081825677340) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 1103496269726875696) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 6272631660065350516762) (lf 7181475939) (lf 7181475939)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 117658213859356) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292319) (lf 2007224) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 6494001596149522546714) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 126452897726475) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 126455917625396) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 7305766411889671651336) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 7453367401470543560740) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 12214951990) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 108861046964236) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 972885284000301124) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 1103463281693196296) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 130851816718356) (lf 66526963769431) (lf 66526963769431)) (lf 3490073))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079184) (lf 810742494819418156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305118384) (lf 5682227753418909384712) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 125909316706469) (lf 7453376403172240179226) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11611021453) (lf 119855827861528) (lf 11611021453) (lf 11611021453)) (node (lf 101166882275492) (lf 117659958689846) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852041) (lf 114358336749576) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 909828290939273254) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496403) (lf 131948912001035) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040583343) (lf 125357748158536) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 82473304375316) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 7674755366246876266558) (lf 2007277) (lf 2007277))) (node (node (lf 981871590588432522) (lf 864785690750451736) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091735) (lf 1103464382010146836) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006221000) (lf 7305658333195195957270) (lf 136354006221000) (lf 136354006221000)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 6493929528659879837704) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 972878685319921696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 963856091224653852) (lf 1302667) (lf 1302667)) (node (lf 783720904639398026) (lf 8486529194683838267446) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972891882211803272) (lf 6272586616372495335436) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974947) (lf 96768432144426) (lf 974947) (lf 974947))) (node (node (lf 98966516703364) (lf 1053952273028038728) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953460911) (lf 126458467762266) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353681) (lf 6272631656766815633428) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293443) (lf 111063962566726) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 963880277192015896) (lf 103914386186381) (lf 103914386186381)) (node (lf 136902151184565) (lf 1103490770423824406) (lf 136902151184565) (lf 136902151184565)) (node (lf 191321466421276) (lf 12349259798) (lf 191321466421276) (lf 191321466421276)) (lf 3244337))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 100067638165556) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 7453223270889304653832) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986469458493610) (lf 118757993938976) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 1026938369496236090) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906463885) (lf 6494019602851450667020) (lf 15906463885) (lf 15906463885)) (node (lf 1728691) (lf 12349472816) (lf 1728691) (lf 1728691))) (node (node (lf 963870386419851398) (lf 15435874315) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557187603) (lf 131957099724906) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 891813891221798932) (lf 48934106488855) (lf 48934106488855)) (lf 3260685)) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (node (lf 864795044384964764) (lf 1103492970386636836) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510288929) (lf 8781559988681230073878) (lf 6510288929) (lf 6510288929)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 126454307012636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926223028272) (lf 1103490773510832196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 828755800259641370) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155211) (lf 94567060045848) (lf 1155211) (lf 1155211)) (node (lf 15503646887) (lf 8043744285419708792884) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489772093574) (lf 7674728314962298044424) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503521126143666798638) (lf 108862657576996) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812127763) (lf 1035927978913873974) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 8486466149786613104704) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8781559983183671934988) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 972886383511928902) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1053965467436007520) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857884217955877012) (lf 1103486371437723656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 7453178242589612261398) (lf 66526426882073) (lf 66526426882073)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 869298094524989600) (lf 76974940848136) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9003074083391570215076) (lf 111061009776666) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6346382602072256233604) (lf 125353654517784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882259080) (lf 126456051843126) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514274869385) (lf 5682263784414951669772) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855513644349823500462) (lf 7969876236634862157862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29138736029701) (lf 12886007872) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446959) (lf 136352864600136) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448521) (lf 828747003763834900) (lf 14027448521) (lf 14027448521)) (node (lf 2023663) (lf 118760007204926) (lf 2023663) (lf 2023663))) (node (node (lf 2214830107) (lf 1053936877918584856) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925158) (lf 1103478675661520916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 7305676347593705472022) (lf 6107586635) (lf 6107586635)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 126455380754476) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 7969669054559328321544) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 7305793446681575456800) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 1026906486276390940) (lf 1433735) (lf 1433735)) (node (lf 1053937981793255562) (lf 981890277923356730) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198019) (lf 7969687071156861091852) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 12349423658) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 14362001419) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686381) (lf 125359358771296) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 7453232284685629177876) (lf 5839151171) (lf 5839151171)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 15301640216) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 1103512760656707606) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843407) (lf 7305793441184017317910) (lf 1843407) (lf 1843407)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 1008905279020417076) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 7453232278088559411208) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726117) (lf 7010528450110397169700) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1026943867054456890) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906414733) (lf 93467883945996) (lf 15906414733) (lf 15906414733)) (node (lf 2007221) (lf 7969876242132420296752) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346069) (lf 15704612970) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170915) (lf 8486484176279750525014) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 12349243412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244303)) (node (node (lf 1319071) (lf 810733698726395932) (lf 1319071) (lf 1319071)) (node (lf 35738356211759) (lf 1103492970520854566) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272273) (lf 6051252716781923729434) (lf 15101272273) (lf 15101272273)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 8043744272225569259548) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 16443293766) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 93468823470106) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 100064886702104) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 8486511179185817124916) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 7674737322161552801800) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 8781559996377811468324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 1105978) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 8634085138372831739968) (lf 11879702695) (lf 11879702695)) (node (lf 1695943) (lf 6051207677487115059220) (lf 1695943) (lf 1695943)) (node (lf 25233924214) (lf 13557497930) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590957989897477251082) (lf 1080992562489983082) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11437260579116744491030) (lf 1103464381473275916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426767385) (lf 7453205264187376533526) (lf 66526426767385) (lf 66526426767385)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 981879282807029804) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 6272559592575707807752) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 131950455947288) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 8043744286519220420662) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311039013061) (lf 7453151215494289850380) (lf 119311039013061) (lf 119311039013061)) (node (lf 202317723713584) (lf 108862791794726) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182836931262867980292) (lf 1035933476472012864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446929) (lf 123159664394326) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206729) (lf 6272613642368306118676) (lf 15101206729) (lf 15101206729)) (node (lf 16510730430) (lf 108864805060676) (lf 16510730430) (lf 16510730430))) (node (node (lf 18143888187405) (lf 12214255640) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 1103496267847827476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569931) (lf 7305703369191469744150) (lf 14698569931) (lf 14698569931)) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 8043744281021662281772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940559313576148996) (lf 7453178234893030866952) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076604459) (lf 7453376406470775062560) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 819749693805658123) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 14630469690) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246211) (lf 7453205258689818394636) (lf 15772246211) (lf 15772246211)) (node (lf 2007267) (lf 108863060230186) (lf 2007267) (lf 2007267))) (node (node (lf 84022336846697872777953286) (lf 15033171975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 136354475212896) (lf 12953460881) (lf 12953460881)) (node (lf 12470404365078690807826) (lf 7010528441314304147476) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3178761) (lf 8781623067663315697738) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 16643981336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414164371814563866) (lf 1103473178908606496) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698602655) (lf 107762206408726) (lf 14698602655) (lf 14698602655)) (lf 3359031))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 7896071253637961613364) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 7453250292487068925960) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974509) (lf 7010555471708161441828) (lf 1974509) (lf 1974509))) (node (node (lf 14026940557) (lf 981883684142137396) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129755929673868) (lf 96766418878476) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147447) (lf 111062486171696) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 16643981323) (lf 18143619751945) (lf 18143619751945)) (node (lf 819754100241744018) (lf 8855446081551400173658) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14564384967) (lf 7453376399873705295892) (lf 14564384967) (lf 14564384967)) (lf 3227925)) (node (node (lf 12819095703) (lf 8043600157037493141532) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935505438) (lf 1103492970789290026) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709555343520) (lf 7305631313796454940698) (lf 123709555343520) (lf 123709555343520)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 864779649745649808) (lf 8634085118581622439964) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171377) (lf 16443375696) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848542244) (lf 7453340374375221149722) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 9887652997286160605194) (lf 1105944) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879620745) (lf 105565330604086) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 7969903241739952013320) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 7453250308979743342630) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 119852807700491) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 8634112159970596012096) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 7010438369321756573716) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708437720) (lf 7453367415764194721854) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120407194820755) (lf 10469212184) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437512784544503480342) (lf 1103478675124649996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930377) (lf 7453223278585886048278) (lf 136904298930377) (lf 136904298930377)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 7896071249239915102252) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 7453151213295266594824) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 91270202834976) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 10469212167) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 8486484158687564480566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972891882211819716) (lf 7453160222693544607756) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507124990128) (lf 111061815083046) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85771907383428) (lf 963880280480464968) (lf 85771907383428) (lf 85771907383428)) (node (lf 11216124835161333678096) (lf 131955757547606) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101206673) (lf 7305631310497920057364) (lf 15101206673) (lf 15101206673)) (node (lf 3219847) (lf 114362363281476) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397525) (lf 12885426200) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 1103473178237517846) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 891813891356016662) (lf 120410617757850) (lf 120410617757850)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 9150566939844758159404) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 7305631303900850290696) (lf 15369576645) (lf 15369576645)) (node (lf 1630361895557480490) (lf 7674755349754201849888) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 11543085067) (lf 2214731789) (lf 2214731789)) (node (lf 1351104630041640972) (lf 15704342586) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906513099) (lf 90169349013516) (lf 15906513099) (lf 15906513099)) (node (lf 2023635) (lf 111062083518506) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7453277320681902964756) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 130856380121176) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1053965465221333016) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 1103473179177041956) (lf 12953559197) (lf 12953559197)) (node (lf 1761439) (lf 108861718052886) (lf 1761439) (lf 1761439)) (lf 3359035))) (node (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 117659824472116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113812943986883) (lf 909828288926007304) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941677) (lf 909828290805055524) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 100059450884107) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 125357211287616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 7453367388276404027404) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 12752191550) (lf 2040055) (lf 2040055))) (node (node (lf 10330573015638421454868) (lf 1026938371845161046) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 169328347856916) (lf 8855491117547673960538) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430036119) (lf 111060607123476) (lf 14430036119) (lf 14430036119)) (lf 3227927)) (node (node (lf 35736342749209) (lf 105563585773596) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575607) (lf 1103500667773452336) (lf 12953575607) (lf 12953575607)) (node (lf 6778806339) (lf 6493992588950267789338) (lf 6778806339) (lf 6778806339)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 119857237147676) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144030826654) (lf 1103492972131467326) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772459235) (lf 7305658335394219212826) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 136348502523915) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 128654940913716) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 7453340364479616499720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856897071) (lf 7674728330355460833316) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 963870384875814966) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 8043744292016778559552) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 7674755338759085572108) (lf 14027448523) (lf 14027448523)) (node (lf 2023639) (lf 13154844740) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 1053962168901124186) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 1103464381204840456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 6051225692985136201750) (lf 53332287348761) (lf 53332287348761)) (lf 3162395))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1008911880453062800) (lf 98967589650476) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194305118368) (lf 5903588682303826657288) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099008066820260036) (lf 108861986488346) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10537246853) (lf 119856096296984) (lf 10537246853) (lf 10537246853)) (node (lf 96768164659336) (lf 119858981978166) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101460469257547055112) (lf 118756383326216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040943791) (lf 12349390886) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029715) (lf 136348502523962) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 6051225691885624573972) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007229) (lf 7969903271426765963326) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 11543085080) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 1103472078591655956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570696) (lf 7453232285785140805654) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 119858310889516) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 828744803935240200) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 12349341728) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 963856091493089308) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 8855464076158700388406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 6493947545257412608012) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 855785095679164458) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1080973870792310856) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 128657491050586) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906933904) (lf 6493992585651732906004) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 14362001432) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1103492969447112726) (lf 16711622837) (lf 16711622837)) (node (lf 15101288663) (lf 7453340372176197894166) (lf 15101288663) (lf 15101288663)) (lf 3309873))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 8264961099116549947444) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 7969732104954111623176) (lf 1630279) (lf 1630279)) (node (lf 1062978719843958954) (lf 130852622024736) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059277) (lf 1026940568519524410) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906513093) (lf 828755799320117260) (lf 15906513093) (lf 15906513093)) (node (lf 1108019663920054450) (lf 7453340386469849055280) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7896026205551422750854) (lf 15436177510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 909828289731313684) (lf 47834326425623) (lf 47834326425623)) (lf 3293453)) (node (node (lf 10805829787) (lf 7895981168451274506268) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 16443015204) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 114359276273686) (lf 6510223393) (lf 6510223393)) (lf 3211583)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 128653330300956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028256) (lf 1103500669115629636) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 7010528444612839030810) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 98965106622488) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8412697181293080428596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 7969876220142187741192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090855) (lf 7674755351953225105444) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 1053942377691824182) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8634040102376557953088) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 118756651761676) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 13289062470) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738707987) (lf 1080989263955099748) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424645268) (lf 1103492968507588616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769417) (lf 6493974572352735019030) (lf 66526963769417) (lf 66526963769417)) (lf 3293467))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 8264961094718503436332) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 5534689829625983565832) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 118757591285786) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 139275) (lf 126452897726488) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 6051198665889813790732) (lf 119311039013063) (lf 119311039013063)) (node (lf 1974385) (lf 107763280150566) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 12885426187) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 8043744296414825070664) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206735) (lf 7453178241490100633620) (lf 15101206735) (lf 15101206735)) (node (lf 16577847487) (lf 7453376426261984362564) (lf 16577847487) (lf 16577847487))) (node (node (lf 15944730714125) (lf 1080958476085461016) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 1103486372243030036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586587) (lf 7453250300183650320406) (lf 6107586587) (lf 6107586587)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 128654404042796) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 82472499068936) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720617126) (lf 7674728328156437577760) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695879) (lf 1053928084040663068) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 1035933474257109050) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 6272613637970259607564) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 7453340383171314171946) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 14362435670) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766673) (lf 126458870415456) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 91269397528596) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 7969930299621600002122) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 15435874328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 1103472078994309146) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843359) (lf 7453367393773962166294) (lf 1843359) (lf 1843359)) (lf 3473717))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 1053941275965210676) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 7674593206973476683784) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941739) (lf 7453250307880231714852) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 12080021515) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 1053965465221333050) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756332376260) (lf 7010555458514021908492) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023543) (lf 7453376415266868084784) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 16107233392) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 8634058128869695373398) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713690646) (lf 7453340371076686266388) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3260687)) (node (node (lf 10671579287) (lf 7084360458003596869660) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 16443031590) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272225) (lf 6125039693076896153626) (lf 15101272225) (lf 15101272225)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 8412697168098940895260) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 1103496271471706186) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 7453277323980437848090) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 80999653353768227677749252) (lf 9328607256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 864791188308705334) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 7969885227341442498568) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 118758262374436) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 475147) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8855446067257749012544) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 6272568606372032331796) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 972891881070067792) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897410068490) (lf 1117021359777448042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578662) (lf 1103472078054785036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509769) (lf 7969714098252183502870) (lf 123709622509769) (lf 123709622509769)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 1053936877918699564) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 6493920521460625080328) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 7453232291282698944544) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647199) (lf 136348502523928) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 8265105215404137693238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 81373255860236) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723467824) (lf 8781541983078813581350) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516339626131) (lf 1116998269764829248) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 125358687682646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948553) (lf 6493974571253223391252) (lf 16174948553) (lf 16174948553)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 981884780365135896) (lf 2214830101) (lf 2214830101)) (node (lf 106115288719541) (lf 16442884116) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569883) (lf 7453277321781414592534) (lf 14698569883) (lf 14698569883)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 8412679162496524402732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495683) (lf 6125039683181291503624) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098570) (lf 7674737335355692335136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 94561892663307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 15033172026) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772377291) (lf 7010501415318493364236) (lf 15772377291) (lf 15772377291)) (node (lf 2007251) (lf 8781541985277836836906) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174817457) (lf 126459138850916) (lf 16174817457) (lf 16174817457)) (node (lf 14698602707) (lf 7453250299084138692628) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 130855440597066) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413179532) (lf 981902372551442456) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1414162721943142426) (lf 1103486373048336416) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794255) (lf 7453376400973216923670) (lf 1794255) (lf 1794255)) (lf 3408183))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 8043645206227906461748) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 7453277314084833198088) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177901) (lf 7453277329477995986980) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 1026919677798285323) (lf 10805715081) (lf 10805715081)) (node (lf 8707655931444491223180) (lf 117660629778496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756332327052) (lf 909828289194442764) (lf 129756332327052) (lf 129756332327052)) (node (lf 7986798679) (lf 118759067680816) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233365) (lf 16644137080) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482805) (lf 8634103167064992415834) (lf 1482805) (lf 1482805)) (node (lf 14564384919) (lf 108861583835156) (lf 14564384919) (lf 14564384919)) (lf 3277077)) (node (node (lf 1302679) (lf 8264961085922410414108) (lf 1302679) (lf 1302679)) (node (lf 11732417495893667069982) (lf 16443064362) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 7453205266386399789082) (lf 1859683) (lf 1859683)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505680) (lf 8855464061865049227292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557171361) (lf 16443441240) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603336999258325028) (lf 104463939911706) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652997285959254020) (lf 196619) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416491657) (lf 7896071254737473241142) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 111059801817096) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943847) (lf 7969759143044550311974) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 123154631229498) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 117661166649416) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 7305586274501646270484) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905708437688) (lf 107764890763326) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 711654513434574986) (lf 1053928081825431576) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 101717107957927) (lf 1103486371706159116) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570696) (lf 7969732112650693017622) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 8486367059599694495788) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 7969660047360073564168) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 7453250305681208459296) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 10470088732) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 9150566945342316298294) (lf 129204361732267) (lf 129204361732267)) (node (lf 936859236700815496) (lf 82472767504396) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1085498367919390896) (lf 118758396592166) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 98966516703378) (lf 981894678989979720) (lf 98966516703378) (lf 98966516703378)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 7453205263087864905748) (lf 16174948497) (lf 16174948497)) (node (lf 3227907) (lf 118760409858116) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1026926274868150296) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 134702523662358) (lf 136902151184567) (lf 136902151184567)) (node (lf 794715) (lf 909828289865531414) (lf 794715) (lf 794715)) (lf 3522861))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 8634085127377715462188) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495621) (lf 7453205256490795139080) (lf 13490495621) (lf 13490495621)) (node (lf 131407411765419) (lf 7969903254934091546656) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 11543863340) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 16107044922) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027415693) (lf 7453232280287582666764) (lf 14027415693) (lf 14027415693)) (node (lf 2023603) (lf 8781559999676346351658) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 15301640203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 128658296356966) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7969786154746709934100) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 4228128799) (lf 1080989262411497496) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 1103475378200330276) (lf 12685058221) (lf 12685058221)) (node (lf 1008926177661403294) (lf 7674755344256643710998) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3391803))) (node (node (node (lf 13490069641) (lf 9059893259) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912193109417990) (lf 119858847760436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 936849886690279432) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 7453340379872779288612) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 12214255623) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 7969876222341210996748) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 891820490707484740) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 1035945571099918422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 169328347742228) (lf 9150639022727563657306) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076770979996205891734) (lf 8781559987581718446100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 35736342732825) (lf 7896071240443822080028) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 16443113520) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 7305649328194964455450) (lf 7181492323) (lf 7181492323)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 548869) (lf 548869)) (node (lf 53330676293649) (lf 123155772080156) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581121) (lf 16443228222) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 7453232287984164061210) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 85770966892568) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 131953475846196) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 7305793433487435923464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833871) (lf 7453376408669798318116) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812111379) (lf 1026920779659116598) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 8265105220901695832128) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7969903243938975268876) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 909835988728627270) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 1117012563684425818) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424759956) (lf 1103469878763061256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 6272586621870053474326) (lf 66526426882121) (lf 66526426882121)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 8264952087519248678956) (lf 1335331) (lf 1335331)) (node (lf 869299194305052832) (lf 7305541231908302716936) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099008066820260004) (lf 7674755346455666966554) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11610988677) (lf 123154362794008) (lf 11610988677) (lf 11610988677)) (node (lf 101166211170440) (lf 123157516910646) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455614661) (lf 8781623031379431981064) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 7453340380972290916390) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 136348770959418) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 128656283091016) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502259728) (lf 6272586620770541846548) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941693) (lf 111063425695806) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236565) (lf 981879282806915096) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669463) (lf 1103473178103300116) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 7969741119849947774998) (lf 136354476007624) (lf 136354476007624)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404707) (lf 123156845821996) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 7305586267904576503816) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 7453340377673756033056) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 981870490002604060) (lf 1695883) (lf 1695883)) (node (lf 1053937981860438154) (lf 12885426234) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12175256455500754599946) (lf 7305604284502109274124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 909828291207708714) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 1117002667811340360) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953460909) (lf 131956025983066) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 7453223277486374420500) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 114362497499206) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 14630469656) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711688377) (lf 1103500666028621846) (lf 16711688377) (lf 16711688377)) (node (lf 1843419) (lf 7969849206241004863510) (lf 1843419) (lf 1843419)) (lf 3375413))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 12080070708) (lf 15369281669) (lf 15369281669)) (node (lf 56629748359235) (lf 90169080578056) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071985919098699946) (lf 7305658340891777351716) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 819754091852234763) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 1080983764853276730) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027366541) (lf 7453250294686092181516) (lf 14027366541) (lf 14027366541)) (node (lf 2040053) (lf 7969849220534656024624) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 15704580202) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 136355548954736) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788998) (lf 936849887495585812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162383)) (node (node (lf 10805829783) (lf 8264916049926136627228) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 1103512761596231716) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 118757322850326) (lf 53332287299617) (lf 53332287299617)) (lf 3244351)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 131951865233436) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 16443277380) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 7305676349792728727578) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 98965375057944) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 8486484157588052852788) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 107761266884616) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 7969903257133114802212) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 1080963975187660854) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 8855401031261475225664) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 5682272796012252938260) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 936859785516154954) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 1117018060974129252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1103500665089097736) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 828750302432985110) (lf 53332287234073) (lf 53332287234073)) (lf 3178785))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 8633895976193365557292) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 5903624711100845686792) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 128651921014808) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 6272559594774731063308) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856716849) (lf 7453376409769309945894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83417800140907063963435012) (lf 12886040640) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 8265123239698251857992) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 6051252713483388846100) (lf 16174948559) (lf 16174948559)) (node (lf 2023615) (lf 7674737355146901635140) (lf 2023615) (lf 2023615))) (node (node (lf 1946378261) (lf 864790088797028376) (lf 1946378261) (lf 1946378261)) (node (lf 9076626847213796245654) (lf 1103489670777962516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 7969759134248457289750) (lf 6107521051) (lf 6107521051)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 55528357404677) (lf 131952938975276) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715013) (lf 5903651732698609958920) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870067985174806694) (lf 7969876233336327274528) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 13422362682) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 7010483400919983849484) (lf 15772278987) (lf 15772278987)) (node (lf 1666396739890462770) (lf 7969876238833885413418) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832447000599) (lf 14630838362) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 128657893703776) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586627) (lf 6494019607249497178132) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 114362765934666) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228692) (lf 15704342552) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629418) (lf 1103492969715548186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698602703) (lf 7674728322658879438870) (lf 14698602703) (lf 14698602703)) (lf 3506485))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 7379562419573154644020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834057990211) (lf 7969741112153366380552) (lf 47834057990211) (lf 47834057990211)) (node (lf 15906726061) (lf 7969759141945038684196) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 12080734260) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 1080987063388209210) (lf 130303739076749) (lf 130303739076749)) (node (lf 114362766885004) (lf 7453277316283856453644) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147495) (lf 7969885249331675054128) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 16107044875) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 8634085150467459645526) (lf 12282388643) (lf 12282388643)) (node (lf 14564384979) (lf 104463537258516) (lf 14564384979) (lf 14564384979)) (lf 3293455)) (node (node (lf 12819095707) (lf 98966515908636) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 1103512761730449446) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101206689) (lf 6272613645666841002010) (lf 15101206689) (lf 15101206689)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 8486484144393913319452) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 16443326538) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 909828290133966874) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 109960223064088) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416508041) (lf 12214288438) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 108860778528776) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192058031) (lf 828755801064947750) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 1138746) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 8486529200181396406336) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 6493929535256949604372) (lf 1958095) (lf 1958095)) (node (lf 25233924184) (lf 13960151120) (lf 25233924184) (lf 25233924184))) (node (node (lf 120407194837147) (lf 1117024658043895920) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578646) (lf 1103473177566429196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 87970996813846) (lf 136904298930391) (lf 136904298930391)) (lf 3293473))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1080958476085575724) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 828743704423596040) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 7674593220167616217120) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044590002182) (lf 810733704162213916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 8486466144289054965814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 5682272791614206427148) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507191877809) (lf 7674755353052736733222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626117) (lf 13422878792) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333678124) (lf 126458199326806) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027399313) (lf 828750302298767380) (lf 14027399313) (lf 14027399313)) (node (lf 3187075) (lf 111063828348996) (lf 3187075) (lf 3187075))) (node (node (lf 2214830093) (lf 475160) (lf 2214830093) (lf 2214830093)) (node (lf 12416639157) (lf 1103512760522489876) (lf 12416639157) (lf 12416639157)) (node (lf 14698504347) (lf 7969786155846221561878) (lf 14698504347) (lf 14698504347)) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 8634040091381441675308) (lf 12148056227) (lf 12148056227)) (node (lf 125907571876035) (lf 6493974564656153624584) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 7969885240535582031904) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 900814492534374444) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458404) (lf 15301640250) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 7453223273088327909388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 7674755355251759988778) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279848181766) (lf 15033171979) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174686353) (lf 128658162139236) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 7969759133148945661972) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 118761215164496) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1026940568519524376) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1103500666699710496) (lf 12953559221) (lf 12953559221)) (node (lf 1794207) (lf 7674737329858134196246) (lf 1794207) (lf 1794207)) (lf 3424567))) (node (node (node (lf 9740205143287027277830) (lf 3219847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 7969786148149640167432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 7969786163542802956324) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 1053941278180196404) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 119859653066816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 12349177868) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 130853695766576) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 981902375571374166) (lf 48929945329673) (lf 48929945329673)) (node (lf 29140480991253) (lf 9150612001129799385178) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 7674755343157132083220) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 1564831) (lf 10469457948) (lf 1564831) (lf 1564831)) (node (lf 11732412989545260630046) (lf 1103490772168654896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 87971265249306) (lf 6913040483) (lf 6913040483)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079196) (lf 8855473069064303984668) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 1103512765085892696) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603336999258325028) (lf 7305793443383040573466) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293082253) (lf 1138712) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589961) (lf 8633941017687197483062) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 8781559980984648679432) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994831) (lf 7453277330577507614758) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 125351036928011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 119860189937736) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 7453160227091591118868) (lf 62128917192783) (lf 62128917192783)) (node (lf 1121531563521802424) (lf 7453376422963449479230) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043492070650799079562) (lf 819749693805658136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107957911) (lf 1103490769752735756) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687688) (lf 90170020102166) (lf 123159866687688) (lf 123159866687688)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 8633941012189639344172) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 81372987424776) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7453277327278972731424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 10469212171) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 8412724203990356328502) (lf 129204227498147) (lf 129204227498147)) (node (lf 972888033719779464) (lf 5903651734897633214476) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507124760752) (lf 7453277332776530870314) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 98966046916740) (lf 1026930675263766600) (lf 98966046916740) (lf 98966046916740)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353737) (lf 7969714097152671875092) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 130855037943876) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 1053947873035026456) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 1103486372377247766) (lf 16711622839) (lf 16711622839)) (node (lf 745501) (lf 936849887629803542) (lf 745501) (lf 745501)) (lf 3178801))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 8855446056262632734764) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 7969714090555602108424) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071986469458690250) (lf 111061412429856) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 16643981370) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906463941) (lf 7674593209172499939340) (lf 15906463941) (lf 15906463941)) (node (lf 1859795) (lf 118758665027626) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 15301959780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 96766955749396) (lf 981902380672499858) (lf 981902380672499858)) (lf 3195149)) (node (node (lf 2080595991) (lf 1080992560946429976) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 1103478676735262756) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 7969903249436533407766) (lf 1843297) (lf 1843297)) (lf 3440955))) (node (node (node (lf 900799099506311300) (lf 1105931) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 123157382692916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 972878683709308936) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929895) (lf 104464611000356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 128655746220096) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7453376395475658784780) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 909834889216999492) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421454856) (lf 1053959969609433174) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 103916265447589) (lf 8855491120846208843872) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 114359142055956) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 53328528777241) (lf 8633941003393546321948) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 134703731900490) (lf 12953575583) (lf 12953575583)) (node (lf 6913024067) (lf 7453223280784909303834) (lf 6913024067) (lf 6913024067)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p32304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d43c250ef8106037416a803b012941fe007907f0f5143b604681f121b943ae0f380d4a1d310dc2315067a0ce0aea7bac08f1ee93dfe0258f7e9fe302dc3578ff0a1cf018413c50e380ca438a872c29d05e5438e2ca807ea1c306940c750a180c2428286fc0ff0a0e035286ec0ff21b7142406a47458e8a026286cc34301a9435e1a280d48eeb21343ba50d582d201ba869c7410ea5216e42d87f90fee103a868c1a50435433e1668334a19b1d4c03b50cb811602442785019a03202da864c3051fed202e43b880aa18f023c18880d4a18b03c406a435186a2035226bc09109ad430e29c86c0a17f078404290bea1830e4480350bf82160e4480d50bd8576002c0c750bb8062026285cd0590f5d42de27c805d086a126423c50b5816e1d9c43a875300e542ce02e816d02a942c60c785bf032942be3b380b69fe33fc419d4ffb9ff609e23b6c76d016d217e43c885f0d9d429602e90a4a15b0f2c1f850aba0b21f0a854c4370909429e02e8076a14b00d403750a382da038417f9006a04f102419d500780ba1dfc41287a904ee002c00290068eff01743ad877f204d406680c827c8edb1db43f4c84d0fd1428608581df010e0f2c1c8818f212240743c4473b801e02dc39d8738a13f20943d9509d80ce07d42ba815ea13721943fe5099821a41aa84bc8250f191d163a280b6a0e31da405b40718066017407081a700e241c40975095a10a103a849d05b041142460858152856b0f2c15a508f810e0ad23eec8790fb9423642687b0a1170254844c7b3104a1d92843c08b01e20b9c81e508590d61fca841ca852103273c0948a0ca0ff20943a1481f90f2207a435c86d10d51dbe3b780b6a0fb059c1bd503986be0dea7d5c7ab1f560cd27ebc22d20723fda3edc40b1fae1f6a147c28f075541ee7ec8378a0f3085c21350778a721af283ac35f06f141ce0779016a0e31dc443b8754a0df142c06a506d81da1cda42bc0bd0186215a835c06703e60e8c0ae5069882e03d410d505786be415a833c0b70e761eb2832c8750f55418e0fb80d4a0c305b4037505f880e0cea82ec8650f49416e3c9905990ca1d5a822c0612089406e02f80b72036056282bc37904760f4282ac87b0fb5414e07e90518be2088a827c43909e941361bc904b9fb21c4a824c7ad20420ce2823c0471f414116019806e9fbf3f7c389475f90ee1d7a7f9cff30671410e3b387ab016e062c15d50418c363ffe3678fff105d40fe079903d809e02aa81dc08700c208b48159039856e40de3d1903590ee1eb280cd0190f4940ce10b842a900b018481547458ece21d43ae47378116011405540078f421ea439b87450ea6201400350318ed602da003c00700e5200e05b84790ed62194401502f8f4240aa816c7a9104a2012815c22d04f140a60e2821aa04f01bc0018152a04b025419a90238ebe408643b87c0a03f406c05b501d90ca1dea80dc77b203321943b547c58e8a1f12003c00708f1405e04581c510ad405643a8776a027017c01a80e102da3fbe03780b71fde1d4a808c84d0f15401680287a0a01f077c0a9500d90ea1e82400c8770f0d1d0643a88008e7721dc3b4400983221e1c3c5873b0e821da440780b70012131a805c78f0415068604681a0a01304340ae477d8efa21343d3500782a601bc3bb900590ea1d4a801c791200321dc3b84fff90f621727fcc08f1ff13e660488f989ffb1d143d4484390f2210a7fdc7a9016e1d143b74ff986360b1a0d1c08d03453fde1168276834704540d14ff5866a3fce05b8ff18f7e3fbe43a876690af0134055474b8e96215a7f6c51909d93fae04681a29fa314cc35c47d98d2a1cca3a7c74f0fb108ee7e887da847308e411d86e49f7f0f6c7df4fe9814213d27f3c44b09e93f9637787109f933f243ed4fe386be3f8638a8fdf86f63f6643487c990f21f2240ec6eb1fb11d2643587490fe6102a3a8c81d0ea2219c38a4fdd864a102a7edc3df0e513f661b483868e3b1b9c38e4fd78ea21fba7eac40d072e3f4e3f787d390f61f4a3e5c7cb081a1d243f94fd190f61f1a7e7c35d06f53f360a7839690c321843674fcb8a7a1af23c1c6fb0e651d363a687829f9321ec4334fc78dce1c6a7e2c87b10393f0e43687ca9f83009c01486149f7f084c05081d09f7b1be42c28fbb829e15a27dcc6d31eed3ede18d82c29f6b0ccc101840e9f670c6416245518aa21fee228800f0ff621d439a4fb18cda135427642e384620b8c1614f8d8a2615cc7c64faf8122143421f84d69f5b1bac1e083d707093eae43a87be9f53144c0fa857b0bb93e9e1ec87289f4b0304068821c9f47125c64b4fa180ca03d403f4f9f818e03340164f9d846608d43724f9b80d614342424f998a1e135a7cbc38302713e5607a8f9383ce086a7c8c6b90d820c5c7c7c51701a93e360f585dc844b03d403284b700fd087e11280bd043d1c862cd87209f171b9c37d871e9f1317bc7c3c5090a893e16293880110ea204a7c1c6eb04ca18b27c0c50700d6129c21b84869eff019407c84b500fd3df637985910e293dee1f087289ef31b547bbc3db0e513dd618e82c69ee708dc1614f718e26186c7b7c869106321e44184f6d8cf61ca27b5c6e30db607b40f783ac9ed3044c08e81ce9ecf1bc42c587149ecb1bcc38a4f63865e1ad27b0c36507ce0f3a7afc23706320a327aec32f05ad) (ReplayFast.packedGroup 6 0xc0419a84091cbd268611680870602019c07a81e702ba040c0868ea31342332469680dd05a200e4766c2b70f5a1ecc43b88250f821d9419a8095080e43424d0c22d010e0c041e58ea7057606943d68f9510ee1f044d08cf5035a35924d0c407053a10741e082f11342288e16882cf19ad268619a89a1144603740948cb29d47019c0f3815d020608b41808ea3034a38ac753c08703c20f2c76e818e9d4703d47ca873707b219ec872842284f30c0474d8e0703c20f2c13c8e350812039c1e583011d4e3a8a754c0870f2a1e4442688770f621e1c85e4ea7810e0a74734822b059e3eac15d47fda0421eb213cc08700ce079c0ae8027002a040c08b810d1a9609e466e80dd05a200e40d6878ba1160ae213cc06701ea01fc5f582791f2a1cdc229c3d91ed909e6247808717d606940e4818f0f121e2c432884d0ffa1ec415d82b9001a001411582cd1cd20a741c3826f0c2e116c2298ea880ef01dc13c8f269b6b39f414e8ef884f309e470a8e9f1d7e36d454ac08503c20f2c185822d07221f9c15d42799d7609e476d477b8cf613b213cc30104f2362c1c8822d010e01847fb87a510ca1ebc15b82cf0ed737fc14e8e1684f308b4043830107960aec3d788650f4a01841808fd71fed05660f080610722424203bc159152a3a9c7728e1b1d9a32146e28ef900ee05b40b881691c8e3c946b680ef1f2d01de3bd810b03be038c116808505fe018413c8d6d00ee3e043b58e469f03301407790170cf607ac39483d9043501de13c8d6d00c206940e28e4700ee1e160ef80e30eae21943c987778b7a082a03bc0e300de00dc78d807709ce3c8c24c84a31e3e3c9403585130ae6418213cc10b03be038c116808505fe018401990450ea621d439a87770f42410c007815504f213dc21684710ac23c7c035848c8ef7042c0ef80e3045a021417f80610f0a391c0b68f81034a069c6b6876b8ed640ec15b862f0f5e1eb443288770eae1da43e0806f00ee02dc19c803708d640623b5c16d01c608b417f806101160b341678e7d009e02ac05d80c101e60e0c791877b10ca1dac05b84fb1e3e425c24685610ae605547928777094621d4866448d80c2418424687530c5e21d4817509780520502830c06f00ee00dc24790a91e351dee0b680610eae1dec3d28077216609e424784990ac218bc2458f1e9f0305b408581df010a01840c887890f0e219443b87570ef61e943b4879100de01dc8598279016e082c01b84690c5e146c7c0478581de1e140b881691e4a35b47cbc1c50f5136962f8821e8f0b042c0ef80e3045a021417f80610f0a40ec15b862f0f5e1eb43d9886510ee20943ab877b0ed21e3482290a500de01dc0aa80b7032235b473e802f091e11a427b81a51f2e3c7c00d8029090d1e1607780e3010a022c16682cf20e639f46b6804f208a02ac3a981a510ea1e140c84195810a065254ac159152a3a7c74d8c6b1c0e369404383cb03c2042c83090b0a07b021c04582bb057208ac166903d1cd14186071805d0796021c18087890f16219442687570f620aec15c8005059a425c8308e34a12f017483990d51a951db63b683f6952b056454a8fd7872237827c6c40907e53bb604281a5038a063c0838d1e9daf17c42a24a958616018454a8c531c2a38446c580e3010e08b40f190a31fee401c6fa87a502d2219469687af20e60b3415b4a95861601840428a9503c20c2c75f8dad18e62fcc85180e31c7a401c76381691aaa071402690730cf61ca41c081428f5307ac2f6821c82b3425c0ac87a91d3e3a6c6358e0719ba0c0404383cb01c60b4415c87b3104a1d9485d47a9872243dc6c54159a12e3f5c84b87a9010a07840ac8e9f1d36337418083cb05a20ae43f3c7ad10ee1f941fb415983c20214030830b0fce31d475f8db519de0f2c116810b01b200c415d87af0f5a219443b873d0ef61e943b4800f02b209fc05b842d08e2158431784f71dda3b46035848c8fcf0c2c03080850fce2a561e5822d05761ebc43287a51fed1f9e18581e1010a16a46d68c732146038c71e900702e23b643f381eb0bda2a541118f8d0bba03f476885611dae13ec85f47e782160c2c03081e1010a16a420381eb0bda2a542ee856107ea056480e87e6a12f3a9c7728e1b1d9a321467c82ff010a08b4071803105a242b415b50198a3a3e0678d8f1f1f023c8a3d4d0fd0f523f5e7038e1519923844030830b01060b447eb47a9a1fa02140f090fb03c2021418587a91d7e36d41e5822d021606560ca8edda11a0aea3d4c7a9080e425c76d4a9580c213dc289851720323b443198edc8f530c2c0f080850f522a54071909721fe042c85190071c7a05c476c85ed043e06940c8878710ee1f941fa4a9598e60f2c54a47a986160784042840921fe042c3d48c7319ce38f40719007006205c476c85ed043e06940c8878510ea1d7404b47a9861601840f0808507961ea287fc30b00c202146d68cbb07963fdc1689037057143f687e8e070722362a87ec08503c243dc87dce9f1d36369466e83010796042c168819505724236846878aa1ef021418583911b6a31246d68cbb01c60f2c116803105a20aec856c7b3104a1d9404c47eb904a1faa84bc30b00c2078485690f71fed1ea67fb8195212e1ea287cc30b03c20f2c7fb83f721ef1e9443287e6a1eb3a8c879c3911b7920463f68810a1e3)) (q (ReplayFast.packedGroup 6 0x2164423483590b220fa412c8591069206e43d881a904721ec42047ed90f620e22a9c7ed0aa51ffe3f687fe90432094427479f904a1e7a2e1c84d0b85205e42688168f2b21343ca481990ee20623a3c8770e8d1ce643b87388f3721dc3cd46cf90c61b3a40dc85d0d9d170e41185c2903320842e145539036154a40bc8190aa51d1e40b8552801f1d1c00747438e86003a39fc73f001d1cf639e800e8e731ce400747358e6a003a3b4c0e100ba1da266ec3cb03c20c1c1f84c7580c24322639c10b00be403a635c05302712fae0ec90268f6707a483447ad811e3eca3d2c08f1f6d0b8e04782e28f1703f47c446278dd2189a1c4c6eb07110e2e375838a851b01a414642cb811e0b2a161c08f05850b1604782c4858f023c1634771811e3dca164c08f0591121e035848682bb019c0ae416380ce058a0b2c06702c901fe032807e8157022c055416180ce05820afc06702bd189637486248c5b1ba431646298dd218a2315c6e90c550e1e3758386871b1bac1c643858dd60e1238fc6e70e3d067e046819e833b02340ce448980d61222245c06b0915121603584848eaf10fc7cd42258096089239bc0691ebd09e60e28e6880ef01dc793420d9f560ada091c0e7020e05cc0d380330ee102de33b872880ef01dc13c820d016e385463a8e9f1d7e33bc04281e106160f2c11680d905761ecc412878d0e6e3b848218e3f0352409c7eb8d5b05a61e2c73a40b7860202dc0918e07199238446fa808305a208b476e4123860202140f081230eae31cc6738e3d01c600c420481a917d640946aa82d51cda3b1c3c5c38300a6043409f4769a12601ba3abc30100ce08b48108f80857315dc67f4123810a0c0474d8c6b1c6a33741e580e3035200c4168878a816f3b6c5f981e70602019c04380b71a5a381c6298cc90066018411680e305a20adc3d787ad0f66219443b88250eae1e943e0876521523fdc19a809502460fb40ae80291d6d02de5f981e70602019c0f083cb057205741808087079608b415d87ad10ee1da43d788650f4a1d5c39e806103c200a40818ea71a96038c05b902b09ee18bc6b981ad0066003c0398471091e121c67f4d738c5e13dc6598031001e01cc238848f090e35ca6a5cc3b035a30a215cc08719ba352c1688107035a0ae4846818e97e7079c0339008841b01dc1068e151d3e3afc04281e107960c2c11682bb0f6620943c687bb1c7e409c5f98d5aa04f021408381a7031d1eee03381e702ba0054081810d14d9083613c8077041a384474d8c7303c21eec71e840917d62fcc6aa4f8d8c2200b25f9c10d1f2d2fae0718173034e424c82247bb83ce2fcc74d806702ba005473481e700ce05740868d55034a040c0b185751db205dc3d5c03301c61dc6822875510ee1dc4098478790b21eea106c27900ee2fac03387871f1a314c6fa820d212e34b23b3c383027d083620481dd01c608b403080870602022c0b990450ea61d5c43a88650ece1eac3c987c3016e0adc1068209204e0b34167851f034a37fc81f8e269f1b019c81e8f8d212f04347c0503d8602021c11683cb05761eb443b87690f5e21943d287570e7a078403081071d4e069c62e80e3006602dc815800f00e613dc317842d08ce123c2438e529f1b0c04043822d07960aec3d688770fca07847c68d3c8f0f021c180806718d6381c71a80e303c20f2c20490971a9604340ae80bd215a21dc3c387ad057640f400590e0a15b1f941f9509782e6069c754820897d701dc84b8beaa153038c8225097845a079c180806702ba0054081810d14da38aa3d0c22d00c2021c2bd85751c4638a424d80730ea621d43d087ab1fee0fbc15d506189d21ca275cc7290cee0f041374eb7845a018404387af0f5a219443b873d0eae1e943b4800f00e640ac05b8467091e18bc27b84871c4539a6077808b0156086c848867b07b20bca536c0ef01160f2c75381a50156086c33d83d90e521bac3698bb10cca42045364beb84f201dc6358e07079607840f380ef00ce05740b18103021a352c5f5803301c601740f38087080e086c11181a5031e1e24432875700de01cc0bb8eb90aee17c475784991d6d2fae0198103002a0f2c0f080e300ba2fac0778087060241841158e69212206940c787890f0e219443b87570ed21f040378073016e0cec0bb848f09ee1ab428e8eb91dae3ada848c0ef011602ac845c67b05da1ca2830c103002a0f2c043830101160aec75387ad034a21dc05587c1219d09e613c8ef2a087019c0f3815c8e6f0214081810d031e06b46ad427980ee09e439b8edaa05f0f74751c67b05e51c6e2cc871a9343088c1e485950e371bfc38d47378602021c11689a10e6e3a8c6648df505a23b7615b87ad10ee1f0476e4ea3845a0c047518cf51c82037416881a91fad4086081810d1d4e406680c81a9034e32ca80cccd3035a34f2751c22d1d460b441679017853a335a751c301010e0f2c15d87ad10ee1f043d788650f3a3b7466980dd1fae06b475180471a793f5e04383cb05761ecc41287651d4e000c04a4edd86023b72751c1a519a606b469e810d02720dd41c18e310076094a39bc7371c2e08b40438301053a37fc1678ea3056d1cde116808706020f2c15d87371d4e040c7cbc0671f0307d40ae473781da069439b82cd1d453b76073840906693a8e3d688770f823a8c0738e5e9d47) (ReplayFast.packedGroup 6 0x403413b838f1dc31ca470ac6eb0dce0f224d6c0ef05de086c0e481c521522ec439441b183620b3c6a387ab820e1eaa0d8c0e3045a0bf475f82b71a8e1ebc82c90a8807b0bf403b803d135a334c62e82d101ba06c24d6c9ad01ba34224d6cc9d1e260a7481587b2807b00f472f420d89f6394a01ec03d041a32724d0c3a31c29083603b8ebb205a0a8c077804500fe07a411682fd082e1ecc7b98223038a0adc6bd87af1d2200fc3ce905d04a609dc60b8375071e0f244d0859b02c63d440b58de0807b3aec03b803d01ba08346698c29135a0a7467a4be3885e11e24d6c0dd01d6341411682fd05e2288c15b87af20ba09dc1c78cf503d2035c20b87b30446268c7728333208e14fc4d6420d807a397c03b820d17c539b63458c9e97c703ac64c8b8d18f6105c0f480d704360bd60e49060841b03ac06b8077041a0b3c1988be3053a011403281e9011601fc7368f0f0a6a14ac4ef82f501a92f8e166906d03922f8c8308e8c841b01dc816820c85eb0c8c331420d808a07a406b807f0546105c3d9820d0446072419982f5135626b43368c898a661b0217ac2f30cde19d44ef420d882e1ecc4df89a3039219bc179403d9d760bf403b8ee1007a334c62e82d1036306c47fb403d845a018417e8087041a30a41688841056e18bc3d7909f203a41743b28277071e0bd45f98c4903be042c0aa876f0ac211d427b8c911da210b421b8743007a322217acc291a960bd461d420d83d20834816c29d1e25083607a822d041a101c10d902b834a403a813c5f71ee1403e51182fd1d223a9c6844ee583d226ac0e987271dca198a106c0871d3608341688cd685eb00e404a42f185ea1c9c1784ee19d7601dc770900f1cbd40961678fb31355404e33d82f307ba3b1a807c22d010e07a40779073038a0b34106840704353b867708e5ea01314d43604ffb85fa412415b4ff79c620a747204f9b810e101c10682cd20da0f6c0e74ee19d7601dc7708f9b18f53f5e02780ef05da3e8e0e480aa9f3730ec07784171f460b341678c63009e02ac0e48f9a9f6f13f47d54fb38cda1ca27cdcb8d1f353e8e20b81071f453eae3988c9e9f4708b417e82b7171a03bc0f4821b034a07243b98c631f370bbc3944ee19dc23dcc7894f898d82277a7c0c45b0cee3ee43124c7398ea1df46394f73859e3d7e14e8e909dcb0c8c2024ee180ee3aec11682fd056e3b84789829d1af6041c74887738f5e1dcc01f81309dc306943d981af1ac93b7682c806e9daf1d3c3674785821605b40ec875321e21e140c84ec7809a050a3bbc06f0ea61d6487887950eee064275fc22b006a3ade15b90b900dd3a9e01d822b1d3f025484482b69d37021c167822b041939d685c8072836300ec11582b7213e1d940d8443d887a10ec37242ef85de39b433689ab065e26fa736c6730cda277a70ac5c902c50ec63ce87ae80ef01dc75d83b11c2a3afc772822d060e39a61e58e3f871e33ba71ac1ad1c0d35ce17f887581ba00ec16a887487630ec476d41b1836202523f2c3830f43014c09f477f8eaa1d7c04b47678ac2122a1d8cebb045a0bfc3b38077071e0ec466482d1056e1dae3d7905d18e90ec611682ff07620aec15b83cb05a233e23b3cebb00ee0e3c6b987671db509e602682788ecf3aec17f876b00ee0e3c116877f0f42321470d8e47109a048c63a8dc51ada1e8c81a82b7059e39f40268ef9021a1d9a3dfc2bb206a1f923d0c22d05fe0e3c63a87a30f4e40d43f482bb079637d420481dd07e91dfe11682ff071e03bc3bf8c85180a31d43d18ffd206a1d6c15b82cd059e41cc73e8d6d009e42a4055816902ee07246e28ef91e4a079c2f68e3f21391dfe1c7877f03ce03bc116808705fe018463a87a31ffa403482e90350eb61efc15d82b707960b341678c53179e41cc6ff80e31a5a013c01990a9015601cc0bb81c91c2e38a471a90310f42057c2f68e3f804e3ae41114e3581de38d419d84071c7b17b41114e3589ee123c356851d1dae389a3bfc22d05fe31d43d18ffd206a0aec15b83cb059a314c6c5907301c6078c3bf81691a59381e08388628ed73aec03b838f0ed635ce7728e151d7e356e18383cb045a33be15d83b18f5e417413b43a987521b741d8476b8ed63b6a43dd02d08f121e63f483f48ed73aec17f8077071e08b463a87a3206a0aec15b82cf1e4e0f2c3b5400981120022106c2fd041921de1838fd690eb020c812474581061d12436c0611ff515462a78550800f018c003486583b6404a431c3071d4d218603090f8856b021c15a485d861642fa038c10700e1216603590de909f076c859484d83b6428a423c08321752106182903a907f128c7d147218dce1c82039c05d00e501be02e806e80eb017403a418f810a063a13bc06104ed02660418098813b020c04e42b7810e0ada0c8c085032111e60318478812b020c04a44c98112132223bc06308ed064e042819284f7018413d427f80c209fa13ec06104f9055602f815482af017c0ab415380be054a263c089098d025e04180968137020c04d42bb810e0aea38dc6e70e3520f64368860906721b441e47d790da1f5a415c86d10651ede43c87b68e7b219439e479d90ca1e723b9c8650ee5202643a90ae8e6b21d439a47f990ea20223fbc7f90fed1f8e3fc87e28fa31fe43e847bd8ff21ef2414c82b1051201e41588069073))) (q (q (ReplayFast.packedGroup 6 0x1b3a19dc2ff20320cec80b8039053a351a367c10b010a039c61482d10352208415b468b81ce0bfc14e8a231a1206a47538e9086770b3c753803f19650bbe11682ff1a1209e607381a905a23a7a01ecebb05fe013c03b803d1c2233246fa822d05a2037415b909f0eca09e44238c5284f30a743d98dff034a3a9a01ec03d1db506c6231867709e1013e0278ef2825f141c242412386f21f243f8840a809f013c76d40f3882e03bc0f489a10445013e09780f31d760cec03b83e504f2039c0918c53009e34b402690991b1605b40ed89ad0d9e37fc1668383015606940e584e71c4200dc177806e824704bc07982791d7601dc0d881232132204c34546cf81ce08b403082fd010e0adc42087af206a18bc82c901d20e201bc85384f7000600dc247846b09ce37347968767109d1a2e84c80f309ce378402690990d160b3405581a501ce1e1479b468b83b2039c116806105fa021c15b88410f5e40d46f0862f20b24074838810b109e429c27b856108ea123c2458f42825f38ac09780ef0d9e3aec03b868b03611e1601b878500dd277e84887528d17048c84c868b102705b46f0468b824626b440980a103b2035c03082fd010e40fc398868b1d25204e4d68e8d0706028476346cf807a37d2097c6cf1c55013e11682fd02e600cc85489ad0ea61d546ff900d20ca40040278277100a0adc15d86f7059a415c1b280ab07a206943ef812f0fae04141cb46cf84f23aec03b81b103b2039c0919099182e37840b689ad1d220e0c81f81a503960bbc03780370e5213ac79b42ef81ce08b417e87530eb240343ca827704120e3c20383c905de153e37387288247048c6bd42799d7608b417e833b00ee0f9401e8bcf18a637d40f484170446086c13c81a51a5a26840198d8b02d204144d690a90ea61d5483290010576415c097433b9de60cec76d45299012402a28fc7e30d9d0cee715806d03610ae6013826e836300f475d8077036202fc05e80ed01e6326407381d9045a018417e80871f6e1dbc7fe87c504ee0e3c202840713be0cea0d8c0771d7600f415c8c9d213201340ec807f053a2fac0e5851f036212e47a8816f1bc106c6073822d00c20bf404381b11e9e13f43988f548a3f069414e807f0a52147a0d8c76f213e06c415b45299d220b3c05484e91356409436986648a3f153c247808b03b208b4030851f0a51153e0858de08a53039c17e80870ede202484f878f10260adc10482cf065e14a4746451f80ca08b417e84f70a3e0adc1678e8d09fa3e24749451f80ca039c0ec822d0f5e1ec480e90110f2a064410585a90a9e12c47a784fb0a3e3a1c1678ffa97d7404c83648af8bd615cc25685dd090a11042dd482183b21ebc3d89035203a40443ca90710322082c27b85a90bbe07dc39885dd193e15842818155192215ec624468b89fa1abc3b788210d15153e0fb85df09ee0354191854f09fa179c7a9454f9bba05542b085dc85730ae405e80ed01e630ec64c81a70a9e059c0ba8c4919360e8c457454f817a02fc07381d90f2e101420382090a9e277e3578faa8f2f0e3c1d18c731891153e05e80bf05fa1e5c3c787c520be424215cc22d05fa0ae42a782b7059a0b3c5f58c3b02ce05d46248c9b0746277a5f5c0e703f201147cd807f20da0a746a381cf02ce05d41ef8d9b1d1e0e8c0f981630b320f222a7c22d05fa1ebc82e8277071e153c61d816702ea31244ef8c9a8a9f0f9414e854f1d21277e0f988af8aea058a2a7c2fd0f5e4174402822d04ee1bdc3d890110f3a039c0ec8061010e0b3c74d81fd1af6041c0b38beb007e06441e682550e7a0e5c2fb854f1dad0ae604581f9045a018417e808705720adc16682cf1d6e3d7c631804f015613a40e783db07be1dcc45789bf065e277c35d852f1f130c8c8314f5f808a01fc7bf906d053a12bc74181a51a8e3a1c0208107085e04c4766c7750e7d3ade16681f91ebe318c02780ab039e1c9c1ed83df0ee626fc1978f888ee71994302861304dd0ae664e829d1d2235ec0d381070ee506c61678e90807b3aec11682fd007a038c0d882b92126334a15cc1b1007a3aec03b8ecd017e03f4071822d05fa3adc15c8cf521270b4415b909f0eca211a15cc2b903d2038c17e8417213242443ae9093209307a403080871a0a32ec0ef8405071e31d47fe876f09fa412215cc22d05fa0ae467a82d12146419415b42b983d2038c17e841721221d4c8518cb31a0a00cc0b4817700e632ec683849907460ae40b150a38eba038c849c2d1108d3ade071822d05fa424c75b509780de00c467a509383d2038c17e841721221d4c03780311a114246116900d211b09dc1c784049d9b06c401e8ebb1d9a01da75bccf505a200c475b506983d2105c84c8223197605c42f68d069d9b08b40f48ecd1a1141263988d0aa08f15ec7684ecd81c60bf404382d100623b320d8c1b11cbd41160c7908d057540fe1c18ec6a05b396c27e87311cc106c601e8ebb00ee06c4816806d055140f67ce826ea077401463a502d81de07a420b8223043607144d08ff79fee05a40bb85ed1bbd40ae82c80729fef347c7b9c1710bda35e2772c5150f5710dc24341b183d206c43d58ee497ff13ac39447ab809e2ffc13c90911aca06943d54ee5836239ec4d6c0e305fa0b3c75f41b181de07a411682fd082e086c0d281c5039206c417789ad0ea6) (ReplayFast.packedGroup 6 0x288e8488753212d123618a841505320c1424689df8ea607dc848448da14a01bc0188cd68413277c1828a230ea608b483282b7059a1d643ca900d18ea0e3c5d88e41041212346b24209862a03c402680ab034a08242038bea97ff019c0f980d49763288c3a9900d18ea0e3c18a841517d5288e852806f006e00cc5118e7b210e35ec0e58f37182e2ffa4efc315060a10640f489df214a01bc67d80331cf6268484381c5176133ee8528a2385323a423d5c5ef044505160a28e2a879b106c394414583263aec01e814501e203ec1e68cf91c8e06a4182804f1cfa0a6477c43cd9d1e0c1411683cb079a0aea3cbcd0b19e906160f381848eef335c71a8d4688df32ec71a8d1e830b108410d414583263aec182822d007a05140f0846f19f200c403787530eaa41943af82bb030a025a237c1e11d1e0c14116879720e635b4083803300de1d4c3aa906520020aec0c28130828b00f475d819308de0c141168145079a0aec1e58cf9006201bc3a98755201a1d7c63a838f1d6e35b45f98e4708e306a404b43cd860a021c03087af206a416482e907100de429c40284f7006e00c4247846b0c5e33ec3d58cfe828b00f475d819308de288c77c8a23060a1e5c2388e47028a0c942468d6d009a02ac0d28777079a3afa741c66d0cc90f36182822d214a1d4c806906518ea201415d86f7079a0e5c7e9840a8eef1da414c80351cf912360838033034e1dda238c067060a08b4043806120e635b4083803300de1d4c80688090e6a201427b842d08e23c7c2bd848c94470c14116808700c20f2c51182bb034a1ebc81a908720b2417483890a500de429c40284f7006e123c235862f1d061eac7434eb7835a025a685ce351ac911be182822d08de37141e58a23057606943d79059214a01bc6cd80311d6d11be1828d0b200e0e4477c810b08de3afe14c8e7c88df0c148038391045a021c0308035214a1d4c80a900d10121cd40aa880509ee10b42b0846f0c5e3b4478f4eb7a10e32ea3cbc2cd05ce3afc73e41939d7600f40c9877f1d261e5a754cc491c6231ea3cbcc7b082a0c543cb8bea841b083472d4e9b8c0a1892718c1f3062a10541d184049b6b19a46a5c68f0cc5327e0ec81df1b253246182822d010e0184818905d211926b60f48419062a10141c78c7283273aec182822d007a064c07b80f101f6314c6428c5d18523a3c1e581a9135a41120c9c03d03261dfe629829f1c2d064e75d822d007a064c3bf8c91193e321443189ad935a000c66ec75d012d327e182804f05360a7c73d4c9181260c1411681a50352406462e8e47008e0f2c15d87af203a1e740ac8d9320420a6c09c8e3106ea00ec16982528eff0c141168c910efe32141e58e3521420aec61d8c490f5e339c5f9477f860a013c6da8305045a0f2c43182bb02061ebc82e88950efe410a648c093060a08b40d281ad192232146a583cb05761ebc3d8901d0fd205646318f931891324674d8305045a0f2c15d87af0f6241743f488951f2a10846318d64912b0a7c87a8c7483273aec182822d010e018401e8cdd112a3a3c7538c85185231741e590a101163aa415d8c4904161ec481a80670bbe4044838819309ee16a40fa8fa901aa324418b8503193d3a9e749803c912b337475d8305045a00f444a8c8518520f2c43190a10576041c62487b11876079c3f481c518c6086a44accdd1d760c14116889519f20f2c43190a10576040c65d87af2086339e82e877e912b337475d803d053e339c753889499cf00f414f8cdd1d76339c753c1c51df208b4708c863020e359266ec03d19ba3a4c5c68c291c223a7e17482eb0e513a6e14f8ef89d270a7c7894cdd99ba069475d8305045a021c0308895190a30a41e581e101160aec3d79035203a41c40ac84f71892355603390ea912b3aec182822d010e018401e80651aaa33e41e581e105761ebc81a901d20e2056427b8cbb03ce225406a4d55860a08b483682cd056e1ebc80e83471f2a0a7c77c81591b79342e0f081df1b8933760d28ebb007a0c5c6738cdd190a30a41e58e1105d6198c4dc4cdd9d1e0c5c182822d010e018466e8d5519f2342c80c83cb008e0aec81a90710a0633fc257807e99bb0c5c182822d00c2355466e8d049aab06946aa4e8f83c207647234e11834a41b40558c5d009a069c61d4ce7807a339c6d6c0cf0435355619e906c99cf0cfc2108cf520da31ea66ec08719f2342c1e581e109fa419a19dc031067508862f7822098c7101c2108cdd071e2fcc87a4beb83ee1012511c9ad0ea601bc001800510c526b61e5830721e24194423800b0575268620c831501e23f5c17387b306b1211e1e581e1031d208618a81f721b91ece33987288f2307dc13c43b184560adc1d882548f0b04ec0a1811107091dfe1c78c748ecf082c04b875f0f211b3e21e84628d17144c823427986463e3a04dc6050cc901de82d820a807b3c4c01e8ef2809f0b4c753403d809e01dc75d803d1c56026c13c8ce70d1605cc0b68d55213236b2345c0310352039c19dc77f00dd0bbe1af83ce84f30bfc1168d09006209e204dcedb05de08b407382ff0676026c614433b845a039c17f833b01370b440d482b7213e1d9404d433ba02e039c1218e9b03fa403a177c0e703f21a2c17786cf0676426465d81a9053a403a367cc29189200e484c8c3a8d1708b417f80610d16)) (q (ReplayFast.packedGroup 6 0x5cc68f418582d205b469e404f9c5600f407d868b1d76001c0c2804f08e211bc0f487aa88df00f40038ebb0d160614238804f08de07ac07d822d0436088c0d285f10f0a36f45f9838f1ab63be23f3c877059a0d62237c30518a6079c3f38dc502e23c942f8821f034a071423747e7952a37823cbc7e705751e160858171112911c6182822d08321e12027c03d000e3aec345818501f6013c20c81e9044611c43cb8dbd021a17240af479781f610640f4822302e217b47884471830a07a420c8315060a03ec10d81a5038a3014834404f81f61e5c02781eb0436069477c822d00c2078443181030216288c6de857b02bd013e0f580fb060a086c0d281c508de0c1411683cb10c60aec08587af20ba11c465d804f0532366a3dfcddd09fa378a3cbc305045a1e1621087bf1df11dde1738784830b03ec0c28c6313be079c3bb84190f551dde63189df03ce1ddc0c280fb060a08b40308ef90796078428f82bb09ee1ec480883f114da31cc3cb43f1845a0fc43cb4c6398c6061266bccd702d205dc6ef4cd79a3e05c46bc4c63884207ac629c0fb0f5529b607d80cf0f5522564318f24830b03ec1828185112a0c5420c81e90436088c0d28a6d19ea3016018909119b929b64ef83150116172c5ff49df8eee36f244ac185045a3be43cb81851df203ec1f88895019e335a44ac1851df20fc411680fb0436069470843f1845a0c141e582bb0f621fa40f0840707e20e3c8798d6503ce0574083801514d91dde0b48d64830b03ec1828421030a0c540f4821b0446069444a8e31053241243bb89de912b03ec210818503d2088c0798ff68eef05a47b94185860a08b460281851ada33e40d6846f853222520c2c42101f6314c2378185034a0a643bb4c5382d2064c0d28f73043d301621080fb180a0054017805118a63c8c6b68f1b02d2127c6e2807303ce05743a9838f201a31d2629c305045a0f2c0f08cd70576033c3d787b1043641748088c6302b23bb2602c42101f60c14116806118a6335c6b68c0502d237140c281c90e520e9e17583a699af0c1411680610796078428f82bb09ee1ebc3d8905d2022318c0f58c738116086c06a80671dd9318e1c88c7498a703ec06783170446314c6b681770bda3c92629c1e10a3e29b40838d7709fa35f20c9c10b02d2218c6b6418998ba30ec0c481671d52064a5e7c53506b12ec66b28e4102ea3c42511cef91e1e3c1c27d851e93bf013c6cd49ad862a0d623dfc3cb0f7e318a246c3050919268614f8c52912b33e40278e7c8eef218c3bb8107009e32ca42ccc99053e3c3a1d3c67306b10e7e1cf83a70887110c22086e48f3f079c828477d89ca107a39ec3df0709147e04383070796419a17ac79f0e85001e0038eda815b147c1e74007800e02bc05880d71d7600f434580e101ca03640568bcf1bea389c66482f51a5a41cc274846785d21ca217ac08b00660bd418a841903d221648488e230ea601d424a84e71c410bd670d84671b16385c5e782f50309119e1c8810518ea1df40a940ad800e1a2c06c8d09000e1a2c07080d7007a02b4233873d1cbd1eee0e587288e7b106444a4467815a001c34580e11d7602c401e8e5f045a41cc16682eb05d20adc3d7905d18ea0e3c5f9814521ea3be20a2c4211dc102b6003868b1d7600f405680e11cbe039405881451aca3c3c18a81e901162164058841921221d4c01980751e0e12542738efe828b106418a81e921221d4c0798145006601d4233831503d2022c42c89ad1baa12542738dcc88cf03cc4d68ddc828b26b468f40ad800e1a2c07280e11d7608b405680b100c205147238d3d1cb60f2c083803305761ebc82c905d0e7a10b403a8805091e119c31789df1ca50516003868b01ca02b405880d71d7600f44d081451aca041c01987bb1df1107e20f87288f7708b403083cb05761ebc82c905d0e7a01d4402842d091e119c31789df1e0d051606b80b101ca26840a2818503920564602906082b308b41e58e3f0f75051606b80b101ca26840568145020e00cc793822d00c20f2c15d87af20b2407482e873d00ea0564402842d091e119c3178dd513bf141c24341459ada051468f49a1845a3c8c6bb83cb020e0aec43187af034a40740ac8ddd030a3c3a44ac1e92051212e67a80db1c8102ce05980b101ae1ebc42582b7059a0d6435686b71cd91dae72080e91e1d1a2e01e8e931939123611683cb05761ebc82e889508e331d41c78bf284f30e3c3b54209853e064e6428e071875062661d81a718b905161c88c72800f001c76d40b586d20e12003cebb007a064c0a280071c2e105414c8dff062a0c144ef90a4800f08240ec8305045a021c0308007016a327c669803100de1d4c8069065100a0aec31781890e6a1cc42168e610c661a2c72941d78a263b4205ac00708e208240eb8315060a1064511400788e208240ef81d7062a0c14045848d000e10648488753214e2684033882104f202d24d0ce7b178a268213cc0f101160c5424c8de117fe09e460b89a084f3144c74340b59d1a30544d0400781e2022c0ec80b503ae0c541828c9f00ce2ffc13c88210a26398472d8e530c6612640038804891b07640eb8315060a42943a9909108323902238c20903ae0c54182841521221d4c67d420984122ec424690970eaa1d7c67a8e41006211c25d8c209091a0c54182841903d2) (ReplayFast.packedGroup 6 0x94a6adc0fb1a8f07a406a44df89be1ca269ec0fb1a5b07ac06a4d1f9ace127c6b042df86220b7c685c23105850126024807e9a133d6c75e86331e91341e2fc8f709a0b188467fcf6f0e2533ee2fc861e99f31b7c3254cef88ce195a673c6b319bb1d2c4374c498ed63d92408c6ff18910e6e408800e87270e4c363839a809f1abc329804e99af0b4404a9089211d334e320828c9893165c7e3403b80763122664cedd0ec132ee0188096996719dc312419381b200c40c981a5012d01060208130993f023c18d80d4993719b43304c998ba23faa648c3150809321608d8fea98f71ce43aa4c7380ae00b2631c60d18bb1c2c37247fd85fa0cd43fe908e98a70bf411582cf056d312616a809920460ce20b2c1ed022a059261dc5731853144c24549df8a1a277a0abc1db203e055a60ac36907be0e1a602cfc30fe52ec605481d4971b17dc30d4a958bee4102536c3c71f15050e087819c827b050c00a813c94471b9c3d942e3863a0b8a4efc43f090d268630c882b108922be05482fa912b19c436048778fa20de2431c3d704ca0e3242cc3d70e51212e1b4838890270f5c1c347e789aa16ea3dfc7df1f8640e23ddc0a309e11e7e302865e8f2f085c21247858c1200b232cc45b09e902de37480b686a30224043865886830d041a8477f8d3603523bbc7150ed742142064765842a084406a468b865e0b622d8c5490b6113de3de82da891b0d7c1ea44718112021c175446790d621121f8c34708450e7e284854301a90bae2fc865a85770224280880884f3022c07780d484431c9c276420d886e12a42424209a09e135a0c9c0fd0441062623c90d300e506160f580fd21b5054e305865e828b125424d8eea81e707b408a819c81af19ec27940b382360672057c1e30722054a04dc66b0135013e167822b1ff5001e0038eda807b1d4c0394007800e00f475d804f01ae02bc07080e501b2397c05980f31c2e03cc0a28cf520e6071402682e90eed051607989df19ea079c0c28ef9028a0fc482841858116019c41041598da21ca20a2cd6502ee3c42079c42101e633240a28d2d02d205dc6c5879f1c5103ce2108305045a03cc0a28159197642645f98e6919f1056608581711a0e17c4111821f03d206944318cf8828b0c141169073059a0bac17482b704f20512079c22d030a079c11185f101e632cc0bb8d0681e70c1407981591ada05dc792418599ae17c4111821f03d206940c98d1f1c0e3712059cd051e1e30540598ddd02d20aec6bb40b39c4e0c1407981591e4502be01e877f015e013c75d8007007a02cc0c28f1301ae0a7c62e80db18520134274829f171a1eec2748467015506161168189053e061425c8bb0830b035c03f8045109502ce057804f007a1dac106829f01d23262057cf131d760c14116803d134202bc0598bf321320a7c1c78471190902ce01e804f1d7602bc0f38e31030902be104804f015e3aec116803d08423a9c624868b062a07a40598ce708090826027803d041203a442c4209841200f427b804f1d7600f478980af073e12340f4829f0d170c141168c8507960e443cb448d8842035c71e4209809e3aec003803d0412123427bc20d1c81123606b84f7091a10640f4821b038a3c3c06f8cf4891b31ec2468f2689ef0a7c5c68c9901be30a415dce9f20e5082610482bb073e05ac14f8c9a873f0a7c62442bb853e30ea106c29f18b9061606b822d030908267888d6502d636f20c2c42104360694104404f800e1a2c02781851bea05cc0bc816d1a5a38a46c5810d213906562bb84ad02c20e7c0974185809e1a2c75d8007007a06140ca820d057614240fb8315193e13dc0bc816d1bbe36f420a8c910e62378c28188af1ba913de0fb8d9309ee05c472e850903ee1cc47308503115e394a237c0a903a10fce01a8072841b013c747803d000e3aec3458185041a07d41f9846f02da07d46f0451f8c263e32106c20d021a057484e838f0a3e05e47a8451f860a08b42388e46841b3a3c1f9881308dd06560ca820d03e6204c72f420d832a061410682bb821a426484e8e4102f23c42106c195062a327c10684f702da0aec6de44f7862a390415dc41519210836816816d0e621efa0cac185032a07d40c2819501a23a3c182822d00c20fcc1e5851f05761ebc82c905d08de05e40b68ddf1bba13ec6ea8573100a083431780371da210dc6e6420d860a2014039862f091e122a0cac22d00c20654086820d02bd11c61e58cee841b3a3c84e857b041a147c72381791e49083610681791e9a13ec7a04195845a0c141f983cb0576427c3b28e8f00c2147c27b8195080e11bc0bc816d03fa377c6ee87bf10c613ec18b80031baa15cc395847101e2025c65d447180d60354012808b1da232ec3ec87e688df08b418283cb05761ec43f48d9307220fda1f9ce4702da37120cac305045a0f2c15d87b10fd20fca0c2c18508e21e147188185060a08b403081f51d1e11bc28f84f70796061443b817302ee065472e48779d1e11bc28f84f70796061469e81791af206562f5909d0aea177408185a903291e16030822d060a11c40c28e31030a3a3c237851f03ea13dc0c280670f0a05cc71a8e5b19a613f404580f11cc20c5c06a478589ee06140338d3d1aee05e427e8d791afa427418b8021218a4082238cd6502e63902237cd6d02e6391a0c2c1851b26)))) (q (q (q (ReplayFast.packedGroup 6 0x48a70dc87717190ce685583389b4f01a4033806518de369c0b68e389c1b1bec7e34e098cda1aaa413c6fb104e3f1a700cc7f02de31126fdcdf11bf630dc03380651bff059c6224dfb80ce37c40328c589bf3006c008813b07be04fa6f8cdf102da05cc68c4df19a6e05a46c74def82d236fa6f5c0c90176088c1ed821c9b9b033405d86730a8936be008801d0cee19ec1374bb187c22ec26c3c06518c1209e2bf88f7078a1bec65583bf1b0e209a416c7c906f5209e034806511d6255447f892b0bd20d74413882d0f921fdc1bc840f04860c941524d878df632ac6a94d8580ce35f60b681731a4535661c88e489aaf01ac03486950c9932fe65f889a9aa7226c4aa82051255353e034806706d20eba6a5c06b00d23526301864a9a8701a403383fb075134ce7e9840c99af046c08881ce902b08a4293c30d21cd03b6293902b1029011602280ed00fd199e27c84c708a2426c40645b58a2a121a15ac60b0ccd063e3838732801716d47f5400387960b4415a818f0006002c66b42b58f1a404484f8763056a001404a4cd785fa335a697c5571a53111c372427f860a09fa693c1bf028534961028d1b8ed61c5a0e0c1c1028534561f08ced83a207540878fea99c717243788b3a99ab08242784ccf90461f1a666c0a30cf613c2662c4c50ca9330e5408a090252272a660c5390be532fe45e812911d532de033815f00420352658c8691062186238fc701077e1c7a657c5f90c3132b6393907899570f1c38e42e38c0a026c171865e9953135427949a18c0618924c5c5f9134219524c1c67f0bfa19524b5c3e10cf602a417b445788ae117c016482b905621524a8c5f90c3621de43b883692073f0c1bc42698116023c33c826905f106c6048808b004a004c0d884ee9193232448189748fb31c0c3ec494d87ca1cca1c2c3d70709245e37e871c921b10d439d4903800e23de37d871c919b165c6be48c99192233446089590b7e171c4a848b18122023c04d808b004a004c33688b091d319a46a548cd883a2562465c6710e5123264818091011a16f444f89511efa17442dd8867129a151c7e28fbc918f0d5436048c584ca189a45cc8690f9240e2003c0071bfe237245bc6731c3522c627984f10a66118a455c8250f99224e4348712911f0d74094837a9113022c04681d2800f001c48b441d87b6022c0468d1a800f0f1c4ba800707820f6c6c58421082e085c20e808b011e222467582d51d8522261e083db1b16108420b8217083a023c73882cd0026008c13786e907b63ae220ec2cd0122022c009808f00460abc44483cb19da107466a4889855e0b340488013011e008c6628dfb083b09bc04d890d11ee22c44c590751fb23df2003c3c1078e25d47038021002604e40038421082e222420e888f11de32aa447c021002604e404583cb11de32c41688d58883b107420b84210042004c09c82cd0116023c011888f11d2224c0948ba9195e353c16a8eb91a85223e01080130272022c047808d111e338c4778caf05aa32a46a98d4307220a446a4488f9986361c7048e0d07220b5470082911bf12226045808f011a22e445b83651112223c1ea8cc31c121f7c16a88a59f8641d2447c2cd0122004c0478023055e33144668dfb013609ba444c889018602e410e8091011e1724462858b029e229415783cb119a026c44748a58172023c3d48dae911f22dc166808b0026023c011826f1196093466a8e6a800f008400983c102720f1c4ba8e070122023c046888f117222dc44486f306ca229445582af0796233404d88cb049a41d43e387d10fa621cc1cb83951efa053c13888c9118a001c2e285af118d22ae44488b70042004c09c80b9011e23bc6998d15207205b40b7814f0fa230cc6ab88c510e6438c7be88c8914b0244047808d114a026c46682af1b0e349c0b38dee914b22dc16680130046023413788cb049a34946f581671b09223e0108013078204e41668e070122022c0478023011a333415788a5195634a465b8cbf02ce22c4447809b04de22ac1268cc0914b0f04010801302723334157808b0796061c6678415082225ac45288f292d738844b548a5830e00840098139199a0abc16680910116023c0118dcd114a026c094826f1306093469781a9195934a616882d3036637c414c8dea9957022c0468cab05a20b4c69482991a49338e045808f19c606b46a74ced85a60b3c6764e218122023c04685bb0dbe199c3988426998b022c04682d3059e331266accd505a239ca70dc091011614e42784ddd8bf2186a666c08f1bba33340d481ad1a6533366ee808b011e32bc0d38ccc9b9b37344664d1b842e0742687c2af0cad32a670d8ca9082e346a477c8c1113e04a44774ca99a1e32a40d48d109c3734541e58d0e9c231be47e64dfb8116023c0468cc11bf20b446fd4e07818600840ae4dff8cf635e61ec808b011e35e26fac67505ed378e15783d50cae378641c87e09bbb022c047808d198637bc0d98d268e9f0e5c3a787129b9b061c4c24d4b8122023c6a54d79868e0bda69cc6f31b99333e6bc8d39035a333a6eac7dd0fa937361cb87150e9f1d3c43948598dd621626e2c54509e136f63758fda9b3714cc2f94d938de60d941f38fd49b17022c04681d09afb1bfc38f4d79834e06a4658423d847a08fc3724d77810e0bf43b74d6d80c208a439a4d658452) (ReplayFast.packedGroup 6 0x17ca208cc6513123344235849b028a17bc06580c900d601a40338df31cc63af46f38ef501c205b40ed884d05fe43041c784111e5522ae4558620828b123c24a849b0e8a05146a64745803e30320a2c49b092a032c034806700b6007439484e51ba23aac0a285ef09b6038c17f8e4f1e6a076c33d866d09d213fc1628cfd0e8a3b3a6a6c49b092a12642478c191e7235c4394446b9312334403588a3131201ac2358f48900b0c14402446b91023344247806b094211ac6a68efc88d733442508c65110217bc0358e591e66304c6bd84e50e5211ac7138f2088d7019c0358ddb03b605b4070806908d63aca713c0cb0192104620884049af7019c0358ddb03b605b40708c1300d23acc06580bb003600441c7884d1de2389c27287290702106c6bd4e2780d6019c6ed80691d661adc7a5830d200d1d160188744926b265c19789349b9f01ac4514d8583c64302668c98900d601946688c9700ca360e6528065092e328a0e3c01b00220e040e381388f831e6c3e04cd1931201946528cd100d6019464b8d7f80ca124c6474cd1910213946684d7b86b20f8409c4d098de6316e8258fce803f007c00886e908c5262663285eb13111d161688744931322044c48c5b091e3424248806519a235c46474d5f80360044375813e9a1326240328ca298b701944c48c2780d6325a4c4cc651102055c4c48495093e112c2f5806b00ce006c0088c5b1bae17b409f813b1caa0e0c0d280e102da076c6848e889313319444085eb091e01ac00f8011184e26247158f00984f220463281570bd617b46af8c2701c2123c0358067003600446fc813f02761bac1c181a50e5235c46bf84991b9635ec7404d7f81c2019c6e78e851af7076c6844d71803e004433b84629abf123c035801f0022262472584991c99353600f80111311342603b90a4984f123c00f801b0022309c231813f0276329e37486771fb5309e0358067194e12646e585ed184d329e2f58dcf0bda05b47264c6582ae25525d7c06519492626231867719a124ce43487c91f9d228e7a384a31e912206440806b1ae922060ab848f019a02ec03480671c7e126424a849b175e36046bf8d711a9a348c2f588810a8a373426c84e71af632d427f8d57006203644c486331b061adc3948d5f05fe361228dc711040f206c43341578bbe055c71f851b0bbe0ee40ab848f00d6019410385a71929146e2ef8e26840f0ee428d8157040e228c24783b90b4e019400d87e518c9228e1dc8157091e01942d38c7e840f055c0dd8207091e01946518c61172237346f542078486055c24780cd017601a403288a30a8a081c35b82a49107180c3134207891e228c6e680cd01761514121806900ca3984153848f0772169c032820717221ca2103c06900d61924033806508360e041a58e6b0b1a34246538c4b18de220c4998503061a076c114820710d939ae121806b00ce2644729846d0c4e2604734c6df0db215f2730c0690486394603282a499a3006c008813f1b7a04ea403c80710e1228e0dd83b900ca334428d8ca09017202c3d1446b861643020abc1bb091e0ee40ab8cd108d6146c451446b891e033405d849b08d63d5a451c0cd017601ac7a2846b9aae15120abc1bb02ae123c1dc851b00d63d1c6e68c1300ce376c1dc8f490b4a37ac72c816d0b7a174445141578376123c1dc806900ce016c24a849b1cc239a479e8c0f1d5a3cec2d28dcd0ac237ac72880e102da258443e863308d6055c79f87311e3939a624d81bb091e0ee42d38f57183a37347348e631bd737ac3944e6989360ee424785a703763d5c2738d0d01b213647a884ff011201a475e80671cc2016c0b6896108da18cc0ab8f5b0e623caa730c5a71bcd36166c28deb1a81361602d8d8503b63fba326c7c906f9192632686d90c91397606480bb04452ebe00f80110dd2118c5d74e278772146a6f9cf1909363c32668c48f198f0ee42d34c839e0a12547864c5b9e1212547804c5189ce33da0ddc06b1cba06ec7864c47988e37cc0d68cd0988f06cc0d38cc6987316dc27081cc90bb1b343638566837706ec24f84a31cba123c1dc889b10ba169c7134c2782da392a42ec3b91bd602dc035801f0022169c2318f308a47135432f415787220c2c0ab41bb877206ec28dc58d12e106ee0358e5d00ca32540348c6900ce311c28d8523091e0ee406480bb0b4a15842f28c5b043a088c20b8c8303c60e44185885d18a206f40dd8c271872020c082901a9cbf19ec05484f49cbb126424b848f077201942d38ca49aaf1c0c6ab4e5b886a131a72bc0c900363faa729c8e311f209344c74c4f8f920de2612c5f70c3122e645c87169847308c61281ad189d308e0d981a71845391e12686209c63032405d82230295209e3e5903887731c04706882711360ee42cc8937019202ec111801b002238c46c38e3502ce38fc09f83c51c8301946404e3f80ca30fa6a9c3bf11ed0ee66a9889b1292053c06487010176088c00d8011077223fa6a9c0c90e0202ec1118d531c73019c6cb4189801a00140c443b9877204fc1df814a9c6b019c0328c4c9c6301ac03384991bb605b472c4dfb8ce218920a5c06700ca37ea0a3c14b028e1cea715c499093e3bf2380c3c711ed0ef638083bd0e3938a633c87289c4f01ac03384991bb205b472b4e2180d6019426043b98e020ee46a7412386ba)) (q (ReplayFast.packedGroup 6 0x8dc3d643a7822a41aa103c66d0c22134c32f41c180a202aa0ddc0850216077c39d41578b0a162c5a941458032121206dc6ef0bee32c43894077840e1c4a037c6330a4d00e606680cb0ce6382200fc06700ee00e400f8e350936379a00fc0db00de019c01c8077091e055c24a8499003e37946e6872881b700e403b806700ca036c24a8c4c81b700e403b814502ae019c24c8de50e4a019c24783a71102365c03384e7006603840b980db197901be2f5806e803f019c00f8bc082af019c0328039189901be01c8e3500ee00e403384991bc900e603b806f092a126401c8f3b02ae123c66385eb02ad01be01c8157028a01dc24780651136059c03781c10a3217c45c381ba838300e46e7406f891e169c24780650dce360c28c81ba807300e42478157028a01bc44d8169003e06ee0328ca3074e3182037c14502ce226a01cc14508d2059c0dd887d01d2076c03b849900de01a40328039185631c42708c9d038231e4208803f0532319a0e0c16705fe0702208c077086a019424c806918e205140b381db01d206ec43e810500de31e414c8c671ada1e3c208403980721d9a2b1c7a304ed11a603b8157091e007c24c8d7108d217b46c344699bd6361a0e0c0e903b6041402d81c1082306d4105433b8e921c5a172d08f213e35da0e0c7930f1e4074404846902a9064e2af86e482af01dc208815700ee125424d8f3d00ee064c0a281570382126c2738e630bbe05a401982e503b60384064801b19a20672172c121039a221c0d981a7199507062f78193832605140ab8169114d064e0e0807702ae126c0a28169038e139c68680d90b820cea0abc077082205145d7816b00ee055c2f7819282af05ac2b188a1032617146bf84e71cae055a0c9c8a70772163445a41578242019461181cd110d026636d86e3076501be0a2806500de02640ab816902d631fa0abc09900ee019c0328c450936370204cc145024201bc0a5806500ee123c0338099188a2ef424c83a71bdd0266037814502d23902037c065190201dc035849900de03646418c511e2d01be0a2803300de01dc24c81450066032c035806900ce016c00e87530eaa1fe43af8c831d4a370c78b810509b2139c7898cf709fe10d426480991ba2194416682c51d9501de03580771e1902be842871680ef01dc613814500d6055c778875100ee051461380af00d6311a057c2e5020a05a4064806b00d2228c6818eb321521d4c3aa90150ebe02bc790841703251d462478751003e05146138077074e36123b0c2d504520bfc43a8da3080e1d843ce905d1aca09dc1ba838f0791368e16a80949b0b055c17281691b0a105c2f68e5c9b0b0b9403580691d663d1c7788f2105fe03946c2475180ee309c035848f0ea20ba41d38cc8981b0cbc20743a7981a17c46f5415782ae1d441d341578842055a664cf33093e3d1a0abc0cb017619cc0ab48658532189a1d3c3a70842032c06480bb003a086c39483e105860a6403580671bb63a2c7698d0302d20b4c44543a788420e9c3a88864874f032c05d83a6988f228c27382e890cb032405d821b03930724394475180d6304a03bc07700d6396203bc0770376309c432814501c200cc3a882e48377177c0dd484f82e600cc15dc1db0ed101de43282bb184e0514033806b1bae076c082817301c200cc24781c100de01dc3a985df202a213c2b0859e90cb05140d28865003603240ce4865834e01ac712475183b601da35bcfeb0b6e13c22b3c6f10ea2159a176c1db01c201da15dc2bb03b60b96033806b1bb50aee62382bb091e37340358c130e51036e66480da85770aec613814502e60384019806b00de1d543af80db1a050aee06680bb091e311c2a28c27028a05cc070803300d6032c033801d09ce1374172806f0ea61d5480082bb05da0b0c35b8dcb020a04c235bc03300d601a4033805b1d66376c7a18ed3020a37ca15dc0e100d6032c02d801d1b460d2c35b82c310ca37f47a582bb1e8537f618683051da9368e0348e5090cb01ac03480671b463abc74c8e671d6a0224184850110c9311e613814502e603840198c471dba1e4a623c5df184e05140b980e1019201ac00d820b034a37f40ce8c469bfb01ac27384dd05ca37f460590609bfb01ac25090610bd63042172c0bb034a004405581a702e6038401980c900d601a4033805b00360b94176819d1c4637f47078e1f1c0a362421890a5020a37443aa4df38862374206dc1b301b53746043822d0e71036e06d8096900f19cc313476783661d9a252c711100e1292613c065184d373e0358065192e360e6478491194535ee2488c8e9a9b33743584cfd80d201946384cd1834a01da632c391109901de0b6807700dd30362f88dcc931321bc38b488180ce374a3acc22904ed1d161578f6088d730dc6b184991acd106e3788714882301940d48d8285d33ccc2508f48838f125424d8f3c8353126c0d441c180d601940e0883f038e373c64941c78936328a0e0cbaf1b9e06a624c8f5682af19ec1ac414582ae2204632898919a211ac24c849b028a3d5c247849509361d140358f3d09ca1ca42f78df30196032405d806900ce106c14c8e951cc63af46f3803501c205b40ed806f0ea61d648068795041606a41ac86b71eb618cc40a41a985d2070468681a91c590516668846b093612644408c65131205142088f15038e) (ReplayFast.packedGroup 6 0x41c65208593134941ae2c989c49f6f00847db50699486162c4d250679672162c4e750619486161c520505f95e6161c57a505b967a274c2c48b2aa0af117427748ab91560de2586cf970af92a7e54f89bf029e2c3246bc01f11ad414615684c50cb5413e14183aea09317cc2e58764a08f10dc24450458bf21952821c53f098141063788748a07f112c06d4fb7802604fc4444d038cfe340a16ecfb705b940d62878208a05b166c7e3502b9ffe2e32814c59b1c1940961e08424a047152459e50218a7614b406a501f8bfa195a80dc44b097d3b1e763861a88d318342344f418c1e3d024c4c9890c35231e3398535118d33ee2c18a4290ef21dc67d5019865e3d8c2f2840ea02f1bc43798ab2a0271c2c145860d08fa192a807c67309e9155e2ab8c629f7b3ef47ae500b8d2a1aec41086b8931320944c450098d660b3c7e65003a0061c5a172c2fd05c93fce07586af06063fca28dc6f30a3515061ab85410d7d401e38890039ede3772800c4c505d53fee77080d49fef20dc41887f710a6102c7be86b29fdb206c4178ddc9fbb02940ea4fdb8306073a15cc0530571245e1e389169fb30cbc7964fd78fe230327eac5bd14893f4e01580270abd3f362fc86569f7b37747dbc7bd106d3eae126895090b7216c35a4fa38f921e027cfc5bd16813e6e28785dc9bd714ac6f54f95878a23da7c9c1cf03a2013409f45818b022c742c289c09e031bc47804f8f8b1e2caa7c6c8810bb93e2638187329efb19f41f287829c4f155c7134f73898a3fb2314c2650c513d7e262844b09d916062c0858f138909b609b826d07153d5625b82a69ea70cbc3594f4f8db616ea428c7ed10a13d3643788350c6d14c634c85310d713cce3848f329e8712042604f41850a192a79bc6dd0e653cd6338862c9e6712043254f2d840a103a793d0110e7d3c9602582a498bb1ba43018c5c9e470cbc3a44cef99de1c4a78fc6f30dde2aaa78dc45b0c493c562de8b1e9e270d7437983949e23019403482a89e1f13342764dc58116024405c80c71b893c2653f8f078b7a29f2780c5fd0cfe3a3244bc01f112d3bf62de8b4693873bf44e189d31dff055c59e4efd96662d4c2c38b209df316f44a74ef38bfa19fc32b4ef1884a0a6421349c38b22160c2c689c29b1702e406182231b152a7637986f1153924d649a88e29ddb14847b14e259c4a13ca55ac6f10de62ad2098c1312006082a465c6e911953bae148871c9dc3084c2134edd8e160a2c30186469daf192c3238ed58a2a12126c1c6771b0528365068b4e9da741b425e4a0d8b822832767cb4f0b7a2d12723c32f049a048a627cf7110d21b2c6274d05849a34147238ec78d8e21da75fc67d0d750a861a282a09d77186c75ccf6f0e213ade30482590c4d3ad6142860f04813ace2df8a7c9d5f2a942de8aa69d5b15245214ea99d5216f42df8a069d532cfc2e08a048e931d243894cff99fe32ba735c3251cd537be6f78af69d4f2d242de8b529d3f2d042de8b4a9d33015c231451b86ba146a749c6d10da61912746c46d0b0e3a32748c2430c4d3a3674687149d1f1fb44334e8d90de20d431a4e8b849a3a262fb86ef1ee13a1e1ae86f710353a162e08b528f0b18b431384610f093a061f28fdc9cfb170453f4e7b8e160eba739c24d1c6b38d47b24e6d86ba41ec38a4e6b83f2103a733c5390d7139861ab90d69cbb14d435c4e579ca2294272ac6ef0e2539461268e4f86ba0de2694c4451a51393612188829c971c7414a86ba8f3b1e74129434f869e1b02720c32505e5141628285110d7938fe38486449c6b0d7483d4e2b888a04747cf84d69c4f1c143724cd387b2334a326c64d0e29389626b850509e92676100899c9c470eec1d44e1f87b2153a707c3e71891382600f89469287007c4a14e058fba37f60c1848c9be700a400c813e9bdf16f457c4deb8a6e03526ebc5190f2537462ab802c9b9f425438a4dcd904621426e5c6f30e25111e22384d69b470d0435e40778bfa1bbc03b4d858a220c746c24d878e06193a451c67d11453616165802b09ad20fe377883f1305360e22d89a09aff41ec38b4d2f9a5e135a057c0af081d19363268868980b30142074d77a10a1c4a6b8c5390411359600e80cb0595356e06782229a4b123411d90749a0711b431a4cd3868e0bea668c45b0c55332e3e8837a926724cc7b2426b88c209ac3154cc98a6a116c25e4cc784c218b2658c2610c4d327618e86be926f007c49b4319846e0c641654c83895a192263cc583138931c625582a498cf0d2417d40ed81ca03b2001c301000531462c88d248ccf10c4333475183e23262174c5190ea1071e0e382e885c71c9c1714c47862a356a615c673201101c60b98070984f079c0af4c238642334a431c3c110c51e7e335879e801707c4005426987ba09a23b8c3190ee12f0648f8bbd810a021c24645738a2e0c7406a420d8a2615cc1064baf87ca32b25c3c24d05b513de238824d09ee2122453c3fb031d228e1f2818e91031c14399487d802a00a4231487581de3e8a41fc4670e292026370864a8f5b181433586268f271ad466e87168f1f144418e865d0d5509fe116827e8ecf271c2df899a85cf03c417383588ea3126466441a98352328c41f8ca4835306a4451457b8e1a15ec1d7400b823a002a293c229061609da0a1c1f1028511a6307802c8823))) (q (q (ReplayFast.packedGroup 6 0x1284607476b8de61daa8ccc6e921d1465e37386eb232b2a244e981291421222609087250dd622244774e07a3261b4c36886d509021914325857d05160c840fa85171c0e035403e8deb09810d161a2869b0d75464e36886d500ce01ac2be519196361ae27f8c0eb1fe1463e38583b2a31b0d7c8c5c2af07a91986337860b0cc12086334868f0d72208435d51899d4a370c1c88efa99df17f433f8cee9c830f9c7b0840b055a39028c3c9171aa628f6381860b0d3a28f4399828917d546161929110a3070cbc7fb45b3888a16cc26b5181822200b28bfc28b22fb1a7430587030c8d45ee1ec83fb07e1050e0a185baa2ef0cbc8bb5179865e1c4c43788730e961fdc8bbc6b30816253633e894ca2eb093462751738c1638fe240869d1c7d45c634e88a6a1ef098433c86269637145c87b4acd87920a8a51ec7030d3a191a3e0ca3d16360abc566436186c20dea129c0e305fa08ac01a82cf066a1f04129516f8e4e0742410c8210f05332622d8cc9053618b2098c10503b604c28b6c6770c5902d61db80b4a2d714e42765169861609f28b3c4d10891426e36d909a9c27021c0428e1281b3036403951658a2e1aaa88ec31d05953806283848a9bef3d841f387da836706cc0d68df69b83447435a4c779c0205e40b68dc09887310c0bc816d1b6d310e63b8c42900320040c84c7782de31da8b1c3db03a128de11e82c288f310d427f847887a30d941e84a29945240e451b419d83e2067289dc1f502c5436e89d90db1869221e0a588868c47188c8a84ff186063fc23fec22b059e1ff28b0c02b00520dcc21e515f810e0bf41678ff49eff012c7bf807f096e17ca8aec3e10cde153a0f6c0f503ce088a08ac11503d9456e023813ea2b3058c0b080bd002a01fa286c50d087e3b4289cc66b22711de602f806107311d1e40b87470e7e1de40308154a2af1c9c3605155821a0582763c1f302c5313e62786c31d8d313e62787128673038c19c8072a2a7153439c515180ae09ba34bc69708090e5630684830c9505561ca839903c605528a7c9a5229b1644523514ba0d22942631c6eb18c54526336854e905720ac30c46918c16191a282c5050d22197a831c53d20c545061eb9140a28f1f4483a51458ab215f28a1c24b20e920761da881ca2830ed405a51118bf2209441c91110c3544fe02b8c4a83cb06f40f2819d003609e285ac05d216911de27f843508ed44f608381d9032108fe16382c3047e197a89dc17302da345a89cc6050cc144de34786baa25744ac3f8512d8d1e1982736c6f3225a39b2899c949226e38344aa913b226644e40a7889aa277160c2c288b4a273019c6f391378772168289ac0e300e544ce4aa80c901760ee489a82230b42226c0338065003600442c29132a26b23fc1dd8d42a26704fc61e51318de23f8a897c5bd12a944b612182a484eb09d431b406f8a0608a4037512b8fba4492894c5c11179449e1268b8ca24b0d7c1e85123892a3cea890c7dd0919447e29a84c0a23b3374389511b8c0a19ac78d4c6182d2059c63051198e0e353a88bc35f103503b601a80ec9adb09946cf403d806a35b401e511589f603b263dcc7b00e5444e1b283e7072944467e68243055a0bca887c44b0a3212f26b8c6731ae141fe114907f0a4d035e05480d684db0f7c136426b8cf609aa6c2c65d1b0932a633c8cc6984f19b4654425d8cf2097243dc10d184d1d8606c8760828f017c0a3406f8c6621ec0374c05980a40e2886c34d067e0352885c60d0909442633d83e10a9d441e023807ea20b1c0c3548732a2070f74394510181fa41ba87fc6eb1ed943f610c90f48ed71dac38950fb86be1dfe0948fe08d331a643bf50f9a1ea1ccc212842321ef0c5c69e50f587fe0ff406a48c58c062312879cd6918fe05a46e050eb80a201540e650e58116024427950bd811a02442dd41c7838e32920adc15b217a15f2871c70b0516056c1d746bf875a0a441d94697868a1a5c35f50e18db61b7408f50df8e160a2c76b400381ba000a86dc17302ce310a86bc6e10db20eb2304c60904b20a0c12050d5938a164c58e463f8c7e1b92868c3db042e0752867c70b0c9542fe85f8ab084bb182412e86269ab702fc6ad4e7783aa074408787a09bff015409f4d0f8bfa343a631c36918c50b5e15782d69be337c462c8dff186d39be667865699e30b3c2054ce9859e0bba625c0911895336666c8ec119e20b4c73b4cd999b20b3c16a8ce899b333641688e6ea19b0abc1e741ed83da057a864c0570c49431611882c882bb07b408a815c83df07bc7f54c4b887200b261ecc4b1a7e30f40b68d2098bf04140aa4c4b98be312c0b98d9498bf059c0b48c5ea1830ebc1d581f302bd42fe553858d15411f2e3e58378a17b144c24350bb89a213b285cd023169142ce4118656a1630ebc08cc1190dc942be3328693058542b631386e10c0e18241c590ab826a00b2854c36b06da00b2853c36f06e200b2852c9c10b222c82851cedf1e560f2c7164f8f93a63e3c5a95085a10a2c0a850c70d0ab20dc4372509d815213c284dc6e30755425e0cb85ba8223044408986e4a12b03040688222a1270dc41d54cb18c0a19bc65850918eca035404f8d14a11b2bd4579858913753dc62fc824d1ee21b1c4a850898b162742842caf50b1626ea83dc9c70b162cc281ad03509e141e64d8859314f1) (ReplayFast.packedGroup 6 0x33ae048850f1a59336e7388cf319b60b3c6754dbf8a6613d263ecdbf1ace05a463e4c7998f2274a68cc1f11f3532560f88fea82ef0f6c0ea4171a1e605c468c8177188905c60b8816b186d31e663c89c88f2f0f6c3cb4c778932127c64a4c5998ee31623bfc35d0efd474e3759102a3a319fc35851cf8cf218aa8e6c67d2271472e26a8e829d0b3a14508509d8cf6427283fc6e10db20eaa3dac67f0bfa1ed2761c67904c2220a6a3c3231a8d0416082839120fd39e61ed84269ce339c476182d31cf139c616a82d11ce147261eb881ca38f19ec27a51c5899e18fa8e1c58315e9470621b8484a00b00dc24f8ca09133226401a900497c713ec2488be2a37f1814315506f81fe41ba395c39104ed190e39586e48c7b18f432186e48c7f19b40a9463b8c7618fa837c31720dd46f600c807ea19f0e4429340e581ca42d228ac5151da1046608b8118a00b401403940f780ca03dc06a427da00a09f2639c43d18e53ce60fa815e9943039403945b38a1e16ca646c0d50d32142435e44999942323424c8f389943124424a8ca09f1f3e3c852d0a51d1f164c2c689c89c8716445a54d8f8cea0d2c8674d119caa3a3c6884c599c8631640b88d8e9a2317dc31c417982e205dc0bc8d10a29f453c52851bb934a278c0948a24a3333084609863317d9050602a8140957f01448cc46918dfa1a343484a6594ca28b41268abe9ab3365c6ac8e3aa20f03e48834f1590b20f6c09e4d7b9e2a2c82597cf15165d208624c8d7a877319a470688e90d1e208435c85eb07713c4e1f28f12a3730a2c1544985a1aa26127e4c32f1bed231633b88c492b33d947e48f60918323042e088b712b139763398e5c9a8b0b4c1688d449ef719ec7bd51b7876e23da15ac091011e0ad2859c6dd0dc219123dac2d7055e42cc3da51b5855e37da6fac08b011e37d2743c5491d0d243627f890c9b8b19dc6e2845b21c9249e1578926a36719dc31351b18c061bf43258eeb110546be33b8882a35b0a7431351ab852e192a8d4c0c50186232420248098dba2022689c14f1a25469e29a8462a34b1c2c8d243f187b20fc28d2c28b0c961b841d540078776001a843c091011614cc27847858cee1e12664c45b09ea18b48438c2a8e37180c30386770e3630ac7688cc8a34700ac0148372a18f0f6c4654ccb995e33fc41b86c71995359617c82fb1aca431a8d0c9f7233f170456a519d8052156c0cec19d0b75465e57c85c113f53ae675c8caea29b170450441ed87c207b2893cad30b7e27da86ac08f0122026a867c3dd04be0bca1b1c363024e0dea6b9cb911ae6306a825c4c5208940563738b669c0f126424f8e069fff133c32f4ffb8dce168a7f3c7230d81381e8ce8c129ae712646094bf981ca038c5fc422f845208bc1bc4899845209ea2f3c6f32096393a2c7c6cb06f107b68868ffa82ab03ac19a40758dce1bac03a89b114f6405454440758b1e055403a857f0dd21c94373872303da27144e589d30b1a270470389cd22ea3a2444c89a483db05542c7816b02ea05dc2c88bfd18061b9c3748b5b02aa177c03a81a517922f645c88297053a07b45f68be5080e09346b98a5101522e822c7c15500ea15fc37486e70e460c947ff85e702ea163c2c88b2b167a2d6c5b38e0716c217dc8678a51068e2c0c207885b0fe21464418861901523f9a867c24d171a20c442985e10d69179e0aa8fff0afe1ba437389c51396274c4e8858d1382381c4e6832522ea39544d2886f10e60d1c3a587f713761ad42f3840e9fff1ba4373834b1ffe272c4e9917513493ffe1a586e90dce05dc2c88b5b14a209345c8829b17c905562bf86e90dce055459989c916a62d2c0ba8593214a381c5a68fff064a3954434887310621fdc2078af9068e449c8a74fff82aa1b9c5a989c90dd22d2c03a9175229a04843928723015225ac0e982fb055a060c1218d2515a922be1a58c2a82ab05542e486e721aa2cf244cc243115d05560aa85c91389055603a86e90da61b4439286e70e461bac0b5817502ee172459e8b3522ea41a40aa8b3718062f245ec8b91042a085c0f3829f052e0a741e482f3219e191c23f831d196d05563738b3d0dd22cd48ba90691caa21cc3fb8155064a0d1c207908482ab1ba459a86e7167a3a24121917520d201d43928723115d01d68cf8075232e164444c812902a92266375874680eb1bac03a89b0825b17044e44075a33e266c03a857f1ffe381c4e0828b113a22648cb8127025a0e3c37586e91986313c124862f0dd21b441ca8bed04f61e8c39c844d181e118c02881b917413ffe4cd889d1132465c093812d0dd61ba466189cd0dde17dc389886910622e3406d83770492217c2df84330aa6003a2a8cfff0c3101d68cf86eb232e154403a89b1202b16443a3c5c914fd15468cb899b0b2205562e48a0680eb465c8cf86eb0dd2330c2bf86e70e4604a409681271366300c1e4855100ea27045c8849b0942128c6098c0f18364664273805719a6341483840758afe1bac3748cc3233e465c094812d024e1544247835d0de62e4403a8753202a1c4c8268867048609343e989a502aa0d1c13882a48aa30d74379889d11321c94391829f052e0a745f68be5045209344d282fb008a123c70389cd0bee1c4c06d886910ce217c3e9855108661d1a8cfc6eb138a280c0948a7aa33b303c02b9198a337)) (q (ReplayFast.packedGroup 6 0x208464b52358406373c07181809efb3df4205523388b632ca918c2431f351a06340851d0d6133ee67d8a46a45f075439384f4a45b1dec836505f8daa1b5c08f4ff189fa3fc27b5d1af08c53b8e82f8b02833f02347b59229033d36e62048ee298f319d46444503885e140a0abc15718f1200e6cb8dc9081236e2281c0630a06200a915c54915ed48a63728c638aba156c0164445888a318a234c6df08d13b6604380891db131ae0f585f2828331ac0a0862a8ffb1bbc33f8e5519de3a24673886f0ffa1d2c07586b099df1bbc677519d8c0a4672913c58b11713f962a186bc856f08b418282b68ae7023c2b944679fca119c77951819e720eca023c065008e4602912c9b31546162c5584d459a8a32d285dc4552175488e1fd83b51ba103c629c86c109e203c490f4c15876e3052910c6dd0dc2191a90fc4f1239f07042764e25815219ec712519d84c2473a8bdc24320e945ae2009104a257060c89542418c26090289ec3bf13e544b60f881a084773f3c11d900a96e310dc2ec8486943328642df8b70905b103c6e787f10d8e20b20a9c69d02a544ae895840c9e6b17242e883e11d512256130834b1e6a1aec12e87ad112a42c627391ec985b05bc61650af81160bc2856c6a102a506b62df8af6800706b40014cf399e6271a82dc5bf169111a608f84689a231bbc688500b87ce0f4273ece7d13dd3fce6a08c611b2d286e1af895093b70a5c1d9420184021daa183c30b060e3a5a0ffc1ff1626286c0fe89da86331b8436e86e3047a0c6488e86469e631a7464d472b86161caa770c4d12339396e1ed8ee08f5707ac3d545058cd2141232cc6770cb131de63b87d8800707840014cc789fe396a384c67b198d068e2ef81a289071c242414f2f8ce645aa311c3bb22f508d611a862281b300c406c43958e120e5274dc1a722793a36334912c9c5719ac74d4d1987be42b2649c3712161322e33490ae990f13f47f941bb8de23a3202fc05f037500ee06e803a98ef355c80549ffa0d6416a2dcc5b91c551dbe2db8d188933017c0f1876e892f08c43d2441388261ca2249c9ff0932126c24b8493191527fe4ff8c77094212746494c779e5e128c64349ff98ee3cc24dfc6770a66267622d84ec83ff26740ff820513fd26764ce89be8d0b0cac34286b2a43b19f476e521b864a146435a52198b76070c278521787ce483290ac3bb1ba1405e0a79016a4270d4c109842aa42308c488e4d498dfa220c1488d48a41f11b47a5520d86ca3842905c28705161aaa673cce70e253f6e0908fdaa3f312448fc4cc788b6331a904c28b1c453bae37e860311063bac76b52078dfa3f1a902c14d02921cea714c6e91c5131261f383d1034e3122901c1f924030c946e751ffa22621047b051fd8802063a8fdc0f1206947e62fb86349e8b028c81a4c7798ee3d128fbc24d1c3547d668f8180a3e7175406a51f18baa175c06a51ef8e0e430208bc11706e547b688e82f09bf7168429f85a28287116c6fd404d89aa050c2ae813b00aa0134613506ba3da161c83551ed9382162c58e5191a3221b022c0c581164227242c48b32a3d7015423151e981f6088a8f3c57d021a2c32570c14f15c10c7e18f828c851f0fec14751e58b82278a8dfc66b237d478e1b2885e8b1f093441887c90b1e186a8f0d1cb0dbe1f9a8efc3530855082e0ed820a857705b415d51db8aea44ea826c12913f53e8e48b8d5317d61922455c35f11553e6e22d916c9bc31bbc8264dd1884a108c58dcb1b0e6536d62878f9a9b5b0f7c2a74d51888612125f5c31f17d530d605f8dac9867009c015878508c530c650589cd02522a0a5b9c0510d9d2db634788a696d730cc61a82cf1861039618580e4921b02244864b69855e3bca59fc1131ba12cb632b8de1079d067e087819e95c304a40bd8fa31f9d148e336852295671b442294a8b80560b0c164831d040d294e26a8db485bb0b7430d49d58d1e1cca1a7c675069d20761eb914100a620724bcc1a3167d25de0fe8d1a83471bc45b985c912ee2a2c3798ab30dda1ccc3778b6b0b9a0a2c66683b706d20ebc0d18a530dd62b840af8027216204343d2860b182a2db450982af1c1606bc6a8497796e6172437886ef16d61bcc5598edd16d20a2c376873307f62c142e6897912ee172c20080d507ca27548ed8b2d00fa45d46278a53048647761a482a4a3b725e44bb859322ea346c52981fd2122284a8ecc3e1039d475e240907b8516192280bc71702f61d3443844838c1a120c3224eff869619d48614e718cf6474a666c3dd04be02d25b9ceff1ce21a545b98ccd167d361633d82f11b0a13c2147c3d706d245041da828f08453e6e21c84d6999b33342e49016999b172433e86a90d4e33347cd86f1165a1bc44bc89770d86173406a907b0e2e21bc3a586b3064a0cbc529828b1d8601f45b491d5854a090c4c44f9b8de21bcc2e48f9a999b33345a24f9b956625dc4bc8b0507f6173406a8f9b043210a421280ff01e21c9c66a50f3855e3b2a7cdc6f10de60eec5594ccd8de233342e48ae0999b1aa43788ccd0b9217344bb89792041333635386a90cfa1bc42e485cd12ee25e406a8ccd0b262752666c6f10d861c5c43488430caa195c26282af199a294a77fc6ef168539c6377869d16852dce6718b729a5b283c0948a8699e728140948a7c82af055c77f85911665) (q (ReplayFast.packedGroup 6 0x25f201bc0011256039406480bb003625541118205006e1f941e287ab0b0a15fc495806900ca2584377882a806f01946308d40800b24ac0028955040a032405d822300d238ea002c5850bd60004002816d19f9007e1958c58800b161400080050bbe039400f8069003600dc0b485ed1c6e34c43f280ed1c5d00de03480650bda3152002c06b00d201942f5800509f631a40b685ed1c650016034806518da05b42f68e36800301a40338da900021eac4b0400180ce01946268585126e24ac239820512aa16540fd8203078a15fc0b980010dde1c544338fc5129211d42b640018b0a03941e2857f12561bbc38a88730fee1c3c01e81a5003e019c0008005006e025465e80830ec242d4185840a812b019c6cf403781ca007c00280730eaa1d7c01e81a51256019c00d87e5196a0a6404180951a2e0c9c85a400581ca019c00d8035006232d43f28cb8800316141e2857f12561bbc38a88730fee21a441882e10c6219340008005006a00dc30e8599078a1c3c072806700b640c482e8277071e0f246b6895a8c9b007c326887f216919362c283c50afe24ac377871510e61fdc2ccc30b05fe102a170c03d01ca007c06580bb00d6019c00d8bc31a3a37e43f281bf1b32362401a8085216a0bfc1828db31b561ecc17044738b0a032405d806b00ce11cc71e8d9088e70f142c2857f0dde1c54438874d02f605fc019801f019202ec0338e390446414c2ef91151bc90f1649b8585113224dc2c285df0b3216141e280e4807b24dc2c2803d0b2a44a44aa403d917a226c49b8585019202ec10d889712aa166c495806703fa25c44a48d9712563d9c438874d0f562584377887f0036004409d80c90176086c2c2857f01ca007c035806900ca053c0a488ff076e23ac65f864d246a30bc6988d3b08e600f23d5c9370f561614442889992aa166c4b84885910a225e2c280e50bbe0f1689983c50b4122163d585850b3316644b847ab8f5616146ab806900d61c0c32585f51a96256c2bf889700d201ac324867d12da1c5c434886f10621d2c4424897803e24ec2e8893d0b9244ba3d5c5850afe007c035806900ca106c437874b0c9219f43d58d570e0625146a5864b127e17d4359832523a91eae3d58584910b01ac0328619221e1ac23d5c7031a9628dc3d5482ba4020a923d5c6f10ac21c3c03580650b4217ac25e844b12b633fc4b3458591ae20ac00f806b00d2019c03288e30c9219f451b87031a96192c73485850f56130444b89451276250c49f858b0de2401c6f38ebd194a339c0a780e311311eae28c858500d6019c03488e311ae1c0c3258e69146e192433e8809003e0194398918f12821eac4a284bf089624d23d5c06b00ce01a43258e691012463c48286490cfa007c03287ab110a406c49d4941920a264c3d5897e926b01ac033806911c6235c381864b1cd21614404918f120a221467f898c910b01ac03380690c9639a4404918f120a352c324867d0f5633fc4bd47ab926a353438a458580d6019c03488e310561c0c3258e691c1a192440480e5003e24ac05d8065128e22d44428981097e130426c85850f561cc461e8da7231e0f244888383029e36746e38ddf1bb2365411483ed07d613fc101886c8b0b16146c349358b16226a492c2650f59238e415801f1282019403584c11c1a14cc4c888ad1256032405d8df091af20ac00f806b00ca355c88f8940905738346a788d7003e24ac06580bb00ce01944a388b5131e20ac471820512aa36ec1ac8935188520ae032806b003e251c2608519097e112c2fb806910560a94121825f11f222ac492482b864a0d2c4cb882b0d69238e4c785f700ca01ac00f89470982032c05d806911c62f3c15248e3931e238c032806b003e251c26084bf089624ac121861f106e1fdc6068535132d3106033806502f231040b58c2e9a9f01ac0328da111ae383470448d781ca007c3778d4f1c62263438988730fee40fc44b893f1df20a64130904311ad3be603480650f5a0a9477c8942a08724ac0338065065e310c606503f9a9e256c03580651b413be61928c589c63226c49580c9017624dc6dd8df192aa088c2c882051cc536ee03580652085263600f806b00ca25144c68da188b612fa6a7d03f1a9d33c61f38cf11ec1353e49b806b00ca12fa62cc6ef18b131f61a5894e98b319fc6734c45864a253e1f080a90cf60bea48cc5c91d510396072889a85c30b841ac477781c2038c6e740e58eee24dc247892b019201ac034806700ca006c008891911d604fc43f81711be238c40fc90530b2a31f44a48f6710d221cc3e487f7081a0f941d488ff1f9e053c1f6812b1b7631146d084fb01c91dde49b88f70eee24644a7911911fd253e033806518b215fc7b288671f8a1bcc6a785a11292171c0a7894f0a9215a26a7c5950ba23be44aa491991ee25c23bbc8f712e248ec09081f912561ddc6a7923d0de61c54438874d02f6053c70789189a9f032405d8223126e01ac03285950f5613023bbc0c90176088c2e481f9125601a403388ff0752353c1f286ed0eee48f62c58948a477032405d822300ce01942f68170a1ff0f7c87f523980d2019415352378cea474a891c3e51e8d3d362fb8f4c9e8f01a403391889b0f14cc4aa4a3780d601a4305869d1b0d241637886f312090ba61748ca322463d1a410c65f0cca0c7451b42e985d2) (ReplayFast.packedGroup 6 0xd1c4a74139959e2cac5918e71148204e41f285bd0b7e2c840d98a00827324e41eb80ed154204e41178b2682730d942fc82af079e16f43ef8b210b9204e42a48b1c851f1f3441c8fcc836f00041fd921483670f5c10b9024831b1c1c147418b963e2b3c5948b2316562bcc2de85bf164228040c58b27031a290419782af1ee23ef453c824307be02d46fb8aa0831b2c9c5678b230cf6474c05483e114f20d7c4a88243129e0be419e82cb002e00ac2318e24831719b46de8a79189e09341218a41129e02a41f0832505f20ab46fb8aa1031617240c78b1d07ca41020c5c67d0d3a339c3778b2482e319ec05482f8829b1d2c8c286b2829700042e5839f1b4504e61b286f31079046648b8b2481db0004383922281cb062c0c6873a81c319b426a87310cc503362cf8e0c8197214c7a940c98002147a05dc2ad239901ae334913680d31c9c78a40679aee3032032c66f0e51016e0ee8ce71b820c3c27e80e90ed900f60e2813c8073000409b90aa803b04340af40118232057a000c00100220f1c47b8010803717f4681401180720044000803d07b63bc401c803d01c2000400d801d1abe0b84064841309d645bc02d85c71fd5016e032806b126e0b840708001007a00746af841309ca1304275803922de006c0648c990b4100e61708011048600f40708067000200746af844b126e0d5419280cd019601ac0348419042e107c1e289550cda16842e888810e0a19f4355864b0bea3e7c30f883110a61acc77e40118022000400d801d027e0f0491c401d8072007402d80e1000200f41ed82e103aa13ac1e6403980720074070844b00020b841a3814b116a222c44680671a0a22a2033c0e108b624da01cc01d00b60384000803d07b60b841e091c90296075405d84eb0825007602d8937000200f4170806b00d2108420c8217003a204c4048dbd078a00e444085a0803b038449b845b00020b84210834700d20194008801d06f9016e1708001068e01a40328011003a1bac374826f00b61084153405b80221bac1708001068e0074374826f00d2019402d8415054d016e1708001068e038401e83db03aa138437486eb089601a403380651c46016c07280ed029a22d444588a91a0a2232076cbd5072223fa072c0110dd60b840008347003a1ba4137803d034a101c034806501d9038649b8001007a0f6c0d282e1080e01ac03480650036004407283c1084210541dd8299027e12f425f85190afe07540b884e909ba0f3402d80e1072203b65e98b8917b600d415d40e180020b840728421082a004400d83c1027e24dc032806b097a00f41ed81d509ba13a41e6805b034a101c5ea8bad109e2e2a02dc06b00d2019c032805b178a2ee45d18bc3170a2efc04484ff01c200cc0b981dd1fde0c2c5dd40e580ce370c0328c81027224dc072806500d612f428c84bf0afe05b4076817100d2019c8c482e100021064722417185c200041aa832512221e4c4874139926e000407282e106aa0c940358065116a22cc09c86f3097a12fc28c857f0d6a3374388413981da2242072c011126e00f41708001068e01a4032801d054e3e0413740bb9e8e224201ec89b0036004401e8001078204ec05d806700ca05c43d4814a807b226c17080010022006c09c80e500ce019465f81b302e20fdc210803c836744a44aa8595126d039623980690022006c0d9813901ca01940db82a681cb11cc16e81b30002350c45086f101c911ce16e81b300020eec482847301cb2244072888d06ba32fc7f0447385ba00041dd890505c21084008801b036604e447f806700ca11cc46188f10efe04a401e4473917a162c3bf88ea85bb004400d81b302720b84000834700ce22d4467898111f204a40db82dd077638247cd89111ca6344a16ec8b505c20004034806700ca05c40a5857f03f210641d48ae1122106de1708001068e004400e829904de36bc0a586e9083d06ce170800100ce0f0423991c9036622d44c089110296053c20c91231b9106ce170800107820f5c239838d00d201ac4098809019202cc1218863239224140d984191df6448c4839027121506ce1708001068e0c940a58887111622a445685f705ba06cc0db8d4088e7006c008813a80df10bc037441b8b16405a1fbc00100ce01940b8842118790f16000806b00ca13043be84be86fb09bc15342e180d20194154897100ca01a4152893705c20df41e2857f048600041dd88eb1c6a23fa1e2c06500d20a9403584bf0a6644cc8c98daf003a116c1e2915086fb0b84475837d00023c441dd88fe878b3e9c000437d926e25c403480651c4215fc73642e1800201a403283c1055108be336885883030f6c81941798cee26720a6c16d02ce2e0a095c1291fbd03b600083b51a85039691e889a807b05e46168c40806f090c3d640058cfe3d4a000c89b126e161401b85951292000400281670b0a0f142bf80e5029e00f48988912807b23fc1db88ea800b03942c2857f0f560f1449b80370b2a00f4438874d10d21f2400080ed029e23fc1db88eb000a04ac0c0803506f90016002892b01ca16142bf87ab078a24dc01b8595007a21cc3fb800101da053c47f83b711d6103443487c9045e1cac3d387e90f46103c17f887f12c205240a686f100b61ce42a585ff10be0d7c1fb40ed8b0a24dc01b8595129102568068753226900f638a841b0dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3e22d8533137e38ac7d784ba9787044c6ff4bbf8b1a2d425ddc5951e8518b612e862d0f5a42c25dcc6e90c0a4282188c2c50622327228ac5150d712ebe568858315a92eb68e18af882b71c340ad452f8a7a14bc06a4b899f820442078cae10ce62e24078498d931a2cd25d1cb370b1627325c5c5bd16852e2633e8cc4970b17045054b83968216fc504423f847e198a5b9ccc3049a46ea5a5c40101a92cfe39386ba87470da41d1815f021a0e1a592c67301e12c8e05080d496431924323851322152c762768b7309e12c6e33991fb12a92b863398e6694f3015c7924a5385161c2c91086470c921b4c6a84a379362162c53d499d869631e24cbc1070321264e5a885c1141d264628b88a692f725ec153498f84320eec1a98428931b162c4e549818d521a9c06a497f8eda12f24bec07d23b915e62bc86e492f725c4809828b0e1601ec03e877f07560ebc2008bfe92e311fc353907a92db324c8604967a29a2d2a4b0c21923bd04c60b3813092b7090c62249558ce6430a4a4c18307c211ba4a3c6731b7925160d5876a9287085c73c4841865e2102350c69f0d420352176c03505d9147e1f3851e928319cc63b40ed81da1eca49fc68f0d7124f61578fcc927716bc1754939a2ca1cca411c82f10463f3249bc011075124d619e834901a924ae03f82a49227079c0b140d18182034410d49118bb20352487c35f1f55106620c88a092170fec8d4882a920f107405085cb0b9a03544158343195924161ed81b691ff3fac8b148f98f0a0d02478d21b1cbd23ae7278fcf0486048446648e390e6090c09087f71199235e157867f1de637347a948cf87ce0814699920c831713540c548cd976239ac4a748c3a0062a120b8c3e102e122f68d18d5081ef0a8c07b82a6916b0344355484f86a6213a44bc8970be515ce1218c7c800300042b9419f8002067a459c00121f122b60009228915300046314469800211a2450c0011635226e00091f0913300046e8489780024642448c0011cc122360008cea91170004619488780022cfa442c00118e521fe000913e90eb000483748638002351a42cc001191907b600081ec909f000486c483d80024432415c00121e9209e00090fc8fd30004880469980021a623d5c0011a311ea60008c4a8f2300048544785800240823bfc001214d1df600090908edb00046f5476580021e1222bc00108ad1d860008d3c8e77000464f468b8002311a13cc00104f119360008764830b00040c2463180021e4230fc00121d9137600090dc88e700047c840d580020352016c00100590f16421883a868300048244119a28e20da056c0ad0ba202b408c85c70199046659180ad02322b3c1a08a010b8e17045904341965619cc09c8dbd148211cc53c41b3800219cc34788e914a606cc16e85d7057a0d047e591f285bb19cc34784d514a6148c11f86d9063627520d9c00101a6030406891f282332b3c05681b316460b742e38b2109ba0f145208b29079a2c9c15783f714f20d7c1268903108a3bcc08c43f7878623da16ecb2303662b3c05683f716420b7426e439f89ba2c8216ecb2915e61b9c7bd8a41065e187c59382dd073e29e216ec6e71ef629041578af316520cbc16e461f9ef6290426a85d10cda3ecc0a98b1d1b7a2c9453c85f706be09342cc861b0a8e20c490c88530a323d8a30ec1fd0252209a2ccc5f70dea40aa2c2c5f91fd9147e1578b2c836706cc5954505855e1a2a0d9c1b3165113f620584bf855a0c944b541b396462b3c05683f7097e17444e1893916422c74378871110d217043ee884314020f6c0d981b7154106ce1ed81b306ca1bac7388fb314822c9c15790071f9a0f3c1218fad0cfa0f9479b41b78e0e06da0d9ca791ce638d452082430365139633e9044897f0fdc59180ad159e3e3c2e88af316422c7437884bf09bb170450044bf897e2a8438888730fee137453c835f117235fc1268121048629045d89203129d13764e08205181a333452044bf86ca3d941f385c110d221bc4398d1b14021f743a587f70bca0f3c2058f63055a0c944b58a4087ef171c05643b98cfa412a1bec24319a502b61fb86fb195602b211dc3db144502b61fb80ad163e2b3c5918af3077228047ca8a7906fa061c11d812913810ee633986e71b7a3dec53c8a4106fa39443e390551ec20abc1dc8b26883f1b74370836b13aa1e9474643f7815a19cc58f8acf16462cac20f8a4108e629e46de83f688e724e41af824d1bc231dc592441f815a04e450085bf163d04e67bd86d10696253c4b5823102720b86165911d06361cca09cc00107c23dec1a58df512d61b4c36886730d1e275428282bd20c61af2076c5390ce617cc81a80ef10ea487c00c8f98815b04e41708acf164602b453c8b1f078a29046bd80ed07ef16fc50040ed849a0d7c1ed854f079a2c9c15789030f721f7c16b82ef064a2eba056c00112722c7c37d83c307ae03b46e88aa107ca0f145208d7b06ca23348a48b1d164e152405643cd87b64522056c6f90bf20abc05643c58cf6387a170c1390dce2c7c5678b2916462bcc1708a790b7e28047bd8a41065e0e7e126812306fb354c55042e195e62b3c58f8e7114820cbc52085bf140236b43368b27055e0b766fb91b71541048e1f38122831719b40a9413983162c7c5918b2b027229e48ba8c4f0b7e29041218a010367) (ReplayFast.packedGroup 6 0x16fc59840678e0603dc0d080670926172c1b483b705160eac3988a528927068407b83b70516019c1b487030756100c1d780ad0dd60e8c8f780111d1e0f7c08685f51096090c4c4896681fb0f7c6c58b8081ef068407b8703078223241eb870f08ae019c2d280ad1d1e1a0c07e85d5242622ca07ec3c107ae02b477085d5116612141a9842b01fa03d4249846304c601541c6468387821c0c1eb88991ff2115c307c4831d91170e2de85c11429140e55285bf13e1131e52e85c113d103de0d0870300ce03dc83585c716de2a6c55189b314563d9c085c8730fee21bc3a5917681ef02b43178e8f01ee2ab4379871110de219c3a587d30216148457f8f631081042e46789c881ef03dc2d4810b034a131c553852115361e4c1978a2a898f1bcc388886910de219c41888430e961f4c340850308e2401c657844f089a204c42082eb1f9a091c2638683101a203c82e85c321ce148435a8f6306622bd456389bb125248141b283988a072bec52486f30e2221bc3a58c431ec6148457540f789063abc61e86f30e2221a443987dd10861fdc07b8ecf12762b1c4db8fd915a903de57d895901ed11f644c85d912160d4c215821305cf174475441a180ce17243878f8f0b4e183c76f81378ba2120a07fc9e10b8228b207bcaeb0b7a2b92033c13700ce0da438583b705160eac4b8840107f60ebc0f9848f06ea1c3c08a83a323de32dc3938021021a01f407b91b901fe0b9c07d81a100e216842e38cd480e338b46c08e6300e232920d0c57f0be6055a09bc06706d21c2c1db828b07561cc48eb406783420f7c03383c111922e04306847d0e062264398864480cf06842478137153e14cc2e3806715522ab42fc870f244a18bc4d98a9b120228ac5518aa5065e1c5c37885490f26339c6e788671d72206c34181fb01d23f14281885c80cf171c0338b6f8de61c444338fc50fa621a442187dd10822dbc634893b15fe273c90b8b3892770d943a282af07aa24ec57b4b6f95a22b4c4db85491f75019e379870f0afe421483485f303f2019a54fc70f02ae2a7c38b88730fee2c4e55389b315363f645154a9f8e1e16840ab860f10263b7a467cb1316de485c57648138e1e055c379871110e61fdc43387d310de1d2c4208813169e2bfc4e78b39119e2b6a420ca391462290c90b89a490270abc563901915a9120e2418c3c8c1f104416482c70c1e1aa2241cecf055e094e56985bd15a904de24085d10b923abc3818f410de604dc388886910de210c3a58c3d07be362c7678e9f04a6090c241867d2011120e1ef8482826f17242bf870307be2e146c581370486094e3798d071d9d068612981a08a0b168478c425387820f5c38188c911320ff41ff8ff908ae101c1ba870f0a0a259c6238ea90de61db42e885d50e22168445988691dbe01f41a988310986329477a844b04a61882282c8c907ae115c381857f02ae12047a088128343327c38785330b922a7c2e3912703422aa4556922515361c5c43488310f6e2f8c7d784ef0126141451541a18e0614cc2e391270b9218bc379871310d221bc43388730fba1d2c3e987f718da06842bf8365108232e440d85f915fd32e69158af497c714cc3818be31e0a18642fa8cac90831bcc4f2895907ce444c420840a97c714cc2ef848f0c5e12f483684ef19723c3478b8cf709f62f8c06f8f849973172c3818cad0b8e111a656d1ab09792a7e2e4870f08962a7c55692250e2e21a441887dd195e31b254fc44b0b921c0c379871310d221bc43388310fba1d2c3e981a1095231b465786190bea1b2c325864504e219f41cc8a9f22263d4c51a41a18e1e171c63585f3224e068461a82c7080a1ccc851867d20d23d4c8424c9f8c5e042e6238ea9232e468437985a907ce0d94389876b10d2219c3ee87d31ec2402c085911293cb310c80583e71c1e06ac4f2920d1331327613083470555326644085d91055324e10b90d1021e458a300c12506171f4c0a78e11073208a418590e70f461ce4300854b1035221e306847d08aa156c8b34813961a0f047d6881304c6221a646c70311591aa638186a898e30d948c54827850a31c47a04629a42e2b7222bc3c1104d0db6370836b06da115c3144c7d84ca3e6a413c7030b96209a354c6a90c8d20168448b3a90032a9c2c889b289cb2a9c2c18aa283bf1394399410b900a0e5c0ef81ab021620043d14ac38de61bbc5614acd959a1cdc1794c798bfa378a0cdc55d033531ce3388535199131b656b8c6995522d5c524874515f52ade3778ab698c713d42868ed2970b390c4e54b819702098c12b8b14826f0f7c586838b026e221e44391e6961b1b8c1b68b0c97030f7c39e838d026e1e42241c483216600e41c54b1587be00e43c883868d2f1f640fb853f0d2d2bc68b684610f550f761ee86751b1e097c1a5873705f601141524ab78de21bcc55b4aef919602b244ac67511292b16130894e95832e145a64a6197022b145308af118862c621a7c539069d297e5bf8b151582297c6218aee98ab090c8d74c4b8dd219dc7bb4c47954e17044f84b3f864a19f459f4c459152066e0cd85ba904f2264459882723bd310e1578958985f181c6174c4187c238a261ecfd5148d30ce2e580d4985f11646594c2d822204ea1d0c2ab07420a9234dc4010d36063a5ffc26501692f565a8859113a12f4e13382590059)) (q (ReplayFast.packedGroup 6 0x1b342a589b707ce402c70789590566102c1cb80e700bd01c607581fb0072123c0388c7d01fa1bcc0a78f6510ce04ce7e2856881fb0dd47b288670fa61bcc366854d0ef203f44b18b55200e115c75c40fd8de6053c7b288670fa61b341cc854b0a9a21c43a6817f04e603f44b78b590722401c01a8777117503f60bf813316b101c60a781fb06ea03ac247833702fa379c0b181651d8e45540f380fd00e20a7c77a417d8e1e07ec2d0899d029e3d944338fc50de615a47b2886910861b2423241338de6053c7b288670fa61b341cc827310de20d423a8e1107d61de42a5854d10e21d344348843200e3ae4238804302fa1cfc3ba813283f71c3c1e480eb1eca21a43e481fb03ca069478c85a10bbe0b941c58dc3029e26c47278fcf007e17ac2f68f171c8a03a4098438b82c60594763915503ce033c05e8efb1c8a47641ac8db885cb1c3c1e48f190d2e16820fdc0eb1eca21bc41a886910861f24379848f071607ec4e689d1136217f413a867f130631641ae8e4f1f9e146c31b8635066608a401f854d0aca225c1f68d3883f73d9443387d30de618a40bf89630c022a0a0bfc14f1eca219c3e9921710e21d34437874b106a1bcc2fe827508ea0014677867f18b2474431b833300c209cc172908f03f61ebc20d817f20b200cc650438b8e1e0f247b288690f923c642d0899d071626944d88e4f22ea090c7cd89ca87df19c47c140eb95362bd44dd80eb0e1e168c136c14f1bce058c8aa915903ce360465281731cc503ae0758a9a840709b43d540eb95ea03ac01c89bb0e1e0f241c540eb891e2a74388886f0e9620d443488430406117c2ef83ef16162c3c2fe867f130631648e8863509f211dc0758f8487df1f041018a9d18fa2bf44dd8b0115f61c4443788350bfa19fc31b80610e96474462c80eb19de11d443387d3200e1ff48af83ef24191f0638783c92276370c4ee8af488bf117c57a44b584be40ba22fc70f0b4226ec0a7913b1bcd080e101899d08be31f425a479d9eaa3c6225ac203133a2a7422f84b50e2221a44218b171d72112c3e044b58bfa2a743888869108611964a380f088bf1c3c1e4845f0ce23adc4d5838b1375117e38783c908be0e2c51d8b0922ea29ca22fc9af137a45d44d1438b829e0cde89d8dc284071c3c2d08f1907920cdc13286711f06117c1c58de713ba24c43d582028717099440386e10ce23e0c1ba848f02c605948aa81e700e20e2c25a829f22ad0cde54e871110d220c457e8337089632bc57d43378e1e168457a870f1e320f2479e8a9d0e2221bc41a8275066e17f43ce84650a1a18d47a886531dbe25b46f389dd829e26ea3cec53509750cde1ba86ad059a097c1a58d8f1d2a3bd439b8043066e3af43e182730f3926ae51d8ac9059243ca407c80f0e211a1e52a874515c5080e4fe85c1160d05f60a7841b02fa07ec10190b488eb17f434384750c6909d62fe868904e912fe67784bf18b1180643487c910ce393c3008fce92e323ac542496d82c2058c01380cf05891f0679787c120010e460fe8977072205fa4a0c67f23f24742486cb71208d0c6636b83189117008c44548cf891e381a3b2cc2f0ec9231629c900e820b018408248bb80ba31ea44bc06312191c6e38d81429117005c445486d97462d823a8c75114a1006e37a801a86171c5c43387d322ea0c2c51f485d8e2e203e4348843106217e46578ddd0896090c1bb4601807e1f4c1ae87790c0117ee436839886ef05c482880d6861726ac5178a57242e28d2151c44d0bf618620f2c0390e1e0f2409e880f1ad6420c6c1871710d2210c41888670e1e0f2409e8d6b0c5e330c6ee847104860ddc5b982a3061606d40dc81af1c8a33dc0f28e1886ef1c3c1e4813d1ad627bc0da81b9035e391467b83771c31203e01c870f101b0f240334377986a079606881e486170ddc01f899b140627c445d81250de20c2a3a8ca410b1a291a282c70f0a091ad64dd859315e51a0e4db858b15a115ee33d80a318cd0b2e17d82f9067a0b2a2abc1571e310a8e144833d054500e673888c50071150635388b2875f27fc033c5a31e3100e6033803906d20edc385828b07560ebc0f986950d3619242bd85131642150465b4493916e225a1d1c2430711019e033803880b3029402c40fd9cc6102479540678fb246a44a0403980721c2c1b4828b076e0eac1fd803906d21c2c1db828b07560ebc0f983e500ce1bac24983a302be25b41ef8029021a17d4425824301fa20146718ebb163227744bb8a1c89270da41db86eb0aae172407ec0fd1325115e021830a8073019c387870300720f5c1e088c908ae22645ea89931702141401485d910561d447df403980ce00e4249460d8b4617ca249c80503432c045578b63149e310c56e40398b9200e405680671d1e203201cc0670d0600e42e481a1101e1cf44c9403989260a4c01c8533177500e6033860d00720f7c173460d8342203a01cc0670d0612043818f410dd6183401c83868d07124c24087031e82019c1488683101e1ad41ef88138ba22462407c4810e062c342ca880d8ba23bf452f46b58dd60e2c30680398b9200e2306c60d1c4d1a0e03381a089271204381864b0dbe20241ca8f4100ce124c34183df0b92264a341c38b23ce165401cc9931b1600e2249c4810e06192c2fa8067048606844c48a60834317245ea40f79406) (ReplayFast.packedGroup 6 0x41344dd407191e2253a00fc071155a01c409680f1003e1714281412d80e2311c078c01f0b9201c40a4812d00e203c41ef801f04be3abc054867b0b9e15ec2e98d648293251c078c01f0b9201c40a480f1025b1c5c43987f716262aba078c14900e204b438780f1003d052600f8f351c5201c442e8aa880e3007c03881490342079c0f285c90de61c4443987f703fe091c60684c683cb007c0f281fa848f2dfc2e08a2083f7079c03886f30e2221a43e48a8521023f3a0f3c1a100e2052400f81e70b921bcc38888730fee273c5268b631fb22d3a0f3c1e7003e068403885c904be3cd4379871110e61fdc43487dd0cf6253c720832513723cb457641e7834201c4379871110e61fdc43487c912e1052600f85c900e205240d081ff1c1e27e42e08aec8293251c0a441a180e22bfa0a4c1490de601c438888730fee21a43ee87c9150a0d741bc8aff149a33c456d4149a46e05220b2cb890275052600f8f35069637d433a86f300e21c4443487c90e1e2a14727824318ee0522038c07103f504de2e485a681d734b44e8407180e2329c38783c900e2007c0758f190b921c3c6c185a681d7059407586f3048e1c4443487dd003e17240f381a1026e119a127c5a71e3103ae37982470e2221a4038824f007203ac421826d94722c0457e8b69158d09a629091d0849f059437982470e2221a442187c900e228e40d08a71158e0d741bc8b69048646bc57e416580e21ba400f867902c9091e03886711b7a1c3c00f807101e303c43388eb705920f2476580f10b9204da101cac7055e28e2078c2611d8603c479a814883cb19ec37581659e6a1ca20a4c34b0cea2b32038c1491eca21a43ee8c6d003e01c401c814902ca079440941fb9026007a0f2c6f31d723d94434886f0e9620d43ee86eb07be079c0f280ad12821ecc0d041e5891e401c75c80430b921ecc0f281a083cf292c3a28ad883cb001441f91d1148e16f4333416595f61bcc388886910861f7451c8ac70ba224ea0a4ce7100e31bcc00f871110d21f243ee8071029231b4379871110ce1f4c43488430fba1f244188561195e37740b28a250e8a299a0b2ce5103c9052657d8a391ca229c2038c6f30e2221cc3fb88690f92007c0a48165059a1bcc38888670fa621a442187dd0f9220c42b08caf1bba01c40f289ef0b821d1a0f2c04308e217e4379835d1f9e092428d8779086604243a1873f213e205c2d585ad208a0bac8058309211d05965408e4f1f9e090c09088cd19850526379871110d2210c3e4883115f629c44dd85f9195e3774447844b04860ddc4fd40718de6203a02fc5db1221007e02f801f1559017e02f8039156e007c38888670fa6273c57f8b39242e2b6a02fc01f155a1c3c1e48067003e2a14379871110d21f2472782431f36007c02f8a8506162d5a02fc01f155a007c38b88730fee21a43e48a8506ba2bfc6bf8fcf048604844669080803f1c3c00f85a300e2017c01c814902ca0fbc8238f4915422a8c2368aaa8293017c01c8071003e05941ee80ad156e1c444338fc510de20d44348831136623f44808aa315522aac51590070bf20a8c0dd846d049e091c344863904ee1e8c39c854d029215aa0b2caa115462aac7808aae825b298c55480fda2ea28aa078c2690cf22bc2075c2690cf20994578407181d63d94437874b0e1e007c2d1805f007201c407e826d025901c602f80eb00e205940f28265100e17d47b288670fa621a442187dd01e227948d041e581d601c40b28f6510ce1f4c43487dd0de6007c4f28c6d0e1e168c75c844b234214e44628f2f198231ac89384cd186a09e20b2c05f07be01c401c80eb1eca219c7e287d310d21f74379801f15de21043a28ad915a226dc236814f0ad901c691b805f8e1e203400fc0eb003e00e455b871110e61fdc437874b00be26cc555807113e207f4207832502ca2abc0028cef14560ab425a416592aa1704553407195562adc388886f0e9601c45578005097e28aa038caab0bfa2adc3888869108622bc5158a97055e195c02dc67d1cb9007e02f8aa30de201c4075871710e61fdc438874d10de1d2c41a88690f92017c55789b314c624047da805b03ca27c4555812921f607f44bb8475003e00146778361211e05ec84f849880b703ac02f8a63136601c4557890111fa1c5c43987f70e1e0f240b28aa90716370c0f38a2b181a0cbc0b3840b1fc6016a0f3cec304c20f84654867904ba1e74566817f86260a320b2c71710d2210c80385f91d7245d4121844b06ee28aa038c05f0e1e0f2478c85a11bf6267438783c914c628ac8ba8aa90ce23adc1888ecb055e2a5a02fc05f138a017c0758f6510de1d2c038803902ca03f20bec67f029903f659d8b37000a33bc62c80fd148505960388c7d0072017c0758f6510d21f740b288af0d0d05967b2886910861bcc3878eb9089619cc29a84ed098a143482284bb0cfa2b842d0407180be3d9443488430f9229ec727888f0486280c0388f9b166901c612186f30bf23ae48ba844b06ee290a02fc0eb1eca21bc3a581fb007201c402f812d939a27440028cef18b2269407ec2ad064a12d202fcf6510d2210c4e685fd00be266c45784650259017e44f805f0ce209941b6820280bf1bcc7b2886f106a11d413a85fd10d2272c02f91e3136d017e3798eb9200e010c7b288730fee219c3e988690fba))) (q (q (ReplayFast.packedGroup 6 0x802026c5d1009a1bc43778b36809b03fc0a9871110d221bc418874b009a171c1c28a0d1582259c1218eb9016a112c393899323a23dcc41f404d809a171c4b3404d86d2171c5608b8d009a0e8a173c44b0a323ec2136c26d15fd080638b81ad0356042c1b141ab93c616fc52240ff808e007c37580ff07be3eca07fc047003e03fc51e8201008e03fc2e38b83224e140c0d683e71eca383c43488730fba1fdc805840b0356278c1978cf11d12287a07fc153008e007c07f83df008e362c22440ff81fe011c64f40ff808e0b9c07f4381a016121c7b0437f855a47820f3c7030d3a13220a9c1e7008e0edc00f8153128e0b7475441e7808e0edc0f34153876e011c0f3815284031c3c2e4908520d2131c91286830de60f9c79141e78dd6007c387866d1b7a3ecc1bf83810b8e08042e49085244a1a0c0f387668403171c8938503035a1d9c4ac8e0f07ce3d941b282ad03fa34e4439816702da1fdc205832513c62dac8368d4482a7011c1db801f0cda36f4754801f0cda174426a815301ff2adc8d09197188e264c1f380ff0401146e5c58b4c8a1b3bf45a840ff98a214344fa80ff0b7e3c8c55c85d11569143662886f30ed63c8c0fe89e684033c8c4d4899f04022662265c29122f9121e156818323c101ee25b848680b301ec02c44c98c16326c3b88646898f20145b344c193be3b9432f41c79a3606b20c6c4c7038e30fa089c9df031a00ac089449998d6086c2f94487897213d223ec7a909e10f061e0802c88f741b488384f487bb2d941ee8ade88ab01142d381a888932e041f7c61107832a2c22441138c22044a1acc31706b10e1e3468fd082ff0aac0bf82a686d719b474184570cbd0a6e49388e4845f167c2b685a6831b121c2da89df01a608fa089c6691916197a023c18d008e0f041eb88c912c2172c4158423068608ba023c8c900ce0f5c1e0804704ae098c089870306d62c5414d83ef06860d4c11785d51d510dae1eb83c102261c1438180471192019c7ca83870b420dac1fe83ff09310e1e01483c102260f5c36e8387008e098c09d422f905603540f5842482270f04023822f04ae098c13288c900ce3e541eb86eb11320ff41ff847d08aa00b458a87910b420a6c1c38c2d02263f043b684c108fe18f441583530551115623e83c107ae23240338f950992484c2d088b308f6142422a84ba899311f41e083d7119222641ff83fd008e019c7ca829b0b4211543b684c288fb0f041eb88c908f90a6e03e829b099220ac211436ba4261094211834305360daa24cc4550eda12ec286847b164613ba224c4d31d050e3625b82a8870b259c8038a0c86d7083c06a847b08aa25fa023c6eb07820f5c1c683850dba1b841b5914111921264023806700fa1b8c459847b08aa132c224449987820aac1a9834307820e1436e91411192019c1eb851b1166150423f90b28837106c24c45698a4217a2033c0670b920f0403385690adb1bfc38e45698782169c294cf8f1e31146e1c282a706d60a32264cfa50855106e20d8462881f3d442078ede898f35f47f940039dea38b476f8f2b1b02000c686447788ee3132251c6690d8112764ef85b50f3d126624c84a30942127465144a3991e128c79d44bfa0e2294225ac0a10a89126679e8f57093e32920e3cc61189904be79e81c7025e329223bcde5093e374a23ac4f9099110a64e18f18843b087421444678eae0ba2232c463087213c222fc66f19a5115e18e82c288a30154616443787fa21621fbc3f718dd106e21b81a8881f194c7ad412f893e04bc7ab43f79d561254758421d817e033c10e43ef85520c7c21143ed8b8e3e621f5cf171902127c78243c39eb63bd43578f5680cf019c2bf89ff07863e2a033c3c107ee019a1c5c38b1e050f761578a508733416c5084391862e1aaa1c5cc7f092a3c2a1bbc05523d600a409d436d977e2ca21b1cb470b7e283a1b0ceb313dd06b60d689fa866f20c44218caf1ebe4112189c28b12f50c46383828b0d2a2c82185c9bb0b222be2184d17513c10bae190873285cb27d42df8ab88547077429442758486313a139c08f01160be212fccc120e62312123c603191907fe567858715a107ee0858a2483cb170459941a19406282c2368a0082d729ec2c18a7e82a30fb40a8839682930f9c80581a70ed504b644886bc80832c6c239401f8082273c096801f0b2201042e48b4e825b007c2c58b3900830104387801f244a17244004041808204b40a486f30e2621a43ee89a50e8a26da0a4c9bb025b007c2c8812d03ce1a0c2e48ad4825748c472740419ce2052400f812b137626c4379871310e61fdc43487dd0f921c3c2f38fcf0486010466186791f3627fc79a8e41136d0106379871310d21f247e785e7007e219c3e9835d0ef2210c2fc847119fe0924020885f06c616fc219873f001e205c3ff858708a104ae0a4801f02d6162c2e486f314f604ac501416b803e16440a486f3140e29fc095c35d0255052687f814902d60682020c03f0e2621a442185f908e233fc124885f021210cc7668040834307944d8416b8de6052438988730fee21a43e4801f03ce05ac2c881a082d705ac53341e78de61c4c43387d306ca0f9c1cb816f0ed505ae7e7816b02ea364c2e4868283cb1bcc38988730fee21a43e488ea834323ac53f4149937604b600f85910e1e42142e48af881e3) (ReplayFast.packedGroup 6 0xd82184c5030b8e311a172c5e705c9066e305866d0b7a135477090ad0c7e472c15f802d0a821a843b687ba829b1a3c72e4127803a066c184867b07b2049c0a6834f06ba16bc2e0895104862b541a382f3055a1bcc6848713035e448443445af86ba1bcc1ec867b12a2090c4fb83470e260bcc434886f055a114c3ee9111079e1b444a6434f824e311a0a6ce7d024f0c2433d819b156618a42d785b5069e0d744a8824904a21bcc1ec85f91a121c4c67f812710d221bc433884310be20d43a587d308e210cc3bc87fb0e863ff4075814d128219f440a8f130e6516d654b89b30b6a172455145af833617e44f886f30e2621a44fb91e30b92171c1464309833618b431d830922ea1802184c30906ba3eac4f1445f918e02b20cdc63d0c9e066c55686f32102316a0cdc45f03361bcc623419da2e642fa0cdc45f0e263aa4434883107b213543218fb308961b543698621033a148c8e58243033615ec000445f916217242e3912d0cf63e9c1ec91270a06313c3798c5b04861c4c090834708be21a417980a70ece44ec3ee82ad057e04a482f848d140a280c01685af029e134c5e2464f8c5239f2321c3d90cf613547d98c271af21b4c0518665057a226a31ec63b0c5a45d4132463b9cfa18b631491750b8e06aa314c5c706c118462e4856c8b7b029c22e8c2685cb0b942e085bd13e518062e08a468bb73cd41f145c58b9a0b8c0c785c38b962d2a0a5c5cd0d1e23a40a545b58252489a0a5c69b0295160e538917514710e8e1fd87070af2229c1dd86a5050e0e8c49b457987760a2c90490931e7115be1a98343119203522b6d069131a45d451b4541802a15020cfc6e3033d039604280e4829719d40a5455f8cf218b22abc01d2079041601f81048a83030c622453d891e3b8a282c1a519e513265bf85bd16f5125e33e901e8927468c694414182220502243c70712710ea68498f39075111ee10b8c9311fd0e8e1dd86d90dc20fec1d1893888d30fec383889888a30ab46774449944e31c453544438d1e44e221ec3e505dd0ec626a852323960afc01688a90b76046c3214305860a0ec220fcfcf0a050e1e334838688071db427a42399fa608e21e0c7330ade18ea164c52f22ad013602682c8819f1c1c0678403127109e63c2804704f217ca1dbc69d22710eae86a82e28737100c5a5438b98ea40dc15b43898806063a1bbc2e30cc50d8e4118ddc863f3efc06a42eb886a0e6c66342e38d4a1a8c06a42b587fa4412150c6f306ca1d3a146ca030a922812132d1e5148d098e3708468845f135417142018b86286209ac69d0cc23e2415e813483e72b0433f8a0c803b3e5400e40b588c64392023c78509e1007611783df0dd63db40f9822f128e0f7c00e804704c62ffc10080b484c700740f9822f128e011c56f8ab1160629445b383dd1f9108061218adf04022c0a0f9c1f3045d097e61384f10a6e47aa096c6730d1e23a4297812c84af0d5c7f2420194a22d6c5b3820116c908be00e81939d0a171c1cc4165967a2d842368b2a82b7199432f86a51a1504ee4d68782826f0a3418f82ea826b173420240ff9eea3fe439940ed880a24e2026c2c30f4a1a94399401d8dd600740238ccd003e19bc8814039a1b634d462b81691b19007600e804d124a00e2026c01d009a2ffc3938f83009a0074387845904ca0edc425805506d21c1c63e873d0dd6114409d80ed18fa0eba076c6df026e056a026c01d04ca011c3d6801e809310f40c9401d803a012401c868d0cd20ad463b4049803a251c076801d009a0124386867306d21bac34d85d90bb617446978135163a14bc00980fe826b19cc29a8c2b06ae487a076c01d009a1c3c09a857f01da055a09ac01d0ce61c3c0b285a3026a14e424940ed8dd6251c2e380ec82cb00743398135116e32247e8835702a7173434c413582a61412089c5a10aad03fe0128091017243948d3921e819303241e0404d803a19a402487070d361a3c47489d5080614bc35c404982a60074023801f009a1a3c33486b904c61c3c1038e5d0a7214f423180ad022601247c7822f0715013600e8047003e054c20f83890e7a007c334868f009a22042ed8beb080a3974150837708f5013600f868f0e1e0b7472e85a306ee097c754401d81fe00748bf8038803b03fc383801d009a0da40a9870f0dd604d400b8013002a00645c086150dca0d8c48c855e826b007402680ff06d2054c02381650e7a090c1d5813512ca3a244af41358e1e03fc026836902a61cf412b8c15026a0e8c383857f0dd62e0444284430bb617242ec8f8f01aa14dc25d416581fe1c1c00e804d06d2054c38780470dd60d8c0b2838904863aa42e483ab8e1e1a0c833898d210a452c100880487471c1c200828707550e1626a819c803b00740f9870f009a0d8c48c401d8e1e013400e8243131a3a24436401d809a03fc1b481530e1e011c425873d06c62464383870f02ae42148a5880510da1734377801d075a0f9479143638b8e17440ab4201855e3ef2026c0ff06d2054c026873d04021c2c14580390756182c24b8f30840303fc1b48153009a1cf4121804703e61c1c1008afb14921c5c0858b5884030804361898884031c44803886910622e345ae41f387be1bac7d9404d81fe0da40a986eb0e0e01341458e7b00721a741d581f30c16193c2bc8010809b03fc023804d0e0e)) (q (ReplayFast.packedGroup 6 0x18846e18c8105da39120bfc5cb0b9a19b464d873702fe36fc25b838d05be0a9a0bfc0a1014a070c0e580d50e760b0439990e1019103f603d802f003e22c400e870f0792049c30986d30b2a00743368729227603f46df84b7046a05fa07ec6130dc21b7c05281c30396047c064407b803a049c01780fd01521c3c1e4801f00f61354613909d047e07bc2598f1880f701ec07e802f003e067415b407b805e1c3c03d81ef8792093a03dc02f0e1e0f2400f807b0c163c6471f85a080f700bc38780fd0792007c093807b0486081a03dc0a90cda05c415f8f1900f605fa07ec1db0c021c5c43487dd01fa07ba11fc127005e007c0ce8713056e174411f419d8e1e1bcc78f819d09c90ade3898127005e3abc78488730fee21a43e488eb1bdd08fe43987f710d21f245d6816b11d61392103ce89189e2a0a0f7c02f144a21cc3fb886f0e9629c4543901914fd03f68ba802f147200bc00f8a31070203f20edcc3d22ea3c22017c01d005d056629b8fe880bf19b406984cf047e19b4267850b09d900be0938617005e017c103812f8cf635e41ed8fb901522ec48b1810f025e106c213412f83de1cc4291405f87b619ec0ac8d79020a106402f410592d60b844a7405f87b619ec0548bb122c6043c165402f824e0f6c0178fb70426083c02f867306aa1a640ac84370e65017e09383db005e3edc109820f00be3ee40ac810505c60adc4858732820b049c1ed805f0e5216d4300870f020a16d4093802f0c0204bc1ed8729082e300a082c5a11839017e2da86010cda017c082812f910219f42e8871710d2210c15d84831f9904160178617024e0f6c2da820f1f6e19b402f812f0842084c38785a10ada1c5c4348871106220a416380d5056a04140ed818306120aec801834f0ede112c0fc84ef0a3217a21a7c7dd0c2e2994224858f148d0c264188c25195e2d720edc105024e00bc107821307b63edc2da805f0c2e19b409784210e1e16842b6871710d220c416380d5056a2adc437874b03a60484240834f03b6146426d86b10cfa0c247a7873283b7210c0ed83b907850d3e542858f1fc628d20edc83109de112c5e18caf0b763b3a082c127005e083c10983db1f6e16d402f86170cda04bc210870f0b4215b40b1871710d220c416380d5056a07140de84eb09d2138c0ed8ed1005610b454584411db216ec7c683ff0cfa308c0828c3d1086163c1678fcd150904166db8ee71aba041475042c78a2619b406982c70a12185c1a7888d09de112c3108caf04863364526434f89d6076a097c70f11321c14097405f824e00bc109890b0b6a105c1fe83db1f6e175402f834e87ff400c767434f8cda3fe438786170b4215b4307415d821e37fa017c15d0b6a185c01783ff0ade105438785d9025f16842b68f18805f05741ff85b5024e0f6c3878617005e1c8c3368673025e028427484e312160d3c20181270e1e1c5c434840f039e3e4c0908df3004e3da466b84810bb2168421586a7078510ae38785a10e2e21a424086170c2a1b9439683c2881f3fe4093870f03de321401380291ed217642d0842b0d4e0f0c20784c88857185c30a872f0dc90d3e05085d51215076e25d870f08aa02b2097c3db07fe1c3c0ea91631be6043c8ad8dff1fd617544858629015a169c85285d1025d00be09383db02ba10ac1a791a907fe0ff42da870f0e5200bc050890b03b6100e2ec815683b7049c0ae91a91f72130c1ed815907fe0ff42da842b069e1ca401780a11216142407f870f0e2e21a40ed867d066e0aee542858f1499076e2038c990a1e144c2d08c111db22f1c5eb8c1917f6307c03181db1fe100be1ed8407034a1c3c0ea9163021e456c6ff813f080600bc2d390a5171e2f1c15d8bd689870ffc26180a1056e242a261c3db0b7a07520aec5b5024e185c0ae44818f922a1c2c78a288837056439981f1062e137435b415d87b6109c2128407034a1c3c0ae8ef111920d4c1aa8343053e14ac052863d09d613a420d84bd0986168438284811271106e38780ad0b4e106a31ec72917b22f945c880350576017c89d8bc88a570f6c21381d522c6043c6ff81f10ade3fac28484cd09dd081e1ed8fb70426083c33d80a9068e334c4b582bd01aa133c06b909d0a561fa41038e98859739dc09f8017059518ee3398fb88c5b03543b68f0e84bf135433680a104be05da314c0a106a614dc08046018e1e453c8ba85919362164453f45bda2c6043c6ff8c271fd505761ed8407034a3ecc2138ef1084a0a7c5ec8be5180e2e440ee80350ed20aec0b98bc9176a05740868f928b6b049c2e385cb0b9a15bc4a1890b014211ea2d7c5eb18390e9e81c8fdb22490d3e84c83a7039d0b8611882e0861314247c642b78cda0b8c7ff4127803a049a150c14d015905260a6801e824f0a841a783090de6049c3898d0910d21f7415b85b50292449a15bc6f30e2621a43ee8d090b8e465c0a4919e85430c24093801f0b5e3aa41a7812722ea007c32883090b5e16d42ef912704171bcc38988670fa621a43ee8d0907ce444c7b082a10ed61d2415b816701ce1ec43ca820a8b6b049c0d645af8de61c4c43487dd0b8e465c1c091a0869f049c184801f069e1bcc38988690fba16bc2df8a6914ea0f9c4a2900a8b5f1bcc38988690fba171c2e08a6b070229da1a7c3090de6049c00f89ed13d61c4c43487dd0702) (ReplayFast.packedGroup 6 0x79422582b7141a07cc00d883b1066210c42a82c683cb17dc37a8c250aa220bc2a5854d0fda1ce42b18638835f0e7c0798ac10166099479a819b132603ac4b385f70dea46841af87251d52093c5068707035d066e0f28a02820703cc56080b304ca03ac4b3819b1326068408141af856e112c1d785510a8e0e120d0cea90dde31646e080db05ce28320cdc0b304ca46841af8ea91dc23cd404b80f31582354c457834b1d0a12242ce89c30dde3f7c7778dcf036a0682081cd531d0902ce1ba8097080e0b341f140059d5200147a980b186de283204bd1970776465c453867d07f61c1c8d083d904ca040c0798ac11d5216a404b8a0d09aa02cc36f909b239608dc1b540978e0e0d7c1c78651055e17f407f8ec50966195c6f181af020e211442481e103223f0c3de878d2022450c3f5876307ea02c4180809705b103ce1c7862f0e16066c8cb83d904ca46848b880ff07f62834157828b1c460eec74b80f31d8a45a470583070f4e078443c419b8e4e3aa4115826523a639f46a98e851d86259c62782430516468479a870b040a25f412e821f0336283212ed0e5217a432c2538cf8843f08ac1328d531d0a3cd410f81570e2d087e11582651d86259c2fc88af13261c9c754886910de20c4421874b0c32112c163916b0cfa0e2431642059cfa3a1462782490516101c317838f1d5216a44e1859d11723af410f827b1cc61e8c0da8819040a266a115c407059a059600e83e282070f5c1ed8e7c81d719e4374801d1d862254130870904ba1eb487b916d0db211847d38e2908aa03ac6a9840f026e02fc19e892a81d7310409e916d1e6a411c3d682cd0c2e168c4ff8f491d2a3604031816511de13240758c31210600fc3b28087045620fc12a8103086a0bd222ac26122da3b0c3848e291e6a411c87b86d91882225400e87ad04ba04f42c0859f1f8e36040758c31232a420c62c867f064a3d6c1cf91ed0abe1152175c08905d5133e39d80010e6513260759195186233bc84144778c3e42721f8c3f1024240e43e387c920aa1fc427e82ee87e302a41f08bb103a607e489543a783f20e9a1dcc6790dd23e9a1c6ccc300f6465211ec01d150905861c7814f091e08f41dc904709123804014816108ed08f66ed891322aa456472c8d7502e6325a061c6ef1e9a3952015ccb12236435400e811317720e341dd90d5003a044c5dc870d077a1ba40108017005608f406185710a51030e016877f209d00861fd83bb07e217241dd801d0226008c01080910186057c86b836a898719b490f44bb99d21d2225ac9a1041a3522259c2af1cde40e2161c2c30f59032e2c780ca8947172c2e6916b01a908ce12c88ac822f08cc08b41d185fe1d62087c1d503a2043c8ad4491989e230a245c02f003d0b7e28a84bc858708c416182df218a1a4c33486ba880708c400e826e81af135406b8402890319dc66842c78d620b1c32a426ba33a11641354449917a1212220c24d06be21da21bc0bf017a1012216c4ef04421dec0e780aa88573f4c7ce44298f06173417142f9857a0be220dcbeb0f05105618a8782881f1bec2e680ec8773122c24480c123790ebe00a83710d9d0d1e2cf8f8b0b4a10a2089c3bb022609c638383fb0751044e034811305263e6c138411380d20eec1388c9d1f020eec1de840f022509c61de83bb075d08d61a38ac480d30eec11a83bd07761c1c23488a707f60ee433e83a90af209c40ab85a100d235a4618919519861bbc7a68710804f009c00a826e8763359c6b084911ac50a6e14d899484d71ba4302826b0761081e1038e5e87db26fc22d8c2f1c560fb2207cd830a6626fc33b845b18c5100e33b8605237e13540ad43ff9146195a1cac26705160e543bf90e317a50f0e38389d50f4a110a153c6e90c0a0a9a1dcc3db08d10eb630291ca8747180c61790de871b0fbc0168bd308c246fa1b7c67d06c71814291434f9bde0cbc61e430984861ed2176c45908c21dfa170c44b184d04060518100859717044cd41f18cfe0d8a059c7e701e607c405983ac850726442ee424188ba0294613419d87de0f6c33684d5002e02941b58c2709e218ec3c5819c847b0dbc1418f9d047a0902163c519098a1dea160cfe901a90aee1268598856f309c7d880a31f0d093e127826880bf309c02f84b51f610a9e26a8820849f214400d423f998e202c63a423588d21c940a9c5c9114e0fec4c885cd131e054c1d180d48417150c33980a1206902d600980250169076e25189d503ee14ba07ec08f215d01ee09380fd027201ea07ec07b01fa14e4017801f05ba00740ed41ef8096118a0cec46323d63f7207ec02f003e01ec336893e80f7049c0ce82cd003a03f403d85df005e007c32881a50c2e07bc29980ad0d6a41e42c989b3041626da0f7c8b1003a397c84e84cf040e08440f7420781520f845d8815d03a1067600e807b0c2e184407ec19d024e03f400e802f0e1e0f246008f7a833b049c017801f00f603f44588207003a0672103c2110be2427426781ef8c9a24d415e896a833b02a41f08bb103a2043c6ff85eb1cbd03f6017870f00f603f400e83c91e3205fe2e485a282b309bc118877281fb00bc00f81e7005e1c3c00e83c91e3201ec2f680fd00f61654017801d003e22c4093870f0792177c33685cd02c6300c394817f05c601f40ac844b024e069438b88691062)))) (q (q (q (ReplayFast.packedGroup 6 0x28c400e8a2506be018451c85a914560f9c08d8a49033605f41248059014a131426a8a4d0bf20054046867d208a2cb4422884905623f0c3eb87f70fc63f3c206900b1d3607643c4901d20ba439c88983930df241f462f408d9c1a1e0c20d86490bae324425882a480b302cc0798a3900c228ac002801d144a28c41af83e70236066c0c183d10fbe3f0c7e78121017204fc02c808c827f0054059408d811a0014059819901e628e45188a2b07ce0074512818307a21f743f8840b064a01841af811b03361bf4443802d050a3d0415284b11c1902e60798a39000a02cc5188a2b07ce0074512818307a21f743f8840b064a0664046806106be046c0cd86fd0dce458405c8f6b104e00b205cc0f3147200140598a3114560f9c00e818307a21f743f8840b064a065c0cc86fd0dce005c53c845d06e60a247e384050782167a052c0b301e628e40308005003a2894518835f07ce046c0cd86fd0ba216ec371855b0aba02940f581e71c1a03fc2cf80cd20a63ad405c80a120ae00b2052c5bb0aba156c002801d144a28c41af83e7023602948758463027e43ac37e81cd011600b47e384a91e8102962dd855d0ab6001400e8a2514620d7c1f3811b03361bf40d087c71f9e04840e681cf011602940508221005a3f1c7c384ad1e8106862dd855d0dc60014518801d20aa3d841568eb51f261c9c27990e5014a22a20bec01d144a05f4518419b949200745128a31048605f672787cd0f8e209482a83811bba293208dc6fd0dce19dc6e288830162180c4d082430332157408887cb0b7607e461c4103833215743f340f3a2120012070c281026d03360f58222816700148848c3c814f253c908896a80c31b9c3d9800507c230f439385d51c1a0d142e8859f185614d41ab90cb0bae035200ace0d0ba2167a002c015000a02dc4b34005802a0014623801d1cfa0d740308993024e3a143738fb30e52283433d8265049a029c8cb891712062b044228b692341029e00e8e7d000a049c74286e7002a1ca433d8265049a311c0308993065e048c8d04015800a007473e801512ce049c74286fb1956465c2ed819b014e1e0c33e80f3019a465c73e83e301c202ca066c005188e46841f380cc81e700140938e850bf217dc5069187158102ce0028c470df23aa42a386c90a9615343f385bb141a131432a884510923f0c3eb87f70fc602ca070d1a1000a311c0c1900b0fbe1f5c90b82cb1391029e754801d1cfa00140938e850df632ac62385db0336175c706859f23b6465c09e806113260f943988e4704ca46847708beb080a0c6c0708a0d0bf203340798fa31906029c25485b7044103ce0cd80611326075c0f98f4b0aca37a2053c0c51c1a1aa47d18c8304c612a405391c6819b001462386f9222e478c3e387ef0faa3f3c2069217036a266a059c005188e0d7475485a907b2465c8d083e71c9e402c7e78bbd0ef2103412882491e4e3a6a00ac0611b8a3aa4058855d1d520014623801d1cfa0d7422a82650e4e3adc0308dc5016200542e8819b185e264c3f385bb0166283426280f3048603343e6883913062b0438186031b060a2476b40f39f36220c1cf8ac100360f144c14015802a01846e2872513263aa40c1811b2342091c079822f0f5903ce5608a0d03e631e2059cea90baa01843938c2f0e4a007473e8993000a17443f385bb141a13140598243019a1f3441c898315821c0c3018d831dae18941cf844905220a4c26c88f70b3a06a2066c0051c9e311a059c19b185e264c7cd8883073e122456081f30d56483a058cc2f17a61d92030cea90ce62304030896711960d142ea80978bae22441644061812e00140938e85144601841328f35115e0332030c005188e0d7475481b31f562832002c061000a288c74280b104ca232c4b39175012d02c605889671d5201840028a231d0a230433992370d3639f41a58c4f048615ec2eb88588163018446580059aa63a140818ac10dde1c4c437874b10d202cc4c98061003a39f405882650b1e259c6e2800508d2465a058cd53003a39f4742810315821bbc389886f13260184754867b0162259c0d08c4f01b605f419282430896283475182fb01fa15ec26a82bd057e0adc0538ee10c5a150401640b19aa63a140818ac10dde264c75486e908a6465c0798c590162339a081c0b31aa63a14030801d1cfa040c4b39175189e0994121867b04e60c4c0598ea90ba20d1a081c6771b8a360c4418395074502ce1dd91971aa63a144c98ea90166259c37486771b8a1c1c07981030c4e32cc23082ed0465040e3028603141a316456040f39b8a354c742899300c23aa4192832f04ca09ac76182611d4628342288ac08167354c742801d1cfa45d4132867b00c23aa42e885a102ae3074394406180c2025e00e8e7c80c302cc13280f3158201840758d5312ce036c742406181660994030845512cd018604b80f3158202cc1328f3503361bd48d0835f071e17dc457839f08da113c2268d531d0a1c4c74481bb1a2221a4124830d00c209dc3ee885f0f462ef48a9409781e62b0405982651e6a066c37a91a106be03ac4b385f71c3609441248097091e354c742871301b621a43ee885f177a152c2a687fb00c2018c6884097816609940818097132603ac4b391a106be03cc5608e1b049209442fb832b1e6a066c1c78ea9073e11b40d7895712a6) (ReplayFast.packedGroup 6 0x20e45ab82af1de6245c5aa4061800a0f6c030854f001e2b7c057890f16c902be0028059001e0b34030837509aa02bc0ac800507b6003c1268be50e5102be120819c814b084c12f409d85ae22943dc4061801e0934380866d15be286c5b24059801e0b3400e8f0900b219b433986771d9e120c2868e9f049a0184753891703e2146a030d175001d016600e8f09001e01640308ea7013a146c8d791751d3d027600e8f0900c23a9c002800f1d16312c74f4061800a0f6c2a74059800a0f6c02c854f1d4d0166121801d1e1201646278e9e80b3312c002400f803a01640308ea7001e001404e82351d3e02a433d8f0906fa313a030c0a5013a003c00280af003a229c03080a7015219ec1ed834d067e10842378e77032e11dc2668d64815f001400780b90139029604e8005001e02bc05280b98cf604bc2298d790426083c36982e30a4502be0078005013a08d402c8ea7005e3a7a052c09d0cf6003c00284531af21b442ea85d7107a041204ec059001e0014528809d005e312c524409d801e0eec007800500c30f6c00e8fb708d10166380800e80a7074c1568dfc801f01640078005013a2c0c0298ab1003a2a240308ade80a7016404e800f003a25d45818ea7000a02a4029409d813a016400780b9000a02a400e80a5019a15cc62780af1e0d03360028573189e1642052c0b9000a02a407980a50486313c2c880af8e2e3dbc07040a5817203cc002894f064a0294580830b0e2e1e4c43485191062397c84e844b09aa32bc57f40a5800a253c19280af014a2a1c5ea8005019a2b72079c0051bde3c242868c4f12b602ca04ec05916a62be402c800f017202740794109803a299a079c91d04a6001405483e10272007456e8a6b189e090c4a7832501e624d40cb85d308de074c5d781f9024220b2079c253000a173c2668baf1bae427204ec059001e02e400280a907c200740798f09189e090c04e40f380b2003c00e8005017203cc85e85d70baa046c08482431d122a4c0c58591092104262ea85d7217a042208dcc4f0486042649a894e81e7016400780050aaa29fc0ab80cc81c318841708490819b0d7c38b88b911c635fa05cc00518822d6c57d80b9019a1c5c43987f7119a2b5c09088b9003a2a02066cb8516b502e60028c4116b6090c00e8a81170a31046bf835f15ad02ce05280af8bca178405740a58f26178c42d405387c22a2456f8053013b05c404e82ad024223340e98e050fe1014e1af80a907c2090c83a87c70bae175482a893512d60ab41ea818303a6014c090870707e20f941f0846f0ba207e443d8c05064a25ac11888a90d7e16ec268877e813b40e43e3905506be0f840b8894f055a0c941ea8c05030607e42374097803a2a22030c3e707e1003e02c8a39001e292433b8a51003a2894518806108b6268452586ef0e2621a43e4923120e9018602c8a51147230f451887510e2e21a43ee806100b230f40028a511472003c524801d144a28c41af87511afe090c8d78a4b0e2e21bc41a886910861f7443388b9007e19dc37485a9034a1c1c02f8a4f1b8a025c315846105da22b4113860904aa0ab43cc83cf07aa43c41f48996812f1bbc61e8a310b5217d4302881b149a042467789830cfe236415982eb0c69017e46585d50d36201c36f90bd012d003e528801d144a001461e8a3106be185c03d8707014a293c02f8a4b0316293404e8717117221a4437887110621f243ee88430e9620a46578bbd001e1c9c52380b3015a1484358867d0e660f941d38568816723645238c3d14620d7c052805f1496062c526807b189e09241288707091e26940928c510ff60f9421881de813b174467d400f94a2007451280b3098a30f4518835f014a017c525818b149a17e403d828b189e0924128838f001e02748a7871710d2210c42f90450de219f48eb8a42813b00745128a5100f60e3c6278251049230f4518835f014a017c525828b031629342fc80b3001e1d4438b886910be1bc42e88a42801f112c61e84d1099a13140028a3106be29442d481a50d8a10cc3898fdf148e236c46c88690212210c00787350e721fec32d85530eba1e8c247858d04fe158404e859d090a0fdc0228ce0816730f40028a3106be029402f8a4b031629342fc8c4f049209442e88cfb0e2e22e4434886710621f746578bbd089613cc27688d914860284378881b021210cc2ea87fb091e151202fca4f189e09241288005187a28c41af8e550dde17dc06d886f10ce3f7c40d844b08661d2c0848a4711b623643fd8269091e017c52640a580f6185c0028c3d0ce60b742ea869b149a0234525807701b6151c22590bd0bae14bc160408d8ce631dc34a8e5d016901865158381003d016605980f3147201645258d531456018437b801d144a28c41f3835f07021f7c3ee8fc30fae1fc47e78397081a059c4d2406181e600745128061016601646a98a2b1496293c0028a4d011a29246e280b1033215742dd84c51306211400a8fc3025502360798a4d016628c402c8a4b0bfa28e40308d5314560f9c00e8a2506be293c33f8b2d05660ac40438e1b04a2090c37d85d10bae03b405f80e1027e3f1c89d80cd011a0a9425b84b1097202e41918f4b1bd23cfc7328ef7014a3d6205cc8031e423c747748f291ab2029627d842f01ce17940a389a8811b0d6409d40599aa618bc07980050166)) (q (ReplayFast.packedGroup 6 0x1fc420583e50f06026633e8f52812700241ae800f006e01ac56d8fab15ad01ae004838f00b200dc00f800f06ca01ac04c805f16060abc05283cf07ca1e0c33e809315f60a3c728409380b200241c78037003e0264581800f00be01ac37d8def0cee3f1c38e8015096a3e6c049824316d2333c72740a5801e00dc04c805f055e0164004806b0fbe1f847e188391ca241d47798afb048646bc049409980d6003c166803700120e3c02c801f065e0f9c0918df71c8e090c157848316ae3e6c00a8b6480d701ac04bc01d014901ae0048037001e0cbc6fb82af047900de00782cd0cda001401b84d500d618140ad80d708b6026c1b1888b08ad01ae01b818b0cda002402c800f000a01ac04c8365012e024c57d91f71b7a029204cc0370316003c166800505ba19b4004838f15b22b5c03d8adf013236f4533406b801e0b34002803705ba19b4004805915ba2c045ac83810fbe3f0c7288dbd150d00de336800900b2003c0028def04a60f9c01b8e9f1b7a3c241268e4702461434192806a806f002402c8def04a60f9c00782cd015e110c286834f08161fc400e87c91e1200dc83a40af84a601646f78009001e0b341568df7065e0b0c2864097865e0f9c3ed8380801300240578009019a3abc02c8005012e2ac400f807b02062aa46e280b0812f003c05c8009019a2abc1978eaf152e1744070809703163834556859f1b062aa4126809c81c300240028eaf0ba2003c54b835f01720334557832f23ee2aa46e28e0d0162167c0818f9b06122ab2066c009000a003c1668eaf152e016433982dd128e007c5568a630ba22ac437d85d50e3a38342cf8c2b1cba14d485d871b053e1a5416f8aa90896110205cc00900b22a6a04bc0091555024e02c8afc80bf016457f40098012025c6a980930dd2017c5b08d830c0603841d18dc5214202c202fcea715be003c02c8b03012602e4121805f16ce1eb446b8b6481732b7c02c8b03001e41d43e687c90e961fc405c8b67065e3d4c451840a81731f1c82a87cd10723a9c56f800f059a0b745b285fd055e03ca049c00f0126025c6a98b5b15be093408c8b8c81330164007824d171a20dc3e89075158e460c56e40938126025e6a980968127003c0028099049a02e428d8b610dce2b641af907511561f34225878701263eac5ae40939f66309c04981c306fe2e1a05cc0b91aa62b7a05cc00f06be3eac6a98ea703162d9204ccd5316b5002604c81050172002434a85d11cba0c42004c00f020a00248ba8b5500be090c2e880cd0e2e21a43e4907515b102e604c800f059a041416e800922ea007402c86ef0e2621a43e487dd02362bec56b90750172228c25d411b8dde1c4c43987f710de20d443488430f92026400782cd020a0b742d486730012016402f824320ea0de45638adb0d96046c33e86570c6e195411f86348237063c74086ba820b19cc007800922ea0b3474f8eb704a60f0c767848301c2146c37785fd0e2621a43ee884301e70ffc17740e18d2a3b7204cc00f001245d438780990e261c5c37780cd0ba23a7c28d8d831f1d033638781568133003c004917500b221a443787c90fba1d2c04c80cd0b5204140708ac7055e03ca082c5a9000a003c16686510e1e069456e8b5906be41d481c82af231a0f3c12181e1020e0f947cd85d50ba206441b6859d0f124174293818f1eea482c74e40e1801e1c1c08540cd80b2003c1668def1d3e14341a78c591ea6487428d4099801e1c1c02c80991bde042c286409990d21f74007800922ea1c1c16680050b520334079810b15ba2d645b180e105de19dc08185d1054e1dc41f280990bae057a079c86f0e9621a43ee87c900b200140d28ac7160240e424682ef03c2041c0c8878d0fd60fd418783010d65033600782cd10de1d2c43488430f9245d402c82ad01c203345638afb20ea19dc12182cf11061acc33e836304d903865ac83ad16c50336085800e80130074383800f059a3c240528009150a0b740664009803a003c78480a50e0e0024066ca870216033438b4009803a0384434887310860022070c01d0b221c5a004c7e30fee00140078f0914ce0abc2d480a5034a03841f2840b081a0f3c1e9832703b21b2c1b386570cb61404196800881c3003c53382af0fb2063c24b8a82819b17440b540a580b229c2030cc550bcd0166066800500b2003c16680611896007405282b50baa0384464802f15ae2aa45ab86f306ca0abc44985d5056a1f741ea85d703060c7a070c3db0bae0fec4538fb701aa084c7df80a11cb606642db817710ea37fc27740cd800a016400782cd00c20f6c62580a5019a1b5436d86e30aaa15743d980e1005e0fec4539181064224e2070c00f15ae2d5c5ac82af19de2d52066c06100b2003c85e80cd005e2b5c5548ac316ae0d9438982af10d21f7442183d5030616ec262865b0bfa2d52066c9050009029662583ef0cda13540528fb91ef2197c3329097000102e600786ef0e2621a44218d0f001e2d5c7458a84815f0074531406180c2025c1e383bd015e2324002823b079a018400e8a85150e298c1b280b9015e003c15783cf0fc220e40308ef3122e2a0a05cc00507b60f9421284230df61062057c10900c300146258375000a0f6c0308b5b1f6e0f1c002800f15ae0f345ab82af07b61bec057843d113102be002800f15ae08ec5ac83cd0fc2) (ReplayFast.packedGroup 6 0xb4c16a8bf082d72f741688bde82bb1c942138e14811b3e4c09e4029895a15dc04680291ff60652070c7e507060ae2046c4ad0aee3b52044cb41005e1c045a440879c1a051a042c5430cea028c0e740818e4e13ac8b7815d03a900b60f8808d10d2020438986ef12c645fc016408183e2020447d808d10d2372a040c08d10d207c46e5802d03e20214043801d11ce3494121807b0f5a2422016c02d12d211c4422886b01c100b6016896301c221a442187dd003a0224043818f0bfa196a016c0e110d21f7400e820503e200b4203801f0112021c0408c5d1dba46bc1338259223a3b6c2dc8e1281030c640f8802d080e007c1b880810112021c0b5839d235e2f4c404843f1db505ae0438eca81c300140f8871700cf17240d9402d83e200b438981f10dde258c016892d00ce1c5c04191710365020e2e4800480cf07c43798900805b24b443487dd005a019c041801d0fba08140f8802f0fba210c2388b6d031d023600e87dd122a2ef4476408392462ef4046406780ce007443487dd177a04945434067824a248a016c8690fba24b40f8802d005e019c1dc820e80cf07c401788690fba021407080671212237c638891e80cf210c0438ef312c619dc6c180671c9a1f243db808302d6234a041c083010e0b6a070c86901c200743ee818e82d7393c46840e181c2007447640e183e200bc43487dd177a03840d3891a81c316fc336895d0dd23ddc45f402d83e221a4421892d02d611c4016800522ea0074070402d90d224b40b587dd043a21a401687dd177a2452016c86902d620c401688ec831f2a145de8920805b0204042808901061bac40e83b506d245048e4825b04862e3430d89630bea1c2c372802d1c2e33d40df818e805b1c2c3758111088a00b210ec617010a020c04388d5177a234440e83b5228247242018ce51c16349c0df885682d70074434821d043e05ac434821d10d21f745de802b1241087e42181f1010e33bc1a8921d12c508763ee820f803a08165e088f483e73bfc00241f192e600140f8801d11da2044496889d129624545de87df0fae485c6a9890083e300144b981f303e2442446d41f1800a25cc536859b00ce23b40f8889c83e729b42cd806711da22740f981f1917e04a40f8891483e729b42cd806711da0f6c2a7866d016e25a44ae8083010e13da0f8c7bf1779079600e8a7083c32ecc5d586af176d077e1fc821c83b719cc83b41d9926a04020ebc3fb0776469202fc1eb00bd074e34588a0836700142e381b3000a15fc387898d179e27fa0d9d067003a074c0eb858b0de21c4c4348831036641a20ebca7b22ea290a0e9c0050b9a00740e98f7b03ae112c67f86f114f601d466541d78152397c2f78d1483a7069c07b81a70b161d9a0e8c37b1509073e6b884f083871a6406a8733062a1af20dac317082901961f080648367377400e824d136106be363871283531bcc4358712834f171c00241a1934a1b9c7bd85c70ecd067e07580ac833b053c690417d8d1a05f206fc0df1975066e21d8462833319bc17c41979b060e8a0c8c69f2389063e36a819e8317123c25f41518df2054204ac035012a07420c1c9d51d02076a0bec6fd0d2219a4725417785c644e205dcf5d01763d4a0b5c02b1509059e49e894d2199058e5f58b2082bf2e446098495181d051e00e83c8827f24f45be413b8bce26c209cce0d0b360012097c811000904ae2cd8a6c824b0104002411b80420012084d0c90c4d010629c85c70b9a22dc0848671008104660f5821a821314e4338893e820b14e400241038b9a15ba079c045021d014e15a805281c3008454240d78a763fa2029c6030cd60edc685862680470f84054805302e1004e011808f00260244137866f0cc903360718c53006a39d205cd2171baa1d12057c1a7026102962d081571839025e81d80d8812714cc002406b8cee02b202fc51701a9016691684ee806f00740898162802b2f545b3400f821a00748ad4009976a1ca2002c01500b20234004806b0126003c01b8059055e37dc02f8677064a0d9400286bb0cfa147c2fe8dbd0d2a2a0a049c059012d017e02c801500be023600e8a8680bf0074339806b0012003c01b82af1bee0c943a287e1107201645408ebf1f9900de02c8015006e00145b1894715090166035801500120e3c02c8037003e003c049805f011a3b3c5b18b6516ae09342e88e0d0b3e048c1928c2a811b017c049806b002a003c01b8009071e016400f87450fbe3f0c7288b5916b6023451180a516a9017e049800900d600541c78059006e007c0078b0100be2c0c57d82af1446093472887cd0f0e20e416b8b3f1f99024e035801500120e3c02c8037003e003c049850d16022d9c5b18e0d0e8a17443ef8fc320ea48c42cf409380120e3c02c8037003e02bc6f78093160502be465867700d6003c01b8009071e02bc05c80931d9e029428d40b980d600241c78059006e007c0078b65014a2d82057c7d9235231da052c365055e17f46fb8b3f0a3d01ae00a803700120e3c02c801f04a62b7456f806b15ae024e2e88e0d0baa1c6c2cf406b801200140078037002a2b74339838f00b2007c56f854f07be299c1ae8fab15b50056035810900b200dc0358009071e007c56f825306ba024c052837904863e6c00a40a58012003c02c803700d62b1c197838f003e2b7c3e687c90e96))) (q (q (ReplayFast.packedGroup 6 0x3ea40eb40e5834e02a601782008137007424984d6810f0f6c73c8425000e213a038d0951aa9018600e809b025e29c40028071158e01840be8b0302a221a43e480f1207101c60a68b0100c205f4581815110de1d2c43487c90136021c22580710486058a043c09b01520f84030817d1606054443487dd1062021c57e892f0c4232bc1218aff02e206640c882ad0c9a2b1c4a4848c813701846a9809b15f628e4581917503c9026e030817d1606054443487c9010e2bf4563801d01ca46ba043c061030605345808139147205e400e8a710cfa021c57d867f15fe44e430280610e0e1ba4497809b237e0d8c17686e5000a17247e9804c8307354c581417982fa2c0c377814d160201840be8b03003a29c4383808715f61ba449781790bea1b2c2fe8aff0cd603ac51c809b1fbe18ac002812105da171c2e286e5035a0854050800b039905f66a9806082f3021c57d817904863e6c57981bb01062bd20bcc06102a221a43e4801d14e2058e83a8ac68273021c097c0eb15f5021e00e8a7100c2021c581815110ce1bbc2fb8ac7222e00142e385c91971021e00e8a71158e0d7c8fb8a39000a171c88481ac80c301844fd80b3160600140438ac7003a171c8968a7115ee061c0c1813d01e234aa030ca9b010e2bec0598b03158e0d940308afd003a442453891f71471021e0598b0301d6021a072d17b14e102ce03d8afb01d6079400f870f00f62bec0a68a9b01662bcc580806115fa1bdc30280e519ce19f400285230b922bd429e8cb908da159a072c01f00f62bec0a68a9b01662bcc580806115fa179c12191bf1472091437b871310d21f247e7803f06ba21bc3a587dd10ce24a4194833105aa0b3c097851d000a171c57b8ac707aa16b407285ff222d04be302866d09821ac433e879f2272138426c873719be18cc6804061825e2c0c0b181e5025e2c0c0308a9a825f001409786fd03061c72097cec3010f383409780b31536021c2cf40b381662c0c09c8005205a1b6491940b3816604e609c8b0302c701ec57d414d800a3bfc0208afb1472007453881631606053457e85f71aa62a6c4088e5115ea1f1c74385c715ed058e00e858315f5053600e8179160600140208afb14e2058c1c3801f029a21a42c7899d1471058e0bc8b03000a010457d8a7103e628e42c788690fb21a5438185c902a2058a0bcc00502fa007457f8a711aa62a6c1ae804115f63eac77f8a38810f0e3c0bc87210b36021a0bcc38f227626ec57a814f003a29c451c85c71972423409987c71ca2393c57d82430f5a1bec0bc80ff1b6104ce37c814f0265060e0c189bb0b8e172457a8cb9077e2a6c89d814f0df2007453883bf15360d7457d81a3049a442451c41a3952a367c57e84cb0b0a2bfa0c1c01d14e204f4078800510220efc57a89bb153644ec0a78d2282f3080c57f41518e2e020c0d9917f0e261c5c04186ef1745053600287170b9206cc347866911d2095c2e2411d9c9e2a5a04dc2cd013608c4383804c8137090c0a68855227219f47a9809b0d4a1c1c28886050cd64354374825904ce00ac312887f06e2044437288ad023a138400281ad0c9a07320a6cfc310d606bc1bc41418dd20502016c02d216905260168c86828700b47fa41358b96133a02dc05b013b027400240cb8bd6001204ec5cb116e25542e68890811307f4509405b968e007453e8089080e016c01180050b922cc44e38589019602742259109140a04f4569850503fa187481c83e70f9e2a943a683bf0e3e17ac8fa40cb805a007453e8005138e1724598805b004620bc41b88311fee1f4c3f687d110a60ccc19580cb168a1a0400d8d53154a0d7472786f9029e054412485fa819729f48ae8a0515a6141481c409d984a32bc5a18b4522fe04d202dc01d14fa016c522408995ee185c1de808880b70cbc2c780cb0fe23df2011c023168e016c09282a080b719cc011805b024a02b409c8987000a14fc1cc820b0b9a11ca02dcb1f168e016c22f90c7168e016c639845e80b7007404e80ad168e19cc29a814311e629d45468c7702922a3c383869b1caa21a443987f703062a1402d833682872d048ba88af1489027600e809d15222b9c5948d8316f21bbc38988690f9241d4121813f0009027633b809d028614d40bc8531029a111a04ec041165d008e04e80eb004504fe3d684810c0e3e644df4023813a04fc0ca8005003a068c5a0871310d21f743e48c4f04862b4c81c8121004633ca0c7c0bf01821df209fc18f1691027609f809c8167446c00f409d831e065458f81bf0166296c5bb8ae9162209341af832f0246027470d8abd16fa45fc5b041bf831e065458f80b3148a45d45a040b39f36090c0598a5b15d22c44197809d22362df2059c243016606fc51940b3839e446c565832f003e1c1c059897922f1073e12181bfa0ea1f4443987130346001209fc195031e2c7c09f8c4b169204fc7cd82430d5a179c0df870713220fec45383bb005644b407f8efb1d96482c70c88611d4906fe0df87d110e60b940d18712837f41d42f38a98827f2d0409f802f157a0d7452d824d1ca2386c3e687c716c220e482a870303ce2df40b38ae8827f229c33e81bf14b62ba4126835f20ea386c3e68b61107245c409f41bfa2ea29120cac01d14f9063e09c8b1e81d300b41978eed1ec63034342833b01d21474151416b82d6) (ReplayFast.packedGroup 6 0x1fcc6788052807f010c0208617005e001c059801d003e19440088003034a171c2ef801b0e26014c43488670216013412187dd0fa628ac09f803f23fd010e01786f10de62a8a020c02f0022001c00d801d016601043788043149245e45ac4043805e01ea020ca4314f645d459a402f8022171c0178041008619dc0338a4f168e054443487dd0f922b745b1835f20ea463412185ad110601dc5af406782a2171c0038067148a001c0a8802f0082010c026806706be29340428a4b0b92065a042c15110d2210c03b85ab1305019e00d810b00c1013600d8a3102162b1a021c02f00061c3c86a85c5017e14ec05085c9068219642d1402f82a20044003801b008200bc0308b5902162922020c1510022001c00e8a87003600740fd8060805f054443488670b8e163c5188a45005e29342fc85c914863ab43789116805f237400185c50cda035c225917f01b6292a008c01b0022172c00f88e9005d004645b869b0b9a172c00180d50d3617342e3812d0415000e0038003003a00441f180b68023171c5c1800300220544434801d0b8e0d842c781aa8023049c2e38011170500be336868f0a72076c2e683570385004605b800702ca000e0758011116219bc01785cd0b8a028c29d84f50b921c3c001853b0be603042d184b703b1000e00e85c7005e001c00885c91162171429d80a30036054443987f70cde13d42e680bf008e10e402083e50e66010c32e80c1225a1d842f6813d0005010e06080bf0afe17cc3b08d85146e09d44c640418e1e01040fc81c7081a4212020c53b0be606b42058325020212dc0f7401180ce17240758085010e006c003802f0b9a010433d8069009a02a48fe832101a60e4433e85c7206a02fc2678401091e008c00e912d02a221a4421881f071e0b342ef870f027a126410d83a9015612dc14e877b1d46131422385b30e4a449c372801100c20d6c40180b1016a39fc7248d6f1dd2387478e804301ce02ba05ac0b50796380c2048dec816b21841c585b1208a2cd2058c8430f92044c264833703a102ae152908b17ea2f44603886117d902a62e580aa810f021433d80690b9a001c38780a90156030404340ab8cf6171c7a280d481531c3c0428007017e021e2d18498810b00bc33d80690b8e006c89685cd0bd614b429d87850802133c851912680d3421c05a404d8b9645ac33d85cd0b8e128c3c280a30412011a020c8b7005e1a6c2e5814b0b9a171c04280d4805f049c2e380eb1705007e003801e803700142e3801d0df61c1c38187050dda00bc020806916c242e45448b3d15622d9c1ae804d16ca17f442f883b00360fb4595404d800a00bc02086fb00d22d9c0268a51003a2a243838ab10db21b4433580871eee01841978adf1d22048a043c6fb00d2064a029c71310d221bc3db87c90e96014a034c01d009a001c002802f00821c1c059801f0b8e177c38187050dda1c4c434886f0f6e1f243a58069034a014c121813f010d014e02990750239021e38988730fee21a43ee86510c2e090c8df844b010e02a45578a4f19e22b72054c71310e61fdc4338fc510de1d2c43487c9007e23f454b8aa314c62a945158aa12072161c236854901d212940b4856a807f1c4c43387d310d21f240548a2520c228c47e78959222600fc18240a98e2621cc3fb88671f8a21bc3a588690fba33c46068f6303fe299c5698ad1159e1494499824b0a9211b4098856a810f2aac56c8cf1149501a60178007016e007402683e280a7289405d8a86809b03ac017c0050b8e1bec368802f009a3dec1cc404d8df61c0c0178b61000a171c5a4870715621c1459e801d15122d6c2fb8e870f8e395a017c7070e0a01ec4c68707000e01ec00e8a81155202cc37687151c6a24cc43488730fba1fdc56b8c4907ce33c450483f1149100ae11c8136802315d40084007800e03ac04180070056014c37086df1192069c625801d225a44ec09e811f016100ae015802f000e1ba41fd8125032e0134034893880a7001c8d98007189619dc0158f1b005e001400e8141119206cc07f81a7225a1ba438782670b46172c2e6809b04f2213c05f83fd0156000a026c02b000e069c09280cf050500ae003802b000e1eb40038259009a001c02983ef21aa15645e9405387de001c02986050cee00bc374870f003a1b941b981171e36127402685c90b4e4512026c0070c0a19dc0ad8cb3000e00bc02691390c0a19dc78d870f09b200142e683ab04321832034c0c502a500be00386770db218940038707119211640178c4b0e0a069c00e8bd3027a44ec89690e0805f001c36c91b2804b145c3994007800a17340038217034e00942e58086804b10741fe847b014230ca003c1390236069c01780a9000e00944c888a707221c1c1fd8939005e0eec0ef4025918e0092017c025118e001c00e81390e0e0fec2e48939018a01a2003c1a7000e0fec0174007800e07d42e6920901c9001e3818733034e00940038981005e263c07840078e061ccc35387d91192001c905907f1e6609c2089cb5916aa3bcc5ab4025834e05340d3802f000a0fec3838025022602440628b25004224e2089c5c9003a044a012c12f0272058c3928153027204bc2e485cb0049058e09c812f0b92172c0b18025804a12140eb4163836e04e20a6c623005d04e60d3802f805e2e0a097c1a70152069c078c3fb2412)) (q (ReplayFast.packedGroup 6 0xfc7f3400d9722003400886e717b205cc0124011801a019c03b8013172201ac01686e90dd600a40088bb3027a081c07040118dd21c9439186eb0d5e2f640048bed184204f43d080e11f6e39dc086809f179231943188c06801b004c60d80671722013c00f806b005a00fc36986d10e4a1c8c375800d0c5e3ccc323864b08fe01041528bed0022002409e8fb704220854431807a80231ba437386eb006601341c78147042e0e32006c06b00ee1abc033803f00262e445fc804f005a1b9c006803100e61d4c3ad900d0f8a009c5f78be705fe08a404a838f028e232420384170022302403890cf03c22f2c0f5803723b6158403a8c1e804f00fc5fc80730eaa1d7c375802717b6015401a8ba721de069409e405597b600fc39286e70e46222402a81a521de2e5c077805f17d20bcc16780858006294202ac6e90dce1bac6619195018630c2013c03f17f201cc3ad87c50ea61ba437386eb004e01540428b95174a021c66191951d1230c2043c0ef0116403487881a5037a2f34083808717ba017e18e805e810f1b9c63a8847071e2f8420b8146810b0bfc01f8bf90dce02541c78147080e0cd416682cf010a085c00240858dd21b9c39186eb071a32d45d480ef0f1e473a02ac2ff00e61d6c3e287550ebe1b9c042809500220e3c02a4085974a06e406f402780e61d543af8753201a1bac09e81a501be1bac09e81c50dce2e541148095071e051c20b8070801b1c9439186eb17da3084006875301b201cc5d08033007a0022006c7f9201a0bfc36887250e4607ac3988517180e01ec004803300e61d6c3e28027071e31d413b8bf5001a0c743c78939182e194423a402783d60bfc37486e70dd6051c1c6840704260cd400082cd17ea009c1168f970e562f2203dc03f0dd21b4436b87250dce1c8c375813d0f4203840e28fb7021a0bdc35f831d03da051a03bc003202901c6375813d17e607145c9872b173900d63758b97007a2e9a018c6eb006600c401a8ba5007a2e52033c03f005a0aa202ec00105e5013e5c880131836233c014c02d005100ee375813c805b004c60d8085005a0b343b8802f807e2ff45f282cf17e900b60338085007e004c5c88bf9007600b420383bb0e6e2ff45f28bf5006a0bf40aa87c320b201cc802848f1ae62434607402d80ce021401f8b910076013c39b83a1074a00fc0098bf900ba2ff45f28c07179200d418081e3029230843c7802f182e123c27c802c809f021401f801317222fe401d8bfd17ca2fd4038848f1ae600bc4ef8c21009e305a038c03f007602145fe8bf505fa2e445f2803500262fe41f980cd0ea6194419c90650d5e01c4610828722c901c601f86d117fa2f945fa8c5300f619446108321116a03b2033c085007e0aaa01dcb91007e004c033806b0c5e1c943918c1b007630843208c131ae601dc601829100e100ee36986d10cfa00ec322406780d6004c5c880670c82306c610803b80762f94042c291180500ee357830300f6123c24f8c0f157e00ec5d0407b806a1bac3578a8706061ba419c824d16b1019e01f801317222fe4142806b0c5e1ba43758c1b18263a4c6b9807709f619f4225915103122f9401a91350ea61d543a0879b08f2305c270806717ea336c066898b04a901de6b984bd003d01c617d8be509c200d489a8c1721a642da035c03f17f9019e32e841080ab101c0a34053807e05ac5cd8b95059e2e62009c0050a66004c0658b9117ca3074029801f007e1c9437387230942126c6058bf709ce0bec5cf82d50315014e28387250e46007c8cd91c100a6158402a806380ea0022014c03f0549004e01f86e90da61c8c3758c030052015c02984d90522019c00981590cca0b3415e8c13182e2e445fe8bed00c613fc07182ff00d6301c0c28bd903ba10240a1406b980600a414886d10da6015c029864b00061b9c5b087312331019e601802905221b44369805700a6192c373800316c2466428586ab017e304c5c88093003e151424d85ae8053024c00f815f1806007c5c8919b183a090c36986d1052200a43238c3a80532fb401f8bfd0dce1bac0148bc90b4e17c45ec816d109a04ec4e940538dd2129c874404d85fe09f489a403f807e010e04186e713fe168c60e403f980600fc04787230da6024433287250116123c37486e7052a0a7c14c8bed17222fd45d08be504e60a6c169809711c20e3c245403f8086300c14f805301061c9439186eb17b22e4401f81731792002408a804c80a71b9c012404d821a0232021cc030dce0a542108147008603ec36886d723d2356c03881e90765010e36885cb03a5010637380a4807f05b414f8b90805f306c5c8801f1ae63b9424f8c0e804b000c4e9401f803e1c040cf801f1aa6290400e8aa1003e02b47068acf23b60494594802514de0cbc1f38df7236a102c1568a850fea44e43a58098804b007c567817d003e02b40928b29065e1b9c03588f713821bec8da8b27065e3adc30287ad1c5621948d6815b048621fc83a81110f92436c7eb401f80062caa008c0dd05aa0cd2001c005003a171c0018011005e0f847db801f0b9a01040c785c3003a0f847db803f00361ccc0128391014d01062e685c722d6172c3be403f8b9a171c0c785c4803f001c001802f0e1e007c0328147180500be2e4803f0022001c00e8ce3005e007c0598add00822abc52781a90fbe) (q (ReplayFast.packedGroup 6 0x1bec00e84010e6200bc231801706e600e47d1800c802b003c0058001017e383401e859b0362004c2e3801d1b6a005421483fd07c5003e00580011c1a00f42cd85ed0b96007c2cb80130b8e003c27a84ed20da119a007c0bf003e19b4896800f0eae135c00c807f05d1003e00e813d003e01642168019090a0ba2005ce0d007a166c2f685cb003e165c00e800b001e1c9c079804305d1003e0058e0d007a166c00f859709da13d43ab804505d1002e37d8e0d0b2e000405f8049007a166c0d885ed0b96173400e80810046002c02881cb09c20ddc0078463005e0e6c8fe8321077e0ea2007c001017e383401e859b0362172c37d85cd0386004c2f68f7f041a165c0da85c71aa61bec00e91db236200ac0c682a5136226dc12190750f9a20e44e889cd134a2da44e7400b9c1a17b400e80810012000405f803d0b3606c42e386fb09e240d421c86a50b8a009c01f80408003383401e859b036217b42e585cd0b8e1bec00e80d500020284019808109e240d421c8027039a0104642800b0c0a003a013d1eb1bfe18140134033814213bc91780d71be619b47cc400191ee383400e804b007a166c0d885cd0b9603542f680130b8e354c8ed804d0cda011c022829f053a000444582c50065000600e86fb0b8e38342cd803d0b9617b40258d5323b606c42e680d5009a19b4023800100b101362f68047008a01e423284f4809738342f6803d0b36171c33b88f71aa6476c0258045053a1eb481a404b803a011e09e818d0ecd00d653c82a5033600d201ec5eb1c1900ce66d81aa802738340198013053a23da009c5eb0b36165c00985cb0085004e01980130066171c2cb86fb007a166c00f804705d2015c43e867b08f9011e130803380660d2401985cb008e19ec0758068808f06d42e680d480671bec01982f1008e01262e68134808f00cc07e85c72052012407c91c701f201e405e80bf0cf603ac023903509a6118a024ce0d0a7617b408040438df6007401dcd53007500ce70682cd129e028c01981190b3601142e48d532276007409e818d034101060e6887d192900fe2e5878303ee44e421b873a800f171c00340018002026a015c001005500f6000842a8077000422440398002012201bc0011eed00d600085568067000422940318002104a017c00122c100b60008f7a805300040e4402780020442011c0010e51005600084de80270004845400f80021b92006c01700321852004c0011eee085c04040078012001c0be87010011001e00e8a7d001a29140038008801b00340098125168e003c011832f000a172400a91b515a5005624780090cee30bc54c8eeb11ae2aea003d109000d0036000800900b6001c006801516ea019452c4015801a2d146588a44801b0034009c00900b62d02006c001059a0034004800f0df604947068985168e0cbc8ed8b450c0a19ac00280130bda3adc47b87ad02120a640648111007100360048015134e016c00789d7136a04945a3832f004e00341218123136d009e4d391b5136d0056004800700b631044eb4013800a00241ba80070026383447b829d0bda1eb402280f30e4e17ac81a40138012166c5e7400f9aa600260018b48800f1d9c011801d06c2001c1cc8a05000a177c4bc859321f62b4a003c005102200240038a130b12123c0078c29142e11b478581612279003e0049206800f007409e819502520024002800700c207f44088b310b1235a469f83bf122606745524009800a165c0078013032a00242bf801503fa0a346a989f31f9e04cc3e34015800e06b2009c00701122c12007c0050b2e03dc003801d000a165c09e81950012003c2bf83bf00261e040bd814f0a05004e00487c9083d003e2478d3701a236940078c37044a3e840a283b0801f123c0368d1f238211aa006c9d70f5a2762004c1291409001e00387010731000636a87230e4a1b4400680130afe010c00784af0012010c006800f000212bc013400f80023084000803f0e461af400986e7001e00bc00a400f802615fc016800f0dd604f439180290be500b6000803f0dce1c8c35e8013005a15842638c21005f2ff43578c1a805b004c392872300c5003e00680430956004c2bf86d10e4a1c8c36a802d001315842be8075001e0022016c00d0086000425580279d26004c373886d23320a5c6014013802630740068c03053a003425884b7091e0004610800d1826303c5f2829700de2fb2009c6e7183a05fc2d3401180062d82000c00d18060a74013800d002200fc39184b90d8212dc2588c0300061b4c36886e7195a0004528802f0f1e13b2000c027001a004425c80010dce12dc00186eb1cbe4652008c001183a01d42b080270006003401f86e90e4a1b9c39186eb13a646540ab817515122d6c03e8be517b20934108805d14a100060008c1d001a009c25c84b70e46004c375800f027a0044014c1c509e900060148013004e003439286eb00fa300c14b915b021a04f47db810f0e4600fc17d86d10dae1b9c0f5863100020ecc0298e151286453a014c6e70006274c00687250e461bac004803d001e2f640b78bc8804f009c001800d0e4a1b9c37580f3232a00ec00940278006300c006803f0e4a1b9c39180f5053a01fc022801700960bec5288053063a0b1432e84f280271c8c39280088023300c006803f0da21b5c39889db02b900360068105001a) (ReplayFast.packedGroup 4 0x50002007400b800301060062001c0050012001c013802d002602142b080230042006c0078003001a00bc00881e70015003e030802d003e158401285cd07da168c47c80bf0b9a021404e800f065e004c00f801b009205dc005802b01723b0400a831723f900862b0809d0afe055c26389ff1b36009c0fc8533042e00b40308085181a1fc43e480210006093483a8012804319dc0148658801b0d7c15d4009804200244a181f707b6085c00685cb1215008601083530b96242c2e480330205008601085cd0b96213a010c34306a60d5406388c9121600842434009804e04ac1e3801d006a06043cb8009006100d61e3801d006a04f46b540358002009c0908037120e4342019c70b0af1009e00285c7004d00be12690750f9a1f1c41c905506be059a001c00316b500ae00183dc804f000c1cc40238006408a00fc00312e900660018b3c802f000c544401580062ac2009c00315bd003e0018b66801b171c0508cec8017000c5b2400994da007c3938217083a00243cb818103ee03cc00583150f09002e2cb848f07d60ba400e87190a2600ea000ce0d0bda00f42cd85970026171c37d8001017e06d4005800f041a07047bf801509e2130c33b800d0f060c8401a400d90fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32304 : (runProg 6 (evenMask 217) (s32304,get4 s32304 0) p32304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h76 h84 h93 h102 h106 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R (R Z4992 u42 42) u106 106),Z774,Z774⟩,⟨(R u127 Z1597 127),(R Z6554 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2524 57),Z7320,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z194,Z3947,Z194,Z194⟩,⟨(R u84 Z944 84),(R (R Z5376 u42 42) u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1799,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1799,Z1799⟩,⟨Z2828,Z7539,Z2828,Z2828⟩⟩,⟨⟨Z386,(R (R Z4331 u42 42) u106 106),Z386,Z386⟩,⟨(R u7 Z1137 7),(R (R Z5614 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z7017,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7743 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4614,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1326,Z5857,Z1326,Z1326⟩,⟨Z2247,(R (R Z7168 u52 52) u116 116),Z2247,Z2247⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z5051,Z808,Z808⟩,⟨Z1649,(R (R Z6710 u52 52) u116 116),Z1649,Z1649⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7371,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4014 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1017 84),(R (R Z5444 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z6874,Z1833,Z1833⟩,⟨Z2864,Z7584,Z2864,Z2864⟩⟩,⟨⟨Z440,(R Z4407 u93 93),Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R Z5665 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z7049,Z2047,Z2047⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7780 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4770 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1372,(R (R Z6094 u52 52) u116 116),Z1372,Z1372⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z7217 u28 28),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R (R Z5248 u42 42) u106 106),Z859,Z859⟩,⟨(R u65 Z1700 65),Z6749,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7447 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4084 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,Z5491,Z1062,Z1062⟩,⟨(R Z1869 u116 116),Z6918,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7639,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u106 106),Z4494,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1212,(R (R Z5762 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2075,(R (R Z7080 u52 52) u116 116),Z2075,Z2075⟩,⟨Z3324,Z7819,Z3324,Z3324⟩⟩,⟨⟨Z684,(R (R (R Z4839 u42 42) u76 76) u106 106),Z684,Z684⟩,⟨(R u84 Z1431 84),Z6202,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7253 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),Z5300,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1757 102),(R (R Z6791 u52 52) u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2767 u125 125),Z7478,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4232,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5551 u93 93),Z1105,Z1105⟩,⟨(R u102 Z1957 102),Z6967,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),(R Z7691 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4570 u42 42) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1244 57),(R (R Z5781 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z7129 u28 28),Z2189,Z2189⟩,Z3375⟩,⟨⟨(R u7 Z719 7),Z4922,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),Z6366,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2465 46),(R (R Z7281 u52 52) u116 116),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z779,(R (R Z5015 u42 42) u106 106),Z779,Z779⟩,⟨Z1614,Z6598,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z7332,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5380 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1815,Z6857,Z1815,Z1815⟩,⟨Z2838,Z7547,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z396 1),Z4347,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),Z5619,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z7025 u52 52) u116 116),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z3058 121),(R Z7749 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z611,Z4654,Z611,Z611⟩,⟨Z1338,Z5978,Z1338,Z1338⟩,⟨Z2251,Z7181,Z2251,Z2251⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5205,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),Z6725,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2610 u116 116),Z7384,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4026 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5467 u42 42) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1846,Z6884,Z1846,Z1846⟩,⟨(R u127 Z2869 127),Z7606,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z452,(R (R Z4429 u42 42) u106 106),Z452,Z452⟩,⟨Z1186,(R (R Z5669 u42 42) u106 106),Z1186,Z1186⟩,⟨(R Z2053 u38 38),Z7057,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R Z7789 u52 52) u116 116),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,(R Z4777 u76 76),Z654,Z654⟩,⟨Z1388,Z6122,Z1388,Z1388⟩,⟨Z2295,(R (R Z7225 u52 52) u116 116),Z2295,Z2295⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3809,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,(R (R Z5271 u42 42) u106 106),Z873,Z873⟩,⟨Z1706,Z6758,Z1706,Z1706⟩,⟨(R Z2662 u116 116),(R (R Z7459 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4096,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1074 u93 93),(R Z5512 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1894 u38 38),Z6926,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2945 57),(R Z7648 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z497,(R (R Z4554 u42 42) u106 106),Z497,Z497⟩,⟨(R u84 Z1220 84),(R (R Z5766 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z7095,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R (R Z7828 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z692,(R (R (R Z4861 u42 42) u76 76) u106 106),Z692,Z692⟩,⟨(R Z1443 u76 76),(R (R Z6226 u52 52) u116 116),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R (R Z7263 u52 52) u116 116),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R Z5332 u93 93),Z908,Z908⟩,⟨Z1770,Z6811,Z1770,Z1770⟩,⟨(R u126 Z2800 126),Z7495,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4256,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1116,(R Z5564 u93 93),Z1116,Z1116⟩,⟨(R u102 Z1966 102),Z6978,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7703 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R (R Z4575 u42 42) u106 106),Z548,Z548⟩,⟨(R u121 Z1265 121),Z5790,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u47 47),(R Z7133 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3384⟩,⟨⟨(R u71 Z739 71),Z4933,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1556,Z6402,Z1556,Z1556⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7292 u52 52) u116 116),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R (R Z5019 u42 42) u106 106),Z788,Z788⟩,⟨Z1633,Z6638,Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z7337,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z5394,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,Z6863,Z1819,Z1819⟩,⟨Z2854,(R (R Z7555 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5630,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z7038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7755 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4702,Z621,Z621⟩,⟨Z1358,(R (R Z6022 u52 52) u116 116),Z1358,Z1358⟩,⟨Z2261,Z7195,Z2261,Z2261⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6734,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z7405,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),(R Z4036 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1038,(R (R Z5471 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1853,Z6892,Z1853,Z1853⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7614,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4436,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1198,(R (R Z5753 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2062,Z7069,Z2062,Z2062⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7799,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4789 u42 42) u76 76) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1392,Z6146,Z1392,Z1392⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z7236 u52 52) u116 116),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,(R (R Z5275 u42 42) u106 106),Z884,Z884⟩,⟨(R (R Z1734 u38 38) u42 42),Z6772,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2719,(R (R Z7466 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),Z4191,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1079,Z1079⟩,⟨(R u102 Z1902 102),Z6939,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2949 121),Z7667,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z512,(R (R Z4560 u42 42) u106 106),Z512,Z512⟩,⟨Z1224,(R (R Z5771 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u57 Z2102 57),(R Z7108 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,(R (R Z7838 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4865 u42 42) u76 76) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6286 u52 52) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7268,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3570⟩⟩,⟨⟨⟨Z163,Z3863,Z163,Z163⟩,⟨Z917,(R (R Z5342 u42 42) u106 106),Z917,Z917⟩,⟨Z1777,(R (R Z6816 u52 52) u116 116),Z1777,Z1777⟩,⟨(R u126 Z2809 126),(R (R Z7510 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,(R Z5574 u93 93),Z1123,Z1123⟩,⟨(R (R u102 Z1974 102) u110 110),Z6988,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z3021 57),(R (R Z7716 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z555,(R (R Z4582 u42 42) u106 106),Z555,Z555⟩,⟨(R u121 Z1277 121),Z5817,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R (R Z7150 u52 52) u116 116),Z2219,Z2219⟩,Z3413⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4956 u42 42) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1574,Z6450,Z1574,Z1574⟩,⟨Z2498,Z7296,Z2498,Z2498⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z5036,Z804,Z804⟩,⟨Z1640,Z6674,Z1640,Z1640⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4009 u42 42) u76 76) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1007 84),(R Z5423 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z6869,Z1825,Z1825⟩,⟨(R u127 Z2859 127),Z7571,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4386 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5640,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,⟨Z3107,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z632,(R Z4734 u76 76),Z632,Z632⟩,⟨(R Z1365 u28 28),Z6054,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2276,Z7208,Z2276,Z2276⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5237 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z7419,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4064,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1047,Z5481,Z1047,Z1047⟩,⟨Z1862,Z6903,Z1862,Z1862⟩,⟨(R (R Z2925 u116 116) u128 128),Z7619,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4476 u42 42) u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1205 u20 20),(R (R Z5757 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2070 102),Z7073,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4822 u76 76) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1424,Z6174,Z1424,Z1424⟩,⟨Z2339,(R (R Z7246 u52 52) u116 116),Z2339,Z2339⟩,Z3530⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u84 Z894 84),Z5286,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1744 102),(R Z6783 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7472 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4213 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5546 u42 42) u93 93) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),Z6955,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2955 121),Z7674,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R (R Z4564 u42 42) u106 106),Z519,Z519⟩,⟨Z1232,(R (R Z5776 u42 42) u106 106),Z1232,Z1232⟩,⟨(R u121 Z2125 121),Z7119,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R (R Z7848 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4879 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R (R Z6342 u52 52) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z7274,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3875,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z940 u20 20),(R (R Z5353 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R (R Z6837 u52 52) u116 116),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R (R Z7520 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4306,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R (R Z5610 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z7003,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7735 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z564,Z4592,Z564,Z564⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5829,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2230,Z7159,Z2230,Z2230⟩,Z3424⟩,⟨⟨Z758,(R Z4975 u93 93),Z758,Z758⟩,⟨Z1584,Z6514,Z1584,Z1584⟩,⟨(R u57 Z2512 57),Z7308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,(R (R Z5012 u42 42) u106 106),Z775,Z775⟩,⟨(R u127 Z1598 127),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2535 121),Z7321,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3955,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5377 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1805,Z6849,Z1805,Z1805⟩,⟨Z2829,Z7540,Z2829,Z2829⟩⟩,⟨⟨Z387,(R (R Z4332 u42 42) u106 106),Z387,Z387⟩,⟨(R u7 Z1139 7),(R (R Z5615 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R Z7020 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7744 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨Z1328,Z5958,Z1328,Z1328⟩,⟨Z2248,(R (R Z7172 u52 52) u116 116),Z2248,Z2248⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z809 u76 76),(R Z5194 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1654 u128 128),Z6715,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2596,Z7377,Z2596,Z2596⟩⟩,⟨⟨(R u102 Z289 102),(R Z4018 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5464 u42 42) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1836,(R (R Z6876 u52 52) u116 116),Z1836,Z1836⟩,⟨(R u127 Z2865 127),(R Z7591 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z441,(R Z4411 u93 93),Z441,Z441⟩,⟨(R u71 Z1175 71),(R (R Z5666 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,(R (R Z7051 u52 52) u116 116),Z2048,Z2048⟩,⟨(R u126 Z3204 126),Z7782,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4771 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1373,Z6102,Z1373,Z1373⟩,⟨(R (R Z2292 u76 76) u106 106),Z7220,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5268 u42 42) u106 106),Z864,Z864⟩,⟨(R u65 Z1701 65),Z6753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z7449 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z4086,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),Z5494,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1870 u116 116),Z6920,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2939 57),(R (R Z7641 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4498,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u84 Z1213 84),(R (R Z5763 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2076,Z7083,Z2076,Z2076⟩,⟨Z3325,(R (R Z7821 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z686,(R Z4840 u76 76),Z686,Z686⟩,⟨Z1433,Z6206,Z1433,Z1433⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5317 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1762 u106 106),Z6800,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2769 u125 125),(R (R Z7484 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4246,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,(R Z5553 u93 93),Z1107,Z1107⟩,⟨(R u102 Z1960 102),Z6971,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2963 121),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4571 u42 42) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1245 57),(R (R Z5783 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,(R Z7130 u28 28),Z2198,Z2198⟩,Z3376⟩,⟨⟨(R u7 Z722 7),(R (R Z4927 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1547 u93 93),Z6378,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2467 46),Z7282,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,(R (R Z5016 u42 42) u106 106),Z780,Z780⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6602,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z7333 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),Z5382,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1816,Z6858,Z1816,Z1816⟩,⟨(R Z2849 u63 63),(R (R Z7550 u52 52) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4350,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5620,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z7026,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R Z7750 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4660,Z615,Z615⟩,⟨Z1339,Z5994,Z1339,Z1339⟩,⟨Z2252,Z7182,Z2252,Z2252⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R Z5212 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u128 128),(R (R Z6729 u52 52) u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2611,(R (R Z7386 u52 52) u116 116),Z2611,Z2611⟩⟩,⟨⟨Z294,(R Z4028 u76 76),Z294,Z294⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5468 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1848,Z6885,Z1848,Z1848⟩,⟨Z2874,Z7608,Z2874,Z2874⟩⟩,⟨⟨Z454,(R (R Z4430 u42 42) u106 106),Z454,Z454⟩,⟨Z1191,(R (R Z5670 u42 42) u106 106),Z1191,Z1191⟩,⟨(R u102 Z2057 102),(R Z7058 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R (R Z7792 u52 52) u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4780 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1389,Z6126,Z1389,Z1389⟩,⟨(R u46 Z2300 46),Z7231,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z881,(R (R Z5272 u42 42) u106 106),Z881,Z881⟩,⟨Z1712,Z6760,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z7461,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1075 u93 93),(R Z5513 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1898 102),Z6928,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2946 57),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,(R (R Z4555 u42 42) u106 106),Z499,Z499⟩,⟨(R u84 Z1221 84),(R (R Z5768 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2097 57),Z7101,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3335,(R (R Z7832 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z695,(R (R (R Z4862 u42 42) u76 76) u106 106),Z695,Z695⟩,⟨Z1461,Z6230,Z1461,Z1461⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7265,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R Z5333 u93 93),Z909,Z909⟩,⟨Z1771,Z6812,Z1771,Z1771⟩,⟨(R u126 Z2803 126),Z7503,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4274 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z5566 u93 93),Z1118,Z1118⟩,⟨(R u102 Z1969 102),(R (R Z6980 u52 52) u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7708,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z550,(R (R Z4576 u42 42) u106 106),Z550,Z550⟩,⟨(R u121 Z1270 121),Z5791,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2213,Z2213⟩,Z3385⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4938 u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1558,Z6426,Z1558,Z1558⟩,⟨(R u111 Z2485 111),Z7293,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z5021,Z798,Z798⟩,⟨Z1634,(R (R Z6646 u52 52) u116 116),Z1634,Z1634⟩,⟨(R u121 Z2551 121),(R (R Z7341 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,(R Z3992 u76 76),Z247,Z247⟩,⟨(R u84 Z999 84),Z5398,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1820,Z6864,Z1820,Z1820⟩,⟨Z2855,Z7556,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5634,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7039,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4710,Z623,Z623⟩,⟨(R Z1362 u28 28),Z6034,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2262,Z7196,Z2262,Z2262⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z5227 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),Z6736,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z7416,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R Z4038 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1041,Z5473,Z1041,Z1041⟩,⟨Z1855,Z6895,Z1855,Z1855⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7616 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),Z4450,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1202,(R (R Z5754 u42 42) u106 106),Z1202,Z1202⟩,⟨(R u102 Z2067 102),Z7070,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7801 u52 52) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,(R (R (R Z4803 u42 42) u76 76) u106 106),Z663,Z663⟩,⟨Z1393,Z6150,Z1393,Z1393⟩,⟨(R u111 Z2332 111),Z7241,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),Z5277,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1735 u38 38),Z6773,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2735,Z7468,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4195,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1082,Z1082⟩,⟨(R u102 Z1903 102),Z6940,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2951 121),(R (R Z7671 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z514,(R (R Z4561 u42 42) u106 106),Z514,Z514⟩,⟨(R u84 Z1225 84),(R (R Z5772 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2105 u42 42),Z7109,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4866 u42 42) u76 76) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6298,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2440 111),(R (R Z7270 u52 52) u116 116),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3572⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,Z5343,Z932,Z932⟩,⟨Z1779,Z6823,Z1779,Z1779⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7513,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4284,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,(R (R Z5588 u42 42) u106 106),Z1124,Z1124⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6990 u52 52) u116 116),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z7721 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,(R (R Z4583 u42 42) u106 106),Z557,Z557⟩,⟨(R Z1282 u93 93),Z5820,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u111 Z2220 111),Z7152,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3415⟩,⟨⟨(R u71 Z748 71),Z4958,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u63 63),Z6470,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7300,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u76 76),Z5038,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1643,(R (R Z6682 u52 52) u116 116),Z1643,Z1643⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7364,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4010 u42 42) u76 76) u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1008 84),(R (R Z5433 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,Z6870,Z1827,Z1827⟩,⟨(R u127 Z2860 127),Z7572,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4391 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5643,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z7044,Z2035,Z2035⟩,⟨(R (R Z3118 u116 116) u128 128),Z7770,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R (R (R Z4741 u42 42) u76 76) u106 106),Z638,Z638⟩,⟨(R Z1366 u28 28),Z6058,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2285,Z7209,Z2285,Z2285⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z5238,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z6742,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R (R Z7421 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4081 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,Z5483,Z1049,Z1049⟩,⟨(R Z1865 u116 116),Z6911,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7621 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4478,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1207 u20 20),(R (R Z5758 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2071 102),Z7075,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3320,(R (R Z7810 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z679,(R (R (R Z4828 u42 42) u76 76) u106 106),Z679,Z679⟩,⟨(R u84 Z1425 84),Z6182,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨Z895,Z5290,Z895,Z895⟩,⟨(R u102 Z1750 102),Z6786,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7474,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4215 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5547 u42 42) u93 93) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1953 102),(R (R Z6957 u52 52) u116 116),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2956 121),(R (R Z7676 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,(R (R Z4566 u42 42) u106 106),Z535,Z535⟩,⟨Z1235,(R (R Z5777 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z7122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R (R Z7851 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),(R Z4885 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),Z6350,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u111 Z2446 111) 127),(R (R Z7276 u52 52) u116 116),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3881,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z941 u20 20),(R (R Z5373 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1792,(R Z6842 u28 28),Z1792,Z1792⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7525 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4315 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,(R (R Z5611 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z7010,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z569 u28 28),Z4598,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5832,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2233 111),(R (R Z7161 u52 52) u116 116),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3425⟩,⟨⟨Z764,(R (R Z4981 u42 42) u106 106),Z764,Z764⟩,⟨(R u127 Z1586 127),Z6518,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2515 57),Z7309,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,(R (R Z5013 u42 42) u106 106),Z777,Z777⟩,⟨(R Z1600 u93 93),Z6578,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2538 121),Z7325,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3967,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5378 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1813,Z6850,Z1813,Z1813⟩,⟨Z2832,Z7541,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),Z4334,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5617,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z7022,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z602,Z4636,Z602,Z602⟩,⟨Z1336,Z5962,Z1336,Z1336⟩,⟨Z2249,Z7174,Z2249,Z2249⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z810 u76 76),(R (R Z5198 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1655 u128 128),Z6716,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2607 u116 116),(R (R Z7381 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4020 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5465 u42 42) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1842 u52 52),(R (R Z6879 u52 52) u116 116),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u127 Z2866 127),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z443,(R Z4414 u93 93),Z443,Z443⟩,⟨Z1182,(R (R Z5667 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2049,Z7054,Z2049,Z2049⟩,⟨(R u126 Z3206 126),Z7783,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,(R (R (R Z4774 u42 42) u76 76) u106 106),Z652,Z652⟩,⟨Z1375,Z6114,Z1375,Z1375⟩,⟨(R Z2293 u76 76),Z7221,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z869,(R (R Z5269 u42 42) u106 106),Z869,Z869⟩,⟨(R u65 Z1703 65),(R Z6754 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4088,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z5496,Z1072,Z1072⟩,⟨Z1871,Z6921,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7643 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4502,Z493,Z493⟩,⟨(R u84 Z1215 84),(R (R Z5764 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2081,Z7084,Z2081,Z2081⟩,⟨Z3326,Z7823,Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R (R Z4859 u42 42) u76 76) u106 106),Z689,Z689⟩,⟨(R u84 Z1435 84),Z6210,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2428 111),Z7259,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z5320,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,Z6802,Z1765,Z1765⟩,⟨(R Z2770 u125 125),(R (R Z7488 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1110,(R Z5560 u93 93),Z1110,Z1110⟩,⟨(R u102 Z1962 102),(R Z6972 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7699,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z545,(R (R Z4572 u42 42) u106 106),Z545,Z545⟩,⟨(R u57 Z1248 57),(R (R Z5784 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z7131 u28 28),Z2204,Z2204⟩,Z3378⟩,⟨⟨(R u71 Z733 71),Z4928,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R (R Z6394 u52 52) u116 116),Z1553,Z1553⟩,⟨(R u46 Z2469 46),(R (R Z7285 u52 52) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R (R Z5017 u42 42) u106 106),Z783,Z783⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6614,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7334,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3986 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z5391,Z969,Z969⟩,⟨Z1817,Z6859,Z1817,Z1817⟩,⟨Z2852,Z7552,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),Z4356,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5621,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z7032 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z618,Z4682,Z618,Z618⟩,⟨Z1340,Z6006,Z1340,Z1340⟩,⟨Z2259,Z7191,Z2259,Z2259⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5215,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z6731,Z1659,Z1659⟩,⟨(R Z2612 u116 116),(R (R Z7393 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4030 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R (R Z5469 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1849,Z6887,Z1849,Z1849⟩,⟨Z2878,(R (R Z7610 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z457,(R (R Z4431 u42 42) u106 106),Z457,Z457⟩,⟨Z1196,Z5672,Z1196,Z1196⟩,⟨(R u102 Z2058 102),Z7062,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3255 127),Z7797,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z657,(R Z4781 u76 76),Z657,Z657⟩,⟨Z1390,Z6134,Z1390,Z1390⟩,⟨(R u46 Z2302 46),Z7232,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R (R Z5273 u42 42) u106 106),Z882,Z882⟩,⟨Z1715,(R (R Z6762 u52 52) u116 116),Z1715,Z1715⟩,⟨(R Z2664 u116 116),Z7463,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4108,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R Z5516 u93 93),Z1076,Z1076⟩,⟨(R u102 Z1899 102),Z6934,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2947 57),Z7654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R (R Z4556 u42 42) u106 106),Z500,Z500⟩,⟨Z1222,(R (R Z5769 u42 42) u106 106),Z1222,Z1222⟩,⟨(R u57 Z2099 57),(R (R Z7105 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,Z7833,Z3337,Z3337⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4863 u42 42) u76 76) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1464,Z6238,Z1464,Z1464⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7266,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3568⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z910,(R Z5336 u93 93),Z910,Z910⟩,⟨Z1773,Z6813,Z1773,Z1773⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7506,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4275 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R Z5568 u93 93),Z1119,Z1119⟩,⟨(R (R u102 Z1971 102) u110 110),Z6983,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z3018,Z7712,Z3018,Z3018⟩⟩,⟨⟨Z551,(R (R Z4578 u42 42) u106 106),Z551,Z551⟩,⟨(R u121 Z1271 121),Z5792,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u47 47),Z7139,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3386⟩,⟨⟨(R u71 Z742 71),Z4939,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,(R (R Z6442 u52 52) u116 116),Z1559,Z1559⟩,⟨(R u111 Z2487 111),Z7294,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z5030,Z799,Z799⟩,⟨Z1637,Z6654,Z1637,Z1637⟩,⟨Z2556,Z7347,Z2556,Z2556⟩⟩,⟨⟨Z268,(R (R Z3996 u76 76) u93 93),Z268,Z268⟩,⟨(R u84 Z1001 84),(R Z5418 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,Z6865,Z1822,Z1822⟩,⟨(R u127 Z2856 127),(R (R Z7562 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5635,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z7041,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7759 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4716,Z625,Z625⟩,⟨(R Z1363 u28 28),Z6046,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2273,Z7198,Z2273,Z2273⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5231 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6737,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z7417,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4042 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5474,Z1044,Z1044⟩,⟨Z1857,(R (R Z6899 u52 52) u116 116),Z1857,Z1857⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7617,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4462,Z472,Z472⟩,⟨(R Z1203 u20 20),(R (R Z5755 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2068 102),Z7071,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z665 46),(R Z4805 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1421,(R (R Z6162 u52 52) u116 116),Z1421,Z1421⟩,⟨(R u111 Z2334 111),Z7242,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z5279,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1739 102),Z6780,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7469,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4199 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1088,Z1088⟩,⟨(R u102 Z1905 102),Z6950,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2952 121),Z7672,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z515,(R (R Z4562 u42 42) u106 106),Z515,Z515⟩,⟨(R u84 Z1226 84),(R (R Z5774 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2121 121),Z7112,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,(R (R Z7842 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z704 u110 110),(R Z4868 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6314,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7272,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3574⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z935,Z5344,Z935,Z935⟩,⟨Z1782,Z6833,Z1782,Z1782⟩,⟨(R u126 Z2813 126),Z7516,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4291,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1125,(R (R Z5608 u42 42) u106 106),Z1125,Z1125⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6995 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3032 57),(R (R Z7728 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z559,(R (R Z4584 u42 42) u106 106),Z559,Z559⟩,⟨Z1288,Z5824,Z1288,Z1288⟩,⟨(R u111 Z2222 111),(R (R Z7156 u52 52) u116 116),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3417⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4959,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1578 u63 63),(R (R Z6486 u52 52) u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,Z7301,Z2507,Z2507⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u76 76),Z5044,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1644,(R (R Z6694 u52 52) u116 116),Z1644,Z1644⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7368 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4011 u42 42) u76 76) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1010 84),Z5434,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,(R (R Z6872 u52 52) u116 116),Z1829,Z1829⟩,⟨(R u127 Z2862 127),Z7574,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z5663 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,Z7046,Z2036,Z2036⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7774 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4747 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1369,Z6066,Z1369,Z1369⟩,⟨(R Z2289 u106 106),Z7211,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z5242,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6744,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z7428,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4082 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,Z5486,Z1053,Z1053⟩,⟨(R Z1867 u116 116),(R (R Z6915 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2928 u128 128),(R (R Z7628 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4482,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1209 84),(R (R Z5759 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2072 102),Z7076,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3321,(R (R Z7813 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4832 u76 76),Z680,Z680⟩,⟨Z1427,(R Z6194 u28 28),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7251 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5294,Z897,Z897⟩,⟨(R u102 Z1751 102),Z6787,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2761,Z7475,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4216 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5548 u42 42) u93 93) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),Z6965,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2957 121),Z7677,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4567 u42 42) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1239 57),(R (R Z5779 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z7124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨(R u7 Z713 7),(R Z4891 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z6354,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 Z2449 111),Z7278,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3895 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z942 u20 20),(R (R Z5374 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R Z6843 u28 28),Z1794,Z1794⟩,⟨Z2825,Z7533,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4329 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R (R Z5612 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z7012,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7741 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4602,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5833,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2239,Z7162,Z2239,Z2239⟩,Z3427⟩,⟨⟨Z770,Z4982,Z770,Z770⟩,⟨(R u127 Z1588 127),(R (R Z6526 u52 52) u116 116),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2518 57),Z7313,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,(R (R Z5014 u42 42) u106 106),Z778,Z778⟩,⟨Z1606,(R (R Z6594 u52 52) u116 116),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z7326,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5379 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,Z6856,Z1814,Z1814⟩,⟨Z2837,Z7546,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z392 1),Z4346,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5618,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z7023,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7748 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z609,Z4644,Z609,Z609⟩,⟨Z1337,Z5970,Z1337,Z1337⟩,⟨Z2250,Z7176,Z2250,Z2250⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5201,Z811,Z811⟩,⟨(R Z1656 u128 128),Z6724,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2608 u116 116),Z7383,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4022 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5466 u42 42) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1845,Z6880,Z1845,Z1845⟩,⟨(R u127 Z2868 127),Z7599,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z446,(R Z4416 u93 93),Z446,Z446⟩,⟨Z1184,(R (R Z5668 u42 42) u106 106),Z1184,Z1184⟩,⟨(R Z2052 u38 38),Z7056,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3208 126),(R (R Z7785 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z653,(R Z4776 u76 76),Z653,Z653⟩,⟨Z1377,Z6118,Z1377,Z1377⟩,⟨(R (R Z2294 u76 76) u106 106),Z7223,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z871,(R (R Z5270 u42 42) u106 106),Z871,Z871⟩,⟨(R u65 Z1704 65),Z6757,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),Z7455,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4092,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1073 u93 93),(R (R (R Z5511 u42 42) u93 93) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1893 u38 38),Z6925,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),(R Z7646 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,Z4506,Z496,Z496⟩,⟨(R u84 Z1219 84),(R (R Z5765 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,Z7089,Z2083,Z2083⟩,⟨Z3327,(R (R Z7825 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z690,(R (R (R Z4860 u42 42) u76 76) u106 106),Z690,Z690⟩,⟨(R u84 Z1438 84),Z6218,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7261,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1768,(R (R Z6804 u52 52) u116 116),Z1768,Z1768⟩,⟨(R Z2771 u125 125),Z7494,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4255,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R Z5563 u93 93),Z1114,Z1114⟩,⟨(R u102 Z1963 102),Z6976,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7701,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R (R Z4574 u42 42) u106 106),Z547,Z547⟩,⟨(R u57 Z1254 57),(R (R Z5786 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u47 47),(R Z7132 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3382⟩,⟨⟨(R u71 Z736 71),Z4930,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,Z6398,Z1554,Z1554⟩,⟨Z2472,(R (R Z7288 u52 52) u116 116),Z2472,Z2472⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R (R Z5018 u42 42) u106 106),Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6622 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z7336,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3988 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),Z5392,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,(R (R Z6861 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u127 Z2853 127),Z7553,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4358,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5622,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7037,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3071,(R Z7754 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z620,Z4686,Z620,Z620⟩,⟨Z1341,Z6014,Z1341,Z1341⟩,⟨Z2260,(R Z7192 u28 28),Z2260,Z2260⟩,Z3469⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u1 Z825 1),Z5218,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7398,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),(R Z4034 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R Z5470 u42 42) u106 106),Z1032,Z1032⟩,⟨Z1851,Z6889,Z1851,Z1851⟩,⟨Z2888,Z7612,Z2888,Z2888⟩⟩,⟨⟨Z461,(R (R Z4432 u42 42) u106 106),Z461,Z461⟩,⟨Z1197,Z5680,Z1197,Z1197⟩,⟨(R u102 Z2059 102),Z7068,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7798,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4786 u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1391,Z6138,Z1391,Z1391⟩,⟨(R u46 Z2304 46),Z7234,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R Z5274 u42 42) u106 106),Z883,Z883⟩,⟨Z1728,Z6764,Z1728,Z1728⟩,⟨Z2665,Z7464,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1077,Z1077⟩,⟨(R u102 Z1900 102),Z6937,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7663,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z503,(R (R Z4558 u42 42) u106 106),Z503,Z503⟩,⟨Z1223,(R (R Z5770 u42 42) u106 106),Z1223,Z1223⟩,⟨(R u57 Z2100 57),Z7107,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,(R (R Z7835 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4864 u42 42) u76 76) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6270,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2438 111),Z7267,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3569⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,Z5340,Z915,Z915⟩,⟨Z1776,Z6814,Z1776,Z1776⟩,⟨(R u126 Z2807 126),Z7508,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4276 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R Z5569 u93 93),Z1121,Z1121⟩,⟨(R (R u102 Z1972 102) u110 110),Z6986,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3020 57),Z7714,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,(R (R Z4579 u42 42) u106 106),Z553,Z553⟩,⟨(R u121 Z1276 121),Z5798,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2216 111),(R (R Z7143 u52 52) u116 116),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3388⟩,⟨⟨(R u71 Z745 71),(R (R Z4942 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,Z6446,Z1565,Z1565⟩,⟨(R u111 Z2489 111),Z7295,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,Z5031,Z800,Z800⟩,⟨Z1638,(R (R Z6666 u52 52) u116 116),Z1638,Z1638⟩,⟨Z2560,(R Z7356 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R Z269 u38 38),(R Z4002 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1004 84),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1823,(R (R Z6867 u52 52) u116 116),Z1823,Z1823⟩,⟨Z2858,(R Z7568 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5638,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7042,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7761 u28 28) u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4722,Z629,Z629⟩,⟨(R Z1364 u28 28),Z6050,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,(R (R Z7200 u52 52) u116 116),Z2274,Z2274⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5232 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z6738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z7418,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4060,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5476,Z1046,Z1046⟩,⟨Z1859,Z6901,Z1859,Z1859⟩,⟨Z2914,Z7618,Z2914,Z2914⟩⟩,⟨⟨Z483,(R (R Z4474 u42 42) u106 106),Z483,Z483⟩,⟨(R Z1204 u20 20),(R (R Z5756 u42 42) u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u102 Z2069 102),(R Z7072 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3318,(R (R Z7806 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R (R Z4816 u42 42) u76 76) u93 93) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1422 84),Z6166,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u111 Z2336 111),Z7244,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z5281,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1741,Z6782,Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),Z7470,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5545 u42 42) u93 93) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,Z6953,Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z7673,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z518,(R (R Z4563 u42 42) u106 106),Z518,Z518⟩,⟨(R u84 Z1227 84),(R (R Z5775 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2123 121),Z7114,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R (R Z7844 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4877 u76 76),Z705,Z705⟩,⟨(R u126 Z1539 126),Z6334,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7273,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3575⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z6835,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7518,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4300,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,(R (R Z5609 u42 42) u106 106),Z1126,Z1126⟩,⟨Z1977,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R (R Z7732 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z561,Z4590,Z561,Z561⟩,⟨Z1296,Z5826,Z1296,Z1296⟩,⟨Z2224,Z7158,Z2224,Z2224⟩,Z3422⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1579 u63 63),Z6506,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),(R (R Z7305 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z807 u76 76),Z5048,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1646,Z6698,Z1646,Z1646⟩,⟨(R (R Z2585 u54 54) u58 58),Z7370,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z287,(R (R (R Z4012 u42 42) u76 76) u106 106),Z287,Z287⟩,⟨(R u84 Z1013 84),Z5439,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,Z6873,Z1831,Z1831⟩,⟨Z2863,Z7582,Z2863,Z2863⟩⟩,⟨⟨Z436,(R Z4399 u93 93),Z436,Z436⟩,⟨(R u71 Z1172 71),(R (R Z5664 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,Z7047,Z2038,Z2038⟩,⟨(R Z3120 u128 128),Z7776,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z647,(R Z4769 u76 76),Z647,Z647⟩,⟨Z1370,Z6074,Z1370,Z1370⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7213 u52 52) u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z5243,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R (R Z6746 u52 52) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7438,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4083 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,Z5488,Z1056,Z1056⟩,⟨(R Z1868 u116 116),Z6917,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7637,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4490,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1210,(R (R Z5761 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2073,Z7078,Z2073,Z2073⟩,⟨Z3323,(R (R Z7817 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4834 u76 76),Z683,Z683⟩,⟨(R u84 Z1429 84),Z6198,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7252 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z5295,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,Z6789,Z1754,Z1754⟩,⟨(R Z2766 u125 125),(R (R Z7477 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1103,Z1103⟩,⟨(R u102 Z1956 102),Z6966,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2961 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4568 u42 42) u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5780 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R (R Z7126 u52 52) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3373⟩,⟨⟨(R u7 Z716 7),(R Z4898 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),Z6358,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z7279,Z2454,Z2454⟩,Z3593⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3935 u42 42) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z943,(R (R Z5375 u42 42) u106 106),Z943,Z943⟩,⟨Z1797,(R Z6844 u28 28),Z1797,Z1797⟩,⟨Z2826,(R (R Z7537 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4330 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R (R Z5613 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z7016,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),(R Z7742 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4606,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1325,Z5847,Z1325,Z1325⟩,⟨Z2242,(R (R Z7165 u52 52) u116 116),Z2242,Z2242⟩,Z3428⟩,⟨⟨Z771,Z4987,Z771,Z771⟩,⟨(R u127 Z1589 127),(R Z6546 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2521 57),Z7314,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32304 ok32304)
