import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s16483 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7674737324360576057356) (lf 155653) (lf 155653)) (lf 97318390243469) (lf 195719848542244) (lf 819738703118647320)) (node (node (lf 7527046286980976582794) (lf 7305649331493499338784) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 101717040857240) (lf 1728691) (lf 100067638165556)) (node (node (lf 828750302635278472) (lf 127556101013566) (lf 828750302635278472) (lf 828750302635278472)) (lf 8043708269824413548682) (lf 3244331) (lf 13691191372)) (node (lf 12148056197) (lf 12618104419007622332438) (lf 3441023) (lf 128651317149802))) (node (node (node (lf 1597603) (lf 127556100014100) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 135805726941383) (lf 8634103130781108699160)) (node (node (lf 3288604689) (lf 999887084515262496) (lf 3288604689) (lf 3288604689)) (lf 368669) (lf 25233924214) (lf 112162400469046)) (node (node (lf 18143888187405) (lf 127556100063294) (lf 18143888187405) (lf 18143888187405)) (lf 6375989323) (lf 3391829) (lf 125358956118106)) (node (lf 8486322024707295297670) (lf 14564368537) (lf 83571944439832) (lf 1044917586049024008))) (node (node (node (lf 581639) (lf 1044923084546768918) (lf 581639) (lf 581639)) (lf 12550840499) (lf 130857656139978) (lf 126454307012636)) (node (node (lf 29138736029715) (lf 118759605190694) (lf 29138736029715) (lf 29138736029715)) (lf 1017928978064261315) (lf 3383707) (lf 1026920779055136822)) (node (node (lf 10625473221738958618640) (lf 127556636950596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14027432081) (lf 3424613) (lf 15704457322)) (node (lf 828759099600830600) (lf 14967070935) (lf 12483387450) (lf 7674638242969750470664))) (node (node (node (lf 1400971) (lf 118757322686486) (lf 1400971) (lf 1400971)) (lf 12148162724) (lf 131407076245678) (lf 116559775957036)) (node (node (lf 118209782145171) (lf 127557845729322) (lf 118209782145171) (lf 118209782145171)) (lf 1035941177349128326) (lf 3277079) (lf 12483280954)) (node (lf 8338730055520019054755) (lf 14698569875) (lf 3391859) (lf 8634040113371674230868)) (node (lf 129204361715875) (lf 6913040483) (lf 983051) (lf 999873890375729160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 891795194289242132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 95119165653132) (lf 127558718603428) (lf 116558433779736)) (node (node (lf 1433745) (lf 7010555469509138186272) (lf 1433745) (lf 1433745)) (lf 105015911276699) (lf 8121147479) (lf 116560312827956)) (node (node (lf 102814874558611) (lf 114361557975108) (lf 102814874558611) (lf 102814874558611)) (lf 8634058124478159274122) (lf 3391797) (lf 126458065109076)) (node (lf 125906229502117) (lf 122610110881943) (lf 112159246352395) (lf 855758700151996424))) (node (node (node (lf 2483101701) (lf 118760543928340) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 9076843046387410583718) (lf 83571340410904)) (node (node (lf 10805715085) (lf 972886381901168672) (lf 10805715085) (lf 10805715085)) (lf 69823216672799) (lf 1720444884563640414) (lf 125356540198966)) (node (node (lf 87971467575436) (lf 1044943977952362558) (lf 87971467575436) (lf 87971467575436)) (lf 16040730831) (lf 3359063) (lf 14630715482)) (node (lf 12416589991) (lf 1558297154224275530) (lf 10469212171) (lf 7305631303900850290696))) (node (node (node (lf 1630343) (lf 855785094336987158) (lf 1630343) (lf 1630343)) (lf 12282388643) (lf 1071985919098699946) (lf 10470015004)) (node (node (lf 29138736029701) (lf 1044939578295173158) (lf 29138736029701) (lf 29138736029701)) (lf 6778626117) (lf 3260681) (lf 100063612108854)) (node (node (lf 10805813393) (lf 127557308121156) (lf 10805813393) (lf 10805813393)) (lf 6107603027) (lf 3457383) (lf 1032312)) (node (lf 1044936280432230536) (lf 14967054545) (lf 14227767307) (lf 891813890416492552))) (node (node (node (lf 81000833945388945089052676) (lf 1044943975268007958) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 30239992635415) (lf 1657386792661942320) (lf 126455380754476)) (node (node (lf 963870386017198214) (lf 972881984928333872) (lf 963870386017198214) (lf 963870386017198214)) (lf 4765294601) (lf 3178785) (lf 8634031091878768312378)) (node (lf 55528894275589) (lf 186922681647124) (lf 3408249) (lf 1053958869091172436)) (node (lf 8633859947400709554314) (lf 7181459523) (lf 117656804900950) (lf 8191246156226359771144)))) (node (node (node (node (lf 1597573) (lf 87965493886996) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 61029808136231) (lf 10201464856)) (node (node (lf 1433735) (lf 891813892027105312) (lf 1433735) (lf 1433735)) (lf 104466155454618) (lf 8523800631) (lf 126455917625396)) (node (node (lf 837755303000948874) (lf 118760544862278) (lf 837755303000948874) (lf 837755303000948874)) (lf 13960323274) (lf 3391803) (lf 14228111444)) (node (lf 56628540203047) (lf 8191327264458147414166) (lf 810731504870522904) (lf 118756382769160))) (node (node (node (lf 9463472261) (lf 122060286967828) (lf 9463472261) (lf 9463472261)) (lf 1369121227842879504) (lf 1925227) (lf 819740902544556060)) (node (node (lf 11879456905) (lf 936849888569327652) (lf 11879456905) (lf 11879456905)) (lf 12819316910) (lf 3162371) (lf 12214796342)) (node (node (lf 4228128799) (lf 972891881472655422) (lf 4228128799) (lf 4228128799)) (lf 14966972615) (lf 3473755) (lf 15301738596)) (node (lf 15637733513) (lf 122060489244826) (lf 11543085067) (lf 972867688592605192))) (node (node (node (lf 10268778629) (lf 118759605059606) (lf 10268778629) (lf 10268778629)) (lf 1482805) (lf 69826572574823) (lf 6715425585324827770924)) (node (node (lf 83418980732527781374738436) (lf 7674737338654227218470) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5839118407) (lf 3162383) (lf 116560715481146)) (node (node (lf 2886000675) (lf 127558247759940) (lf 2886000675) (lf 2886000675)) (lf 14430150867) (lf 3457387) (lf 963882478497087564)) (node (lf 90067113590792198824411146) (lf 14966988961) (lf 14630469643) (lf 1071957875511640072))) (node (node (node (lf 112710479126669) (lf 7305631313796454940698) (lf 112710479126669) (lf 112710479126669)) (lf 105015777091735) (lf 811091) (lf 11543756844)) (node (node (lf 13745439023113) (lf 118759067516976) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 3195173) (lf 102263038083130)) (node (lf 11611185315) (lf 14497259730) (lf 3506553) (lf 8634103164865969160278)) (node (lf 26941055131685) (lf 15369789603) (lf 85772107743256) (lf 1044949471886704648)))) (node (node (node (node (lf 1335435) (lf 104465953177620) (lf 1335435) (lf 1335435)) (lf 11879702699) (lf 128108608643271) (lf 8412670144302153367576)) (node (node (lf 2214731789) (lf 1044939577892519968) (lf 2214731789) (lf 2214731789)) (lf 483373) (lf 16577781975) (lf 12080627764)) (node (node (lf 1286173) (lf 130857454469230) (lf 1286173) (lf 1286173)) (lf 13960323212) (lf 3457353) (lf 128657222615126)) (node (lf 15503515811) (lf 9076798001593970114710) (lf 981868290710913048) (lf 675614715459846152))) (node (node (node (lf 1105927) (lf 8191048005539336503318) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 1630363545428901930) (lf 116558702215196)) (node (node (lf 10403111059) (lf 1044939578160955428) (lf 10403111059) (lf 10403111059)) (lf 14161600707) (lf 3318163) (lf 8412670160794827784246)) (node (node (lf 6375596059) (lf 127557845893182) (lf 6375596059) (lf 6375596059)) (lf 1712209) (lf 3342687) (lf 15435956326)) (node (lf 12416589961) (lf 69825364451415) (lf 954862086109429812) (lf 7674593206973476683784))) (node (node (node (lf 352267) (lf 8191210135125922136086) (lf 352267) (lf 352267)) (lf 1387137825643986964) (lf 131407411994799) (lf 100067101294636)) (node (node (lf 84023517438318590189256710) (lf 972881984525680682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 127007486173379) (lf 3195157) (lf 126456320278586)) (node (node (lf 12013838499) (lf 1071984267951456326) (lf 12013838499) (lf 12013838499)) (lf 14698602707) (lf 3441009) (lf 112158240014412)) (node (lf 102815948431523) (lf 1777825) (lf 15435874315) (lf 972881982243979272))) (node (node (node (lf 112711552966797) (lf 891797393312874522) (lf 112711552966797) (lf 112711552966797)) (lf 12416639157) (lf 2023635) (lf 981879284283686956)) (node (node (lf 1261021641035644936) (lf 972891880533131312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 129206375243971) (lf 3227943) (lf 125358016593996)) (node (lf 125905692565667) (lf 1761367) (lf 3416479) (lf 1053968765098475622)) (node (lf 3288703013) (lf 15772442819) (lf 774702706307989528) (lf 7305586270103599759372))))) (node (node (node (node (node (lf 286725) (lf 972886380558991372) (lf 286725) (lf 286725)) (lf 792728653582860428) (lf 1603336999258325028) (lf 102264782405656)) (node (node (lf 7527046286980775231620) (lf 747685503637438496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1531963) (lf 135255098540210) (lf 7896026217641687826484)) (node (node (lf 972865490711134344) (lf 1071961177267748926) (lf 972865490711134344) (lf 972865490711134344)) (lf 8634004080183119200394) (lf 3178801) (lf 13691240524)) (node (lf 15369412773) (lf 12618104422856248573974) (lf 3473791) (lf 8456700016))) (node (node (node (lf 7158066364012550996100) (lf 108856349327380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16040452267) (lf 131407143297191) (lf 1026904285978066968)) (node (node (lf 5436088337) (lf 127554086797344) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 25233924214) (lf 116560447045686)) (node (node (lf 2214830101) (lf 1071961172301348926) (lf 2214830101) (lf 2214830101)) (lf 6375989319) (lf 3424597) (lf 126458467762266)) (node (lf 12416508069) (lf 119311374647448) (lf 810733703893778460) (lf 7305604282303086018568))) (node (node (node (lf 1122439) (lf 6272631657866327261206) (lf 1122439) (lf 1122439)) (lf 12148170915) (lf 130857656139946) (lf 128653330300956)) (node (node (lf 46730922074131) (lf 855775193229410342) (lf 46730922074131) (lf 46730922074131)) (lf 5704818755) (lf 3178761) (lf 1035927978309894198)) (node (node (lf 1297054836638023696) (lf 118760812396612) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 114912791199888) (lf 3457381) (lf 15704506474)) (node (lf 1044936280432230564) (lf 14967070927) (lf 102263910498362) (lf 972874285662470152))) (node (node (node (lf 1663115) (lf 7674737329858134196246) (lf 1663115) (lf 1663115)) (lf 12349513892) (lf 62129856716849) (lf 117659287601196)) (node (node (lf 819738705199775878) (lf 855780690787549232) (lf 819738705199775878) (lf 819738705199775878)) (lf 1035945575395639430) (lf 3293463) (lf 8633995063081749282874)) (node (lf 1351717) (lf 1744981) (lf 3424627) (lf 963886876543598676)) (node (lf 129205167055019) (lf 7181475939) (lf 1032203) (lf 127552476184584)))) (node (node (node (node (lf 1106053) (lf 118757322309652) (lf 1106053) (lf 1106053)) (lf 96768634421388) (lf 15369781412) (lf 125354526933016)) (node (node (lf 1695889) (lf 792721499911225376) (lf 1695889) (lf 1695889)) (lf 105015911211163) (lf 8121147447) (lf 117659824472116)) (node (node (lf 120407060603027) (lf 14497022020) (lf 120407060603027) (lf 120407060603027)) (lf 1495239061920104516) (lf 3424565) (lf 128657088397396)) (node (lf 125905692565637) (lf 135804250415303) (lf 117656804573195) (lf 74771354255368))) (node (node (node (lf 2483134469) (lf 999907975236206612) (lf 2483134469) (lf 2483134469)) (lf 8781505959783715651750) (lf 9076870067985174806694) (lf 94568469331996)) (node (node (lf 11879456909) (lf 1044943975939096608) (lf 11879456909) (lf 11879456909)) (lf 11732412989545260630046) (lf 1720444884563640382) (lf 126456051843126)) (node (node (lf 10537353356) (lf 7674755366246876266558) (lf 10537353356) (lf 10537353356)) (lf 13893198023) (lf 3359067) (lf 14630764634)) (node (lf 15637815463) (lf 1558297154224275482) (lf 10470121500) (lf 7674566185375712411656))) (node (node (node (lf 1122313) (lf 101165136642070) (lf 1122313) (lf 1122313)) (lf 12282388627) (lf 1957999) (lf 8634103132980131954716)) (node (node (lf 46730922074117) (lf 891803990382641190) (lf 46730922074117) (lf 46730922074117)) (lf 6778691653) (lf 3293449) (lf 100064014762038)) (node (node (lf 88521156264080) (lf 122060286967876) (lf 88521156264080) (lf 88521156264080)) (lf 6107619411) (lf 3359083) (lf 954875279242330188)) (node (lf 1044936280432214152) (lf 1827033) (lf 14362402902) (lf 936849886690279432))) (node (node (node (lf 86321394720901) (lf 972891878788300822) (lf 86321394720901) (lf 86321394720901)) (lf 34638307581975) (lf 202317723467824) (lf 128654404042796)) (node (node (lf 963870385950048390) (lf 1044939578966261808) (lf 963870385950048390) (lf 963870385950048390)) (lf 5436399625) (lf 3244321) (lf 954865383100809274)) (node (lf 10773132750418740527108) (lf 1531270608053633044) (lf 3424633) (lf 1053958869493825620)) (node (lf 8633913990596238000266) (lf 15504023779) (lf 128652189565034) (lf 1044943974328483848)))) (node (node (node (node (lf 1204359) (lf 891800691847462932) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 13208400242012121219142) (lf 10201530392)) (node (node (lf 1695879) (lf 855771894694527008) (lf 1695879) (lf 1695879)) (lf 104466155389082) (lf 7986798679) (lf 128654940913716)) (node (node (lf 981870491076804746) (lf 127556637884486) (lf 981870491076804746) (lf 981870491076804746)) (lf 114362968260748) (lf 3309887) (lf 119861129461846)) (node (lf 10846928735012479320070) (lf 9076798002144061571222) (lf 918817895927611416) (lf 999873890375335944))) (node (node (node (lf 11074084997) (lf 15571025940) (lf 11074084997) (lf 11074084997)) (lf 11879702701) (lf 61030076604459) (lf 102265050841116)) (node (node (lf 14027071633) (lf 118759605174308) (lf 14027071633) (lf 14027071633)) (lf 12819284142) (lf 3195139) (lf 12214845494)) (node (node (lf 6375612447) (lf 8191291221909447508030) (lf 6375612447) (lf 6375612447)) (lf 16040714439) (lf 3490139) (lf 15301804132)) (node (lf 12416491657) (lf 122060489179290) (lf 94567329103916) (lf 828753600028393480))) (node (node (node (lf 684626317392527492) (lf 127555698081814) (lf 684626317392527492) (lf 684626317392527492)) (lf 3557187621) (lf 69826438324327) (lf 98967589650476)) (node (node (lf 1237015) (lf 972886382303821862) (lf 1237015) (lf 1237015)) (lf 6912860231) (lf 3244303) (lf 117660227125306)) (node (node (lf 3422871587) (lf 972891882009526342) (lf 3422871587) (lf 3422871587)) (lf 14698586323) (lf 3506539) (lf 1026932873280389196)) (node (lf 90068884478223274941366282) (lf 1826977) (lf 14630871130) (lf 855758700554993672))) (node (node (node (lf 95118293049477) (lf 101165405077530) (lf 95118293049477) (lf 95118293049477)) (lf 9076653869361651925158) (lf 679987) (lf 7822338316140471222316)) (node (node (lf 18143619768329) (lf 999895880608284720) (lf 18143619768329) (lf 18143619768329)) (lf 58829979623499) (lf 3309861) (lf 116561923440716)) (node (lf 12148056227) (lf 14497259730) (lf 3539321) (lf 1035945570495938646)) (node (lf 3288703019) (lf 15772475619) (lf 8633778871607937433624) (lf 999917873659625480)))) (node (node (node (node (lf 1597579) (lf 14497021972) (lf 1597579) (lf 1597579)) (lf 12819243183) (lf 131407277777095) (lf 8634031073187070640152)) (node (node (lf 3288473613) (lf 8781505950983259668512) (lf 3288473613) (lf 3288473613)) (lf 483357) (lf 16577781943) (lf 963869284760207412)) (node (node (lf 18143888236565) (lf 891817184522174526) (lf 18143888236565) (lf 18143888236565)) (lf 5436465223) (lf 3391821) (lf 14362214486)) (node (lf 12282355879) (lf 14564384981) (lf 1026904286984699928) (lf 7305586267904576503816))) (node (node (node (lf 73735) (lf 828750302432985110) (lf 73735) (lf 73735)) (lf 3691421747) (lf 1630361895557480490) (lf 117658213859356)) (node (node (lf 12013756563) (lf 7674737337554715590692) (lf 12013756563) (lf 12013756563)) (lf 15235342531) (lf 3482023) (lf 8634031089679745056822)) (node (node (lf 4228112407) (lf 1071975471321563198) (lf 4228112407) (lf 4228112407)) (lf 7583965263) (lf 3514795) (lf 15436021862)) (node (lf 15637881009) (lf 69825364451407) (lf 12214255623) (lf 972868788104249352))) (node (node (node (lf 614411) (lf 1044939577221431318) (lf 614411) (lf 614411)) (lf 101716973740197) (lf 131407344877774) (lf 819749697698054188)) (node (node (lf 84023517546408279781031942) (lf 1044939578563608618) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 127008023044291) (lf 3162391) (lf 128655343566906)) (node (node (lf 11476983971) (lf 127557846040656) (lf 11476983971) (lf 11476983971)) (lf 14430134467) (lf 3457393) (lf 112158642667596)) (node (lf 129204227498147) (lf 1712289) (lf 15704342535) (lf 1044939576281907208))) (node (node (node (lf 6346382602072256233604) (lf 118757591121946) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 101717107974297) (lf 2023603) (lf 1026915280557473836)) (node (node (lf 101715094462601) (lf 104465953226814) (lf 101715094462601) (lf 101715094462601)) (lf 129207314784459) (lf 3309863) (lf 126457528238156)) (node (lf 12148121765) (lf 52232641372183) (lf 3359103) (lf 126451891175526)) (node (lf 26941055082509) (lf 15772442787) (lf 774702706844860440) (lf 7305604284502109274124))))) (node (node (node (node (node (lf 286731) (lf 101165136265236) (lf 286731) (lf 286731)) (lf 96768634470564) (lf 195719848296484) (lf 837753101628162072)) (node (node (lf 81605370723245044590002182) (lf 7305658338692754096160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11584834533905444192282) (lf 8523817079) (lf 102266661453876)) (node (node (lf 972878685320454294) (lf 108863999754308) (lf 972878685320454294) (lf 972878685320454294)) (lf 8634058124478226456714) (lf 3211569) (lf 117661971955796)) (node (lf 15369281669) (lf 119311441748167) (lf 83571943604235) (lf 972854494452875272))) (node (node (node (lf 1089541) (lf 114354578554900) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 9076870068535266394310) (lf 1053925883742339096)) (node (node (lf 5436219409) (lf 7453376406470775062560) (lf 5436219409) (lf 5436219409)) (lf 69823216705591) (lf 3080313) (lf 117659958689846)) (node (node (lf 88521223397517) (lf 7674737351848366751806) (lf 88521223397517) (lf 88521223397517)) (lf 14027448523) (lf 3473749) (lf 128657491050586)) (node (lf 11208532105) (lf 1794139) (lf 837755301926486044) (lf 828750301493461000))) (node (node (node (lf 1237127) (lf 7305658333195195957270) (lf 1237127) (lf 1237127)) (lf 12148170899) (lf 130857655943338) (lf 10469900316)) (node (node (lf 29139004497941) (lf 7674701309857208188966) (lf 29139004497941) (lf 29139004497941)) (lf 6778560579) (lf 3211529) (lf 1053942376416755766)) (node (node (lf 1297054836503805968) (lf 118761215098948) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1728595) (lf 3506533) (lf 983152)) (node (lf 1044931881714614408) (lf 122610245099727) (lf 13690830855) (lf 855785093397463048))) (node (node (node (lf 1155085) (lf 972886381230080022) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 202317723713616) (lf 119858310889516)) (node (node (lf 963853893275631750) (lf 7305766433879904206896) (lf 963853893275631750) (lf 963853893275631750)) (lf 1035945575865442438) (lf 3326231) (lf 918836586081779770)) (node (lf 55528894275619) (lf 46734814781461) (lf 3252619) (lf 981901274516242516)) (node (lf 129205167022243) (lf 6778806339) (lf 117656804786262) (lf 7674737322161552801800)))) (node (node (node (node (lf 1204357) (lf 127553415331860) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 15571132580) (lf 126454038577176)) (node (node (lf 1433739) (lf 7305703374689027883040) (lf 1433739) (lf 1433739)) (lf 102816351084699) (lf 8523800679) (lf 119858847760436)) (node (node (lf 120409073885339) (lf 122058139484228) (lf 120409073885339) (lf 120409073885339)) (lf 1495239061920055308) (lf 3359031) (lf 14227996756)) (node (lf 8412526040113556504708) (lf 119311441649815) (lf 702645106632753159) (lf 891787497707831304))) (node (node (node (lf 4630683653) (lf 118761215098900) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 15638257893) (lf 98966515908636)) (node (node (lf 14026940557) (lf 6272640672762163413028) (lf 14026940557) (lf 14026940557)) (lf 105015911309487) (lf 1720444884563509310) (lf 128655075131446)) (node (node (lf 10738704524) (lf 972888582937722942) (lf 10738704524) (lf 10738704524)) (lf 14966972619) (lf 3391835) (lf 126459138850916)) (node (lf 12416508041) (lf 1558295504352788506) (lf 954848891969896476) (lf 972865489569316872))) (node (node (node (lf 1677860873) (lf 891813891356016662) (lf 1677860873) (lf 1677860873)) (lf 12550824099) (lf 62129856929895) (lf 1026906485001322524)) (node (node (lf 46732801155093) (lf 936839987327434790) (lf 46732801155093) (lf 46732801155093)) (lf 55531042086981) (lf 3195149) (lf 100064014827574)) (node (node (lf 2617548835) (lf 15571025988) (lf 2617548835) (lf 2617548835)) (lf 5839151171) (lf 3391851) (lf 8412679180088710447180)) (node (lf 1400875) (lf 14967054497) (lf 14362001419) (lf 118759604944904))) (node (node (node (lf 95117487743109) (lf 127557845565462) (lf 95117487743109) (lf 95117487743109)) (lf 11437512784544503578646) (lf 974947) (lf 11543642156)) (node (node (lf 1253401) (lf 891809487940780080) (lf 1253401) (lf 1253401)) (lf 5436383241) (lf 3277089) (lf 1026922977138868282)) (node (lf 10773348927599370608674) (lf 1531270608053633044) (lf 3449251) (lf 116556286525524)) (node (lf 8633913991695749628042) (lf 15772459235) (lf 9329115248) (lf 972888579313844232)))) (node (node (node (node (lf 1335431) (lf 118757993480212) (lf 1335431) (lf 1335431)) (lf 3154468903) (lf 13208400242012121219110) (lf 10201579544)) (node (node (lf 1695919) (lf 7305766425083811184672) (lf 1695919) (lf 1695919)) (lf 102816283967642) (lf 7986798647) (lf 12080513076)) (node (node (lf 981886983818403978) (lf 118761215950928) (lf 981886983818403978) (lf 981886983818403978)) (lf 114362968260748) (lf 3350935) (lf 125358687682646)) (node (lf 10847144907794593103878) (lf 9076770979996205891734) (lf 954846692946640920) (lf 127552475791368))) (node (node (node (lf 11074117765) (lf 130857453862932) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 1630363545429098570) (lf 7822257242551085383708)) (node (node (lf 14027202705) (lf 855774093717782564) (lf 14027202705) (lf 14027202705)) (lf 4765294659) (lf 3260675) (lf 7822338321638029361206)) (node (node (lf 2080595991) (lf 1044949475510583358) (lf 2080595991) (lf 2080595991)) (lf 16040845519) (lf 3277151) (lf 15301853284)) (node (lf 15637880997) (lf 120410617757850) (lf 12080021511) (lf 747672309497905160))) (node (node (node (lf 106507) (lf 855766397136388118) (lf 106507) (lf 106507)) (lf 29140480991253) (lf 61030076833839) (lf 8633886968994110799916)) (node (node (lf 47832447000599) (lf 972891879862042662) (lf 47832447000599) (lf 47832447000599)) (lf 6912925767) (lf 3260687) (lf 119859250413626)) (node (node (lf 6644097059) (lf 1044949476047454278) (lf 6644097059) (lf 6644097059)) (lf 14295916739) (lf 3285391) (lf 1053954471044661324)) (node (lf 102816082665643) (lf 1777873) (lf 15301640203) (lf 7305766411889671651336))) (node (node (node (lf 112710479093893) (lf 7674701303260138422298) (lf 112710479093893) (lf 112710479093893)) (lf 9076626847213796245654) (lf 1666396739890462770) (lf 8412670155297269645356)) (node (node (lf 18143619751945) (lf 7674737344151785357360) (lf 18143619751945) (lf 18143619751945)) (lf 120410416455883) (lf 3162407) (lf 117661435084876)) (node (lf 15369281699) (lf 1745106) (lf 3187075) (lf 117656200872022)) (node (lf 26941055131661) (lf 15504007363) (lf 702645112269930520) (lf 127557845450760)))) (node (node (node (node (lf 1335443) (lf 104458168549396) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 135805324288199) (lf 954846691940007960)) (node (node (lf 2214731785) (lf 891800691847757856) (lf 2214731785) (lf 2214731785)) (lf 434221) (lf 16577650871) (lf 102266795671606)) (node (node (lf 15944730714125) (lf 936853181466968126) (lf 15944730714125) (lf 15944730714125)) (lf 6376005711) (lf 3457357) (lf 14362280022)) (node (lf 15503581351) (lf 119311441764505) (lf 1035911486239457304) (lf 7674521149379438624776))) (node (node (node (lf 188423) (lf 7305631311597431685142) (lf 188423) (lf 188423)) (lf 3959873587) (lf 131407411962027) (lf 119857237147676)) (node (node (lf 14161240211) (lf 972891879727824932) (lf 14161240211) (lf 14161240211)) (lf 14161633475) (lf 3514795) (lf 8486466144289054965814)) (node (node (lf 6375596055) (lf 1071984267414585406) (lf 6375596055) (lf 6375596055)) (lf 7583965261) (lf 3375461) (lf 15436071014)) (node (lf 15637815433) (lf 69825364451359) (lf 12214255627) (lf 7010555456314998652936))) (node (node (node (lf 1155211) (lf 891795194289618966) (lf 1155211) (lf 1155211)) (lf 101167217918116) (lf 131407344877742) (lf 102266124582956)) (node (node (lf 100615582834835) (lf 8781505956480817807402) (lf 100615582834835) (lf 100615582834835)) (lf 127008023109831) (lf 3211543) (lf 12483166266)) (node (node (lf 12013887651) (lf 1071975472529522768) (lf 12013887651) (lf 12013887651)) (lf 14430134419) (lf 3482023) (lf 112158642733132)) (node (lf 129205167038635) (lf 122060287901856) (lf 15704342539) (lf 8781505937789120135176))) (node (node (node (lf 7526974222789667537028) (lf 7674737332057157451802) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12416639129) (lf 1859795) (lf 94566456623148)) (node (node (lf 119307817394313) (lf 891817192172601406) (lf 119307817394313) (lf 119307817394313)) (lf 129207314800843) (lf 3162411) (lf 128656551526476)) (node (lf 11611185285) (lf 65426780905495) (lf 3383707) (lf 126452293894246)) (node (lf 97318390292621) (lf 1876069) (lf 98966247473176) (lf 7305631306099873546252))))) (node (node (node (node (node (lf 286739) (lf 82467935666196) (lf 286739) (lf 286739)) (lf 96768634470540) (lf 15571132642) (lf 112160387203096)) (node (node (lf 1187975) (lf 7305676353091263610912) (lf 1187975) (lf 1187975)) (lf 105015911276715) (lf 8121147495) (lf 112162266251316)) (node (node (lf 1269787) (lf 111063023042628) (lf 1269787) (lf 1269787)) (lf 8634058123378647646346) (lf 3309873) (lf 125358553464916)) (node (lf 99517413499013) (lf 122610110881991) (lf 1105931) (lf 101164196724744))) (node (node (node (lf 1409359877) (lf 936857579513495572) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 9076870068535266394278) (lf 83570937692184)) (node (node (lf 9731940489) (lf 7674737335355692335136) (lf 9731940489) (lf 9731940489)) (lf 69823216672815) (lf 69826438225983) (lf 119858981978166)) (node (node (lf 10738704538) (lf 972886383914434622) (lf 10738704538) (lf 10738704538)) (lf 14027448519) (lf 3490133) (lf 14630649946)) (node (lf 15637733541) (lf 52232909840411) (lf 10469212167) (lf 720650711733633032))) (node (node (node (lf 1368199) (lf 7305703369191469744150) (lf 1368199) (lf 1368199)) (lf 12550856883) (lf 129207784521898) (lf 10469965852)) (node (node (lf 46731190542357) (lf 972881984257245222) (lf 46731190542357) (lf 46731190542357)) (lf 5704884293) (lf 3227913) (lf 1053942376819408950)) (node (node (lf 10805813401) (lf 999913472794427460) (lf 10805813401) (lf 10805813401)) (lf 5839167571) (lf 3359079) (lf 1032304)) (node (lf 1044936279761125512) (lf 122610177982670) (lf 14227767303) (lf 101164197117960))) (node (node (node (lf 80999653353768227677749252) (lf 8191246163922941165590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34638307680295) (lf 202317723713584) (lf 125355869110316)) (node (node (lf 7896026202252887867526) (lf 7674701315354766327856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 5436399685) (lf 3490073) (lf 8412670162993851039802)) (node (lf 55528894341157) (lf 186922681647172) (lf 3375481) (lf 1026937271326900308)) (node (lf 6862972516324592599178) (lf 7181492323) (lf 117656804851798) (lf 972886380290555912)))) (node (node (node (node (lf 1335429) (lf 101165807435796) (lf 1335429) (lf 1335429)) (lf 3288719403) (lf 1892455) (lf 128653061865496)) (node (node (lf 1695883) (lf 101165807730720) (lf 1695883) (lf 1695883)) (lf 104466155454634) (lf 8523800663) (lf 125356405981236)) (node (node (lf 120409073868947) (lf 936857586492899398) (lf 120409073868947) (lf 120409073868947)) (lf 114912724082829) (lf 3522871) (lf 14228062292)) (node (lf 1368103) (lf 9076798002144061571270) (lf 702645113813434392) (lf 936823494652624904))) (node (node (node (lf 4630814725) (lf 999913472794427412) (lf 4630814725) (lf 4630814725)) (lf 62125695672337) (lf 15638249700) (lf 100066027552796)) (node (node (lf 10805715081) (lf 891813892295540772) (lf 10805715081) (lf 10805715081)) (lf 12819316918) (lf 1720444884026638398) (lf 12214730806)) (node (node (lf 2214846487) (lf 1044946176975650878) (lf 2214846487) (lf 2214846487)) (lf 16040714443) (lf 3440987) (lf 128658162139236)) (node (lf 15637880999) (lf 122060489244874) (lf 11543085063) (lf 1044923083607244808))) (node (node (node (lf 9739988966106397196292) (lf 936849887629803542) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12550824083) (lf 69826572574827) (lf 85770363666460)) (node (node (lf 46732801187861) (lf 999890383050145830) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 3293453) (lf 112162668904506)) (node (node (lf 2885984291) (lf 130856380121156) (lf 2885984291) (lf 2885984291)) (lf 5839151123) (lf 3441003) (lf 8634040108973627719756)) (node (lf 58827831877675) (lf 1827025) (lf 14362435670) (lf 999900281473581064))) (node (node (node (lf 95118293082253) (lf 1071984264730230806) (lf 95118293082253) (lf 95118293082253)) (lf 11437512780695877238806) (lf 974931) (lf 11543707692)) (node (node (lf 18143619768341) (lf 936845484885573680) (lf 18143619768341) (lf 18143619768341)) (lf 180325276221448) (lf 3178789) (lf 1026922977675739194)) (node (lf 88255274414894044026257412) (lf 186922681532436) (lf 3473785) (lf 116556689244244)) (node (lf 1417261) (lf 15369789635) (lf 9329164408) (lf 972891877848776712)))) (node (node (node (node (lf 1204363) (lf 127554086502420) (lf 1204363) (lf 1204363)) (lf 4228243495) (lf 13208400238163494748198) (lf 8633995044390051610648)) (node (node (lf 927837190414745734) (lf 7674701306558673305632) (lf 927837190414745734) (lf 927837190414745734)) (lf 483381) (lf 7986667575) (lf 12080578612)) (node (node (lf 981886983751221386) (lf 15571026104) (lf 981886983751221386) (lf 981886983751221386)) (lf 13758972044) (lf 3342663) (lf 126458199326806)) (node (lf 12282290339) (lf 9076798002144061472918) (lf 963853892201398296) (lf 828744803935240200))) (node (node (node (lf 90169349832837) (lf 7010456384819777716246) (lf 90169349832837) (lf 90169349832837)) (lf 97318457409680) (lf 1630363545429098538) (lf 112160655638556)) (node (node (lf 1543675923) (lf 972881984123027492) (lf 1543675923) (lf 1543675923)) (lf 13624729795) (lf 3293443) (lf 8633995060882726027318)) (node (node (lf 4228112411) (lf 8781587032269226901566) (lf 4228112411) (lf 4228112411)) (lf 8781650092566125297862) (lf 3318163) (lf 128658296356966)) (node (lf 15637717129) (lf 1826911) (lf 12080021515) (lf 7305658325498614562824))) (node (node (node (lf 221195) (lf 7674701301061115166742) (lf 221195) (lf 221195)) (lf 3557072917) (lf 131407411994831) (lf 6863008545114027376684)) (node (node (lf 84022336846697872777953286) (lf 7305703380186586021930) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 98531217821735768159698950) (lf 3293455) (lf 125356808634426)) (node (node (lf 11476967587) (lf 127557845958726) (lf 11476967587) (lf 11476967587)) (lf 14295916691) (lf 3408241) (lf 1053954471447314508)) (node (lf 129204361732267) (lf 14564335777) (lf 15301959780) (lf 7674701293364533772296))) (node (node (node (lf 112711552835717) (lf 8191210137324945391642) (lf 112711552835717) (lf 112711552835717)) (lf 9076653868811560468630) (lf 2023651) (lf 963864885774172204)) (node (node (lf 1261025489527685140) (lf 972886382974910512) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 129206509478091) (lf 3211559) (lf 119860458373196)) (node (lf 99517413499043) (lf 1769685) (lf 3219847) (lf 1053968764695822438)) (node (lf 3020251173) (lf 15504007331) (lf 94568200896536) (lf 1071984263790706696)))) (node (node (node (node (lf 1597587) (lf 936853181466918932) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 128108608413863) (lf 981868289704280088)) (node (node (lf 3288473609) (lf 936836688792551456) (lf 3288473609) (lf 3288473609)) (lf 434205) (lf 25233924214) (lf 837769594705231926)) (node (node (lf 1946378261) (lf 118760007041086) (lf 1946378261) (lf 1946378261)) (lf 5302214727) (lf 3375445) (lf 14362329174)) (node (lf 15503646887) (lf 14564384921) (lf 83571944390680) (lf 972859992011096072))) (node (node (node (lf 319495) (lf 972865490508840982) (lf 319495) (lf 319495)) (lf 12282405043) (lf 131407411765419) (lf 125354795368476)) (node (node (lf 945853788618670227) (lf 127557845680164) (lf 945853788618670227) (lf 945853788618670227)) (lf 15235375299) (lf 3547567) (lf 963870383869182006)) (node (node (lf 6375858207) (lf 118760543928388) (lf 6375858207) (lf 6375858207)) (lf 14027448525) (lf 3391845) (lf 15704391786)) (node (lf 15637880969) (lf 12913148743045081579550) (lf 12482723851) (lf 792708305771692040))) (node (node (node (lf 1269899) (lf 936831191234412566) (lf 1269899) (lf 1269899)) (lf 12349513906) (lf 131407344681134) (lf 112161729380396)) (node (node (lf 118209782161559) (lf 7674737340853250474026) (lf 118209782161559) (lf 118209782161559)) (lf 963883583311200390) (lf 3227927) (lf 12483231802)) (node (lf 15235113123) (lf 14698569923) (lf 3359091) (lf 8412679184486756958292)) (node (lf 102816082649251) (lf 1859683) (lf 917515) (lf 118756383162376))) (node (node (node (lf 7527046280383705464964) (lf 972886381498515482) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12416622745) (lf 1859763) (lf 6863008549512073887796)) (node (node (lf 119309428072601) (lf 118760007991358) (lf 119309428072601) (lf 119309428072601)) (lf 129207314768067) (lf 3195179) (lf 13691125836)) (node (lf 15369347237) (lf 12618104422856248672278) (lf 3408255) (lf 128650914431082)) (node (lf 95119232770189) (lf 195719848542276) (lf 100065759117336) (lf 1044939576550342668))))))
set_option maxRecDepth 524288 in
private def p16483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26da201c3e3080528b62338a2b897615ba2bdc57b0755108e02483968343108c0d04a2980c2088404b49b38886262a05dc0bb1351140601e89b283a314040e841f583ea289e0a881d089ff0fd424d8482841f083c11884ff03a103ae05c80ea941f0cac5074a25886e288e1518a21839a0a3a2bec2b1051215f246ec1cf089e23724cec2a51339287e03c812c943b0f842004a1b868e0da250cc17b04b9285e1ac83b0942b113c2554a1384420aca508c3c30605283e15b82e0941b14ec2a74a0b815a01fa504c47f0815281e1a98372940b090414a4a038a4214fc1ff847106cd28061a9837493ff0f6409349fd831209824fdc24104c127e603c89f7821a04aa4fac49d073127ce0ee82948873113c21c49f187da11024f7c2fb075d27b608683b093d7088415849e98ad2128a4f3c3f107de008a4f2c353075d278e02d8059087127860a4809693bf077422149dd83ba0a3a43bc241051d055e0ab81e890b3016c02c81389073127c41bc56b0a9d04ee2b584a282730f8c21d413786920eb2002c4d3000a065209ac137026a04e209bc137106e04f443b4137827604dc09f8838827304e409b885893b70fcc22049d98a260aaa1e2c3c506b20eba4ebc0b9022101a609d826b00d127561ac83c1075d04560888115017a0eba4e9c3330581273e03c8128938b0fec4e242bb85760ae424149c7864e0b824dbc35106e113d60a684e309ea064a4dac23f04b925961f684068afb0ac42bcc2b3048e0a52029c0b100a515de230845f0aeb0fcc223455d866a15722b6c3ed088d157e4e381408abb08a423040338066014a2adc229012d1556263803a8aa326d401d454b84520aca2a4c03f0ab50e461c8839285af04bc4e741d3825e26da003c12f000d013e10a81d2807700ec0274193807e064a06cc04105ad035e01e80d880d300f406b405580aa01a22a0c9650c8914ae2b6852a8a7715b42a0451b8af2146a268c57509a112c62ba84b08a6714ec29945278a76149a2a3c55d0aa1150e2ae85488a3b157428e45198aba146229cc55d0a8511d62be84748a6f15f42a545358afa151a28ac5150a7113ce29b84f289e3155429a44ed8aaa13b2259c577096512de2bb84f088eb157c23a4009896e002225ac4b5001112ce2598008896312c4004499180c226424bec04912f90c06031830081070174041407f80ba01fa181c06306050c1e03183068343011c0d041ed80c207b20f3c06103cd07a603081e892f701844bd41eb80c207aa170c04905c1038e02280e281d3011407440eb808a03aa03ec05d00f901ee02e807a8103017404040e7808a039a072c04501c925a602f89688227017c089411180be0442171c04905c50b9602482e485bf012416f4983856e260a4b0c04712c127161fc8022937b027c4e244ff937a13fa4d6c031008626b24e8c0b30685144e29b851280cf015404d81fb0056019a4e7c0b701de035a4e6c0dd017d272e198842a832b00fc0ca44d5853218ca029c04300a5021626a8084939307bc118430580c60c124d9c08513660362184c063061126fe13580028a03131c28049b7807603cc06c44d189a202122adc55b032915862bc856108e913ee15286d489c700ec014804e800f03cc04e8211000700ec271853709f6064c0038003136d138e01d84cb09c626fa28bc5150a2d074602c81d093830a5c36d45118af21442100c05d015608044e049a78692269a25ec4bd0a4d15ee2bf852d8af214b22b5c56d0ad5135e26b80848a4315e429045658afa15ec4d144fd8aea13f227cc56509f1271e27584c78aca131a4e2c03f1389036e01e80851366036a4e2c027009d13362bb84cc938300d403d41d380b200fc0a889c103a613dc2bb84fe938700c409544d389a602124e0c151032926fe027800101ad26f62bb850493770c9404b45078a0e021226fc56509bd26ce26f856509a5141e26a84e101ad12e625c850689b715d426d4989931208c227ac9b309e926e62ba84f4822b017c08a49b781ae013c4dac4db136715d426144d98aee13624d8c4b909f526be2bf854d8af215322adc4fb010a12e426b411780be02e408b450384620214281857509a112ee25d855a935b029c02949ab86720c424d4c05f022d25be242896e8a1f15fc25544bf897e143a4d3c3690a4e128c25ec4bd0ae126764ce84c1898215ea4d2c487093d268e24284ac8a1315e428444c18982159c25149a1847e097a4cfc4850945267624884ac8a1b15f4286439d86a20e741b9499b84fe2666120825e8ac70354136452b8ac611d2291c56d0a45139e25e84e68a3f147c2be852a8a5315f4294499785220a4c12681e88a1715b4285499580e20524094499381aa0dfa4c8c21f03d1263e1a3836682b305640ab8294931b0a4414a806102ae08840f4497f856e25fa4c5c06306560adc184498989ea15d428144e18aaa13824c3c24104b92616047809300450e4624c839100920cac170498380920cac16f40fd88ee11f41c940af815e010c07e805293030874230497f80c60cac1804397872e11e41c8497d864e0b7a4bdc15b03cd25e6250840112ef15a429fc5790a7d25d617983ac92e702f40934971890a10ac225896f894212ac2b3896d8afa15ea4b5c489094525a605e811292cf122c2514965854219b24b1c35506ae008a4b0c15b043e06824afc34b0751) (ReplayFast.packedGroup 6 0x2a0c00989bd0422130c27e84db00d2225402a811900161ff408e8a390222221c14181f48017000c05180070092224402a81191506011c44289bd099612e4108809f010e002c4e4807a80ab0124022883d016e2a0c0238885137a130c26284d9099a027c01380d10236229c44e82c7058622ac02a87fd036a220451e805b0b120c3c452411b80920ce41768830800f000c0518049008e011404e80f5000e046c090812f108a211c4de84c909da0512090c0a3000603d404e80270abd046e00380a3013a000c0138049008a046c091884c8237028c0038003013a009c0918049008a06ec43440c5825e027401388a8800f0314051800301ea02740438049008e0114009800b0232048408d800711a2218c400887d025e01ec08881ef050604cc10081fd1176237c271814d042a0742099c01302220a0c022804910c6011c46888f5028226f44df84c3124a13f451c8a2711bd001e00181210232028c07a809d0092021c023804500160bb40998007109a21143fc886900f607bc0dd8847028226f426584b90461001e05182ed0092011c46580030232028c1768133014601240018007120a0bb402481bb1281001e0a0812f05da03d404e804911da001c4df82650a02246a0a0c0490026084410b821511ca28e446b41338236012443c4123825e22a206cc12f013a22a2062c0c5025e01140248133079e219a062c0a3000603d404e8027018a155427540c58146000c07a809d0282000c05180c5024201241ea8802818b046c08c80f50092004c06c8113018a0f5449f40c5810e002c03e830f00f6011402183cf07aa0ebc0818377090203142ca8261059606242cd40d980920f5443f40a38092010c00180d90fce048c3d4882300860124022879b025e02dc07780d709be13ac27285150026028c0a0811902361e8c08983a507961fa418e83be8133048404c80548247012402183d90fcd036602180490fce010c0248003008a1e6c09180ef01b1048e091804300920de41d183cb0fd216841dc87be8247000c02180490f921f4407f87e50f52028c022879b025e02dc02387b70072048c0a084eb09be0b5c034826511a5048e091800291a714043ea47d187aa010c02487e68f8311f41ba47bf940216623d5c04900861e9e3d387ab05ce1ea23dcc04900861fac3f182e70fe1145e17387b888231efc17387c081b30f643d44093808601243e480450f2e0dec19180930122145c06c840f082211843e8482387aa1f923cec04500861e643c6c2e70f39000e411800307aa010c3c6878e904f28ac232482587aa1ee2411c00307aa208c17688250092209a454c0f30abf157c01d4823904a012441148658ade1292412c2eb05d220941ea8002905b06ec4774829877e145427245cb87ae223a0c9c14d032512f6228841282ab12f41b34003905201144a3800305d221840aa800306f60edc21185ca8007012402388d300920114432882d009223dc4a38049000603cc1ed88a8800708444a3809f02aa04f400189bf04ca0124493850181220aca000c09f0422134428084c3000200ea416c8330376206a414c049128e20a4175882c928f010c3c848f391e6010c3fa48f385d6256a2b2c565133d141625b8504913f043453a4831913a0bac44f482f928e0f5c450482b837623ca3c9c909079224320aac04902aa1e4c3c688268f2701240aa882b079220a20aac15505d61e4c41883d5105d1e4e1e783cb10590556021879300860f2c3c8415382aa054c23a4a8d893e11d42b34a8b87d61022544c47d08ee0e5253cc49914f12a1e174894c90e3243c3fdc2e9121104763fd8871023a1ff23fdc12102361fea542c4a5097a263a541c049008a20f40788812950312142544a7f85f6110253ec079063129ee48287c892bb0f841ff478d80921e3417582ed10451e3602480430f171e34173878a901f0114021880e920b0bac176890490d70124022886b12a609ac20889310a96257253cc049008a0d441ca480f900a203c3c38045008620ee0778796901f011440280430f49201640780f301ea2012407c80f01e220ea406c10d024d033e07980f51019031606280ce9413167416a859684bb282412e4a77819a286a53ac247052116e619982e08b5b0fcc22445a388ae0fcc2124591857e120a298c5470a61163e0728276819f163c2ca80cf0b21031606285a3019a16b2062c0c7018a16e2539c5690a7e0ffa538c2cb14df0f8c1ff427b84f62682536c2c907fd29ae1658a0294d30bec18b4a6785ee0c52532c3d506e1298e122826094c311341f3843494bf01e41034a5d8742281a2bac06300c215d252dc05d00c206241044a5982f6098a52bc06300ba0c5252ac33d08c9294e031805f07652946031805d062d293e2938366949b112c2554a4b854a25ba524c3e3080122b617984349087210c13588ac948f0d241b44a4580c6017c5204563892e158a521c2f3087529061a983b48b83017403082088ae705ec10444bf891615ca136c4bf04d915ce13684a3097f12fc2b945ab82be170414d85aa8253017402f81470251057e02e805f025505760ae815f090528fe241815f052928f601f814d0961134e10b813f09a528ee0a6816a94730a2c0884a37891a12aa48ac90b05da245251ac33305c915962b2856694671014518c9770941108e0228422945f0d644f649b78736)) (q (ReplayFast.packedGroup 6 0xa743304597893602722cac29d0cd5164e15086528b17067c215458989121c7a2c3c3250605161615b832b060515e608985788abf0d24390455580ee081a05ec2bd017a26141844551864a0dc41aa83530611147e24c842a8a33258c1b9451786120c9418c451592c60dd2283c54f0a7629ba280c9a9025513f634482970da113d614b86de89db0a5c36a44eb84760962274c147143d139606689a689c70c2415f82b489c30424095438f89320e3a26fc3e7090e2a3226ec5270a89136e243883914c1132e265869685a71304169858089b30e7c1c744d388a225ba268c47306d11336216840689970a7c32344bd897a1a52264c32f08bd131e2b484a4897312e434c44c58546041c14844c3820e0a8c2958239052113062468451095107460e88692897b0a7c32244b9853e19221aec35d09050d9e1a481370a3e0d9a25bc35d01c227d225ac2cb140615a222ec29f0c5d116e48a87cc884701e4095441185aa104a1e4c44f00750df64cf849f09121a6a1b2c2cb131d0c8e2938571133d0c7e216840885df113c4b742d78a8e160c25542d38ad6267a168c451146d0ad60bf840a84e72834200421f859628ca0c6c1f503190856344829f0c71056e0ad821f03d9080614b829f0c6907d614f81d3852e18ca0e8c29f0c850686111845e831b18b414d868482ab12444ce4145891a12f20a1c03f09a50126244804880270ce40094141950e255a014c029147504f611381a0825f087c4bd411d823a04bc03f4133806a0632097c00f002207a404a8302824704341d94121821a0ec42408294823b022404581e900420c0a08dc3350223088c04b40ff852e16fa06dc29d0b6102860868044813b091c139408788fe10a2040c241052101a6056808080ab1b4414d863880930d1c1c0404789261224247877c80270bac009404586a60ec2021c3f7004500ee24280da8073106c2dc402d82b62642013c3f905f21102005c45b012a1172003c1dd0409001625b84f68007121c1f08a730941000602280070002000c00282e910c1001602280430f3d000e1ea8007000201143ce82e905d6217a000c007009200ec01682e905d600040018831079a20bc09e80548007002c003802d05d20bac0008949008e233400180f100720014416400180760f5c0508003005a03c42c2800705d2009c01d80b70016011c01c83c9000204bc02a88cf000a027202ac003005a03c400382e9014200ec05b832306f6015404384e50b2a14542cf8099077d000602380391142220c451813d06460dec0dd8001111500b6001803b005a03bc1ea83d90f5500b6050859f014200ec0038049008e00b42cb8a0907460dec1be8375093e11e423e8567085625b422584a90b4100b60508003016e001c4db8595094a15a4290802d05ce0c6c0768379008616641e087e1027a20a402a402d80760284252856f0a32159c00189b70b2a161405b8007008e010c01c82ef056a00b41b285a1090a20944b68153096a138402a8069095903b61a4836681b7130425440d7945a127a051c9b10329028601d83d5000e028c0218111082200ec005800301b6084407f87ab014203fc3d580ed025e02dc01c8587028613ac27484df09a20b4406b4111814600ec00583d503761ee206dc0470086145c3da40a38076002c07f80ed000e000c17480a301b6228c08881bb111504460238883016e26f426184db00aa0f2445040db8146001c174800301da00ec005803901b6001401380ed016e0f2404ec09d0aa20154415895081b7028c00382e90006009c076803b016e011c1e480db00aa233a06dc09d0aa1028e00380030076002c07f80ed0146036c17582e9008e233206dc2e905d600e4002882d05d603461748948800b04bc04e80b7137a084426184c709b626e40e982d505a20012051c2e9009220c204cc4a50692055201dc0030016001c023803b05d603c404c88f311aa06ec47c809f137a084426189b9036a22f427a814d04ca21ac0ca4099800e000c01d80f1008601141ed810301320f3c00382e9129502661db837b0846165a01dc003016e001c0228043014600ec3d68103025e034418d82d305a20c7c3f7859d0b2e035c3f68a7909ba165426687df058e00b42c98099061e1e12068c0a30086000c022803b02061eb402387bb00160344132826b0a021f62068c585025e010c05b803901b6141c05080d081b7011c02187bb042203463e181bb0fe9028e021800301de1eb401dc3db000e010c3f7831b11e6011c3dd8003016e002c0dd83d30f86108c3f98211014a04f41bd85e50b16179c2f4846301b609ac4b7400b8006010c005803b014603c43e640a380760114428403b80160f64407400b800e010c005803b0f96024e17387c6810f26dc1d085968077010c00580470f66001c3e387cd056a00ec27283c901261f3a01dc04300161f341eb80430016000c0228797016e1e9409780d706f2010c022800b0f2e001c08085970f9a0dec1e487ce8017002c04e800705d200ec2e5890a8077012400382eb10e1002e0018027001600ea02ac13d06f6035a005c4c309b6001c17582e9000601144858909109602dc1eb8793111e0dec0e940078146012400383db07b2002a009c94105da2552005c93f05da254a003c049000e2244005888d037622aa005c00300920114003883d016e011c44288910146) (ReplayFast.packedGroup 6 0x217653182610486008a412c0790629208e0a383dc8f331b4415286a28dab1b541dc86d28aff12142bf477380de04b2365c36107611a0e34683b90d15163e243877286fb1a04152868484e70fb415a4221844228520efc15710ed059e42f879905d6217208ec0e30729003e08e88cd001d04e6356860f01aa1c6205ec3e314d9024617480f8801f047400783768033121424586ca802b03ac093400f90fa024408e839b002a003c2e587ab0179003e43e811d01220e6c00a837d0ad21eac007810706ea0d144114015823a0e6c43e80910032172c00a80bd87c609cc25288d10ace059c4b686710cda198c1dc87e8803304741d0839b10fa024400c85cb06ea11e42c782a31049006604885cb10fa0474048839b0d06127c2b4854d0a7e005400c8a4902c60dd423e83d507b20c443d9812705e202f409c8a210caa0acc112809503bd10ee0e6843a910304341da487d812216823d5c353021a1eac010887c802b043405082910f560a544ca83c3002a28a243ec0a10d7f28441da443b85e210ea32ac089056515161f184348953072401981c281230474120809083ef0ee435f411d83ee090408e85ca877f0354428411d877e07dc1238241047204742548655113a0d2414e83e30d02122c54643bf877e07da25ac21b05650886511889083ef047425a81f710fa172c110829d0a8a1a3243ec6890e1619840b384dc896b07dc08e810d05220a8c44585cb05de179a0fbc11d10fa07dc44042738e561c94393844f12de267c151856911a60a3a0fbc1f70e8e22ec39f41f783ee1d0c25a899e83ef07dc139867083ef07dc2a2872a8e270d241a3871291031c2c330870d03ee1c4235fc34b1325047608e82410b4112a6240810d13da10461e98126877f09042cc4367889a10420fcc3c1145d047608e81f90e810bd61df80ec83f31c3c44781f884431514332411d84421c3c08e87290e020d9c3a0411d8e82043414a81cd0f56008414882a30e1e04741db83c306060ed41a28749095e113c440875884431d043a482210e521d14227871d091e12a2110c10d05220a5411082f48aff123c24886be8af70ab417a44a9877215ec25481070afe234c14a457b891e0ee41a5857b09510bd600c810d0f56265400a809705ea0f0c091476386920d2c3b148d586820cfc04b45318a6225d2447c10d06b2223a466c48106e91ff624c848300870fd4021458f8ffa0a3c016858e911f223c24e88cc898b0434148427387c6121413943ab87720eaa0fbc44f03ed0eae2b485670a5a25b426283aa91a707342a6889091a3155c20048cf8426029428148cd821a219a048c26104be1ff40b9818104f20244465c35506e922f60b98181004522ee242886590ca127a455c23b092214aa32ac6550cd6199432c83e306921a6a32ac6550ca222a64b388658ad214fc53845578a7221920fcc5450e5107de0fc85570a7e153452481f71121229e283889089bb1374252469b89161a6a452c25709e3127c26ec977149109ce1398978880714fc1398a48877f13742014085810a13c41df48a3891e0d2c1dc857b09591ff600e87fc914301d409644af912226bc257467d853a19f2139c16304c107e61f1846703e607e413988909117222c34a489d853a1a3244ac34506e90b5e16b889187c610da007c7ab001e02a2447ca3f0f550476086811d0765223616580ec91170a74336454585960d242a24887826e2216298843491070434520475f8b3e1a3a35cc5e90d19172e2ca869286cf0bcc16680ed06ce149408385470b960a5230cc6b90c3203543af4881859a1512185c33d061521f6086887c90ff0bc4530487d931a098243cc2a3039a21da438c2f1135521ae1ad848290d3113c3e341e985e20c42048c2410032008c0f48091056621da433c29514260a42430c44f092212a2196c32d0605212e163898e908f0edc51748458f7e28ac4d2483d858e03b2054c127025602a403f4839869225d2418c0010ff116662cc868890031fe414741df802a05840ef809683d307a4400401980be00643d546c3890a122c24386c2905f0fc40ba840a905b09040c1826090570f9c22684368d07122c2448682905310a4212819d08bd209e19e882683d302440f448258d2a0bbc34c48238a5a1a4c34389750d19203e148829300c21fe2401c05f00c20a4a400c7f900461ff608487aa8ff3093412780228fe71abc3568a610d551fb624584890d49145e28b83168fd3113c54047e587ce114c5128a368fc3113c23247d18936067c1f5842d084d04ee09d85588f9f120414747c987722a023e3ca2d133d1f0e1f584cc8f7f114423247bb8852109c19982de8f730ee425447b7820e0eb2363c48509161b1a3dac0e307311ece03a83188f570a54148822103d11ea614e86688f4711fc147479d848e0ab4147479787c614fc53644c5898a268a2cdc4530b3626bc51b479385660a3a316ca3114dd1676165854594e2293c2a245938b260a7c2ce45938b2618b23c2c453091a12a234dc23b151918d61668a028b2f067c2cb45e9853a19922f3c6990bcb0a743384579822615e414945cb839a04e22dcc2d50b72128a29ac5350acd16e62b78543082516c61f0848712f1125611d849508e91686337829d0d2d167e14e86668b3b0a743154083806a020a2c8c2bd0b21166e1f384530869047608e89f68b33))) (q (q (ReplayFast.packedGroup 6 0x27bc091847d022923064608a06822b0bec515811507650d86000836112ae008a4e2c0011389043e037810e904f209c24f436787ce0d9a54dc18904152a1e1a38a869533233413047eb8fd60982547c17b13f52726243844d01ad269603c820a91830f34406485191822142262c241098925561ba848104bd04ee19c813a8fe307744f9829308fe091c2a589de81a30d4c4b4401380261fc40688954927b1ddc49e47eb89020dca3f1c1a71391004e00987e30fd524be0638a1a91b724f4497843311b5223e02f80968b1f163c447436186c20d7c0114995889e24ea0f8c4a10ad2153406b81f1086d20de243844d134a20ac2d880d70ade265425d80a508c90cbe516832f13bd206654786868f8b20643e2410f83ba081a05fc10f06c202fa08dc061023520ae4d2883710551afe35f80fc952f10bc48b4a95930610aa549c2fd15251fe615787f910cd2a4e1e183b28f070adc18847778eee1e0a544c48106aa0d5c45e8260884f11ec23f84269077076c1fd883a939b092c4e64841865e0c0235fc6bf151118ce42086328643015c1d3832101092a460b8817d0045210632482a50c5d205e40b87af10810e461ac8391075d2a3e14f863687230d6450b89d707210e2e1c58734951b11ec24087ee94f711fc23d848102ba056c4ce8426892f15fc24b86cc932f200c4cb4a3f891a2a32509c48714250c0e00e83029347126451f493f83de268a3efc27f14b107861fb81e0865b126419641a1865e0682181c00d060507de24781f6808f121402341118882111c19981108ef71f7c3bd893e921f29ec4874a7388ee11fc53949b9859a26e22aac28d0aaa1fe24c4c23d0ac5254e19a845e8eff0b9c3bf47e78bfe172a3bfc3e108251dee3f389528eef1ddc3bd84530efd1dde22784510eed1e0e3be8783089a1e0204dc1fb01362622546c3e708a610521e2c3c505fa025a298c4470882088c230443585e614c421a4a87847a1582526c3df08da29342214389871203a226ac4d50c550b7e15d82de829702240a54a83889e2242540c035025529e60e7882a94ef279c0c4840a94e70aec1714a63913a120a530c02103ce07ac1118026949f09fc1314a4b83ba0822520c2cd07fd03de25280f709ce15c251fc3f505b6109251ec17b134d28ee0c389fa8fcf1f7c17687e6947309144fe4a31889a11921d5c34b075528be2278a5484db0a9411e80d504d9005600a8100945b07742234a2b85f6111a30ac0ad00f517fe0bf831e8b0f17fc30a82a50c050c3e1878a0b0022161a513c00b08c20cbc2234a25941e11023f7c15d03d90ae615c8374809f07c402747df8fde1f7c17589448fdf0b9c17487ee9347283414c868490ef21dc39a89a300061d2243bc8771346000c1c5c6a9054a1b5a1c2c38b070a120a511c6590cba0a943384a2190ee1d22360c9670d81284e1f0841694230d2c1d44a0d853a0a5c32e47e385d60b9c3f149a184f226822b9c05d00c215ca442c0a513290ea6179888507512816046806100be1b2c50245ad80c601842d64a0988f611fc21245778aee111240cc0f1103128161598292810f11ec04346cb848e1b2a4fbc06300c2111a4fac06100be28122b6c4890c59086e10d809689c70184031856c80fb07740038209015601f2192ca7d11ee0c944fc84e293db05ec10249e9836204024e4c42b085d26fe29f8404937b0c3c0568325068526ee1f98442921308b448449b9940627a24dac1d90529223e447802282470bec09149b18cd21cdc0e786d8874319c433482d10cd9029e1d08376806300c405349ab889e10da114c3350451269e13c89b493471cf436c82a50d55267611181ec89e70c9c172447388e60e0209dc13b08d5133e27984ce845308a422f41e188b2078422141158516045205ac0b5068526560a781f1041d02e605c80e4863f0fac18f4993935a07024c8c2fb076925ee2908a7686d308b4235432d87ea0b6c2144323868e0c8c1b442bf88fa0ec41da82bf06590e4e240847b072525de2288a4a919f0c7409f88ce92af0bfc1d74503814a0c74281490987c614e42a389090801095e29f8521080a095c1b6495180be02cc4dd41a1887e0682460c8c104d623fa4a3c3f313bd06460c8841492830bc422047af81e203bc3d74915847211d2484c89102c6073410248f98f82102a47bc079062d23d60ea82929037206c3e680f110a1022e044808b08bd23ce221812f085523be02f8063076905060a087f4872b03841ca86bf072523b6070827491cb0a0448b48bb81ba09d2447c88f117521ae24d819f0f75029e053807e880f0fbc20340af815e04b228cc0010a3120ee0cb8160878b0f1404b480f80460424407480586b60b022c7c49d10d5011e023858e8f4b0f0450b4787900a1e9441d878691bf0b543ba435d89320d72365c05f00c20a5227ac4f50d2d042e08586ca91a3086410e8442907f02e40714815860e202e1f7840a8f5b0fb4205479f812a079a3c8c79f102a1e44079880a8f3f1eb43cf80f5107d1eb607780f10f591afe19882e08cdf2344337430386c2042c35f83af07620c0c085898484db1214136899e91af227412f48d38936223c24146e18dc2073c3a148d185321b7a45dc49d06b91026204847f04c1227612182450045223e124824b004521f63d0837b0fd521de36f82a50d61217e37082970d31) (ReplayFast.packedGroup 6 0x1a4c25285670a1a15a429f8281081e1fb439f81390e5e183c35685dd058a08ec137804b019222540a98008809708ec25f8217031e12942b884e70ade12ec2b4850909d603dc07c816302ca04c4025804d0a92070419d8368801312942b3850d0fda04e430786ad0bba176c25f826f0182002410b80a2858b0b141f283fe869f09ec2c9827b081e17fc0e8834f094a15bc2ff8630869f12942b4853f0ace0a7c3f6863b0b4e16a431f862f0be215b41f18a4904760d3c34d46318d2a2aa448484b8880718c414d869e84f7100c33586b7059e223c13d8a4f155628340b1848b09e11ade4cd84028cd71f7c201459d90ca11bc2ce44dd82be2a22201c4030cd60b3c35b81630306137455546b7880619ac01789b71516269c506848b093e15a4535831f155519ae201802f13ea090433589fb0302263408488bc8cd7100c35d89fb02c6060c26e8666880700bc54789b7147a17fc20186a90e62122c4b3856712da235a201ca3d080615a4324c49f133e180e24586b2880729ac38586b70e190a862f882a10bed0dfe31782a10cb109e634e829b0c5d02762f8829b0c0500be017809d059e26841bf827915550dfe3f6849f0ace15a450684f107c6058c54c840305321b441bf86d2880719843318a870cb90dfe1a3891508050b3e33582990db5027604e8241005e1b8c13c8649001e1fb438387150c161aa424f834701aa15a42b385210a52263c024837f13f62664167898d036a06cc41f82e910f9192613c802f0d76199c2a0809d0fda127c43c864884f310b4376423f8cc20a8431c409d8482126c0cf8279047e0272371c9f5151118de31b82a10cbd1aee33582a10c851866367829b0c6d158e36d829b0c8500be30c8a8f147a05ec2ff81a90ac629644d281bb005d1ade38886e90d45158e3f6849f0ace25b42b186b7093e15a429f8a6b0c2f02f437945638fda127c2b3850d0ad2148430b856314d6212c3b845638ed6158c35d46b791ae1cc230bc7570c2e1d3c371826d0d6d186651e87ed151e17fc27b86190352219402a46198c1e1d0c36d871904da1ab2277c3d5063104ee116813a896324a43ed82e912410b0e24c847f153e22720b5c20b041208cc0f6415b928a23c4231894e816f2784093402f816e00ba002c005032902de0bd815b065a15cc1308a7b15462272017ca3d0bfe05ec0f783a3117e25340178260807b007c42e402f805e09441228a7b01ce2384419886d00b2053c05b803d02d613bc25882c3058a18620d4c17b1531056e0bd815b03520812544ca8906e92a9e03a80368f331e64388434f869e00bc1a64a9f85b610aa50bca9f149d158e2b1861a935706041314885869e0d323b0c2db157d1ba6245849f0ade12ec2b4854d09e20f8c177844f10d226ac15288848ac71ba43b082a5131111ce06a84730ac5235e1c58aa6905309fc46b47a98f521a423dac199105113de55986d68967075411543e992a61ed21a6c50d01aa158c137814d042e065427b84b307d20d3423a49d787822b0a414c1d902c11b86348829f0c81061e23c847d105101b60c3806d04151af624386bc817f093c05f465786b2285c1d789d70b0a0e5a328c65705320a5c32846718dc219c2562c2630302235a561c35902161ed2560c93f001e1d7a55fc481048a0472506c69d0532196249fca0d127e194a324c649054219c2545c66105321b424fec47f13f91af6244848b0d79223e0c18a4e8cdb19b414c86dc8ddb060c545467f876e0ce441146578cfe0a7432b40b38166223a0cec089033a12a233dc67b05321bb255ec37515770d541ab84d09573091c3f244d1830a05d401144a3894615a4290850909a209621cac49d07291afe1f786be956f1a4455ac2970db119a633482990db12ace14d863e95630a84334423f847e09d226ac47d075d09c626a82a10536197205cc2ad012d020605c8080847f08fc138825e8ccf18fc1508666955f0a5c36945f5853e17d2556c6dd052e1a52554caa90c7d22ee12588ba95572aac36b4a8395061b5a555c2990ccd2aa614f868e954f1cbc50a873495070a5c34748bd917a1ff61ad87fc90f3159c4b685690a9a2a0c43c8a14910b221423248c1859a18b2050c8c1014124262278908952b26f40964105828e049c08b81049107115c22c809683d7115c2d1832b13b5071e54a89da82bb05740f5417786ea2a641ab8355030e05dc01141c3846608d404b411b85f6220a029c1c700a6070a00ac1b700290006000811a911f0004447458f8002163a544c00115112a460008a908ff300043fc4111800204421e2c00107891556000855494ef000453b40438002010a3fec0010ff9298e0008a628ab700042ad45158002145210dc0010435234e00088d293cf00044f348018002200246bc00111ad203e000880e913b000444e48d58002235242ec00110b922f600088bc9453000451449e18002278204bc001012d008e000802292c700044b14aa582c6255a551c07704112866120827f14312a864e289de953f058c5244a9d84e203a24a8c00100f2287c53e88f712a204aa520c1cd045a297a515c47114811ede03c88f702560bc43db48f387e623ca503c0790411242625d890908cd27be31a84c6815b02b41a147a383ba1e8c516499191a202ac11b495784fe261a2aec55d051626422aec2fb145611141f9855c822b)) (q (ReplayFast.packedGroup 6 0x24017804906fd028e22e868080930024051827b018204e40c189fb009104e600480c102722832024c6590d5e1aac024869c8273003c35440c182720024051827b02f6030435786ab090e20ac09d81cd140d04ee35186a913721a8209cc4dd01470024017804181461a02017c1ef001216ec2de86af094a15bc2b384bb12da1acc016c44f10d20bbc3f488cf08c9002601680090d7600b40208009805a1cfc00481390e5e172c13d81830e6e1d0c4bb818e801300b439f848b001200bc060872e805f05ec26e870b13721bf44d2813b14f900260168693005a183c2458009005e1c2c27289c103f21c9209cc00f059d0106321829f0d2605ec4fd8562805b010401681390306053c0a8c9fb04e1053e0208139030627f42054139805a164c016804102fe17fc245849f0ade150c140832b097903e619e830c805b0104016827b030603044fd866d0cd220ac4e4867103e625dc32e40c18306102406081bb04b9030651c808b953601cc07c402d8082122c0608281093e159c4b6856f0976150c004888b127e179c141844f10d20bbc3f48465045a0a8c1db80a502721ea42168499033a24644cb808b08be20fc25482dd005a1f3c1cc413987ce20ac20a8151029d0306140848b093e159c4b6856f0a860104004817f0bfe06a41168139018208c434a87390e8e0a5c10d8785108e1b72118c30310d21cf210dc61109ca1c9a09cc0530081030638683030e11024611e86848093073c41540418082122c00480490c16127c2b4856f0ace15c4290854312da139c060827b0e5a0f9c09c863f018e0dbc39a8453147e28dc209826b012104e613d872d0916127c2b3896d0ade150c39a8453147e28dc151838b04ce13142af84de8183122c24f85690a42182c3478aa9019a291c54181f90e4101264548041805e010413d848b0e0e1c2424f85690ade14fc2a184bb14de086c386404180822b042c94041805e122c24f85690a9a14fc383868907c6292414f81630c72012c30b402f936e00260208719018200bc35e8041093e159c29480090e1600bc09c873705aa01220c7c9fb0db5030602084a50ad21a4c00480c082db13c41f180cb82c6012a061c06f012d013637584c50ec901063f68009093e15a429f83a300821a8c53886a9009a09ec21688e4809b1a943f6849f0ade150c1a786aa808300243f6849f0ad20e8c29f804104f60a0448b842d009a0da43828a710e2901363048a710c15010600487ed093e15a41d1856f0976150c29f80410e0a1c5c53883e70e2a030c12881830e3628c4226804d082622cc45f82eb037e1ec2061c7ed050209bc345829d031e198a020c0090fda127c2b385290ade150c02086090c1a0d1c1f384df05aa105c1348048808300243f6849f0ace15a40b683a30ae2139c294850d0ade150c29080d506d207c40dd81af036a083c1a3892f0092010416a85d90c82212c37d89a50462030c06589fb04c21b644d88481047211ec1228989069a05740738842846302441b5420f8e12032438641f181d221b20b6c3a305020da4304860d0bfa0d1c19d414f83e6083a026c3e7009a20ac22689c91462053c0f880a5046214140b6436981d20efa1b3c5fd053a17da19dc3e7092909be3458191853e18ea026c3e708aa0642004c04d00121af424f856f0a8609bc19d86a5069f0324357433b809a1ab2137c04d00121aaa029c17f11f10136026805300121af41b384dd0f520c9424f856f0a8609ba192c663053a1a2a137c0c91115013600486bd093e014c1b383690502159c294856f0a860b1411d804d09be0d140c780c905aa0d2c308872701aa0e0c1db83af0216260c072884c831f1c6c1a7833a809b002435e849f0ade150c029836706d20b1411d82810ace143425d860d0e2e1ce406a826f031e0134396817f156a0c9437d833d08d608b44c9820a86d3057c0bb43678d7a127c2b385290a1a183c09c87190e6e0b542398381070611c42dc84a70e850d3e4158a4113910cee1f3849f0ade12ec2a1844d14620c0c209882702c605fc1738a330e9906a6102820b12c2264a029c0530352164a162c68b0d22032434a41a98352060c47c41a980a600240d486bd093e15bc2a1833b15620b1424f856f0976150c2b4853f14de086c2a0433b8d7a127c2b4854d0c5618fc320864514f220da0d4c6bb00a706a4140805300121af40e884bd02fe127c2b7854306571b84181c3e7105611344e481cd082a08b4101818f132506a6029817f1531014e00486bd093e15bc2a181a900a60c0c325829f0d25014e004842f03520a0435e849f0ade150c2b4853f03a229240b1832b0dc21c6c16a8a131226063c171801100a50cae24f85690a7e29bc2b784bb0a86086c37043038e5a0b1639880c90e29086e226877f1461085e172832b09e60c420b4c3eb0d7d0596244849682a7007c181409b8422026a098c05d043503e652d8a7681ef200c40040c989260d9a060c70b0c1e25ec38c40a3853a1962004c7c3001209ec25285690a5a0d3c20780a30fda01342cf8a830e2a1cc406089f90e420d2c3db40c18df2209c2278734809b1fb42b4854d0a7e159c1f18a49017a21640b4804d02c6094c02585610d42181c37a85c51109028e34784a50ad2153429f83e3149202f40b1804d00961a1a026c00f127d012e503843b11ed002613d87e704f6) (ReplayFast.packedGroup 6 0x118219dc76d089e1dba195c42f12790c3e1c58a210f320b2c1b785250a4e14e42b8849f08da0ffa0ffc30d061e1d9a0efc3c10721063e4d581ff07e6098c0b981de822f247c46c818f061a0c3c08b41df888e077c220430f858e0b2c3a9430d85920b2c3a5423f8cce18dc4f7823e8607189430286270bf6237431442eb834a021a174c92d11b210cc49d42e593de1862171ca210eee240a167c47b0ec108ee52c82ce816308ec3ec4033806626b4058820a84f7090444e8a6104f50b56398833d0df10b3e4cc8270858b044c43342a98fb20ba449342a79112226c231889683e30b943cf81f084f711fc12e889c84d7193c14d86f084d3206c300426787f206a44c2846084bb0be422340338066098a12bc7c5109108f616482cb0ce507060e5841f038108ee49882ed123d08c60678816829f053c10cc21905d20bb4492414f923a1f4c175891a81df03bc0a7422387e605ba079c49907e60e1421440ef81e61e9c077822282df0d743fe802281e703c4079816e84471e2c3c7416f90220ba440940f381ea03cc40382e91011019e1888a0f002500ae01581fb00ce133c0b7421f929a256c17687f484371ebc3d042198faa0b9c3eb41f1930607c20b3c983146a27c20a7c167029e1e343cd41ff80c60be441441f39306024a0f8ca35089105b60b687f483d3289c2214081953a02020efc22303cd073e0d48981144e0fe44c241a98886111403189c4833b07fc14a418f8ed20b1c3aa416d82da20ca0c4c6250c361884363821e82db03c40f8414f85da0ba4431413986ea0ae423c847d05c6068c3dd4093921e024c3fd87ca823f11fc16040fb81f6242a08bc6e7039e19d2081c64d05361bba049c905012503ee3e682e9122103b64ff8372818314d425040858a9a07a42a2407f89fe010c4694035934a281c10c87ee801300d435680c1006a010401a80a30012051c50f807f0bfe00d40048085073e1b0c25085690a9a06a43f986a105e61a9a042c0850183053c03f4085806a028c0048147010a00d450f8040810b063c01a87ed094215a429086a30d4a212c350407f801200d403f86a901da030203fc035031e021435480a3008201fc076c4850d65021635484a50b3a15a43cb86b4806b00d40a780ec806b021401a85ca81db00d439780850d7602140078035059e021601a80ed010a002450c856281db00d40e880858012051c50f8035010a00241cf87430e7e122c07684a10ade159c25d896d0bfe1cdc3df867f098103b601a8009010a0e7438586fd0e5e1f7c166803509161a4c25085690a7e035e5158256810b00240a38a1f006a1c6400486fd014e1c2c3a1899f0ad21484425406586921eda01ac065029e00d2032c08500ca09c403280850cce122c0048035094215a429f8aa514910196042803500ca00241cf8147025a06744cd827f0209021600487df006901fe250807f0ad100d601a8593006a019408f8008806b019401a8009073a040c24584a10ace25b42b784bb0ad21534290839f097a085425c844f10c2285406b89e308ca0edc15482a7014a0ce418e8085012203b4173831113161dec48880fb072d02161bc83a5010a169c14f85b482070024274803481970f8c0658a4881231a3414f863c80ff15340b64035801201940488189006a26dc09c4035873e051c09681270062040c0ce811713f600d403f80890caa077a0cec39f13aa0f0418788228273122c11f8637118204e433341898122086c2c9411f873e122c2f3888b03e61282048c19d00ca00241cf848b046208ec0488189023e286402a8619093e0b1c2b4856f0a4212ec1078a2f01da1caa08fc3c113f6195a048c23b04620674032848b001212842458569047a14fc04888650a7e024431f811f0e4108f61cf83c11432195a11dc2310916206424f856f097612f451784b8846300243ef821b833a0194245800909420e7c2b485210a9a06a410781f30e061c4441e872a841f1c3437f883d0e4d07ce2b3896d0ade12ec22788610cfe11920d4c9d507820d640d48585071d06a60fc89d5155a21fc55b419d936e01920c8c9fb0c3104e609c827082770a5c367411f8a42047c52341398306255a017c80f005e008a064ca5106ea2aec47c406580ca04e4064800904fe060c4c3827104fe04ea064c0c900ca164a064c065027217fc24584a10ade150c1628191053e1914064864082730674032813900121f7c333411f8a5a1be408f8838833b0f8c09c8065091625e40b18151091612842b7818f10ca1c3448487108273063c032848b094215a429f8aa907c604e40ce8a710d11067624588a4827314842458138831f029c004413b8312098a09cc13904760a7c2b08215068e18ea07cc4d1063d024630b870680cb002424584a10ad204ec0c7888f028e049c096812900ca222c49f880d0e26179c1e487c30d061ea41f3869a80cb019428d848b143e01cc0bf80910e361bd416380f881230d1c20583df13ce15840848090831f029c24584a10ade150c382820f111e17fc2cc413b891612842b48009028e029c0c7813b143e1674560899b1555063e004848b094215a429f80a70a9a1c1c30b816d001e2a2a0a7c88f001104ee290813b0e0e1c5442586f8827714fc2ce861682731a2450d868a8183127c2b4853f142d024611d8090809326e4372402f82121fe2004c0090d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x96c1d182db14c600dc035803f038a0874213403f87e604bc09e844280330fcc02184dd002a09fc0dd81b5035e098423d8019004a115c193842a804b09840af802504f6282c4e8812c804b00dc03a80ac803301544fd82af02be0fcc00c851f029e116422b858713c202dc41f80ee803327ec157826102be0fcc20d82db05ba0b0c012803700ea01ac0448387071a006451081ff069e0dac48e87d310aa02740788626803312942b48019071629ac3cc4019894a15a42888379048608e41578119069e00fc1d287a5078a041c092822b039a0a1400c809d054e1f5c06c88568033006402680490cf500fe157834f08860c040f3820d017604d4336809d118a1f5c4738875125624cc01f809f0641027623188e305da1ef2044c2af0112288405840898202131a02ac3a30ef6106c4c189da80870274044804300aa26dc532847908fa0d544be81870652109204ec015008601544db801302722a62044c04300aa033c00a40438112010c157801504fe006c02a807a8113005413f809d0086006c1578055010312c4072821f01020e3407940818312248203dc3d51271010e04e8055002a09fc4fa824113f605cc0bd8181008601ec4c6883f0c2602041d1810302821e4416c814b016502060b7808107ae0472040c0fd07a21e4203dc043002a27ec0d1818102e609044fa827f013a0154062822301020f6c3c88612808700544fd817b034606040b9824113ea09fc02a821f074603140b7832d131a010c41f8013017e0b74184818f051e055c044807a831f195403dc07b062608fa081c3a312fa050204ec055002a002404e80cf936e033a07ac58701e70f6408e40cf87e60dd423c83550f76068c54c409d8012005402a827f01a60abc00d80e5055e005413f801b096224e41c6827f07b2033c04e40e5874624e2069c3f3002a09fc4fa824113f6031c0b981810346088c0628141064e260c16f842113b5031e10f8013070a0e8a062c0f30745015600a8055036a2a6202ac0c507aa0152036c81d0fa603d44494055802a09fc0da81af018a031c130847f13f6006c1d182af00da147c10c844b0036040c02a8279140609ac248850e80db005413f81b5035e03140dd80c704c2091412189fb0746106c1c682db00da006c157834f06d6063c13880d303fe1f4c078885481a7295c18c8077004501b61d182db048a090c2d680230b5a0b744fd82711376075c0368096818f0e8c24c89fb003600241f98261090208e4063897107960e6406984bf0805031e1d182610012106c16d85ad113a27ec063805505ca13da063c4ef00ee09c2062c015035e06d40dd827f0fd627ec157801b018a039c20c841b083a031c00481ff123d031e4fd801b055e039c4ed81c712fe0bfc0ef40c593f6006c1578261048609140ca8009018e09c4102820b151a267403b814b0586039406287910311065600d82af14a209c41058077113a009c20d80e6818f018410280c6831f1894313844f0c51026e0a6809b0329062631182cb0c39056e150811d8462086c3ca40cf8fb6033c44c4105803e0b12080c2af01621e641c58635059602a40ad875a81d71e641c582cb10ed00c61fd803081cf0aa448f4033801600241578032808b20fc1c48044818f0024046808f0239006e319879900360c3a062c3a3123d02a635082a50d9d00ce510832a8063271413380610351006e0638586802b266400a801b0016002415782e28037097c11d801508fe27dc562801104c6006c17f817b0062090c0f88236806308ec23f89f7158a004423d848106d2098c00dc17b048a09ec4d480a8802b266412f82af006608ec00a801b0fbe051c096812701d60404018818f00122884480401b802a006c5628575011e0234004845f06e5006e019801500360ae41d189168037098c0c18015090200cc11d8a09010e089c0d2801b12a613241d781048037098c04381a51412089c00d824501ce0abc08c845713c21e1c2c387db1132216c0628820815f0abc2c38938802b00cc11d8015015e0d6208ec45f06dd00561318147002902be122847f08f60abc01980e7015e107c20d8955074621440e382af0012288436286c9132a1b32057c2450066039c00d842d08fe11ec157823b14b2098c0db81a70fc602bc0048a8907462144134410584760024510826302c60914073801b055e26a409383db1512086412b81890c3a188c17a861e815f004400d845708b209ec4f0812d1416024a019c99904be126411d848106d204141c1823b0932120408e824513460b6c167832d044e0fa40198011003609ec17c83d5104900ce00882cf05b60f5400982eb006602ba1b4c8ef13aa0f0456282b709b22b0a08ec23b06b20474216847f09320b6c1b4411d8902126411d841b023a275c1e084d8823b0474082c39f020904761228481093204741c783cb07310e3e12280e2870716ac5624381821a0d7c17f83b486ff0254159437380c6018415785eb1442236a1b7c061055e17ac2d985c30bde17b451088dc86d7207c3c482ed1039047e240811e815f00c405743698fc6098a1acc15f15890cf60c187ac861b0fe4530825c84cf002c4e2843d011a099a11bc48108fe08da160c1ff124108de16089f71589087610e823685d70bac009423f8a82199c31b823f061a0cf44a4434f8fba248c1768936869b11fc240843f13a6) (ReplayFast.packedGroup 6 0x27c043824f1521017e04e8009031a017c051406d83ba001c525808700ee03dc1bf806c80bf12e424584a10ade12ec2c984bd03ba021c057896f08ce0a8c11689dd00be0a4a057c593089611444a386e0815b079407b40ab8896251a03ac2fb145a1e8c23e8074813f07744a384590f25027600288190006058c1648557080900461648404800700140128aa90006001440c4003800a000c008826e80fb0ee45084011831a164c164856d150a07440088214800706342c9800300fa074425c84850c5a0b344db821481370b341b6407d848e292c03e89f313ba001c036800d02260cbc1e182fd09a9022e1f988d28007000c0c88818800700140048593031a001c0ee8011045a085416680030dc226ec25c844b0f8e12f2040c3f7010102261bc8164810f0fe412e408586aa0dc2041c0050d29020612687b480f7294c1b040758aba045202fc05f0aa901b6055813080d729bc4ae877880d30f8c1d4401180fa00340088a01009211fc08989f2809328b41978300805714fc015403383ba277c44181e880570b3406b4025863e23e4012804900d200cc3d6800500d600ac205882f14e605ac4d68047094215bc25d85690a420e8c107885f0ef60ce42328845089e1cda015c025009201a43d6802b028e04a4205840d00f611fc23b827d01ba27a413a406b82a6170403d402580d21eb4024802b140a01d440a8033001601ac1d1840b14e601b40a483db07a60cdc012406d80da01a2012c0250172070c0cd84b280d701245028069028e01ac2054075821a0afc2054069800a01a449f403380ea00ac24e87ad0092001449f840b081a11f423f83f107de05ac0af8073004603841ca83cb096e0b8404a8033056208140d5827680f7102c1f889e700e605aa03ac04900d22814015840b00d6102c1f7847d081a0f6c1ec839513ce01cc10581bb037a116a036c40b00922814035c127025a042403989e680d300ac12387ad000a179c252856712da15a42a685cb0fca1ea202ec3c305fa279202aca550616112c4a0404f800a12e2026c0050429012601580050f5a12942b485670a9a25b40e884b9031a2ae43704043801a140201fc0df073e05a201bc1cd105500d6002893e806720bc0f6402b8f5a0022014c0050b2500961ee833713c1006e241816112c500661f981c6800b268400240158b220c5a009ca3110e2136a007c46506720212002c019000a060c00a801b001e004c2048a390376022a007c01900360024007401b867a001200cc82d0009004e004866e801f1b7c14d8646800b005413f8005085e003c004800b00661ddc12089fb106a06cc0bd898d0c2600643fb400f801e046400a8005085e09fc1288013135a06e40d981ad041604ac4fd8261055e02ec26e8a6901d622e449088eb11921ffc0fd814d047a00aa009c00f02be0054002842f04fe137400d817b13f6098423f801307aa0f6c0a08773141e0442009c2af0026087c01a83a3071a03d200dc00f09ba057c00a8005085e09fc00d81730302096c012802f055e03ac25889c7006900961fc80c7004a05041d183d7152a2012012c3f9006d006e21789fb055e03ac2588035064e0092007c015000a10bc0078009001600cc3bb801b0fee06cc4fd401b800a00540078033048209fc0048777001610bc4fd883502f626343098019907e03c4437400f802a09fc007801900ba0054002842f04fe00a40bd89fb04c20abc23f8177003612c401a8037941e0c9c298402980320054002842f04fe00a40348615137a0cfc00881810a620b844fd847d055e0dd400d84b0805310bc033808302a1006600a8005085e09fc01f817b006e098400c85730416082442e847f005208cc1ea834d144a004a01fc42f007e09c41208867107e010c0a083d702b5010e50784f3138e2754082403f885e004c507831304e227ec01f89b7027100fe217823e806b1f6c49082ed126900a60a0821f064e02d200cc4ef062e283c0a04005802a09fc2078005037e26b40dc81b3035a0064014800913f609841578a21084e021c199845f041a232447588b901361ffa014c9ad025a09840af81491106109a00cc01504fe0014007c1b9036626b41058150800b010c00a827f09ba003c0bd89fb04c20abc240847b000a0064004803514420b0200cc26108f607ac00c83db0ee6287c1a1401982be087c00983a307b20b6c096807310b9001600a800f02f627ec157804304c2057c0f784dd081e09440dd81af134a00640048004803305ec00a81bb035e11fc23d820b13da01cc03780191106071a00cc89d05860b6c0d0811e800b28840ff87d3116a230c4718029029a0844002400f80860064004803f0092003c1578a2100f5003e004800e809300fc02180190012137400a827f00920abc51080808093057c26e801504fe09044fd8173030200bc1fa80c6807f010c0af80190012137400a827f037606d40d789fb04c20abc510848108f6057401f8049113a0f5420780e7116e23a446388d908360adc174804e80932a9c1ea8116807f27ec130848108f605740048a21055e057c0a7841b060600fc5538783113900fe51082af011207fc1ec806c801f003c39940198086137400a827f02be0064069803f009205cc0c081a304b6088c062816d015d0126130802508f60c9c2d1403f87e6137413f80c7043e004c240847b0486)) (q (ReplayFast.packedGroup 6 0x223429385710c910106053800500ca00ac02f8009004e01040468042808326dc3f6849f0ace14a41b389b7064a01040fb85e680cb00143af80650d52175c00489b7014e1c54074803d0c161cd41df80d504da0f54429884f0dae10bc04e82d480cb00140048707023e1d7c54180fd00da00ac2b480650a4220f437c406d933e1b02000c0010055015e0ee80bb01e202b4104402b8e52024402b80f700ae1ca401584a50ad2153429f80910e421c9405e80cb0ded015e2f4805680571c9c3948081018a1cac4cf856900ae0a743328115004e1bdc036802b12de134c2b2803108961c8c4db8947052e1b52036c6a70ba61ca4151806d09f504560488057053a19942e9803309d9031608a87208103058c0978729022a015c2e987210b620a7439184ed0cca0204062412f8e521cac2428115000a02442e987210d1a00c4519829d0b620b3433284ed0e461bdc019809c822b0014394809101ee1ae2003c1c3000d0246002809080db00240ee829300da292c0108002820b0cec3b440ff83ae234410340f180de01cc05d8247017227cc19781091389037e227854f0b02088202ac3ed00aa1eb2060c185081502ce0028a82811f001409d868680af00143464055807606d407d403b81be259201bc56712da15a42a686e109721f940e84031800a1a2438680550e1e12942b784bb04ca171c14b84fd0e2200dc3e3846512de00ec10980a5063a04fc018403780ae00dc384870d0896113c07840378e1a00dc2288710806f1c3c388805504ca1c342e384a512de15bc15184bb011e0a0c12380b30cc2277414780370e1502ce169813f022a1efc109822f063a00c601882aa80b711441f08265094a030416981150b6225bc2b780b30a8612ec27c81450f7e0c6c052805a80ab1c3c004805700aa09cc38340558e1a1a8c24580270de612842b78055001103c64a3870a803300642c980010209036e39a82ef0e5d00662c984a50ad2148406d889f0546067c14e80830d320bbc4b786930896006206dc65f0cc2212c331409381260f5407d40d9913e24fa05bc3b90f9203cc078895e8063144c02c402d806200b2055c0310a05016e018814280b300c426b4057800a1662024c2f7016e1102018c03101b6015c2ef85e100b6016407f85690ace15344b685e30872177402480bb054625bc16880aa80af00c406d82510bc2002402b82730ba9015e2f085bd0916002402b805b00be12842b4852d01b203f42e88137075a17241a589b70b9903fe25285e0815702ac2ec40d981fe16da024c5bf052e00c600285b6804301bc039807901fa04240ee8007021e008401880d880870dd4011c47d06ae0d4c1aa80210092010c01141298da60a5c092c0050d15023e00284fc811b0184031808d011e15da091c96d0a6e12ac4488780823f132c02f8aa8804300841fd811e8237018408d411f83b6046a08ec023106226d2089c1130045033e03180ce8237110c4208446811315fc04487748227044c0ac40198936006208cc7ad036a259201ec0050501005e00b803c8223121c088408182e20202018c3f30061004e2438012822f0f9c45640558976147429c8a6d05920f7c02a40658a5a019208ac4510f8d044624684930ee9043e441894681ef00e407b41058af6227a081c96b0ad214841b240c1890e030420a410180e6081a068c0d106e903f608687f081ef05fc01240398072287a07ac35506ae2a4201eca3b04820424270819d007903ce247844f0f7103c6178844b13e21a4a077c1dd0af103ae0c58179004502ce108819280ff1b2c03f400185f602cc091847d079e0002073c3e312ea14bc29d83fe81cb075c10440e1866a272a063c49d018d037e0db840a8027127c2b784bb0025037621683eb080e21aa06cc8d1039d00ce12389dd13e60ab40698033046a043a069c3f90212271454880731495031e12588ec8163092405840bb848e277205ac75d059a1dba058c1711075028e46f877c810b12142c4407f848e01fa038c8bb0045010e0398042801f113c00740678902163a01aca51104a0bdc01a8a1e80730f6c53e402780be009c03c800914a2287c1ed8a67006b27840e181d714bd009e01383db007202ec042800900be034c0338575006a228428c883103c207943c94027807202ec042800900be034c03383f30aea00143d98519003a0664140800900be038c038809f0a96009a038c2af11fe2144511829d0d0100e6004805f01a60ff403383f3000a0a0405d80a302360f541ec812d135a264401c8070814702ec1cd80d3000a0a0405180c70631028e02f800901a6019c2ba80bb061a0e6c1f9800506720cfc1a0897d0162028c22580d8814702d424f85670a5215bc25d846501461a5206cc8f308f20dd2063c9ad03e60c4201cc3f3000a0c4404982f9007226cc0e081e50265019e002828107fa2a5c1ec83fd085e0f5409689ad00cd01c61f980051322031c0e54001862a110422380710001035e084829481a7029c05dc0050175033e17c8022818f0fcc4c8813303320722062c17d0a2902fe25180cd0bed02ee252856914d6166203dc10b00f5028e33e829d014502de17b8329062102d62458650804f009c22181e5004502ce17d888081630bec53f88830a6102b60b182a3149a1002051c5f90cb619e40fb8676813f02b4407405f800a017a04ec1dd00da) (ReplayFast.packedGroup 6 0x1942ff800d000a03345238037005500460038009094a159c4b6856f097603dc00881ef001a006c14f804f0b1a00b4003800901ee0044006829f04e617ca00dc009000e03dc00885f50019002600880030c16006c002800315520034242802309ca00ac0038003003203f4086800914ea0a8c06d87308047000c383401b80061cd2008c00700360194008803f0569004600d800701ee00c402780010646001c00d85ff008e05fc0128217094a15a42908031001a019413e85c1068e263c15a882f081a202c1ef8477002215841ea825511620b9c457401b800a000c554801b001a0a5c00380030dae175c01980408037003414b80030dae1cd43978009048e12144cf827d0ad2159c2a6896d0fca1cb42cb82a3142a1cc2008c27d01f601440d88070800f003c002893f0b26003414e800707da030427180110062267c2b3896d003620c404f82a312de15941d0844b076e03e43e8806906ba0114015401b87da0e04015801b0cbe0be40404007802212140068005133e15bc2b384bb12da0a7444585950b5e001a008c5e5001b0034002800315520034002818d004605fc252856712da15a42a680650bfe004400287ad048e1a4c3f2869080470034014401b858e0262008c04f001b0034008800501ee179a006c005002203dc2cc801101ee006c0158023004e00341f680c1099a20bc4b287ad009214c45078055034e06d4067839f018e00ba006c00501061a4c4cf844f10d20f242b7896f04260ef41dd84bb0fc2194c2da80a500120a640064027800a00ac4cf85690d0e148441e4023803600ac0088083000a267c2b485670d1614b44b680b680370044002808300360edc16983c90d26001400880f707da13343d4401b800a020c00d8693133e159c4b6848501ee00142188a1505460364004401b87da0304417807a8033000c0594011800a000c347400f800a000c3af400d80b209944ec40078fd22854434800f0fc1000e0038027094a15a429f800d0006058c008400d803201d40b185c100960064006802308f2120402d847d041201cc4b181970035008e00c800d009612040e6806104c201d401384a5001a012c1a9802b0032001c01185690a9a159c1a88481068a01dc1f18693138200041d5874280ef290c34982530002122423a4075894a15a429f8011004d018603080f480470d4c1aa847d0236008a025c3750019009e025800700ea01dc00484a5048e15ac04280270e05021600386fd00ef0ff40208019011a091c4f9803301a2003203ac0070dfd016e1fe80408097001c0474027890a037a007c213027e02aa003c007001b12942b48a6b0061001e00c800d000e009c007804b00f2016a007c00d0032003c52f81d512a1003e00c800d004e1b2c003800f119628041ba851706ae01dc089400f80320034105820500ee0764007405b848e012c0fe80d10529012e18b831907aa154201ac37707aa29f2006c00d094a15a42a6853f003200d402d83e31492058c02581d280b7001c4e0800c806b0a7c006400f94a21452003c007003205f401380b1094a15a40b1853f001e10041ef803500f203fc4a84035894a15a400689bf05960a5c14f82010b4a1452007c027094a15a4006800702c626fc165825100321b2c123807513e600cc4b483750429001e00c808d006a0214007805b000d021600c8035001a0944046833f000e063201ac019011a01e407288d5006900de0c6824700ea00da007c1f5001b12942b48005001a1a4c2b784bb0106003c34c400d810a0014013800d0d960632006c005010a009c0c68083094a15bc25d85690a7e00640ee82470f3a0a5403a808701de25a4006808b03d20f7c2008163040a08b423380af0971021604184a50ade12ec2b4853f003201e4046808502c62694072822d08d60ce453389e10259021603c840107be03fc036c8d514f9016e17b8310803300141fe8041094a15a4290893f0b2601b42f385991116016c3d48019111a00aa00cc24703f20062036c0050b2624fc050802b0bce267c49f83fd136e0c941d58247008101a60868a93024220340f189e080cf1da43a5810500d1007600e851480bb034c51640538e62014c3864057921a241c1d3887280031c7402e80670e2a015c0188085025212942b486350dea1484432888d00021c6202bc06700ae1c52033c05d000a1a2c14e80f70cc5015e092871d00ba015c38c84a507c615a429f854d053a29bc524866302c6012c16486f480af1c7402e85cf053a129433185690ace14fc4b6871f00be015c557405d8c76001414f868a808711f4033402f80ba01040bf805f094a15a4290804100ba058c0028031008601b414e8593127e00241f684e3030a05d4017801f070200ac41e8687019e020602484cd0a6101b605f865280cb05fc02e405f80ba010400484e31579017600487ad00810116331865907560ee40aa865c8083019402f804100da0284002885f00ca017c020806d0142019402f804100da29744cf8569004e00f4004805d148a0abc040856511fe0edc1cd804513ca21244c188fd06f62abc34540818a7e02a41be82c9053a101451181630386081410581d7018501b6032803105960104021805f004e26e4381806d0102040c37a4081873e07e415780a9123d01b601e890b074607e415780a911f5010e24286028083019401580410062))) (q (q (ReplayFast.packedGroup 5 0xac07684230072011401c800900aa00f4123829513e6073401283e30a0e018201ec127028e05240048a0510ce0dfc01e847f050e156c221807700ad018621b8a43010900ae24089f3052a073423e84790546281401c8867005601841ad82bb06aa013c033844b0b15019e02a8025008a0734453404f804a015402680410222013c16b853d008e01aa030c009090227cc502802b00c200e414a81d9025601cc08e896312e60f64022894312960e9c43d4061857a01d2015c481052a003e0ea806c801304ac502807300de003c0338009140a01cc007806f00d1003e007802b00c20472034c0870fe2019c514801b054600940328295090211ec23f824700d20bc42c280890a96166c112842b0099020600c8011008e020203ec101154100e62ff803880c700d4227801a8073018c1398025007200ee0268041005a0f9c00d807d007600044db803081130a542be829280c70194208806280e30d24018406380ca01c4007802b00c611f415e80eb081501c60328070810f01e4032812a810b00a4227801881070d2c16480e681030d24073407b874a0f1a03bc3a5060901d61d2830680570ec40154071876600aa034c3b50055019e1e1802a80cb0434015406186be00aa02fc575021d00ce365803280b70ce4178882480770f9c246811705e60d242a788870986166a005c041001610bc4ac4005800a00ea02cc24f01ad01260028048806f001401b40038006019a02ac0030e65014e001861280a3000c044404f8006048a026c0030e75012e00180a28093000c27a4047800602d2022c00303fd01060018776807f000c3b1403b8006168201bc003099500d60018744805f000c3a8402d80061c02014c0030eb1009e0018696804b000c3a0402380061ac200dc0030e910066001875c8027000c3ba401180061dba006c0030ed9002647a8096800f0a2c4f540038012001c1b1800500062aa42c9817f0bfe09cc01286e100a6004c0e84009800e00140018009001a00d43af400f821600aa006c0090192001a004c007136e0024003805f001a0fb406e8167023200ec049400d80320024003805f140a00cc006835706aa003c26888f8801b0dd40034009801a001c004800500060284541400d8012001c00280f7119a1eac49f400980560034004800700be001407b86cb127d0036003805f000a003407b88f902ea06144b18011003624fc12384828037003407b800700be12942b3896d0ad21534002847b09361ea449f85e70fca172a008c7c1000d003601580098006001c02f84a5000a2a0c4db82470e2a0eac39a40078012001c07b804d000e0024008817f094a15a4290802501ee) (ReplayFast.packedGroup 4 0x28140188063086a221c01682f111aa2092004c00300ca01c4001828d00ca041c50280090a5e002c012805d05e204dc018400b8ab214bc4ba802d14be08b401a8063075a016c234400980720904013824700aa002c01283e30011002e29d850b00720904013823900060154005816304b200c40668a1d00a601340a3877300bd002e50280211495002600d88ab0045000e01c80550012000c1498a75052207340ee8239049e00941f1842300c2153c00b89b70016049a00bc0510a5600461a580008017051c071823907b20f4c1c9803f00a214aa001c02b00060f4c4e74003805600ec01c87f105460024502800308f211f4240829510ce07340ec804312c601ec027819f01c1000e015803b007201543f8802507c60edc1518009140a002c00f801700b200743fc8027039a273403080530a9e151c2918583000611bc1a484ad0021000e00180cd013600b201dca0500e62a0409389c3007a05241e683d110ce02e4198877a801700e401587f104520edc1518009140a015408e800b0082219c1bf82b308f611fc03d8225153e00ec0124041804a0f8c123807f052a013402081cd00c212bc2a780470a762572005c02b0fe200941db82a3001200e402a89b700f602541bf8331011201fc00581cd008212bc025403d848e0a1c25a82028057)) (q (ReplayFast.packedGroup 3 0x12d42a5807c8003000c004800705460194083803900aa000425a8a5f006a002c4db8051005a0bcc0068083002500362278a15135e1512005c3e3001d000600180090512001c0848065140a0ab400089b7093a0054008800d0692002a00ac079140e00545484011800226dc01c805507c6000c0328107001f0204227802d05e6221c018400180020024151800300ca041c451801a8013000c0328009136e0044004800f119a0a3a007c9b7000601940838a05007201540e681dd004a0f8c00780610aa6151c299858312ea00bc00c80f300510026001806500122774147802503aa01c4005c03900aa0f8c0018065020e) (ReplayFast.packedGroup 0 0x28049006e000c0848009000e00040128033140a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16483 : (runProg 6 (evenMask 217) (s16483,get4 s16483 0) p16483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have good : Claims4 f s16483 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7017,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1114,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4811 u124 124)⟩,⟨⟨Z297,Z7404,Z297,Z297⟩,(R (R Z1443 u96 96) u124 124),(R u121 Z2963 121),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R Z593 u74 74),(R (R Z7739 u28 28) u52 52),(R Z593 u74 74),(R Z593 u74 74)⟩,Z1919,Z3521,(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨(R u84 Z904 84),(R Z2213 u44 44),Z3883,(R (R Z5871 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7143 u52 52) u74 74),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),Z2656,Z4890⟩,⟨⟨(R u7 Z342 7),(R Z7465 u98 98),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u62 (R u30 Z1520 30) 62),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5432 u32 32) u96 96)⟩,⟨⟨Z663,(R (R Z7774 u52 52) u98 98),Z663,Z663⟩,(R u7 Z1992 7),Z3708,(R (R Z5626 u32 32) u96 96)⟩,⟨Z969,(R u112 Z2281 112),(R Z4046 u127 127),(R Z6762 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7200 u52 52),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1268 121),(R (R Z2766 u118 118) u125 125),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z443,(R (R Z7593 u28 28) u44 44),Z443,Z443⟩,(R Z1706 u98 98),Z3341,(R Z5498 u127 127)⟩,⟨⟨(R Z780 u48 48),(R (R Z7801 u52 52) u98 98),(R Z780 u48 48),(R Z780 u48 48)⟩,(R u112 Z2071 112),Z3778,(R (R (R Z5648 u32 32) u96 96) u124 124)⟩,⟨(R u84 Z1017 84),(R u112 Z2428 112),(R (R Z4372 u32 32) u96 96),Z6834⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7268 u44 44) u98 98),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z2876 u120 120) u127 127),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨Z535,(R (R Z7683 u44 44) u52 52),Z535,Z535⟩,(R Z1814 u100 100),Z3427,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩,⟨Z859,(R u121 Z2128 121),Z3835,Z5757⟩,⟨Z1062,(R u57 Z2509 57),(R (R (R Z4463 u32 32) u96 96) u124 124),(R Z6860 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7046 u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1127 u94 94) u118 118),(R (R Z2608 u118 118) u122 122),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u71 Z321 71),Z7435,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1485,(R u57 Z3021 57),(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z631,(R (R Z7743 u28 28) u98 98),Z631,Z631⟩,Z1923,Z3564,(R (R Z5612 u32 32) u96 96)⟩,⟨Z908,Z2222,Z3931,(R Z6739 u74 74)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7154 u44 44) u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1175 71),Z2663,(R (R Z4903 u124 124) u127 127)⟩,⟨⟨(R u71 Z362 71),(R Z7470 u44 44),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1572,(R (R Z3232 u61 61) u64 64),(R (R Z5437 u32 32) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7780 u52 52),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u71 Z2013 71),Z3716,(R (R (R Z5630 u32 32) u96 96) u124 124)⟩,⟨(R u84 Z1001 84),(R (R Z2316 u46 46) u61 61),(R (R Z4071 u32 32) u96 96),Z6786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7248 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1276 121),(R Z2771 u125 125),(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨Z454,(R Z7603 u52 52),Z454,Z454⟩,(R u36 Z1724 36),Z3355,(R (R Z5506 u120 120) u124 124)⟩,⟨⟨(R u112 Z799 112),(R (R Z7810 u52 52) u98 98),(R u112 Z799 112),(R u112 Z799 112)⟩,(R u57 Z2089 57),Z3789,(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127)⟩,⟨(R u84 Z1021 84),(R u112 Z2485 112),(R (R Z4431 u32 32) u96 96),(R Z6841 u28 28)⟩⟩,⟨⟨⟨Z269,(R Z7276 u52 52),Z269,Z269⟩,Z1355,(R (R Z2902 u54 54) u64 64),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R Z544 u79 79),(R Z7701 u44 44),(R Z544 u79 79),(R Z544 u79 79)⟩,(R u36 Z1822 36),Z3469,Z5547⟩,⟨Z884,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3859,(R Z5784 u124 124)⟩,⟨Z1072,(R u57 Z2524 57),(R Z4618 u127 127),Z6866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7074 u74 74) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),Z2632,(R (R (R Z4835 u32 32) u96 96) u120 120)⟩,⟨⟨(R u71 Z328 71),(R Z7446 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z3031 57),(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R Z646 u79 79),(R (R Z7750 u28 28) u44 44),(R Z646 u79 79),(R Z646 u79 79)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3591,(R (R (R Z5616 u32 32) u96 96) u127 127)⟩,⟨Z935,Z2237,Z3986,(R (R Z6744 u44 44) u74 74)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7167 u44 44) u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1203 u20 20) u32 32),Z2719,(R Z4965 u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z7526 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),Z3317,(R (R (R Z5441 u32 32) u96 96) u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z7787 u44 44),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2021 71),Z3738,(R (R (R Z5640 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z1006 84),(R (R Z2344 u110 110) u125 125),(R (R Z4203 u32 32) u96 96),(R Z6802 u44 44)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z7253 u28 28) u44 44),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1288,Z2830,Z5193⟩,⟨⟨Z462,Z7613,Z462,Z462⟩,(R u36 Z1770 36),Z3382,(R (R Z5511 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R Z7815 u52 52) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2112 121),Z3806,(R Z5723 u124 124)⟩,⟨Z1044,(R u112 Z2489 112),(R (R Z4439 u32 32) u96 96),(R Z6847 u28 28)⟩⟩,⟨⟨⟨Z288,Z7300,Z288,Z288⟩,Z1373,(R u57 Z2945 57),(R (R (R Z5246 u32 32) u96 96) u127 127)⟩,⟨⟨Z548,(R (R Z7708 u44 44) u98 98),Z548,Z548⟩,Z1871,Z3489,(R (R Z5586 u124 124) u127 127)⟩,⟨(R u84 Z891 84),(R (R (R Z2183 u98 98) u110 110) u122 122),Z3863,Z5803⟩,⟨Z1077,(R u121 Z2542 121),(R (R Z4738 u32 32) u96 96),(R Z6876 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7128 u28 28) u74 74),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1158 71),Z2642,Z4862⟩,⟨⟨(R u7 Z336 7),(R Z7459 u52 52),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u62 (R u30 Z1509 30) 62),(R u121 Z3058 121),(R (R (R Z5351 u32 32) u96 96) u127 127)⟩,⟨⟨Z652,(R (R Z7768 u28 28) u52 52),Z652,Z652⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3656,(R (R Z5621 u32 32) u96 96)⟩,⟨(R u84 Z947 84),Z2241,Z4018,(R Z6756 u98 98)⟩⟩,⟨⟨⟨Z88,Z7185,Z88,Z88⟩,Z1235,(R (R Z2743 u54 54) u61 61),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R u65 Z424 65),(R Z7537 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1700 65),Z3326,Z5467⟩,⟨⟨(R u7 Z720 7),(R (R Z7792 u44 44) u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2030,Z3757,(R (R (R Z5644 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z1013 84),Z2413,Z4274,Z6813⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7262,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1312 u28 28) u58 58),Z2864,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z515,(R Z7656 u44 44),Z515,Z515⟩,Z1803,Z3413,(R (R Z5516 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z7832 u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2121 121),Z3828,(R (R Z5750 u120 120) u124 124)⟩,⟨Z1054,(R u128 (R u112 Z2499 112) 128),(R (R Z4451 u32 32) u96 96),(R Z6852 u44 44)⟩⟩,⟨⟨⟨Z293,(R Z7370 u98 98),Z293,Z293⟩,(R u84 Z1422 84),(R u121 Z2956 121),(R Z5289 u120 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z7723 u44 44),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1903,Z3501,(R (R Z5602 u32 32) u96 96)⟩,⟨Z897,Z2189,Z3875,(R Z5865 u127 127)⟩,⟨(R u30 Z1087 30),(R u121 Z2550 121),(R Z4781 u120 120),Z6910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7018 u44 44),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1123 u94 94),(R (R Z2585 u54 54) u58 58),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨Z298,(R Z7415 u98 98),Z298,Z298⟩,Z1447,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5318⟩,⟨⟨(R Z594 u74 74),(R Z7740 u28 28),(R Z594 u74 74),(R Z594 u74 74)⟩,Z1920,Z3545,(R (R (R Z5607 u32 32) u96 96) u127 127)⟩,⟨(R u84 Z905 84),(R Z2214 u44 44),Z3884,(R (R (R Z5872 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7145 u74 74) u98 98),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1171 71),Z2658,(R Z4892 u124 124)⟩,⟨⟨(R u7 Z343 7),(R (R Z7466 u52 52) u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5433 u32 32) u96 96)⟩,⟨⟨(R u30 Z664 30),(R Z7775 u98 98),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u7 Z1995 7),Z3710,(R (R Z5627 u32 32) u96 96)⟩,⟨(R u84 Z998 84),(R (R Z2292 u100 100) u124 124),Z4058,Z6772⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1270 121),(R (R Z2767 u118 118) u125 125),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z444,(R Z7597 u98 98),Z444,Z444⟩,(R u36 Z1714 36),Z3351,(R Z5502 u127 127)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z7804 u44 44) u98 98),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,(R (R Z2079 u100 100) u120 120),Z3780,(R (R (R Z5649 u32 32) u96 96) u127 127)⟩,⟨(R u84 Z1018 84),(R u112 Z2429 112),(R Z4416 u124 124),(R Z6835 u44 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7273,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2888,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R Z540 u79 79),(R Z7697 u98 98),(R Z540 u79 79),(R Z540 u79 79)⟩,(R Z1815 u100 100),Z3428,Z5538⟩,⟨Z864,Z2136,Z3837,(R Z5759 u124 124)⟩,⟨Z1064,(R u57 Z2512 57),(R (R (R Z4467 u32 32) u96 96) u127 127),(R (R Z6861 u52 52) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7049 u44 44) u74 74),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1128 u94 94) u118 118),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u71 Z322 71),(R Z7436 u98 98),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1487,(R u57 Z3022 57),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z632,(R (R (R Z7744 u28 28) u44 44) u98 98),Z632,Z632⟩,(R (R Z1945 u46 46) u54 54),Z3566,(R (R Z5613 u32 32) u96 96)⟩,⟨Z909,Z2223,Z3939,(R (R Z6740 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7155 u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1177,Z2665,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u71 Z363 71),(R Z7472 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1574 u32 32),(R (R Z3233 u61 61) u64 64),(R (R Z5438 u32 32) u96 96)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z7782,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R u71 Z2016 71),Z3733,(R (R (R Z5631 u32 32) u96 96) u127 127)⟩,⟨(R u84 Z1003 84),(R (R Z2318 u46 46) u61 61),(R (R Z4072 u32 32) u96 96),Z6788⟩⟩,⟨⟨⟨Z141,(R (R Z7249 u28 28) u98 98),Z141,Z141⟩,(R u121 Z1277 121),Z2825,Z5043⟩,⟨⟨Z455,(R Z7605 u98 98),Z455,Z455⟩,(R u36 Z1726 36),Z3357,(R (R Z5507 u120 120) u127 127)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z7812 u44 44) u98 98),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,(R u57 Z2095 57),Z3801,(R Z5715 u124 124)⟩,⟨(R u84 Z1022 84),(R u128 (R u112 Z2486 112) 128),(R (R Z4434 u32 32) u96 96),(R Z6843 u28 28)⟩⟩,⟨⟨⟨Z284,(R Z7283 u44 44),Z284,Z284⟩,Z1358,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R Z545 u79 79),(R Z7703 u52 52),(R Z545 u79 79),(R Z545 u79 79)⟩,(R u36 Z1825 36),Z3471,(R Z5548 u120 120)⟩,⟨(R Z885 u20 20),(R (R Z2160 u44 44) u58 58),Z3860,(R Z5785 u127 127)⟩,⟨Z1074,(R u121 Z2535 121),(R Z4716 u124 124),(R Z6867 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7075 u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),(R Z2634 u52 52),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩,⟨⟨(R u71 Z329 71),(R Z7453 u98 98),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z3032 57),(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R Z647 u79 79),(R (R Z7752 u28 28) u52 52),(R Z647 u79 79),(R Z647 u79 79)⟩,(R (R Z1973 u98 98) u118 118),Z3611,(R (R Z5617 u32 32) u96 96)⟩,⟨(R Z938 u20 20),Z2238,Z4006,(R Z6745 u74 74)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1209 84),Z2735,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u71 Z369 71),(R (R Z7527 u28 28) u44 44),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1604 u79 79) u96 96) u127 127),Z3319,(R (R (R Z5442 u32 32) u96 96) u127 127)⟩,⟨⟨(R u7 Z714 7),Z7788,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2022 71),Z3739,(R (R (R Z5641 u32 32) u96 96) u124 124)⟩,⟨(R u84 Z1010 84),(R (R Z2345 u110 110) u125 125),(R Z4248 u124 124),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7255 u28 28) u52 52),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u30 Z1293 30),Z2836,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z493,(R Z7614 u44 44),Z493,Z493⟩,(R u36 Z1771 36),Z3385,(R (R Z5512 u32 32) u96 96)⟩,⟨⟨(R u1 Z825 1),(R Z7823 u44 44),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 Z2115 121),Z3808,(R Z5741 u124 124)⟩,⟨Z1046,(R u128 (R u112 Z2490 112) 128),(R (R Z4440 u32 32) u96 96),(R Z6848 u98 98)⟩⟩,⟨⟨⟨Z290,(R (R Z7354 u28 28) u98 98),Z290,Z290⟩,Z1389,(R u57 Z2947 57),Z5258⟩,⟨⟨Z551,(R Z7709 u98 98),Z551,Z551⟩,Z1879,Z3495,(R (R Z5598 u32 32) u96 96)⟩,⟨(R u84 Z892 84),(R (R (R Z2185 u74 74) u110 110) u122 122),Z3864,(R Z5810 u127 127)⟩,⟨(R u30 Z1078 30),(R u121 Z2544 121),Z4747,(R Z6878 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1163 71),Z2645,Z4864⟩,⟨⟨(R u7 Z337 7),Z7460,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u62 (R u30 Z1510 30) 62),(R u121 Z3059 121),(R Z5389 u127 127)⟩,⟨⟨Z653,(R Z7769 u98 98),Z653,Z653⟩,(R u7 Z1984 7),Z3672,(R (R (R Z5622 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z948 84),(R u112 Z2269 112),Z4026,Z6757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7192 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1239 57),(R (R Z2744 u54 54) u61 61),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u65 Z430 65),Z7547,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1701 65),Z3335,Z5469⟩,⟨⟨(R u7 Z722 7),(R Z7793 u44 44),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z2036 36),Z3763,(R (R (R Z5645 u32 32) u96 96) u124 124)⟩,⟨(R u84 Z1014 84),Z2415,(R (R Z4317 u32 32) u96 96),(R Z6814 u44 44)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7263 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1316,(R (R Z2872 u120 120) u127 127),(R Z5219 u120 120)⟩,⟨⟨Z519,(R Z7658 u52 52),Z519,Z519⟩,Z1805,Z3422,(R (R Z5517 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z7844 u44 44) u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2123 121),Z3829,(R (R Z5751 u120 120) u127 127)⟩,⟨Z1056,(R u128 (R u112 Z2500 112) 128),(R (R Z4453 u32 32) u96 96),(R Z6854 u52 52)⟩⟩,⟨⟨⟨Z294,(R (R Z7373 u44 44) u98 98),Z294,Z294⟩,Z1423,(R u121 Z2957 121),(R Z5300 u120 120)⟩,⟨⟨Z580,(R (R Z7733 u28 28) u98 98),Z580,Z580⟩,Z1905,Z3505,(R (R Z5603 u32 32) u96 96)⟩,⟨(R u84 Z901 84),Z2207,Z3880,(R (R Z5866 u120 120) u124 124)⟩,⟨Z1088,(R u121 Z2551 121),(R Z4782 u124 124),Z6925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7043 u28 28) u74 74),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1124 u94 94) u118 118),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4824 u124 124)⟩,⟨⟨(R u7 Z317 7),Z7416,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1473 u61 61),(R u57 Z3019 57),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R Z595 u74 74),(R (R Z7741 u28 28) u98 98),(R Z595 u74 74),(R Z595 u74 74)⟩,Z1921,Z3546,(R (R Z5608 u32 32) u96 96)⟩,⟨(R u84 Z906 84),Z2217,Z3895,(R Z6727 u44 44)⟩⟩,⟨⟨⟨Z35,(R (R Z7147 u74 74) u98 98),Z35,Z35⟩,(R u71 Z1172 71),Z2660,(R Z4899 u124 124)⟩,⟨⟨(R u7 Z344 7),Z7468,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1566,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5434 u32 32) u96 96)⟩,⟨⟨Z680,Z7777,Z680,Z680⟩,(R u71 Z2007 71),Z3712,(R (R Z5628 u32 32) u96 96)⟩,⟨(R u84 Z999 84),Z2295,Z4068,(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7220,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1271 121),(R (R Z2769 u118 118) u125 125),(R (R (R Z4988 u32 32) u96 96) u120 120)⟩,⟨⟨Z452,Z7600,Z452,Z452⟩,(R u36 Z1715 36),Z3352,(R Z5504 u124 124)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z7808 u44 44) u98 98),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,Z2083,Z3782,(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124)⟩,⟨(R u84 Z1019 84),Z2438,(R (R Z4425 u32 32) u96 96),(R Z6839 u28 28)⟩⟩,⟨⟨⟨Z247,(R Z7274 u44 44),Z247,Z247⟩,Z1341,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R Z541 u79 79),Z7698,(R Z541 u79 79),(R Z541 u79 79)⟩,(R Z1816 u100 100),Z3430,(R Z5539 u120 120)⟩,⟨Z873,Z2145,Z3854,(R Z5765 u120 120)⟩,⟨Z1067,(R u57 Z2515 57),(R Z4610 u120 120),Z6864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7051 u52 52) u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u71 Z325 71),Z7437,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1490,(R u57 Z3029 57),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z635,(R (R Z7745 u28 28) u98 98),Z635,Z635⟩,(R (R Z1950 u46 46) u54 54),Z3572,(R (R (R Z5614 u32 32) u96 96) u120 120)⟩,⟨Z915,Z2224,Z3973,(R Z6741 u74 74)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7163 u44 44) u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R u84 Z2696 84),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u71 Z364 71),Z7489,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1590,(R (R Z3234 u61 61) u64 64),(R (R Z5439 u32 32) u96 96)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z7783 u44 44),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R u71 Z2018 71),Z3735,(R (R Z5638 u32 32) u96 96)⟩,⟨(R u84 Z1004 84),(R (R Z2320 u46 46) u61 61),Z4082,(R Z6789 u44 44)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z7250 u28 28),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u121 Z1279 121),Z2826,(R Z5045 u124 124)⟩,⟨⟨Z456,(R Z7607 u98 98),Z456,Z456⟩,Z1729,Z3373,(R (R Z5508 u124 124) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7813 u44 44) u52 52) u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2097 57),Z3803,Z5719⟩,⟨Z1023,(R u112 Z2487 112),(R (R Z4435 u32 32) u96 96),(R (R Z6844 u28 28) u44 44)⟩⟩,⟨⟨⟨Z285,(R (R Z7288 u44 44) u52 52),Z285,Z285⟩,(R Z1364 u28 28),(R u57 Z2939 57),(R (R (R Z5244 u32 32) u96 96) u120 120)⟩,⟨⟨Z546,(R Z7705 u98 98),Z546,Z546⟩,(R u36 Z1831 36),Z3472,(R Z5574 u120 120)⟩,⟨(R Z886 u20 20),(R (R Z2161 u46 46) u58 58),Z3861,(R (R Z5786 u120 120) u124 124)⟩,⟨Z1075,(R u121 Z2538 121),(R (R Z4724 u120 120) u124 124),(R Z6870 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7078 u44 44) u74 74),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1141 7),(R Z2635 u52 52),(R (R (R Z4837 u32 32) u96 96) u127 127)⟩,⟨⟨(R u71 Z332 71),Z7454,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z3033 57),(R (R (R Z5349 u32 32) u96 96) u120 120)⟩,⟨⟨(R Z649 u79 79),(R (R Z7759 u28 28) u44 44),(R Z649 u79 79),(R Z649 u79 79)⟩,(R (R Z1974 u110 110) u118 118),Z3613,(R (R Z5619 u32 32) u96 96)⟩,⟨(R Z940 u20 20),Z2239,Z4010,(R (R Z6746 u52 52) u74 74)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7172 u52 52) u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1220 84),(R (R Z2740 u54 54) u61 61),Z4969⟩,⟨⟨(R u71 Z370 71),(R Z7531 u98 98),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u1 Z1663 1),Z3323,Z5454⟩,⟨⟨(R u7 Z716 7),(R Z7789 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2023 71),Z3754,(R (R (R Z5642 u32 32) u96 96) u127 127)⟩,⟨(R u84 Z1011 84),(R (R Z2346 u110 110) u125 125),(R (R Z4261 u32 32) u96 96),(R Z6810 u98 98)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7257 u98 98),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1296,Z2838,Z5204⟩,⟨⟨Z503,(R Z7623 u44 44),Z503,Z503⟩,(R u36 Z1773 36),Z3386,(R (R Z5513 u32 32) u96 96)⟩,⟨⟨(R u1 Z827 1),(R Z7825 u52 52),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u121 Z2117 121),Z3823,(R Z5748 u124 124)⟩,⟨Z1051,(R u128 (R u112 Z2497 112) 128),(R (R Z4447 u32 32) u96 96),Z6849⟩⟩,⟨⟨⟨Z291,Z7365,Z291,Z291⟩,Z1391,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5271⟩,⟨⟨Z557,Z7713,Z557,Z557⟩,Z1899,Z3498,(R (R Z5599 u32 32) u96 96)⟩,⟨(R u84 Z894 84),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z3866,(R (R Z5816 u124 124) u127 127)⟩,⟨Z1079,(R u121 Z2547 121),(R Z4748 u120 120),(R (R Z6879 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7137 u74 74) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1165 71),Z2647,(R Z4866 u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z7461 u98 98),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u62 (R u30 Z1518 30) 62),(R u121 Z3060 121),(R (R Z5418 u32 32) u96 96)⟩,⟨⟨Z657,(R Z7771 u98 98),Z657,Z657⟩,(R u7 Z1986 7),Z3675,(R (R (R Z5623 u32 32) u96 96) u124 124)⟩,⟨(R u84 Z950 84),Z2272,Z4030,Z6759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7195,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),Z2758,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u65 Z431 65),(R Z7557 u44 44),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1703 65),Z3337,Z5476⟩,⟨⟨(R u7 Z723 7),(R Z7796 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z2042 36),Z3775,(R (R (R Z5646 u32 32) u96 96) u127 127)⟩,⟨(R u84 Z1015 84),Z2417,(R (R Z4319 u32 32) u96 96),Z6830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7265 u98 98),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2873 u120 120) u127 127),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z522,Z7659,Z522,Z522⟩,Z1808,Z3424,(R (R (R Z5518 u32 32) u96 96) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7845 u44 44),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2125 121),Z3830,(R (R Z5752 u124 124) u127 127)⟩,⟨Z1058,(R u112 (R Z2502 u110 110) 112),(R (R Z4455 u32 32) u96 96),Z6855⟩⟩,⟨⟨⟨Z295,Z7378,Z295,Z295⟩,(R u84 Z1428 84),(R u121 Z2961 121),(R (R Z5311 u120 120) u127 127)⟩,⟨⟨Z590,(R Z7734 u28 28),Z590,Z590⟩,Z1911,Z3517,(R (R Z5604 u32 32) u96 96)⟩,⟨(R u84 Z902 84),Z2209,Z3881,(R (R Z5868 u124 124) u127 127)⟩,⟨Z1105,Z2560,(R (R Z4786 u32 32) u96 96),Z6939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7045 u74 74) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1126 u94 94) u118 118),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u71 Z319 71),Z7427,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1484,(R u57 Z3020 57),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨Z599,(R (R Z7742 u28 28) u98 98),Z599,Z599⟩,Z1922,Z3550,(R (R Z5611 u32 32) u96 96)⟩,⟨Z907,Z2220,(R (R Z3923 u32 32) u96 96),(R (R Z6738 u28 28) u74 74)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7153 u74 74),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1174 71),Z2661,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u71 Z361 71),Z7469,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1571,Z3231,(R (R Z5435 u32 32) u96 96)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z7778 u44 44),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u71 Z2010 71),Z3713,(R (R (R Z5629 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z1000 84),Z2310,(R (R Z4069 u32 32) u96 96),(R Z6785 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7241,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1274 121),(R (R Z2770 u118 118) u125 125),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨Z453,(R Z7601 u44 44),Z453,Z453⟩,(R u36 Z1723 36),Z3353,(R Z5505 u127 127)⟩,⟨⟨(R u112 Z797 112),(R Z7809 u98 98),(R u112 Z797 112),(R u112 Z797 112)⟩,(R u57 Z2086 57),Z3784,(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127)⟩,⟨(R u84 Z1020 84),(R (R Z2453 u79 79) u127 127),(R (R Z4429 u32 32) u96 96),(R (R Z6840 u28 28) u98 98)⟩⟩,⟨⟨⟨Z268,Z7275,Z268,Z268⟩,Z1352,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z543,Z7700,Z543,Z543⟩,(R u36 Z1819 36),Z3437,Z5545⟩,⟨Z882,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3858,(R Z5777 u124 124)⟩,⟨Z1070,(R u57 Z2518 57),(R Z4614 u124 124),(R Z6865 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7072 u28 28) u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1132 7),Z2613,(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u71 Z326 71),(R (R Z7445 u28 28) u98 98),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z3030 57),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z644,(R Z7749 u28 28),Z644,Z644⟩,Z1954,Z3579,(R (R (R Z5615 u32 32) u96 96) u124 124)⟩,⟨Z917,Z2236,Z3974,(R Z6743 u74 74)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7164 u74 74),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1198,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u71 Z365 71),(R Z7524 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z3235 u61 61) u64 64),(R (R (R Z5440 u32 32) u96 96) u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z7785 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2019 71),Z3737,(R (R Z5639 u32 32) u96 96)⟩,⟨(R u84 Z1005 84),(R (R Z2342 u110 110) u125 125),(R (R Z4201 u32 32) u96 96),(R Z6791 u52 52)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7252 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 Z1280 121),Z2827,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z459,(R Z7609 u98 98),Z459,Z459⟩,Z1765,Z3378,(R (R Z5510 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R Z7814 u44 44) u98 98),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2099 57),Z3805,Z5721⟩,⟨Z1032,(R u128 (R u112 Z2488 112) 128),(R (R Z4436 u32 32) u96 96),(R Z6845 u28 28)⟩⟩,⟨⟨⟨Z287,(R Z7292 u52 52),Z287,Z287⟩,(R Z1365 u28 28),(R u57 Z2940 57),(R (R (R Z5245 u32 32) u96 96) u124 124)⟩,⟨⟨Z547,(R Z7707 u98 98),Z547,Z547⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3488,(R Z5575 u124 124)⟩,⟨Z889,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3862,(R (R Z5788 u124 124) u127 127)⟩,⟨Z1076,(R u121 Z2541 121),(R (R Z4732 u124 124) u127 127),(R Z6874 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7080 u52 52) u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1146 7),(R Z2637 u52 52),Z4855⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z7456,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R u62 (R u30 Z1507 30) 62),(R u57 Z3034 57),(R (R (R Z5350 u32 32) u96 96) u124 124)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z7764 u28 28) u44 44) u52 52),(R Z651 u79 79),(R Z651 u79 79)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3651,(R (R Z5620 u32 32) u96 96)⟩,⟨(R u84 Z945 84),Z2240,Z4014,(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z7179,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2741 u54 54) u61 61),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u1 Z389 1),(R Z7535 u44 44),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1698 65),Z3325,Z5460⟩,⟨⟨(R u7 Z719 7),Z7790,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2024,Z3756,(R (R Z5643 u32 32) u96 96)⟩,⟨(R u84 Z1012 84),Z2401,(R (R Z4263 u32 32) u96 96),Z6811⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7260,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u30 Z1305 30),Z2863,Z5208⟩,⟨⟨Z514,Z7636,Z514,Z514⟩,Z1791,Z3388,(R (R Z5515 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z7828 u44 44) u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2119 121),Z3827,(R Z5749 u127 127)⟩,⟨Z1053,(R u112 Z2498 112),(R (R Z4448 u32 32) u96 96),Z6851⟩⟩,⟨⟨⟨Z292,Z7367,Z292,Z292⟩,Z1393,(R u121 Z2955 121),(R Z5282 u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z7714 u44 44),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1900,Z3500,(R (R Z5600 u32 32) u96 96)⟩,⟨Z895,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z3868,(R Z5864 u124 124)⟩,⟨(R u30 Z1081 30),(R u121 Z2548 121),(R (R Z4771 u32 32) u96 96),(R Z6883 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7140 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1167 71),Z2649,(R Z4881 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z7463 u98 98),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 (R u30 Z1519 30) 62),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5430 u127 127)⟩,⟨⟨(R u30 Z658 30),(R (R Z7772 u44 44) u98 98),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u7 Z1990 7),Z3707,(R (R (R Z5624 u32 32) u96 96) u127 127)⟩,⟨(R u84 Z952 84),(R u112 Z2275 112),(R Z4042 u124 124),(R Z6760 u44 44)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7198 u44 44),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1265 121),Z2761,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R Z436 u74 74),(R (R Z7562 u44 44) u52 52),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u65 Z1704 65),Z3339,(R Z5479 u124 124)⟩,⟨⟨(R u7 Z725 7),(R (R Z7799 u44 44) u98 98),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u112 Z2058 112),Z3776,(R (R (R Z5647 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z1016 84),(R Z2423 u48 48),(R (R Z4371 u32 32) u96 96),(R Z6831 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7267 u98 98),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z2875 u120 120) u127 127),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z529,Z7668,Z529,Z529⟩,(R Z1813 u100 100),Z3425,(R (R (R Z5519 u32 32) u96 96) u124 124)⟩,⟨(R u65 Z856 65),(R u121 Z2126 121),Z3833,Z5755⟩,⟨Z1060,Z2507,(R (R (R Z4459 u32 32) u96 96) u120 120),(R (R Z6859 u44 44) u98 98)⟩⟩,⟨⟨⟨Z296,(R Z7379 u44 44),Z296,Z296⟩,(R u84 Z1434 84),(R u121 Z2962 121),Z5313⟩,⟨⟨Z591,(R (R Z7737 u28 28) u44 44),Z591,Z591⟩,Z1914,Z3519,(R (R (R Z5605 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z903 84),(R Z2212 u44 44),Z3882,(R (R Z5869 u120 120) u124 124)⟩,⟨Z1108,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4800 u32 32) u96 96),(R Z7007 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16483 ok16483)
