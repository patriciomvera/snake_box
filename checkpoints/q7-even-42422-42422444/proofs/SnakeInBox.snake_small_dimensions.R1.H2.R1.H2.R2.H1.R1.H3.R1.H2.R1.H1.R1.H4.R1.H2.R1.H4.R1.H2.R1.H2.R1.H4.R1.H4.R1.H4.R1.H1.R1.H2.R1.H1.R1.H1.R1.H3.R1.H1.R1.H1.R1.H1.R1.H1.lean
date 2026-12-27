import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s42935 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 15436406946) (lf 8264979113515059462196) (lf 15436406946) (lf 15436406946)) (node (lf 5436465223) (lf 1130517866820010022) (lf 5436465223) (lf 5436465223)) (node (lf 909391) (lf 7969930278730879074340) (lf 909391) (lf 909391))) (node (node (lf 647185) (lf 131951596797976) (lf 647185) (lf 647185)) (node (lf 131954281685136) (lf 8265006138411358617658) (lf 131954281685136) (lf 131954281685136)) (node (lf 972894631594852500) (lf 909801896485765128) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986667575)) (node (node (lf 7822230220957885309060) (lf 9150593952646429409308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911276699) (lf 9150621000632472748108) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008927826794610844) (lf 7674737324360576057356) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162391)) (node (node (lf 120956816408716) (lf 117661971955796) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 1130493676355878932) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1071953475719790614) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437))) (node (node (node (lf 1409359877) (lf 8486204919017992585240) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 8265060178308352278580) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1130512369932877872) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510992464) (lf 8781623050071129653290) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (node (lf 4094074917) (lf 8855473085556978401338) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571270) (lf 8781650052977196253192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905708339416)) (node (node (lf 1677910025) (lf 100067638165556) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 9150621011627589025888) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 6125012668180596998164) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277089)) (node (node (lf 14966841503) (lf 8855247897879028072492) (lf 14966841503) (lf 14966841503)) (node (lf 1468229559387799623) (lf 138001460477974) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8781695141208057757862) (lf 999913472794427414) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 7084324427007554584600) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 9150666023434607001652) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 1130534361507938372) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 8560262132181328658494) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161687) (lf 8486511185782886891584) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769369) (lf 8559955859918876213260) (lf 66526963769369) (lf 66526963769369)) (lf 210014103650366)) (node (node (lf 14496768136) (lf 117659958689846) (lf 14496768136) (lf 14496768136)) (node (lf 105565935583390) (lf 1130496974085505032) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958095056) (lf 7674638249566820237332) (lf 123709958095056) (lf 123709958095056)) (lf 3178801)) (node (node (lf 2885984291) (lf 8265006130714777223212) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1130517866014703642) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449976875) (lf 7969930273233320935450) (lf 7449976875) (lf 7449976875)) (lf 3342697))) (node (node (node (lf 9887797112474236461060) (lf 100065759117336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130534363252768862) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 8781623065464292442182) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 8486340029205837201436) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 131955757547606) (lf 8120705077) (lf 8120705077)) (node (lf 1117015867454570648) (lf 882782497342226444) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260681)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 1581232) (lf 1130493675819008012) (lf 1581232) (lf 1581232)) (node (lf 15637979301) (lf 96760244731926) (lf 15637979301) (lf 15637979301)) (lf 3506491)) (node (node (lf 11611185315) (lf 9150503889449974857772) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 138004682096672) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 972885277557686304) (lf 7584194605) (lf 7584194605)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 7527136372163099492404) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130500274902138922) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235982) (lf 8560262118987189125158) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1216014783430770704) (lf 8265060162915189489688) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1071931485487022088) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 10256632915856673923090) (lf 98967589650476) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1126004372998013082) (lf 8855401042256591503444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690001999) (lf 7969930265536739541004) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 2214846491) (lf 131955757547606) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1130507970007253012) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 891820483057057814) (lf 131407277777063) (lf 131407277777063)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 8265096207105371308084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130531061630828592) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 7674737344151785357360) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731940489) (lf 123155772080156) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 131954281152576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621101254) (lf 666609712812425228) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 892989)) (node (node (lf 2214797333) (lf 112162266251316) (lf 2214797333) (lf 2214797333)) (node (lf 35738356211759) (lf 16845283360) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 882786895388737556) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 53328528777241) (lf 7822239236948668891180) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 138003205521430) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 738675003700281370) (lf 1908841) (lf 1908841)) (lf 3440987))) (node (node (node (lf 145136608681988) (lf 8855211858086892765208) (lf 145136608681988) (lf 145136608681988)) (node (lf 1062946280693907620) (lf 7896044233139708969014) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670224) (lf 1130534361642156102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 8781587035567761784900) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 8855247889082935050268) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 9150620994035402981440) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 882782497342144524) (lf 119311441764505) (lf 119311441764505)) (lf 3219847)) (node (node (lf 1946378259) (lf 136351656640566) (lf 1946378259) (lf 1946378259)) (node (lf 4362592317) (lf 1130512367248523272) (lf 4362592317) (lf 4362592317)) (node (lf 843875) (lf 7674728321559367811092) (lf 843875) (lf 843875)) (lf 3326257)) (node (node (lf 11476967587) (lf 112161729380396) (lf 11476967587) (lf 11476967587)) (node (lf 13826097355) (lf 1130534358689366042) (lf 13826097355) (lf 13826097355)) (node (lf 7449698347) (lf 792726996127137824) (lf 7449698347) (lf 7449698347)) (lf 3457387))) (node (node (node (lf 112711552868493) (lf 8264979098121896673304) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 8265060179407863906358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486509076) (lf 7231754255613330292744) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 991349) (lf 8781623067663315697738) (lf 991349) (lf 991349))) (node (node (lf 99516071190661) (lf 9150449837458353291292) (lf 99516071190661) (lf 99516071190661)) (node (lf 1405189058732671000) (lf 136354475212896) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 5570650139) (lf 999876089398689804) (lf 5570650139) (lf 5570650139)) (lf 3195149)) (node (node (lf 15944730714125) (lf 136352327729216) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 1130500272888872972) (lf 6644342851) (lf 6644342851)) (node (lf 127558517031076) (lf 114354578259990) (lf 127558517031076) (lf 127558517031076)) (lf 3350935)) (node (node (lf 11611185285) (lf 8265105209906579554348) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301381) (lf 1130507971080994852) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 972886377069330464) (lf 16175177901) (lf 16175177901)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 112162266251316) (lf 3959808043) (lf 3959808043)) (node (lf 7449862223) (lf 1130514568553513002) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235982) (lf 7969786166841337839658) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 13825720464) (lf 9150539907251877609496) (lf 13825720464) (lf 13825720464)) (node (lf 12148170899) (lf 8265060181606887161914) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 999873890375434248) (lf 52232641372183) (lf 52232641372183)) (lf 2039929)) (node (node (lf 10256777044239291965458) (lf 1409068) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094124077) (lf 9150593983432754987092) (lf 4094124077) (lf 4094124077)) (node (lf 778327) (lf 8781623033578455236620) (lf 778327) (lf 778327)) (lf 3277083)) (node (node (lf 2080595991) (lf 131956831289446) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1130525562193559572) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 1071964470836232214) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 112160387203096) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 8265105214304626065460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298487312) (lf 1130514569895690302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057856721) (lf 7969930285327948841008) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940553) (lf 6862963500321660567580) (lf 14026940553) (lf 14026940553)) (node (lf 12148048020) (lf 8486421113790339317824) (lf 12148048020) (lf 12148048020)) (node (lf 66526426882133) (lf 6493920523659648335884) (lf 66526426882133) (lf 66526426882133)) (lf 1941725)) (node (node (lf 48930482233353) (lf 126455917625396) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341807) (lf 138004682154094) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315872) (lf 999880487445200916) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326247)) (node (node (lf 87045020344130017658339344) (lf 102266124582956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126458200121538) (lf 1130493676758532122) (lf 126458200121538) (lf 126458200121538)) (node (lf 197920146980969) (lf 972862187813208090) (lf 197920146980969) (lf 197920146980969)) (lf 3408225))) (node (node (node (lf 83572548509828) (lf 98966247473176) (lf 83572548509828) (lf 83572548509828)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 696403) (lf 1130534361910591562) (lf 696403) (lf 696403)) (node (lf 13651122103079349665842) (lf 8781695121958818873412) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 131955086458956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930389) (lf 1071933684510277644) (lf 136904298930389) (lf 136904298930389)) (lf 3285391)) (node (node (lf 10404224882845128286226) (lf 117660227125306) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738356162593) (lf 1130525561388253192) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 8781541973183208931348) (lf 15504007363) (lf 15504007363)) (lf 3178809)) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 138000520839200) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545496010794) (lf 972874282441244704) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 3408241))) (node (node (node (lf 112711552966797) (lf 7896071238244798824472) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 8486457137089800208438) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330785941) (lf 5682263782215928414216) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 8781650092559614853200) (lf 991351) (lf 991351))) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638710399003) (lf 8265096220299510841420) (lf 34638710399003) (lf 34638710399003)) (node (lf 190221015138330) (lf 7969759128750899150860) (lf 190221015138330) (lf 190221015138330)) (lf 3326221)) (node (node (lf 10478020865789331144716) (lf 1835104) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 1130514566540247052) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482311) (lf 792726996127137814) (lf 57731273482311) (lf 57731273482311)) (lf 3195205)) (node (node (lf 56628540203047) (lf 8855473077860397006892) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 1130525563267301412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 999913472794427424) (lf 1957999) (lf 1957999)) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 7084252369413516525592) (lf 1597603) (lf 1597603)) (node (lf 11544125602) (lf 126455917625396) (lf 11544125602) (lf 11544125602)) (node (lf 16040730831) (lf 1130525563669954602) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 8781541985277836836906) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 7969930263337716285448) (lf 122610110881991) (lf 122610110881991)) (lf 136905775456473)) (node (node (lf 1677910037) (lf 123156845821996) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 8486511197877514797142) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 891794094777614356) (lf 123160269340878) (lf 123160269340878)) (lf 3522845)) (node (node (lf 6375596055) (lf 98967589650476) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 137999715434518) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1071965570347876374) (lf 131407143297191) (lf 131407143297191)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 8855446060660679245876) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 1130534361105285182) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 8781623053369664536624) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 1543675923) (lf 1543675923)) (node (lf 3691307031) (lf 9150539929242110165056) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 7453151215494289850380) (lf 66526426882073) (lf 66526426882073)) (lf 7449862207)) (node (node (lf 10268868744) (lf 105565330604086) (lf 10268868744) (lf 10268868744)) (node (lf 106115691372703) (lf 1130488177992351752) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179345) (lf 7305676346494193844244) (lf 123710025179345) (lf 123710025179345)) (lf 3260715)) (node (node (lf 87046201075363972919787536) (lf 9150422824656682041388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5167996995) (lf 1130507970409906202) (lf 5167996995) (lf 5167996995)) (node (lf 16712081641) (lf 7969786158045244817434) (lf 16712081641) (lf 16712081641)) (lf 3514795))) (node (node (node (lf 1155085) (lf 8264952076524132401176) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1130534362313244752) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8191291226307494019142) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 7527109337371195686940) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362526745) (lf 126458065109076) (lf 4362526745) (lf 4362526745)) (node (lf 1117015867454570708) (lf 7969687071156861091852) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3514795)) (node (node (lf 86871888846994) (lf 136351925076026) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953567408) (lf 1130484879725854732) (lf 12953567408) (lf 12953567408)) (node (lf 15906660549) (lf 8781587009179482718228) (lf 15906660549) (lf 15906660549)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 7896125292435443646508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124496039062568972) (lf 138002265882656) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 925805) (lf 936853181466918944) (lf 925805) (lf 925805)) (lf 3359091))) (node (node (node (lf 918828892453732493) (lf 116558433779736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105564995944592) (lf 105565599039546) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307415701) (lf 8781316786604770230280) (lf 119311307415701) (lf 119311307415701)) (node (lf 974951) (lf 8781695136252470034526) (lf 974951) (lf 974951))) (node (node (lf 7822122132367603810436) (lf 8855392004271011168284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11584834534455804051498) (lf 8265105227498765598796) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101304989) (lf 7969786150348663422988) (lf 15101304989) (lf 15101304989)) (lf 3260687)) (node (node (lf 121506572230797) (lf 117661435084876) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 1130534357749841932) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 882802288551657494) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 1324114369164197927) (lf 8855256909476329340980) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8707854107422429315212) (lf 1130507971215212582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1071975465952673824) (lf 7584210991) (lf 7584210991)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 126456052375714) (lf 8855274923874838855732) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376005711) (lf 1130522264866586662) (lf 6376005711) (lf 6376005711)) (node (lf 909359) (lf 8191291207615796346916) (lf 909359) (lf 909359))) (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 8855301948771138011194) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 936823494652641288) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712130791)) (node (node (lf 47830836387863) (lf 8855473069064303984668) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 9150666036628746534988) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7969885229540465754124) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 990878240020267148) (lf 131955623329876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1130494775867523092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 936853181466918934) (lf 128108608643239) (lf 128108608643239)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 8855139800492854706200) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 8486421107193269551156) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1130514568956166192) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 7969849220534656024624) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1277980) (lf 3288604689) (lf 3288604689)) (node (lf 4094074901) (lf 112163071557696) (lf 4094074901) (lf 4094074901)) (node (lf 999917878962176198) (lf 8781695088973470040072) (lf 999917878962176198) (lf 999917878962176198)) (lf 16712007896)) (node (node (lf 48929945346057) (lf 102266661453876) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 9150666047623862812768) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609909481630) (lf 7969687075554907602964) (lf 122609909481630) (lf 122609909481630)) (lf 3293473)) (node (node (lf 122058542669978) (lf 9150395803058917769260) (lf 122058542669978) (lf 122058542669978)) (node (lf 12027736550504854511682) (lf 138001997414422) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 1071971067906097174) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342681))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 7084387493895012302902) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670284) (lf 1130514570432561222) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958563) (lf 8781623061066245931070) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 8855446067257749012544) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987498008) (lf 8781316788803793485836) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3162371)) (node (node (lf 118757524668552) (lf 123157516910646) (lf 118757524668552) (lf 118757524668552)) (node (lf 105565935550622) (lf 1130500272620437512) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958062288) (lf 8781442893991406600212) (lf 123709958062288) (lf 123709958062288)) (lf 3211569)) (node (node (lf 3422855203) (lf 8486367059599694495788) (lf 3422855203) (lf 3422855203)) (node (lf 113263389532354) (lf 1130522264061280282) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315480619) (lf 8191327230915257237530) (lf 7315480619) (lf 7315480619)) (lf 3359083))) (node (node (node (lf 9887797121270329483268) (lf 102264782405656) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 5460866824533992112136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 8781650087062056714310) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 9150422815860589019164) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120606745) (lf 136353804124246) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454554264) (lf 891789696731185164) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3293449)) (node (node (lf 18143888236565) (lf 123158187999296) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 15906414757) (lf 107756703186966) (lf 15906414757) (lf 15906414757)) (lf 3244351)) (node (node (lf 12148056227) (lf 8486457131592242069548) (lf 12148056227) (lf 12148056227)) (node (lf 121509793849541) (lf 1130494776941264932) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 999906875724562464) (lf 7315497005) (lf 7315497005)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 32438747504683) (lf 7822284277342989189172) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1130507971483648042) (lf 7449731147) (lf 7449731147)) (node (lf 16108085478) (lf 7231916403891613597738) (lf 16108085478) (lf 16108085478))) (node (node (lf 1302673) (lf 7896161310237346398232) (lf 1302673) (lf 1302673)) (node (lf 12282405043) (lf 117660227125306) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 693629111553441800) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943)) (node (node (lf 10256777031044749778962) (lf 100067101294636) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1126002723126591642) (lf 9150548947436481200212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338135) (lf 8781587004781436207116) (lf 6510338135) (lf 6510338135)) (lf 3162395)) (node (node (lf 2214846487) (lf 136353804124246) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 1130512368053829652) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288199) (lf 909834881834975254) (lf 135805324288199) (lf 135805324288199)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 8486457135990288580660) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1130534360165761072) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7969885249331675054128) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 131951865233436) (lf 11879456909) (lf 11879456909)) (node (lf 12148162724) (lf 136352327729216) (lf 12148162724) (lf 12148162724)) (node (lf 1108007568553951430) (lf 6051198665889813790732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 208914994790460)) (node (node (lf 1677893641) (lf 116560312827956) (lf 1677893641) (lf 1677893641)) (node (lf 4362592311) (lf 138000118751274) (lf 4362592311) (lf 4362592311)) (node (lf 53332689952801) (lf 891794094777696276) (lf 53332689952801) (lf 53332689952801)) (lf 3227943)) (node (node (lf 53328528777233) (lf 8264961094718503436332) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023109831) (lf 138003608223766) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 747682203089240090) (lf 66528037642343) (lf 66528037642343)) (lf 3473755))) (node (node (node (lf 145137145552900) (lf 6715425574329711493144) (lf 145137145552900) (lf 145137145552900)) (node (lf 1062946280693907596) (lf 8264979114614571089974) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898653840) (lf 1130517869235929162) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 8191327254005001420868) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 9150395794262824747036) (lf 29139004497941) (lf 29139004497941)) (node (lf 135252682399922) (lf 116561923440716) (lf 135252682399922) (lf 135252682399922)) (node (lf 136904298930391) (lf 891789696731103244) (lf 136904298930391) (lf 136904298930391)) (lf 3227907)) (node (node (lf 3959660571) (lf 105565599039546) (lf 3959660571) (lf 3959660571)) (node (lf 35738356260913) (lf 1130514566271811592) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892579) (lf 8191237155624174780436) (lf 1892579) (lf 1892579)) (lf 3391797)) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 13691871426) (lf 137999715434528) (lf 13691871426) (lf 13691871426)) (node (lf 6644391979) (lf 1071950177184858144) (lf 6644391979) (lf 6644391979)) (lf 3506539))) (node (node (node (lf 95118293049477) (lf 8855274908481676066840) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 8486421108292781178934) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530437) (lf 7453115184498247565320) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 8191327260602071187536) (lf 958549) (lf 958549))) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058732654616) (lf 131956831289446) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 190221820510282) (lf 1071933684510359564) (lf 190221820510282) (lf 190221820510282)) (lf 3244301)) (node (node (lf 33537051025429) (lf 1671244) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 129757540286628) (lf 118753161642006) (lf 129757540286628) (lf 129757540286628)) (lf 3522881)) (node (node (lf 12148056197) (lf 9150548925446248644652) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323589) (lf 1130512369127571492) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 999907975236206624) (lf 1941709) (lf 1941709)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 6346382606463792283672) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14027448523) (lf 1130517867088445482) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 7969849217236121141290) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187857) (lf 8265105198911463276568) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 8486421110491804434490) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 7453367386077380771848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147497)) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 8855473099850629562452) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 8781695091172493295628) (lf 778319) (lf 778319)) (lf 3293467)) (node (node (lf 4228112411) (lf 136354877866086) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 1130534358286712852) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 909835981346619414) (lf 131407143526567) (lf 131407143526567)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 8486466143189543338036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078771728) (lf 1130517868430622782) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057856689) (lf 8781587024572645507120) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 7084324429206577840156) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 7896161332227578953792) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 7010429357724455305228) (lf 48934106603545) (lf 48934106603545)) (lf 16779149532)) (node (node (lf 5972959257) (lf 131953475846196) (lf 5972959257) (lf 5972959257)) (node (lf 96111964126363120197550110) (lf 1130480481410842632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401054597152) (lf 1071938082556870676) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162411)) (node (node (lf 87046200935750735069642768) (lf 7822257251347178405932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126458200178887) (lf 1130494776270176282) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175145191) (lf 6494019610548032061466) (lf 16175145191) (lf 16175145191)) (lf 3440993))) (node (node (node (lf 9664798852) (lf 7527082313574408159256) (lf 9664798852) (lf 9664798852)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 712787) (lf 1130522267685158992) (lf 712787) (lf 712787)) (node (lf 2056439) (lf 7674755370644922777670) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122309) (lf 7527091322972686172188) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362526773) (lf 136353133035596) (lf 4362526773) (lf 4362526773)) (node (lf 123709622493337) (lf 6051225687487578062860) (lf 123709622493337) (lf 123709622493337)) (lf 3318163)) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575905) (lf 1130531058946473992) (lf 4362575905) (lf 4362575905)) (node (lf 15504007331) (lf 7674755343157132083220) (lf 15504007331) (lf 15504007331)) (lf 3227961)) (node (node (lf 15235080355) (lf 131952938975276) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 138001460477984) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630362445313294378) (lf 1071953475719790624) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3457393))) (node (node (node (lf 774704907479523460) (lf 8265006119719660945432) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607917) (lf 8265105215404137693238) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 666607513789169672) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 8781695128555888640080) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136348821) (lf 136349911810076) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115755) (lf 8486457149184428113996) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297153620230170) (lf 8781415867995595816972) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3162383)) (node (node (lf 10478020867438799912972) (lf 1884262) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624713411) (lf 1130517865075179532) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 891806189405683734) (lf 61029942616135) (lf 61029942616135)) (lf 3260741)) (node (node (lf 1324087980348203042) (lf 9150666019036560490540) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8117504253868195217548) (lf 1130534359360454692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 1071971067906097184) (lf 7584211047) (lf 7584211047)) (lf 3219847)))) (node (node (node (node (lf 106663500726404) (lf 85772107743256) (lf 106663500726404) (lf 106663500726404)) (node (lf 12483657899) (lf 131953475846196) (lf 12483657899) (lf 12483657899)) (node (lf 13893198023) (lf 1130534359763107882) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 8781587021274110623786) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 8265105217603160948794) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 8191291192222633558024) (lf 135804250415303) (lf 135804250415303)) (lf 136905708339416)) (node (node (lf 18143619768329) (lf 126455380754476) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074925) (lf 8855446079352376918102) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 936830091722407956) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178785)) (node (node (lf 6375858207) (lf 7527082324569524437036) (lf 6375858207) (lf 6375858207)) (node (lf 1468220762757849154) (lf 137999849668630) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 135805189808295) (lf 936859778536783894) (lf 135805189808295) (lf 135805189808295)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 9150593965840568942644) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 1130512371275055172) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 8781695110963702595632) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 8265105220901695832128) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 7674512144379207122956) (lf 66526963769429) (lf 66526963769429)) (lf 210014640652382)) (node (node (lf 118757524668552) (lf 1490998) (lf 118757524668552) (lf 118757524668552)) (node (lf 105015911309471) (lf 137997836353544) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709890961617) (lf 8781415872393642328084) (lf 123709890961617) (lf 123709890961617)) (lf 3309867)) (node (node (lf 87046201075363972785569808) (lf 105564659515436) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 630859) (lf 1130511268944838682) (lf 630859) (lf 630859)) (node (lf 136355549880550) (lf 7453376403172240179226) (lf 136355549880550) (lf 136355549880550)) (lf 3457383))) (node (node (node (lf 24740152582149) (lf 8486313005409049673752) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 999917872384557144) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 8781587036667273412678) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235091) (lf 7822257242551085383708) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705079) (lf 131955623329876) (lf 8120705079) (lf 8120705079)) (node (lf 1008925627905638552) (lf 738667307118886924) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178761)) (node (node (lf 102265185861787) (lf 1572928) (lf 102265185861787) (lf 102265185861787)) (node (lf 12953567408) (lf 137998104707084) (lf 12953567408) (lf 12953567408)) (node (lf 15906660517) (lf 8191327227616722354196) (lf 15906660517) (lf 15906660517)) (lf 3391803)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 138002668584992) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893005) (lf 972881979022753824) (lf 893005) (lf 893005)) (lf 3391859))) (node (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281685164) (lf 7527136375461634375738) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510330671253) (lf 693629111150755848) (lf 121510330671253) (lf 121510330671253)) (lf 974935)) (node (node (lf 7822230220957885309074) (lf 9150539909450900865052) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455804051482) (lf 8855446073854818779212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 8781442889593360089100) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 121506572181645) (lf 126457528238156) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 137998641578004) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 891809487940616214) (lf 61029808365607) (lf 61029808365607)) (lf 3260743)) (node (node (lf 10847144912193109418018) (lf 7084387492795500675124) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854109071898083468) (lf 1130511269750145062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 1071978764487606304) (lf 7584211047) (lf 7584211047)) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 15436529831) (lf 9150422829054728552500) (lf 15436529831) (lf 15436529831)) (node (lf 7449747535) (lf 1130525563401519142) (lf 7449747535) (lf 7449747535)) (node (lf 7449927759) (lf 8560262117887677497380) (lf 7449927759) (lf 7449927759))) (node (node (lf 647199) (lf 7822338305145354944536) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573102740) (lf 972852292208476168) (lf 990910679573102740) (lf 990910679573102740)) (lf 16712130775)) (node (node (lf 47832447000599) (lf 9150620974244193681436) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998078634) (lf 8265105231896812109908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338135) (lf 8781541968785162420236) (lf 6510338135) (lf 6510338135)) (lf 3277079)) (node (node (lf 120956816359564) (lf 136353669906516) (lf 120956816359564) (lf 120956816359564)) (node (lf 1613893) (lf 1130496974890811412) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 972881979022753814) (lf 135805726957799) (lf 135805726957799)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 9150287705672744402968) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 9150503893848021368884) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 1130517867491098672) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510795824) (lf 7305793455477668479024) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 116561118134336) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568621101266) (lf 666609712141336588) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2056379)) (node (node (lf 5972893719) (lf 105565196386356) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244527) (lf 9150666050922397696102) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 738671705165398036) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 53328528793629) (lf 100067101294636) (lf 53328528793629) (lf 53328528793629)) (node (lf 118211393151171) (lf 138002265882646) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266164902) (lf 999917870841004054) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067))) (node (node (node (lf 1188963496839159812) (lf 7527046284777389129752) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130303739076749) (lf 102266795671606) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 1130517868967493702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 8781541999571487998020) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 9150593972437638709312) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 76967961608204) (lf 123709622509781) (lf 123709622509781)) (lf 3187075)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (node (lf 105015844192414) (lf 1130507969201946632) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709823844560) (lf 7305793440084505690132) (lf 123709823844560) (lf 123709823844560)) (lf 3244337)) (node (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 1130525562596212762) (lf 113263389532354) (lf 113263389532354)) (node (lf 7449894987) (lf 8560262112390119358490) (lf 7449894987) (lf 7449894987)) (lf 3391851))) (node (node (node (lf 95118293082253) (lf 7527109335172172431384) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 5682227753418909384712) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 8781695123058330501190) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705049) (lf 126458870415456) (lf 8120705049) (lf 8120705049)) (node (lf 6376022091) (lf 936825693675978764) (lf 6376022091) (lf 6376022091)) (lf 3326217)) (node (node (lf 18143888236557) (lf 126456722931776) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1130496974353940492) (lf 4765294659) (lf 4765294659)) (node (lf 129757943185604) (lf 108856349032470) (lf 129757943185604) (lf 129757943185604)) (lf 3277119)) (node (node (lf 99517413499013) (lf 8855392013067104190508) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 1130496975964553252) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974509) (lf 1071964470836232224) (lf 1974509) (lf 1974509)) (lf 3375481)))) (node (node (node (node (lf 1161964990027153412) (lf 3506559) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3154485291) (lf 8265006135112823734324) (lf 3154485291) (lf 3154485291)) (node (lf 6375989319) (lf 1130511270018580522) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 7305703380186586021930) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 8486457120597125791768) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 747672307484590088) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 10256777044238889312274) (lf 102266124582956) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4362575931) (lf 8486511196778003169364) (lf 4362575931) (lf 4362575931)) (node (lf 53332690001951) (lf 8191327223218675843084) (lf 53332690001951) (lf 53332690001951)) (lf 3195163)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 1130514567077117972) (lf 14295802051) (lf 14295802051)) (node (lf 135805324288167) (lf 936856480001851414) (lf 135805324288167) (lf 135805324288167)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 8855392017465150701620) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502292496) (lf 1130511271360757822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192074417) (lf 8781541988576371720240) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 136349911810076) (lf 14026940557) (lf 14026940557)) (node (lf 12148162708) (lf 7822338327135587500096) (lf 12148162708) (lf 12148162708)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (lf 2056429)) (node (node (lf 5972893717) (lf 117659824472116) (lf 5972893717) (lf 5972893717)) (node (lf 4362592287) (lf 138002266234954) (lf 4362592287) (lf 4362592287)) (node (lf 53332287299617) (lf 936830091722489876) (lf 53332287299617) (lf 53332287299617)) (lf 3260711)) (node (node (lf 53330676293661) (lf 8855256905078282829868) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570228418) (lf 138004682096662) (lf 117661570228418) (lf 117661570228418)) (node (lf 197919610052710) (lf 891797393312579610) (lf 197919610052710) (lf 197919610052710)) (lf 3490139))) (node (node (node (lf 145137145610249) (lf 6862999526919656341528) (lf 145137145610249) (lf 145137145610249)) (node (lf 1062944631225090188) (lf 8486340043499488362550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1130522267282505802) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8560262135479863541828) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 6863008536317934354460) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252212596902) (lf 117661435084876) (lf 135252212596902) (lf 135252212596902)) (node (lf 123709622509721) (lf 909804095509020684) (lf 123709622509721) (lf 123709622509721)) (lf 3252619)) (node (node (lf 3959676955) (lf 1523770) (lf 3959676955) (lf 3959676955)) (node (lf 4362592305) (lf 1130517864806744072) (lf 4362592305) (lf 4362592305)) (node (lf 1859779) (lf 8781532965983954173972) (lf 1859779) (lf 1859779)) (lf 3424565)) (node (node (lf 15235063971) (lf 117659287601196) (lf 15235063971) (lf 15235063971)) (node (lf 13826089154) (lf 137999849668640) (lf 13826089154) (lf 13826089154)) (node (lf 1630363545496207434) (lf 882802288551657504) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 3285391))) (node (node (node (lf 112710479093893) (lf 105563317338136) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 9150503894947532996662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 7674476113383164837896) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 8560262142076933308496) (lf 958517) (lf 958517))) (node (node (lf 117110136316053) (lf 117658213859356) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (node (lf 190221820510234) (lf 7969732107153134878732) (lf 190221820510234) (lf 190221820510234)) (lf 3260685)) (node (node (lf 18143888187405) (lf 1736788) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 1130511268005314572) (lf 5570617411) (lf 5570617411)) (node (lf 129757942939812) (lf 122052099178518) (lf 129757942939812) (lf 129757942939812)) (lf 3547567)) (node (node (lf 810742502000967812) (lf 8855446056262632734764) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 1130514568150859812) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941677) (lf 1071965570347876384) (lf 1941677) (lf 1941677)) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 6641530511643681980440) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 972870985852846122) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 7674737340853250474026) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 8486466127796380549144) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8265096210403906191418) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 7674728314962298044424) (lf 122610110882003) (lf 122610110882003)) (lf 8121032793)) (node (node (lf 18143619768341) (lf 116559775957036) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575925) (lf 9150621005030519259220) (lf 4362575925) (lf 4362575925)) (node (lf 123710025162959) (lf 81366008119316) (lf 123710025162959) (lf 123710025162959)) (lf 3375389)) (node (node (lf 6375596059) (lf 136355548954736) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 137999044263958) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 936857579513495574) (lf 127008828350631) (lf 127008828350631)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 8855401024664405458996) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 1130522266477199422) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 8191327243009885143088) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 936845489248239752) (lf 94568469331996) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228309031) (lf 8265096213702441074752) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 7231790286609372577804) (lf 66526963769431) (lf 66526963769431)) (lf 7986864191)) (node (node (lf 5972893705) (lf 136351522422836) (lf 5972893705) (lf 5972893705)) (node (lf 106115691405495) (lf 1130484879457419272) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025212121) (lf 8781388850795878055956) (lf 123710025212121) (lf 123710025212121)) (lf 3195179)) (node (node (lf 87046201075363972919820312) (lf 8264979109117012951084) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1035945575865442498) (lf 1130496975293464602) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712016103) (lf 7305676349792728727578) (lf 16712016103) (lf 16712016103)) (lf 3473761))) (node (node (node (lf 10201669764) (lf 7822230218754297856024) (lf 10201669764) (lf 10201669764)) (node (lf 4228259887) (lf 8486367065097252634678) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 1130525566220091472) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 8191264204709729747014) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 7084387479601361141788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421721) (lf 117661971955796) (lf 3691421721) (lf 3691421721)) (node (lf 136903762026649) (lf 6125012663782550487052) (lf 136903762026649) (lf 136903762026649)) (lf 3350935)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362477601) (lf 1130534357481406472) (lf 4362477601) (lf 4362477601)) (node (lf 15638225093) (lf 7969930269934786052116) (lf 15638225093) (lf 15638225093)) (lf 3277113)) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 138001863180320) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363544824922154) (lf 882809985133166624) (lf 1630363544824922154) (lf 1630363544824922154)) (lf 3482023))) (node (node (node (lf 918820095555379332) (lf 9150449835259330035736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030833297) (lf 8855446061760190873654) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237829) (lf 7674512142180183867400) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 8560289168072744091736) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283269) (lf 8265096193911231774748) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115739) (lf 8855392030659290234956) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 7231916387398939181068) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 86322065875085) (lf 1966192) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 972854493178429452) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1071950177184858134) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)) (node (node (lf 1324114368627269666) (lf 100067638165556) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 8707800064226900869260) (lf 1130496976098770982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 925807) (lf 999917870841004064) (lf 925807) (lf 925807)) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 7526974227183351070744) (lf 1089541) (lf 1089541)) (node (lf 102266125508770) (lf 136351522422836) (lf 102266125508770) (lf 102266125508770)) (node (lf 14966972619) (lf 1130507971886301232) (lf 14966972619) (lf 14966972619)) (node (lf 62129722695761) (lf 8191327239711350259754) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 8486511182484352008250) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 8781587002582412951560) (lf 122609976631495) (lf 122609976631495)) (lf 16712122600)) (node (node (lf 2214797335) (lf 131952938975276) (lf 2214797335) (lf 2214797335)) (node (lf 4094074909) (lf 9150593984532266614870) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340830) (lf 1071938082556788756) (lf 123160269340830) (lf 123160269340830)) (lf 3211553)) (node (node (lf 12819095707) (lf 7822230229749414133804) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558850871362) (lf 138000118136854) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9076870068535266394310) (lf 1071967769371164694) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 8855473082258443518004) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 1130517868833275972) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919390896) (lf 7674737351848366751806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 6862999529118679597084) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 8486466149786613104704) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332377) (lf 7969660049559096819724) (lf 53332287332377) (lf 53332287332377)) (lf 210014640652350)) (node (node (lf 14496768148) (lf 112162400469046) (lf 14496768148) (lf 14496768148)) (node (lf 864796144299327646) (lf 1130493675550572552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013431976714764496) (lf 7231916391796985692180) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457325)) (node (node (lf 1335331) (lf 7527136367765052981292) (lf 1335331) (lf 1335331)) (node (lf 647243) (lf 1130512368456482842) (lf 647243) (lf 647243)) (node (lf 7449976931) (lf 7674737332057157451802) (lf 7449976931) (lf 7449976931)) (lf 3228009))) (node (node (node (lf 42334217805837) (lf 8855247886883911794712) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1130525566756962392) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8191327255104513048646) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 7896044218846057807900) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623129) (lf 136353669906516) (lf 8120623129) (lf 8120623129)) (node (lf 9150593986187843240088) (lf 747674506507845644) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211529)) (node (node (lf 102265051635858) (lf 112163071557696) (lf 102265051635858) (lf 102265051635858)) (node (lf 1581246) (lf 1130488178260787212) (lf 1581246) (lf 1581246)) (node (lf 15906709701) (lf 936833390257324054) (lf 15906709701) (lf 15906709701)) (lf 3440955)) (node (node (lf 10773132750418740527108) (lf 8486421102795223040044) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 138003205521440) (lf 114912724082885) (lf 114912724082885)) (node (lf 892973) (lf 891820483057057824) (lf 892973) (lf 892973)) (lf 3424627))) (node (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (node (lf 131953275011216) (lf 7822284280641524072506) (lf 131953275011216) (lf 131953275011216)) (node (lf 990910679573217476) (lf 74768938352648) (lf 990910679573217476) (lf 990910679573217476)) (lf 974903)) (node (node (lf 7822230218758660702340) (lf 8486466129995403804700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584825526706189451290) (lf 9150593979034708475980) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832803997) (lf 7969876222341210996748) (lf 14832803997) (lf 14832803997)) (lf 3326223)) (node (node (lf 86321998758028) (lf 131955086458956) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1130488178797658132) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780391) (lf 936845484885409814) (lf 65428391780391) (lf 65428391780391)) (lf 3293511)) (node (node (lf 127005875298467) (lf 102266661453876) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1130512369261789222) (lf 1695823) (lf 1695823)) (node (lf 909415) (lf 7969759141945038684196) (lf 909415) (lf 909415)) (lf 3473789))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 126456052375714) (lf 105565196386356) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 1130534359494672422) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 8191327237512327004198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 7896125281440327368728) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 112162668904506) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 999873890375352328) (lf 1761367) (lf 1761367)) (lf 16712130743)) (node (node (lf 47832447049751) (lf 9150666010240467468316) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004372998078618) (lf 8486466160781729382484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 8191264172823892541452) (lf 794719) (lf 794719)) (lf 3293463)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (node (lf 1459208065340948484) (lf 1130500273425743892) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 131407277777095) (lf 1071961172301299734) (lf 131407277777095) (lf 131407277777095)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 7896161325630509187124) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1130525564072607792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312604388730732592) (lf 7969876242132420296752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 123158187999296) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068102) (lf 5682263784414951669772) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 958525)) (node (node (lf 18143619751945) (lf 1474612) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592315) (lf 137999045009434) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 747678904554356756) (lf 53332690018385) (lf 53332690018385)) (lf 3195173)) (node (node (lf 35736342732825) (lf 7527091331768779194412) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007486173379) (lf 138002668584982) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 1071975465952673814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835))) (node (node (node (lf 1188963496839159812) (lf 8264916047727113371672) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 792728653582860428) (lf 7527109351664846848054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118928) (lf 1130525565549002822) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974947) (lf 8191291225207982391364) (lf 974947) (lf 974947))) (node (node (lf 945853788618653843) (lf 8486313007608072929308) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 104465887019174) (lf 8855473088855513284672) (lf 104465887019174) (lf 104465887019174)) (node (lf 136903762043093) (lf 792710503452557324) (lf 136903762043093) (lf 136903762043093)) (lf 3195139)) (node (node (lf 2080612379) (lf 131953610063926) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7453367392674450538516) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 1130531060154433562) (lf 113263389532354) (lf 113263389532354)) (node (lf 7449894955) (lf 1071946878649925664) (lf 7449894955) (lf 7449894955)) (lf 3441003))) (node (node (node (lf 112710479126669) (lf 7822257240352062128152) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 7896125297933001785398) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 630578716770140168) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1126035161941164210) (lf 8191291228506517274698) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525703317) (lf 7822284264148849655836) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405158271735988248) (lf 131956428636256) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 6375956507) (lf 972854491231813644) (lf 6375956507) (lf 6375956507)) (lf 3178765)) (node (node (lf 33537319477275) (lf 131954281152576) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033730115) (lf 792710508083281932) (lf 5033730115) (lf 5033730115)) (node (lf 129757943185572) (lf 111055640723478) (lf 129757943185572) (lf 129757943185572)) (lf 3309887)) (node (node (lf 12148121765) (lf 9150539918246993887276) (lf 12148121765) (lf 12148121765)) (node (lf 121509793849485) (lf 1130500274499485732) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 936857579513495584) (lf 16175177933) (lf 16175177933)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 9150449850652492824628) (lf 3959791659) (lf 3959791659)) (node (lf 7449731143) (lf 1130512369530224682) (lf 7449731143) (lf 7449731143)) (node (lf 16108085454) (lf 7674638261661448142890) (lf 16108085454) (lf 16108085454))) (node (node (lf 1695903) (lf 8855392002071987912728) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 136351925076026) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 972852292208558088) (lf 52232641470535) (lf 52232641470535)) (lf 1117028512710705334)) (node (node (lf 10256777044239291973655) (lf 105564659515436) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4094124085) (lf 8855446078252865290324) (lf 4094124085) (lf 4094124085)) (node (lf 6510338079) (lf 8560262104693537964044) (lf 6510338079) (lf 6510338079)) (lf 3244315)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 1130517865612050452) (lf 14295867589) (lf 14295867589)) (node (lf 128108608413863) (lf 999906875724562454) (lf 128108608413863) (lf 128108608413863)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 9150539922645040398388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540220432) (lf 1130512370872401982) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507191877809) (lf 7969903263730184568880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 6641602571436743295004) (lf 11879456905) (lf 11879456905)) (node (lf 99517749035156) (lf 8265060184905422045248) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 6272559594774731063308) (lf 53332287348821) (lf 53332287348821)) (lf 2056413)) (node (node (lf 2214797321) (lf 123157382692916) (lf 2214797321) (lf 2214797321)) (node (lf 4228341815) (lf 138003608412254) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315920) (lf 972858889278324756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863)) (node (node (lf 53330676293657) (lf 7084387488397454164012) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663250626) (lf 137999044313114) (lf 126457663250626) (lf 126457663250626)) (node (lf 1621361844068098150) (lf 936833390257373210) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3318163))) (node (node (node (lf 83572548509828) (lf 7084360455804573614104) (lf 83572548509828) (lf 83572548509828)) (node (lf 1062946280693858444) (lf 8855274924974350483510) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1130525565817438282) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 8781623064364780814404) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 7084369465202851627036) (lf 46732801155093) (lf 46732801155093)) (node (lf 135252682399910) (lf 123158993305676) (lf 135252682399910) (lf 135252682399910)) (node (lf 136903762043033) (lf 936825693675896844) (lf 136903762043033) (lf 136903762043033)) (lf 3260675)) (node (node (lf 3959644179) (lf 116560715481146) (lf 3959644179) (lf 3959644179)) (node (lf 4362592289) (lf 1130522262853320712) (lf 4362592289) (lf 4362592289)) (node (lf 1859747) (lf 7674737328758622568468) (lf 1859747) (lf 1859747)) (lf 3522869)) (node (node (lf 11476983971) (lf 123156845821996) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 138000118136864) (lf 1679437) (lf 1679437)) (node (lf 1630363545496207402) (lf 891809487940616224) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 3375473))) (node (node (node (lf 112711552835717) (lf 7822284261949826400280) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678096) (lf 8265096208204882935862) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510330785989) (lf 666607513118081032) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 8781623070961850581072) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638710399019) (lf 136355548954736) (lf 34638710399019) (lf 34638710399019)) (node (lf 190221820444698) (lf 6494019602851450667020) (lf 190221820444698) (lf 190221820444698)) (lf 3293453)) (node (node (lf 10478020867438799962132) (lf 1753174) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6644359235) (lf 1130512367516958732) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 130849265942550) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 1368103) (lf 9150593961442522431532) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1130517866685792292) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 972891874627551264) (lf 15906480301) (lf 15906480301)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 6862891440528599253016) (lf 1597587) (lf 1597587)) (node (lf 102266125508770) (lf 123157382692916) (lf 102266125508770) (lf 102266125508770)) (node (lf 14966989007) (lf 1130522265135022122) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913489) (lf 7969885246033140170794) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 9150666008041444212760) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 8486457139288823463994) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 7674755336560062316552) (lf 119311441748167) (lf 119311441748167)) (lf 13872496543863466164312)) (node (node (lf 13745439023113) (lf 117659287601196) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 9150666041026793046100) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 792714901499068436) (lf 123710025162911) (lf 123710025162911)) (lf 3490077)) (node (node (lf 4228112407) (lf 6862999537914772619308) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 16844587030) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 972886377069330454) (lf 135805726941351) (lf 135805726941351)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8486511179185817124916) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 1130525565012131902) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 8560262124484747264048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 4228309015) (lf 8486457142587358347328) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 7305577262904345001996) (lf 53332287348761) (lf 53332287348761)) (lf 7986733119)) (node (node (lf 119307280490633) (lf 102266795671606) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691405471) (lf 137997836271624) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212113) (lf 6494019607249497178132) (lf 123710025212113) (lf 123710025212113)) (lf 3244331)) (node (node (lf 87046201075363972919820304) (lf 8855274919476792344620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 7305703371390492999706) (lf 136905372803303) (lf 136905372803303)) (lf 3490145))) (node (node (node (lf 10201727113) (lf 7896017195049270280216) (lf 10201727113) (lf 10201727113)) (node (lf 7449485359) (lf 9150449851752004452406) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1130531063778312272) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7969930297422576746566) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 102265050841116) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120623157) (lf 123159530176596) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930329) (lf 7453178237092054122508) (lf 136904298930329) (lf 136904298930329)) (lf 3482023)) (node (node (lf 837756402579759250) (lf 131953878499386) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11806208975238779502624) (lf 666609718516678668) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638225061) (lf 8191291198819703324692) (lf 15638225061) (lf 15638225061)) (lf 3309881)) (node (node (lf 15235113123) (lf 7822338316140471222316) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 138001997414432) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 891817184522125344) (lf 1941613) (lf 1941613)) (lf 3506545))) (node (node (node (lf 918828891648401540) (lf 112160387203096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607889) (lf 9150593966940080570422) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237781) (lf 7969660047360073564168) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 8781695132953935151192) (lf 8121147447) (lf 8121147447))) (node (node (lf 6641530511650192507012) (lf 8486457122796149047324) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 9150539935839179931724) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 7305703363693911605260) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 121506572230805) (lf 2031736) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 1130525561656688652) (lf 15235326147) (lf 15235326147)) (node (lf 65427989127239) (lf 855780690384781334) (lf 65427989127239) (lf 65427989127239)) (lf 3211591)) (node (node (lf 1324114369164140578) (lf 8264961099116549947444) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8707854109071898132620) (lf 1130500274633703462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 1044953867785797664) (lf 7584211023) (lf 7584211023)) (lf 3391869)))) (node (node (node (node (lf 872488965) (lf 7822122132363240767512) (lf 872488965) (lf 872488965)) (node (lf 12483649698) (lf 7822338320538517733428) (lf 12483649698) (lf 12483649698)) (node (lf 16040714443) (lf 1130511270421233712) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 8560262121186212380714) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 9150593969139103825978) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068487) (lf 8191327221019652587528) (lf 135804653068487) (lf 135804653068487)) (lf 16712122584)) (node (node (lf 48930482233367) (lf 136350985551916) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 8855473106447699329120) (lf 4094009373) (lf 4094009373)) (node (lf 123160269275294) (lf 6051225691885624573972) (lf 123160269275294) (lf 123160269275294)) (lf 3244321)) (node (node (lf 14966579355) (lf 8264952087519248678956) (lf 14966579355) (lf 14966579355)) (node (lf 1468229559387742274) (lf 138000520839190) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9076870068535266394278) (lf 972891874627551254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 6862963498122637312024) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 9150620987438333214772) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 1130525565414785092) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 8191327250706466537534) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 7084360458003596869660) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 9150548936441364922432) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 8191020978444014092300) (lf 66526426865689) (lf 66526426865689)) (lf 210014640521278)) (node (node (lf 118757524668552) (lf 116560447045686) (lf 118757524668552) (lf 118757524668552)) (node (lf 105565935583414) (lf 1130494775062216712) (lf 105565935583414) (lf 105565935583414)) (node (lf 123709958095064) (lf 7305703368091958116372) (lf 123709958095064) (lf 123709958095064)) (lf 3522861)) (node (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 614467) (lf 1130514567479771162) (lf 614467) (lf 614467)) (node (lf 7449976907) (lf 8781541976481743814682) (lf 7449976907) (lf 7449976907)) (lf 3309929))) (node (node (node (lf 9887652997286160605188) (lf 9150395792063801491480) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 963886882651390098) (lf 1130534362850115672) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056371) (lf 8560262136579375169606) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 8264979100320919928860) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362510361) (lf 123159664394326) (lf 4362510361) (lf 4362510361)) (node (lf 1117012018962530456) (lf 792710503452639244) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3227913)) (node (node (lf 102265185853586) (lf 116561118134336) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953567408) (lf 137998104789004) (lf 12953567408) (lf 12953567408)) (node (lf 15906709669) (lf 93461307195414) (lf 15906709669) (lf 15906709669)) (lf 3473723)) (node (node (lf 1315075282931302404) (lf 8855355984270085161004) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 121510062301387) (lf 138003608223776) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 936856480001851424) (lf 7584194637) (lf 7584194637)) (lf 3473779))) (node (node (node (lf 385041) (lf 126454038577176) (lf 385041) (lf 385041)) (node (lf 1080969475564863632) (lf 7896071256936496496698) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990910679573217428) (lf 765686706262425608) (lf 990910679573217428) (lf 990910679573217428)) (lf 7986798647)) (node (node (lf 7822230220957683957892) (lf 8486511165991677591580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 8855473095452583051340) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 8781532961585907662860) (lf 14832738461) (lf 14832738461)) (lf 3195157)) (node (node (lf 120956816408724) (lf 136353133035596) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161633475) (lf 137998641659924) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 972874282441244694) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 12215181474) (lf 7822257255745224917044) (lf 12215181474) (lf 12215181474)) (node (lf 5436465227) (lf 1130514568285077542) (lf 5436465227) (lf 5436465227)) (node (lf 7449927759) (lf 7969786163542802956324) (lf 7449927759) (lf 7449927759)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p42935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eac5f98c07037e1b247cf8f370d4a3ecc6158237183609647da8fb7068a0acc0f9872b0fc61bdc04883fd01113ede79b86c9046e306c12c81a118c22eb47ac80890dee1b3439582b91ed13ed63648be1013a02945aa8c59005e3ac27d9cfab17e6301c0df8f3704423ecc7d780a317c13ece7cf83fd1eb202440d08c609f5f094c35280891ece1bdc1a386cd067e1cac15981f29f571b2479b82210d4a08ec11f8c1b185609447d58187034231845f08f590146022437b86cd0e563ebc6038f671ed23ec61a382b3067d3ebe7d581870d923cdc11d8c1b047e30ac12881a118c23d645d68be10146022437b86cd0e0606745e480bb038e07fc7d6c2b3023a04227d5c6c91e6e08fc44d4fa9832204227c2c35504d13cce3f8872891371a947a446c996f23cdc7d38be1012e1ab444d8c1b049a3ccc36481a1033a31845d68bc902ca3e14089811b022a3ea27c2c0bb1eb23dac7c2808904b2301c0ff82b302121c04362871b0a0e06ca364cf371f4e2f845bc82210d4a0d141a082b3068e3eac364816102ca3e2c5e446c9812e3dac0d8871b0e3a1b1436487010dd2017c000810917593eae0898129025e3ea65c98b55007a3ba2799c6ad1e6e226c1268c1b16f22f8404b8f6b1f3e004400a81c71f06301c5e4825902ca3ccc7c98113009e04bc5aa4f33802a3e0c5e480191e65226e79b8fa70d4a08d410f8011002a00647c18bc911360d04799c08f03420f34799489b9f062fcc79b82210cbe0d1c1558b7900522f8404b8f6b0d5e2f240c0816500be226c37482a50d922e4c38e80f7022606c27d3c6ad1f4b1a941258fa3849e3e860e4821e9f3f3cdc352808b068209c41b04ebd879e3b9c1f283e11892310462c840106ca3e64630841d0a3e148c29284871d793e763f887749f3310040ca80890de61bdc36286cd0f0e1de4216850507353d763f986f49e6f24447bb8c1b17c23dac79b808b034206746308bad17923d6408e8f5d1f32025c04e80a516f22d5462c802f00ee0f847cdc4e718a13e667c2820d01113e5e362871b03653e1605d8f849f2b028c7c84f4b8d4a3d2a7c9c6a5068202441a383fd1f2306c47c6c0891ec21c6a79bcf8905662f847b586a5175a04741a0834706c23cdc08487010d8a1c6c7c681b10126025c04e8b7916aa3e3e01780529f1b05847c58bc91eba05940558b789f171a940ad4f898d4a0d127c3c0bb01123e1637986f70d8a1b3438d8703036614140854f83833a3cba7c0c1f31eff1c147bec7cd0e593dee08480451ef31c043f886da8dff1fcc37f4f778d4a086a7bac0a518b13dce1f083c89e6f02dc05d8f369ee31b4c3974f6f900e1f163fc87c49edb1cbc04486d30df53dae0c58bac9ed307140f94f6784d23d960448f638e823d863f886f29ebf029c13487410d8a1bcc04483ff08023d5a7aec16102c605945c98b791eb700dc0394f59881a10247abcc491dce31427a3cf4700a53d56352808b06893d4e0e381fe9ea3071c1004f4f90161f4e31186d78dae1f4a7a6c6a500a6022c7a5c0af1e930d841a04f478d5a196c01980350ad53d1601a80529e8702a40284f418ce21af4744ce890d2d3cfe283852e9e7b3ac45aa4f3b802600640f64f39806a3ac279bcf2f17913cd605480529e673144798c4e718c13cbe352815e9e5b10842914f2b8d4a184c04783409e531a3414a82ca9e4f13ec23e4f25898e1a7a791c1d103a6199a36cc6d90fdd3c860d4853080cf019c1fd416f829605ba78fc6710d7d3c762eb86b28e971fe43a54f1b81ca3c6614582ac9e2f1a1c34f4f0d9e1a14c276dcedb00353c5634284cf0d3d3c4e33e86be9e230394787c28d05593c363ca87f90f613c2e073817e9e13115426484fd01ce11fa783c28d01da0ab23eec7dd0ca11e5e3f587969e0b1a0c34e4f038f5a1ee43b047a5900a1e9234dc7a5100a1f922dbc5b70d353c0632887a90fd61f723cfc793100a1e7a77fc6a5060e0c2414c82188e9b1fac3a64efd84ee024277dc4ff00ce060277cc681096e3bde08284929deb13ec2f5838f07e11ece40188050f9d112e29787e90fd61eca221c443011a112a779c5650d6211f2778c00f002e0e5a777c1cb03920c2a776c30b1dd7072410c4ee9815e013a1e2c37907893b9e20d837907993b9639487f10e810c2e352830a9dc70ebc34483ac9dc31dec76fc7cd0e093b7614682aa9db7072c0e686669db3106c1d64ed796a23b5620e83cc9da718e4768c42501213b3e060845e9d9b13dc1fb4ecb8caa19842524ec98d061a82763c3ff08613b1600b837506ee03fc15486669d8713dc1fd4ec18bde1aca75fc0af00a53af61cd842d1d771dd4254c7f10f0d0f1620d83c4894712a432b84a29d731abc2a24eb7882e1124045851e9d6b2d2c2738b509d67105428ec371075d146628e808f0a313ac605880529d5f10541d74ead81620142755c41507593aa622d845d0cca0aac753c1eb03c6006a752c4ff0d653a8e1dd85db1d4313ac74fc6ab0f4a3a7640287f49d37176c1dd85d09d3308bc74bc6ab0e7a1f543fe4e958cba3a4e2f78e9189ee1aca747c6650cae06741654e8d877613c2745c5991d013a263f28e87900a200a742c0c502b13a0e22b8459003517e62fb85f901113a060e782069cff141422984ea9cfb39ec16d8943096a250273dc961096a258a34bc6690d2d) (q (ReplayFast.packedGroup 6 0xeec6254fdd8d4a3f741a0907384ca0d827eec2650ca6197404781a10c260d8479b85990956243c7ee8511122d41c605d9042a0df1064048506d84a2094c5fa506b86d60032834cb4102360132833c03100a9411620684092089419605e8f82a0c7022c7ad4b7da0c62df45ac816316b92df60b6816516f9418e5bf8baf02d22d7a830c0a316bd417e30586130c2a0ff47e3505d97b2062c5d25037a06e2e540c48b969f9b2f3c0c58b9c8c0b3f3437c872d011218140fd4f5d81123d7439a47338fe21cca82dc03300a94166207840b080a0ff41f08b711f5f00bc79a4f3d98223b9c60746cd84ae022437b86cd0e5607148018faf0ade3cf282bc3c907c20f3c00f8060a0ab3da40fc857f181d414e3f1872aa0a32e745c28b41209f045c084504d8fc61b7a825cb4b1dce2d22824d03d0d4a042408582b3090e0cfc1a381b90a4a14642828c04a08f102c207904597fe3b9c5fe504381123f4c088503d816e02ec81e5041890e12442918c04a07f029c0444759900a1d627dec09f01323ef47b98b32a07b3e0c5d9503b811e0d121f0cee707922dbc1f08c44a073028c04f8b3aa06f062c0c88baea06b0084022503397fe15fc62150318fe61ba2817cf6504d53a765d98bbf0afe3b9c5de47d98ca21aac74e87d8a05b40a435f502b8cd23c7c814c6ab1d3a200a3fdc7fb0d55409e01c80729fa33f44395502583120594044806120471bcc3f886e6a04300bc03949038d4a2a840a58902a03f1abc017803103051b1600f86d3009207d436d800b0d8a1dd41ce4f7388263dca80ec40b081e310a80dc5c917fd40663bf86d581121b5437e46d38e521cbc36286d30db61df47e050178d9a405637b8088a0273ef412b86a5176a303c6098b41081e186c550814d2023022437986f70d8a1b3436d87791f833f04024500f81120e7437b900d8fc61de2805c23b0435402639787af0ef9401e20e8522a00b06f410f5003838a07d2800c36b07393ffe2bf8ffd86d60e8a7fdc11300a13cde352865f0ca60b3479b4ff986d612441d14ff78afe0e727f9c015043d3f96205840f1fb7308c7738c209f973b9c6234f6b9ed63e9c7bb81dd1fb63f2c5b24fe18e0604227e5cc090132095c3528361179e0d040c381a1033a2e7460c8fcb17693f6e0ee8f6b1f4e1abc352825d1fc20d8419f83410566022c0c381a1033a06047f982271fee104404c82271fb62e5c5ca83551fc93fde5ef8bc51fba3f960b288b29fb7097404486f70d9a1c0c7ed81091fee02ec5e24fdb8226046408e8b7f1fca3f6a7fbc109021e02ec24885c91feb2ef47738bbe9fe72d7c5ad8b7716ba028c08e84111fe302ec7e74fef80663ac27f6c09f024202247f5c6f30dee1b1436686db0e063fa6022800102113f1e7e380889fcf00cc0294fe183ba3dac7f08b689fcb00c40274fe3882602427f0c25d0d4a0d845e88341012e061c0d0819d173e309c5db8fcb823a10440b28f869ed73dac0ee86a51f36226c0c381a1033a0d8419f82b31f953f7e7e980889fb72ebc59d80bb013e04847e7cfcf01113f663f18702958f17f45634fcb86c21b440e3803904023f2c7ec858f0b66197432984ab1faa3f6c7ee8fdf09220d545cb4fdf86aa2f5a7eec35517bd3f6e2fa89889fb30d84356865b0ca618ec2ce8ee71faa0d545e78fd78b922f627eac5f512cd3f4e3818fd18fc61bda7e7c6f91f9b3b7c0844fcb97a22edc6048b9f184e097405d811d0822042438186cd0dee022404e8fc980a62d0a7e3c6fb1f8b09b47e1c6d30e8d3f06002839c9f7f17245d24fbd814e027c5a64f6b8d4a3dac7a44fab8fe21c027b5c6ad0da209240ee808b030e06840ce8fab04ba3dac5f38b9917622f2c5f880a308223e1408e8f869f0b05840b18073006e2e027b5c1dd0da23eac12e819d0342061c04586ad0492196c7c28bd1176e2e7c61384111f762d0c017807700e6058408e8f87014a3dac6124fbb804602747dbc11b1f6b01147b0c0891ec21b6a7c2c1dd0da23eac0ce81a1030e023c1118fb50d4a0d8419f82b31f093ed605180a70b922f6c7b98bd89f0b09747c28baf172e2f7c05d84110b9202245ec86f71dce1b345eb87031f6712440884f8584ba3e143a086c50de63eb630080889f0b09747c24fab833a06840c386a518122ed45ce8c19179e095c05d84110146022437b86cd0e060d847d6833e8e231f343884f9b8d4a022c7a44f6b87da15aa79ec6a5041e17f44aa491b8bfa246a79bc361067d1b4635286c883bb1ab43528f371f563e7c0ee82490d93073c10f41dd9f3e1a940ee8345011e06840ce81ff18c22f2400c83cd1f35077679b82210d923eac5f98237183607041598bad17c23dac08e8fb502121c04362872503ba1b4462c81df00463cf20eec01d006e07741528b928da30acc5d68be11ed604747da81090e061b3437b8f370d9208dc60d86af0d4a10a405286d1068e0d040d08c610a823d6429580890422254a368cf9f17c23dac5d6811d05663ed408487010d8a1c6c0528fb717921b247d58fb3188200ec38286d10ef6197c15581b903621494296852b02c2058c62f8c61172611e40d0851f0a32108420e80ff07fa121c6248c51002a0dac1008fb98ade0e8a7dbc6a5033a3e2c1a08161068e06c27dac0b701763e0c5e44fb38d5a196c1c2856a9f3f3e7c7b58be09f3f) (ReplayFast.packedGroup 6 0x3b9c1e68c47002e0dcc200840f02ba30fc62a8c6102c200947b9860f16ee18bc8658227184d0ca684f819f033a0ca415b8c36a253023c203840b188e3184893c5990c253ee62e48c4e8653427c093819d030e1a947dc90db17f22f3408d9045224244945fa8f77043e088400a815d02c20ca43f986e900be2d8c8728bf706a209547b343298dea1c740448329036144960939121208a427c5e6811b033a2fe486d818704b63ed2890c01f00422d8c83e8b82a23b00940234fb9a13e023c35286d11f7210242088403081a3d6479e86130c1e16646218bd7188a0f341f0811b0c5e005c00f8c2102ba089c0b090ca9f73427c0ce8fb90eea1fc436d911d004644845e9809d02360112891c2631835448615b909ea23f172484a8be0a23b427c0ce911b056e2fa288dc2b31ea5446636886ad0c2a18ec2cc8c0f18422f5c617825b013e44461a8826e9f730acc84f819d22220adc7dc5117811e2fb477383cd17d60d8c88ac49107353ee60478c311dce0f34617801906c612447dc8206a2231b4484f819d22221724889c2b718154446159909f033a4444889856f1ff244542cc82b7185d445615b8c38a227023c1038613038e2fca888c6d1213e06740c3808f2226184c368856f1ff216646178bd72222303a889cc3917c2306c888c25b1f75443e2b7839ca13f067c5d590f9033a2e840938b9b0da22e7412d8b97013a061c04486f70fc61de437987f10db63f0484f510d8ade08027e0c08f0c2616642b78fc1174544162958432a1330d1c14041ef811e16243094127833e06740c3812703de2e5c5d08bab013a097c87c80890dee1f8c39590058d4a3da40f99005173907be02181ef213242de04e903917a14266093819f030e023c352910504be3dec84c811b16fe2f7c05e815d02c2442c39787af216d442e3528f6903e640145e74f7b9fd21ebc39781f3000e000c7bd41ef824e067c0c386a5220a097c88581ef17be046c7f487af0e5e3da40f9900518313fa637187071fd1442e882825f024e061c04e809516be41f48728b7f179e045c05c8f691efe04220f7d10504be049c0c3808f03de1f3437c872d03f215bc0448613221310447ac41efa20a049c87f81eea20f3f440fc41ef824e067432f865303de0b440cf808f0d5e1ae42838be10c1e18bc2a08a5ea20b049c0ce819f20fe2f4c61b809d0236011437087cd21fd440e5ec8ee717ad43fe3908705030e1a9408d8109021e02dc282815d02c206ca87bc6f90f9a1d92850c63704f9415e0c386a5023604240d880b721ed049e82b819d172e2e8404e825f024e43cc5cb819d17420d440cf8bab21f2061c04486f30fe21d0413786152141049e0cf8bab21f206745d0825f172e02740c3808f0d4a022437987f10dce049c5ad801f21fe42645bd80bd02ba0584030805f079e08841e48f77174a2e741e985c922032e9c84a8baca1ff049c5ad801f033e2eac87c819d1742097c5cb809d030e3ed287ec34721f7088413c4127833e2eac87c819d1742097c5cb809d030e022437987f10db641f45bd8021024e011287cc409081a2e947738ba2a0af067435282bf20fe2f4c04e811b008a1b6c36e87f10fe61bcc38086e920ae094c12c8c1d18163ddc872821f04422dac00a805f21ef05840ae5057833a2f4c08d809d033e30dc0c39057171202e40858491185e3b9c61890f58812022282bc19d17a602740cf8c37030e023c35280bd02ba058404484090806103482b8c30a1e7307415f8b9ea1e309640e286f90e5a02240fd856f0bfe184c7ac8c60a1df1a9484150ed9fb21c3a39dc7af0e753e86316860a97cf1a945f38fa1181143ae8758bc8a15f072485750eb85ee306a874c6fd0742439e3b4877ea1cb1a9411b821aa1c70ff48238c070c5a183a870d0230111437e01c823b21bb07240f644a9811210cc25486f2a1b702745e650d981722e6a86bc1871f1640da86ac0ab04f142be35282350439426608b90ae97bb42645ee50d3807a43460e381eca19f0bdc0a850cb812a432a5c0c01f00422e045ac9027170d43360458278a197017c02390c9a09a1baa863c0bb0211431617b8212a1871a940ce8340a17b181c32d86530d5a42f2860c6af0d4a09e404580ab02b642fe79780bd030942f62ce84150c7142ee10f824ca173197c329813920ca0b2a85bc6fb0dde02242018409081a415c5ec475b8ff21d6a85ac09d031606c408490b39fb21c7a858cf2f017a41ec5bd90af824e2e5a856c5b50d3942ae0188ebea153121c28c8bc4a14f1cec3d786eea14b02ac11f8278a147163c1d95027815608fc81346d58daa1e42850c08f033e183c5d5909f8d722eb284ec6ab0fce1fe43fb509b801e00bc0c2815ca13342645cb8131166d4266091811f16752f765d48bdd02362d3a84bc32106b94256317860e8db31b643cd47a78ff21e9a3f4c7eb0fd1424e37d80888f2b1fe43ca509181ca0ab2847c3cd1861423610f8c0aa1171a947b481f3200a2ed2844c26f0c2a1822843c67b0a161afa842cc31081630e2841c19d068942060128048a0fb1a9483e507f8d4a007c0108b6b171241f605e817502b941ee08d811716fd1fd63fa86aaa0f310647eec62b0c1d200e40288031e3d246e132865b0ca63f740ee8f6b123617d42cf85b3123941de5da85c9177d3d2e0458f4a9d6b3ad459c50758856))) (q (ReplayFast.packedGroup 6 0x2844a9c0890dee1f8c395910a86632f34192c127030e023c352809d02360c9419881a117ce2ecc6029045187e3cdc159833f12a6301c81e8bf5043e00641e684e717fd40f612e80890de61bdc3f887e30e361c0c8244953980a023c35786a50c1e09cc317821b180215045fa852b1232083c4a94f37987e0c941988be703423014822903d024e2ecc08d809d030e023c86390b50e021c140b287f10f9a2d8c38d86f921ca06e40448bf50a5609746009095180d30fe79b833097f708848314be78572046c04e8127030e3f8461f81871fc2046c04e80bb218e42d4380870502ca1fc43e686db0df21cb48718be7023602740c38bfb16c242bc84f8b6486630c9408d809d024e061c19890d91fc244bc5dc8c1d0176431c85a870102c205943f88b6b0db6011c813802317d144be0c3833121b2046c04e825f1ef54366198812703460c9408d809d030e2ecc5fc80bb218e436485a870316c605840b187e317061d8c831912f17ea096c898c2f706650cc615c8330a25f0884872823b17ee2f8c12a912d804609a4022911fa09a1d1286cc12717660c9408d809d030e1a940b281b106ce1c8417b87cd17ea1bb410d8221003e017a1b3c0bb21fe0542192c11b013a061c04586a5068e0c94159833f21b20afc88f908d06ce30cc361801d003e008c0128b6b17d230b403a902707ca43cc618825307fe3d867b0804c8d87049c5dc80bb023602740c3808f008e1b6c3f886c30e0200340858363090e0f34618836b075a30ba1b3c127177202ec0d1811b013a061c047912d008e1b6c3f886c30e0200340858363090e0f3428c8c310a4a0d9a896c08b003a007c0128b6b224a30b21b3c127177202740c380470db61b7c3f887e30d861c7c00681b306ce44b4616508d8d4a06f40e2908ca25b022c0b1816517122dac01b912587da01d288fc11b013a061c0b0912503661c7c3f186df223d449609386a505660cfc15f8bb90176068c08d81870a4a1464243810b0e021fc436d911f8236027402650ff8e1e1c343f187f30e061c7408590f18366436e24385250a3143661a386a5064a0acc19f8331856e2fe2192c347023602740938187064a0cc45d990c70e021c143f887cd0db61be486c808921b62f8c871c0230089436e04e808b008a007400f8b63204e01cc5fb823b20d9415e00f9056a1b3023c32d8653208e41146038c050c2606845fc8351077a2fdc5ff90e31dce168a198c11b013a049c0c38fe1066230fe5db8c3f176242bc5da909f84b23dea61fc11b013a049c0c3808f037e3dec7f482610f5e2f24397909e8663061c7f083310236027486387010fe21b6c61f8b69216f007c0224fe1823602741298f7a987f046c0c390c70e0a1f3439687010fe21b6c04e808f187e3dec02282610006008c7f0909f83ee41f62b78612a0af059402f4fe1983642bc5f94c3f8236061c86387050f9a1ce439686f9013a023c04581c504b202240fd856f04f2184c110821321e217fc17b81a118712f9e0c3808f17ce071412c808903f63f942b7861318550c9619286af024e0604198c11b030e0cc486387010fe21b6c38287cd0e5a2fee08d809d030e023c7bd804504a60964130800300462f9c0fb90e50ade184c60d43318236027409381871ef6094c12c8bb721ca2ed2192c6af024e06040b0811b013a061c0478bb30176431c38087050e061fc43e687e30db61be43878151064a2ffc1e483e5223a2fea192c18709ce30140d08bf9064a0ca61de8088824f061c352819d033e049c84f83290662436c5fc8c05179a44848928bf51eee087c110801502ba058461f835117ee43fc87287cd16c61bb402f4c3f8236448486d81b1216a1c8486c87cd17061bb483e805f16c50cc60ce808f0d5a1b4461f833108121044201840d1eb23cf4309860f0b322f5c6178c45188618bc1f08f7306be092c6108351044e26ea198cc3f0da20ca484f819f033a061c85b8c0b179e027408d833101121bdc82b87e300023f82198c6d1179e023c35786530d4a1974131825518363024309860f0c5e16642a08c130956303c295849106622a6a82bd09f0da22f3c08d809d033a302c61f8329030e022c35286f30dee1fc43f186e70e361c0c0849057016e0d1c1a8815d1812058413c91310442017a85bd09f0242447c194909f033a061c85b800120fe042412d8fdea16f447c61f8329213e06740c3808f0d4a42dc0ae8015002e02dc1e681090e0a1f3437c877b0112096c12e8201186230e42b785991ff230ba88fc043013a40e404a911f17a142de021912f216e0674897913502c230fc194909f030e022437986f722621fc43f1912d0e361c0c113810f17a2142c0d9513584b6094460e512f987e427c0cf819d030e023c35786530d4a1974897911f2262022412d825d04222f4c61c86130c1e18bc2cc8541186612ac61791338a56124454d51318652427c0c386f70df21f8c3e68703021202e487f8b5f20fa2dfa88fc08f013a02845ed8b5f1ee6447c5ec512f82c20674896822106ba4302896c095187e0ca484f819d030e023c02f86eb0dd21f8c3f987030dea043c04484870922096c12e8c2f187244ae2cc83b2987f1b44194909f033e06740c38c3717be306404e825b187e022437986f70fe21f8c38d8703069e415a61fc6d1033e306484f8bdf0236023c3529129189e) (q (ReplayFast.packedGroup 6 0x6045b488d782ca235a865c5c9185542d619286d10582302412d818701121bdc3f18703024e0b045db818717a22e7c08d80bb0bef0adc08442c1a16a095404782c10c1e1ab419281ef0c82184c2cc856f0bee049c36881870d4a2ebc5e78bd705ee40442038bd91ee6092c5af8227136142d61608325011e184c2cc856f0bee1b440c39045179e2f5c5ef8251081a2e5c044849121d10b0619286d11ed645242fb818717c2440c04486f7179e1f8c3bc85c92206023c2fe8bd91dce0f341608bd6a11f023c6278ee7079a311c160c36307390af616082bd0fb13f567738c4e9eb312448214743864a1b44605808f0046070400683630b92423a2fbc3550e860c94047860f1ed60d7c7ac8fd50da2452409381870d5a1a9485a85f71792306c7e0824b1ece3d7c1de8c591ee631422fbc1870bed42d60c38c390bef17dc7b34fd5811e183c13390b51faa30e285ac2670d4a252c133808f0c1e049c19286d11faa43aa7acc325011e1d0c3078f6b06be1b4409386a51eb20d54541820f176a302c0a7814b065e2e747c2c11b21693d6619286d1011e1d0c3078f6b22920d7c093818706aa1a947e38a830c0243ac61c4743824e0c9436881870d5a18547ac87431ed618f431d835f22923e1411082490496071c7b9820103fe163c159901d01123f1c37b83510fc62ee45d0870320d3046c863501da03a31242038c509f0b04bc30a8127064a1b440c3915320d23e1400f9155044e455c5dc81652195455e35283511f823f1c3008bc8a2ab049c19286d1030e2ed46058b9d02ca0d4405d8367065e42d28a9c023008a1b7c3f1874504d644441118c0a9f0b0c943688127030e022c834915317322fa45d88b611f0a2f9417b8366a2a70c948a8c65f0ca6071c8a5c2cb03fd41a68a68bf08e873d6419281870d5a07bc320874320d20944113812f229606845bb804d1ee61b6c62787f12252453e3798088a29701343a19069044e0944356832503de190404786130c2a061c36d86df0fe21f8c379874501124464888840716d6447e7b98c30a0d30c947ac86150da2010c60c81a12292302c5ce9111223e41a23a1c6ad064a07bc320808f0c2616647ac86150da2061c8a7824b1ee61d0c60c8c0f182206842039149205d1d0e356832503de1904368914f04963dcc04786130b323d6430a8127030e09448a881a122961d0c1a88bbd177e101c7e35151864a023c3098599030e311c6278407205d1d0e128861522960d4417b826d0e8a1d0c3f187f30dbe1cd410980030091453e19286150da2246c1af914922960d44487514b974209ac08d87478e8e01343d786e29f830d4417b89ae9eb30c943688127011e1abc3568fc108061044204840d1fea3d6479e861303de16643208c431ee60f840c0824b02ca089c45a4fc18c2a0c9436881871f823dac8a5514d838e16cc1004fc1864a1b440c38fc12297451c8a4d13504aa302a7e0c65d064a023c30985990ca6140c25586d10d4a0d8419f82b31f8209445ce8c0f09220d544b04fc1864a061c04486f30dee1fc43f186db0ef23fb47e0514781121bcc3f891458e820d541375143843e45060de8952a27f2ed489ec1c512a53fd6204840d1fe944ee04f80a117a218bc5ed4f6381120d447b1826e985330a42c38c20a203059429588a8a1f343e4130826317f143e6603825f18713f2e7e58c4ea1b31f8c82bc779073917e610f81bd03e90cc62738c30864b0c940938b9506622eac04786a50bf22e7410f8019079a40124a9cf6d03e917e61928331175643e45cd85f9030e023c12c8953175a184c307856f03ea1cbc3d786fb0112027c0508b9f0c5e2e9a4a9c325173609641988bab21f2049c5ca8953200b139c5d249538bf2023c77383cd17460d8c2bf839d0efa17fe3d7872f03e90cc619281a117422e5c1a78325173617e40d08ba104be2e5c04e8187011e0cc40fa856f0bfe184c5cf8bad0afe2e8c7738ba50816022437987f10dce254c7bec5c9173917fe2fc8b97013a061c84f8bad0bfe43622fcc6a5037a071410f8b9c86630c940d08ba1024e2e545cd8b97013a0cc412f8187011e1cbc39487af0fe21bec3a08f7d21e609bc30a85f90c1e2eb27bec325172e02745cd81a11742097c0c3872f0f5e1bec044808f0cb6194c3008bad0c26183c316862f0b462e9c77383ff1749254e0938b95172e0274352821b21ca088482b8b5a8663097c0c3808f0d4a401439787290e561ebc3f887e30df61d043b1808906660bdc5ce821f0436006411083cd04d22e945cf840b07fe4402192c32506623df44a991398642049c0d1510b82423dea881c40b081e440a4a9c953221543de87b8088a26f088410d512f811e184c307856f0c2a412682481f8a217049c5d750d984c2027c04486f30dee1fc43f187410e5609bc2f981f4a13f094c04786130c1e15bc30a81f520933b941374f7d864a41145ef8331024e2ebc15c8f7ca08b06845e947db8ff21f6c3284f7d81763df42738bd89efb061c04786a51dce0f345eb80190922087c0888bcf0e0a09647be8f68a07b04848634f378d4a2f76193893692a70afc12f81870086254c5ee8f37218d2f9e110821292a702ec0c38be717ae254c5ed85390a32121c0888f378e0a1f34396910a987f18dc1404953830e0284200895297cf061c773849917b214641de853917b6) (ReplayFast.packedGroup 6 0x449c3178c47080631125f4cee71f712f960f782c1064a023c30791270c2a18bc6238bd7220a3112198cc2f186e3b9c1984b6d9e7a1d0e2738c1883df049c19286d1030e07bc847874317922ed45fd825d01111d0e88b8b6d030e1d0c5f281a1208a1b0c5d04be5a11e07bc09383250da2061c0d181dd17ca022412e90f101762e725f2c74317d202ec5f24743a11e07bc0a48743034243c484c511782962db484781ef064a1b440c3814f17d2022487881a121fb302c12e8c38a1e30c943688127030e023c0d181dd04ba2f3c5ce8c190922139c8ae8c110e0a0f343e683630ef60e6a5f4cb6d030e1bcc37b87f10fc61c6c3818be9034242d68228ba1023643c48ae4be98dee1f8c38186f30fe21c6c5b68127030e1a940d18be917ca3ec608d81b11f62431a5f2d08f064a023c5d584e717ca2e9284cc2c102c22db4847818701121bcc37b87f10fc61b6c3818be902ca42648ae849116ee409c7dd8bf0a1332d6c097902721c62e625f4c187216a2e5c24891568e8705845b6908f03de0b0419286d1030e302c61c8bd304ba05940448b6b0dea409c3f98be90d8e1d0a5b6d08f03de0c943688187224602245b68bfa9f6f084c0e08bf317e2172488b4bfba11e07bc192808f22ca2f968ad83cc96db2f945b683250da2423c0c381ef2246022437a87f30e6a1c3417b81510012001c109822122d52f965b69099064a1b44847818703de448c04486f70fc61c0c37987f10f0e1c6c0478c13179e0d9c60c84e70a5630442168b81879e0f225bfcbcf02c62e125b6c161064a1b44847818703de448c04486f50fe61cd416082650296449487e8b6d0006008c5c08be516c22fec1094b6d864a1b44847818703de448c04486f30fe21b6c5b68fb7172e2dfc89cc117008d3ede0b18fb716f52db684c91390a4a0c9436881ef2246423c0c380890dea1fcc39a814b224a43f40b086f30fe21e1c0458b6d22da3edc5ed8b5f00ea457e1e7842c9f6f0c94368908f030e07bc8918fb6a2730c9436881ef2246423c0c380890dea1fcc39a814b0dee1f8c89290fd0292058438191390a32121c8af916f172e2dfc8b8c117021545be0b1915d16f5457e19286d1030e45b48ae8b5f179e457c5e5516d973a2d6c5cc915fa0c62f9e0e08be6a2bb046c08550fd82ca2f3c5e581c10452084a5b6c3250da207bc891908f0582061c045803f006e2d9487e8b6ca2a30dcc1e65125864a0c848a85099864a1b44847818703de448c04486f70fc61c0c37987f10e3645748b29099183630445e7915f224a0d9c8b3c6b9183144961b586f30fe21dbc16083250da2022c0b08163204e2e145f280370046449403a8c0d079e0e1a84cc1ef22ba459419286d1211e061c89180890dea1fcc39a82f72132084c1109166a13307bc8ae916505ee0c94368908f030e448c04486f90f9a1d941cc82c1011606f436891230cb6194c10081ff0b3a0acc31b90990665459e0f7915d22ca0bdc19286d1211e061c89180890df21f343b283990582022c32d865304fa459c31b859ca2d70c94368908f030e07bc89180890df21f343b286f70fc61de4160808b22d30e742b79167840a09e41598347066543f604486f90f9a1d9437b87e30ef21bd43f9873506ca0e742b78201040a06f4159821321fa0cca8b2c3250da2049c8b1d077179144960459124a2c30bd417887d886cf049c19286d1176a061c1b3515f864a1b445e78127176a061c5b281650d7230641b3cb9d0236431c1b383230361448e12d9122a2bb423c0f783250da2061c04783cd22be306c131915ca2bf423c192818704b64576044915b8dee1f8c3bc836300324566886839ca11f07bc1cc83250da2049c0c3840f081a100480e8bc9183607746308c591ee630e45bc82f717c22eb40b286c382360d9a0f7c2c1064a023c32d86ad0c1e07bc31786c3080e100462583cd06e61592361c6c3011e184c2b783250da2423c8ac839d06c60dac1e68bd8a2b3061c3bc87e30dee022412d8bcea11f023c0c383250da2049c309856f0d864564307861522ba456c2198525211e1de43bd87e30f9a1bdc382808904b62ed460c8519173a121c08d80bb0215423e1d0839d090e0dac28c908ea2b71b0c160808f0c1e18bc309856f064a1b440c3915aa2bb023c0c383250da2184c2b786c322b20b04307862f0c2a44148adcc1304b640428acc78b0f221f8c3b487790dfa0e74044836306d6096c1e68c10a2ab14ac25446c38582023c307862f0c2615bc1928399024e1b440c386af0ca61a9432e86c317722ed45e081a1175e15042558b95178a14ac248901104222a6a361c6c322aa42d28abc121021545560c38b97024202ec248804d22a73de408550b5a08a2f7a361c2c1011e183c31786150c2615bc0c390b503422e84619811b01761b0c1ce87750ef61fc43e687870e0a10cc86d810a8d87001400586c2a16b023c309856f216a04bc02686db0fe21dd41ce836b211d42d604786130ade061c8a980bb2169454e160808f0c1e18bc30a8ba70a5604bc219804d209a1e2a85ac11b22a50b061928127030e023c1608bb7216a30740d08f6b17a22e7c6138613224e046c05d856f184210348a9c49121d7042c874cee1074142d619286d1058230240938bb7011e1abc35686a505ee42d47f28c2b0c1e07bc89386411842101c6118f7317a2)))) (q (q (ReplayFast.packedGroup 6 0x51435786a522e6087c00c83cd0826240c12b826117ee30048728b630a8206048808bcc92071a9410f801907960f3c1e68413043608843298ee70cb6169c88481950d5a022437987f10dce1e1c8b7916d21ca01c431e85070bea240c2188c010afe311261cc1dd1871405e81e8b711dce053c884819518362fd4605826122e6405c3958261024e1a941a282b320a91dbe3f8876f070d42068928f73184931068408c40a07b2dc40a79173207a1b4435c8c1aa2e7049c049809f012a02841928091082630948728b72a07b053c19090f916e244240ca80890de61fc437386b9207945be00f8062a2db2d8c5b7857f202140f609386a51836086c10f8221003207241e58bf3079e3af4011806316f12dc60a784e718a22dc4608825d2212065481e808922b702745ec503d829e139c0ca81270d4a1bdc3f1870322d640f46184b7189ce456c04f8095184643945b8503d868a0acc81e82c0a2d71ae46285165856a2ffa8adc14f09ce31448848195024e1a94368821f17fe06f413080890dee1f8c39581f305660d1416082bf1861455e20f90b4a277027c2039010a25306245ef4ee584de3b947b4500187fe40020a7c6a5029e2532892c09f012a2da288fc0251f633ec4044511781121bcc3f891138f0e10ba881c18111ad43fe09384190c1e18bc84780911846304419086ad0d4a02b45ec835f21fb2dc412590f1844e3f02847c6ad0d4a086c10f80910392423a835c403014210cc28283a09faf06f400581c5073a44345ff4f9982c202340b18165171a3d6c5b8414f829a052c0a78f991756049c352906b186e0d141a082b3068e3e145ef4f99a1e21064093860f1f323f5c1e450f18d5a3e6420f83c90d5e0f341b983fb024e183c30980910156433e2d98640a133088c48d4f999f32139c0a7814b024e1a941608c31068a0d0415983471f0a2f62835c1270d5a1a9417b8c190da2086c822821f180a313c0de81c904be2fc4011906b18aa106484c506b81420ffc4a980890ade1bd430987f308461b1c8358c46a16b0f243078fd7887e02427cdc0ab1f353e66273814d024e1ab435282f71f322db4368821b043e06f40e4904518863f5c20a90998c1e0244317908f815a093a822c6a5200b087c00c841f07993f5e6218c4b17fe108c050840304be3f563098fbf8ade254a7ccc2f7029a10341cc84e71f3210a420c8fb918222f3c19283c9013a007c1e7902504aa059c3074fb98832196c32986d10c1e184c31585a29f33103427381270d5e1ab43528fb7083e0f241e683cf00320d8c1b983fb00b23ee47cc821f06493e660508f989f731a9412a8091043e02ac6044fb78d4a2f64608809d0da2087c5ff81c904be2fb404480231f631bdc5fdd04d00912f9e3079127184218bc6224be598c212445d646fd96ee3dcc62a46cb96f23dcc62c46c3986e30cc5b584e7223d0c9660c8b651826139c7b98c1082cf30243178c12824f049c0508095013a0c943688bcf16be2f6c7b98bd902ce07be2e48be082cf049c04e808f2276183a093c325024e023c0f78167177a3b9c893916486cf1bf404442c1a00a2eaa0b3c1ef064a061c0478be50342059c36f836717ce0b047739127210a0bdc5f486c30d952fa65d6840b17490b060d081ef064a1b440c38bd717460b0405d811b21fd2f9e3688c0f224e2cc236fc6df04b60974617912718711b7e3688c0b181e449c891436782ce2f940d081ef064a1b440c3808f01121bd43f9870d05823b9c89383670dbe054405d8fbf17591b7e5f2816706ce1bdc3f187030de61fc438d81a1030e053c17b90b486cf1bdc3f187030de61fc438d81a1064a1b446058367179d0b065d18c0f185e02ec86741678296059c04386df05821b2e8818be085830c9436881ef1662021c0a4814b02c20b040c3808f02c605945f3840508160f845d28b8d16e2310c813906317da088401181c104261cdc3f186cb0e0600348ae8363090e0eb25f3c3bd1ead2cc679e840b18351b7e0f782c1064a1b44047912717ae2e8c607811b17ce1b7c39b416797ca068419286d117d2059c2e3d12321f9059e5f281a117d2052c0f782c1030e022437a86f70fe61f8c39a870317f62f9c7738167057b3f5c5f041678292052c0b081a103de0b0419286d1030e059c0b181651f62046c8ae90c708a62cc42e085c70b9230c459682bc96632cc461c8f570b96170c15e4fb196f62d6c813916c97cf05845eb816302ca2e2c5b7902720c62f9c5f54bfb864a1b440c380890dee1f8c3818bcf173a046c88990c697d305840f782c1064a1b440c3808f224e2f5c5d18c0f185e059412d8b6f204e3eec5f54be583de0b0409383250da2061c3528b6d17f6068c5f281dd04ba022437986f70fe21f8c38d870317d23edc5d58fb117bd3ede5f483250da207bc5b6812703462f940ee825d05822fec0c384e71f723b9c5ec8fb717493ee60f7818717ae2e8c7dbc11b1f0d2fa609383250da207bc5b681a317ca07747db8be9188d3ede0a58161024e0c9436882c103de2fec0c38b6d03462f940ee825d01121bdc3f187030ef21bd43f9873509ce3ee47738bd9174a058c0b28b8d16e2409c83182211f6d3ee60a4818717ae2e8c288915c97cb0b0419281ef17f6023c8938be517ae2e8c3c5811b0dbf1f8c36f804c97f7023c5fd9109188e44a47ea4bfb8c1e) (q (ReplayFast.packedGroup 6 0x1fcc3869169001205447cc8bd8a2df2cc41cc816704b6064c2e48bff228740cc89e51298c2616243205069856a3da2598c16704b6064c04486f30fe21e1c0a7812716623144212860f21fe147c30a8c4b182f14942194be98c1e184c31685a29663059c12d819301121bdc3f187790de61fc43c3814f077e2cc41dd85f89663049c83486cd882e109462c45f98736436c21641678326053c3528167083a0f3400c85f9043e049c1db8f3d081e100460d9157182517e620e83cd00321a9410f8127083a147c29283cd06c60f241e783b71e7a2fac3ba87790fe21f8c3c386f7085a022460991572245059e0c9814f024e059c2fc86cd081e40742058b310da22fa482382bf17b23f845f1cb6118451b362fc82630326053c09380890de61bdc3f887e30f0e1de438186cd0da230445f18c0f08422e7429180bb090e12640858123182d2f8e1b58be317d5423e21990db07352fae093906897c70dac3688417182640041cd84870a3214942fd84328d9b17e41318193029e1b340a48be3029e064c5f54c03824e2ff42108b9b0a4602ec24384990216048c6014beb84c62fac04450818246043a5f5c1270d5e1a9410d821f044206f40e48beb0842148c28f908f06952fae37987f10e4a2fac01181de97c7098c0c983b981120ee45f150698a46121c1cd4be38de61fc436d86a5043e07245f18b6f804601221dcc6a50afe450a0a4c089029e049c35290af21ca086c10f8221037a05245b083b918852d8635784210a46147c0488499016615121dcc6f50fe61b1c37987f10dce2fac5b780230771052604486f50fe61b1c37987f10dce2d8401186c317fe2d8c1b5814896c31bd43f986c70de61fc43738bed16c20dac00f81498292017a366c2630326022437b87e30ef2049c6088bf52016303c21086cd1739402e093836b0afe0e8c80084871826255620b85228bf3053c0b38c51077a306c368832121f2064c04486f30fe21b6c2fc46cd8a4602ec15f8487208517e63528049003e008c5bc900b17e5059e0c98127084a147c29285f90da2449c3078c0f188e18544aa87750ef21fc43f187870dee10cc044825502cd17e609384250a46064c3668bf10bf2311c24c8b7117ea305c5ce8fb982463ede15f8f7a988f311c6218c0f07fe3ee46224c478732101c2008c111f72312a5f8c25504be2fda2fcc1270d9a10940c980890dee1f8c3bc872b12aa2fc483e85f897e31094291848703262dc45fa833117392dc6356860f0c26161c84786408bf31a945fe85f9181d255609384250a46121c7db890386d60e6a366c4250afb148c28f857b8d5e196c329860f0c2618bc31685a3069712642a24331817608b615f9042829f053c198822d1dce311c1a5857d0af630dc89486cc8dfb15fc4aa46cd98c2097420781270d4a022437b87e30e060d141598bdf20d22eaa361c57f12a515ee2be81930af515f604a80a10df915ee630825d1dce311c20785fd20210d2e0a7833118c208b47738c47081e30643688c0504c215fc2be857b186e064c1a5457da2e608b21a5cee72022311a116c331045a02745ef422d829e0cc46308c4f081608b461b834b0af7049c35286d1180a087c1a28261037a0acc0f9872f0f5e1bec8948088845b053c1988c61045a1b441a5422d829e0cc4630822d0697172460c422d866230140a78c610816064c131808909d21b0c61385f504590aee2e287d8845b098c04486f70fc61cac37987f10e822cbc352826f205e0d2c110821d037a07244a981f317e215f42bd82bb045a1f62361c6f50fe61b1c37987f10dce0cc435290e50436087c5bb8221037a007c1dcd16f00be0ee40a4c14900190cc60a7812716e2240c36690810662027404a80a10d8631047b543319206053c5b886cd210230e412e9109032a022437986f70fe21f8c37387870ef245dc7b58c1d0662405c619917b0d8545de0a79109032a240c5b890811872097404486f70fc61c0c3bc86f30fe21e1c38d81270d4a44948bc8c33068a3104159812f218e2e9a8afd15f0be610cc2178505079e0e6c1b183caa1030654840825b22ee1ae48be515f873a0e841b1850522be0f2a8bed10904b6022437b87e30ef21bcc3f887870dce3b9c6248c2b202e1b2c62c917b844e104c5c0916ea2ef1ae409391252212022437b87e30ef21bcc3f887871dce312480b8c58a2eb02341405081812a028435c86ca8d9b2dc409386cd20af027404f80a1210231068928bda8d9b240c0a78c41187209745b88ee72212065404486f30dee1fc43f1878722ee1b343958779202e45d420983cd06c617f482b46cd987230bc5fe86cd184145de0a79109032a240c6208c3904ba022437b87e30e561de437987f10f0e1c6c5b88ee7024e44948bb91799dce049c3528507202e30bc1a0834717ae04bc0dc5177988a45d612e81270d4a300461981c50afe0d1415981fa9883053c5b88903032a0bdc35c8c40a2db0dcc05583fa9883310404a80a10d95310660381c504b6442404486f30dea1bdc3f887f30fc61b6c3c387350ef2084c8b68c2b1882089c1b98b7907ca0f2a8b6cee718924424093901718b24496209903d8166024280bc5110a0e0e6c2168363079e0f2a481cb71029e44240ca81270d4a40f461c89030da22db4605834522e60acc5ce80bb0922180c8214903a02e053c81e8c3916e2) (ReplayFast.packedGroup 6 0xdac1e68c4a96ff30cc29c8c3491af0014024436d829e049c0a4851f0a4a148c2438167077230e42fe8b7e828f0e640a781270292147c29181670ca619740a38a7b06da235c61c8be70b922a846254c03828a40da5f5c4c5072d2f9e368851f0a46194c32e8c13154314e425348d7824e1a94307862f18663bf41a0436d828e049c0a781490a3e29ec36885250a46121c0b386a508020ee461c836d186230441a2825d17b20acc0c4907117490db60a4814f024e148c243851f0a4a10041b643b98802183c30986150ade2a820a3c3990292059c0a781270d9630e420783b917d60f0c3bc87e30dee02240c4814718822f620a3c167073205243658c39081e049c1dc8beb029e0f0c3bc87e30dee02240a381890eea1fc437383b717ce235c00f83bb00c10f0e2078399024e148c24383c306c60dac1e6903307412fae130903d18010f0e2078bea8773059c1cc81490d9630e4207814f024e147c2928523090e0ee41e18c3b0afe300c12e808903122f3261dc149029e049c29184870a3e14940b383990d962dfc61c4c0387321a94819857f079a2fd45f4c019043d2dfe20785f515430e8475d84328787103c1cc86f30dee1fc43f187870ef210b41cd83a1079e0d8c1e190328773059c1cc81490d9630e4207814f024e147c2928523090e0db61b5839b0eea1fc43c383bb085905260b3814f0cb6194c35684170842109461c83b9185e0db40a48c210c7a3dac30d85a70dd317f44c84149824e1a940b3814f08420ee461783450566109461c83fd17ae062409781490da2303c5508ba28293053c21083b902ce30bc5eb81890d4a049c1a282b3084a30e420e83fd17fa09840a480891fa241521dcc167029e109461c8421082e196c32986ad077230cc374863d1ed630042d3857f0bea2642374c1270d4a059c0a78417077230cc1a282b3084a30e41fe8bdb031204bc37486d118262e9c550c25d1fe11ba61dc814f082e059c5ed8189084a30e420e83fd180209842bf814912a6071460943b982ce053c2128c390772097420e83fd028a049c35286e918620d141599037174a04847f846e982ce053c2128c390b920ee22fcc5c918710ee60a7842502ce17e41dc86d11ed6302a1dcc14f084a105c35685f90c7a059c61c842107fa051432d86530b4e1ba41dc814d0bfa1a942fa8aa087730ee4549c25704c22fda374c04318122fd42bf90128bf3053c20e83fd011a059c09386a50dd21b446088c0b06d60d141a082b3068e2f3c7e68b9d024202ec7c2810902c205945bf87010e0a2d9401b87f10f9a01d43c3877b079e17e2374c167029e109461c841d0842105c1fe81270cb6194c2d386e918062a4c5f490e517ea09848058fcd20312fa65f4818916bd2a4e35786ad00b20f4c1fb8a9298071a9460890331862086c2fa834104e62a82549c6a50bfa2a4a374c167029e109461c83fd011a049c0a6814b18061ba45f490e518162fd41308bcf025e3e4a5f4c167029e109461c841d07fa2d945f48b629807059c0a78425187210741fe8c1117fe2fa613081488dd3007c1b583d300c21bac37487e30fe61de43c485f886db105c2108c4482cf059c04981270122053c20e836c97cf0e6436582bc97c7312c2e48c5891af2f3c8728b5e8ee32dcc8728c128d97196c3298be886db059c0508095013e053c20b86cd189630945b990e50b92304a0b3c36d02ce053c20e83cd06e63b9c61d836307920f3c012804907c31b743f98771070d059e1f0814f024e0db420e851f02ce0bdc12d86ad081e100436588d714f6455c598d1290c1d235e20e83cd06e6049c28f83c905ee082419086ad0d4a15f45988f730876092c1af88d7151a26c41338a7891af1abc0a281810d4a2da446b8bd09663096c6008c3d004a012436d87f10e5241a2365c14f083a049c1e481450d5e1a9475e86cb22062f821f0c14f024e0db420e851f0a4a148c24383cd06e60d8c1e483cf1dce059c12d819301121bcc37b87f10fc61b9c3c38779073630ec0128a7b184210b41f0822700c529ee1e6837307921ab4892809101563b0a1b6c193029e049c1b683fd0a46147c243852514f62cc46218499174a313405d812302161c043f8871b17b206e41a88be296630ef41b64a7b8732101c200901d21fe312a1b6c16704b6064c0a7812701121bdc3f1870306da29ec2e48c4308422e9429180bb090e12640858123189929ee1b6816704b6064c04486f70fc61c0c37987f10f0e1d04190814f024e2cb4291848717ce2cc46018a7b06622e92598c1270a3e149430786131662162488c4be7824e2cb4291848718922eb424c80bb0216048c62f4b3184ca2f9c3078615086529ee0a78127165a147c2928523090e059c12d819301121bdc3f1872b0e061bcc3f8878705ee0c843528c03038a0eec1988bad16623efc30486151d8e2e9c21d835f14f60cac7b4433183260cc2598cb2d024e3f545b08c48965b10842128c4886db059c12d819301121bdc3f187790dea1fcc17b814f0a06049c59885c9165a3e64291848707361cd4386800900160db40a88213063e17047504f9982ce096c0c980890dea1fcc39a8b310b922cb48b786f70fc61de437987f10f0e0bdc0a78503082e312c7eb821304423e6461185fd044a186c1ce842f06da3a8a7ccc08d0326022437c87cd0eca1bdc3f187790dea))) (q (ReplayFast.packedGroup 6 0x408e05083fd028e1a945de8bc91dce41dc5df90af21ca086c5d88b5d0442022401183d32046018a827c0a107fa3e7c7f2cba5171a1b1601081171f69181632f865307721b1411686a5024e057c00a914a845b1a94093815f002a087c05e80b7045a10743028f49832e2eb47be8ba48c0b448c05083fd0c0a415404486f70fc61c0c7a4857f175a2e4c5c8c2bf209d181605083fd1f3e31445ff8fe5174a18145c6422d87321a94093815f002a087c05e80b7002e028421483fd1fa2109c1e583cf045a3f448918c61183230145d58b910c0b071415f81170c0908b689180a101121bcc37b87f10fc61e1c3bc842d22be14145d6822d180d415660d857f17e91b160a38bc90d8a1b4483b841d17cd1b160a38bc904c602841fe8bb30afe1b1483b841d1fa91b160a390e50d8a2d727eac14717922f9e35c8bc4970312448b849578cbe194c16582068afb097c5fa43b9a0163d640a381270d5e1a941dc8bb91f16057c05e9071028e2e845dc86a5024e057c05e8b89022e41fc1fe841f084a108c6188c3720aa30ba1dcd00b1eb2051c09386af0d4a2f9c1dc877117810ee68058f5917ce051c09386af0d4a0ee42be9127177a1dc67c5815f012202f4836457da0163d645f386cb1dce0ee430786130ade1dc412d81270afa3f444ab80890de61fc43c38b8106da2ffa5c0c61520163d641dd842e8773402c7ac8be70c1e1854309856f0ee2096c20083b91fa202247ea86f30dee1fc43f187870ef241ac2178b81189d3d6604e80a117b52f9e0a384251fa2108c20f83fd0ee2096c80581270d4a022437b87e30e062f9c84a8f59178231040af8ba7016e02f487fc49122e22e3a84ac147024e1a945de815f1746005405b80bd1716045c844c10920d30acc0ff4f59828e049c3528fd5177e313c0af8ba5016e02f4248917117192f9e3b8825b084a3f441fe80890dea1fcc3638423083e402c7ac8f3d18022f9c6254f59828e049c3528bbd17fa310c0af81c5077e02dc05e800d00422e2a79ec147084a3f4420f83fd024e1a947ea8bbf189e2ffc0af8ba5016e317e15f8f588ee3402c0a381270d5e1a943b88f3d0da2304c5da8c5f1f16057c05e906920e30244836c0ab030941a60a38bb5173a1a94093815f017a2e1408b8021083e10942118fe51832404c82ac3bf09224126023839b20373e7436d500b883242527ebc147024e1a945dc8fd718153cf63b8812720161b2c309860f073215bc0b38f3d18262fd41ff825f16c23f441b6500b8ee2107c21284232016404c7f28fd104be2f9a3b8c09501421dc25f3c3fd01121bdc3f187791faa31045f38ff9174d404e0a381270d4a2ef47eb8c0ea017051c09386a517663f5c5fa4fe5828e049c3528bbf18223f5e7f9815e9fab0eec7df4fd1832e066c5d54fbf9f3e02242b786f30c161fc430a91129f3f40648004f999fca30aa7b0c3fd208a2dc46234f49a036301a763c21d044240ba75ec0890dee1f8c39586f30fe21d047b48fbf06564222598c6ad16613a866138491173d2a4e87c8a931f3d29ee62f83fd0732101c2068a7b224a425480e4a7b98aa312c53d851e98bf0ff4200840507fe255c7ab851f224e29ec6214c4d989a316420a8c4898af304c20a8c0e989b10642118c449883109420c8c54987b17142df87d88773049c291851f090e14941dc4c3ba16606e2614d1070111300e12c8f6897cf15bc2bc860b0c5a315a4abc40307fe3f2a2bdc2b503f50f0e055809086db022437987f10db60124001895282cf1a9410d814f84ea02420a3c127029e051c049809d01422f6c0a4c4170121051e09386a506da3d241b6857b0da2051c0a48167185e30747739127229242141e1436d86da051c0a781270292147c291903d0d5e0d2c622457b8af61b7e0938be68af715ec2f8814702ce30bc6148ee7210915ee0a781270292147c2918167187215ec36f889b824e226a36fc14f02ce052409385230a3e15ec0a38c2f183a3b9c5b8906d18620ef41e1436d82ce05240a781270a46147c0a3836d12ae30e420286d10852121c35786a50dbe0d141598c030a8a12646078ba304ba41c236fc1670292053c09385230a3e051c1b689571872101436f83c292af194c32e9127094e2f5c09784cd105d0db6093816706da30e42028be7185105360a68956985343e41e14be78cbe194c35282cd06891bf60448fd302150db621481470292053c356836d0dfa183c30986410b52161c614825317f91bf60a7816702920db421481470dfa30bc1e18ee707fe30c237ec1270d5a1a941a083450c1e184c1a382b30c2a19042b785a90b0e30a48248bfc8787051c0a781270292148c0b38c2f09322e8461a819102463d821b6c429024e147c29186af06961b2a0a3c14f024e052429184870a3e059c0a3836d07861bf461c8f6b081e30745bf8bd304ae06240988aa181121bcc37b87f10fc61b6c3bc877f808e00141cd46fd8732053c093851f0a46194c356865d0c1e184c2c48aa10c810f0e0a383990292059c0a7865b0ca61a943bf8c390b4e103c1e18a930ef21f8c37b80890312053437e8bcc8eff05240a3836d029e049c291848702ce0e6461d81270cb6194c352860f0c2618542b785a30c5630cc6128be706820e7c1a3877e9877196c329860f0c26168c3158c0104a630923bfc77f04de1da43a44be786c6) (q (ReplayFast.packedGroup 6 0x448c19486d11d42010c37b87e30e062e142e4906920a12e1637987f10db6440a5c0cb8f057a0ee487c8b810d4a049c0af80bd16f63f5c1dc90f9057a1b1c5c08b7b0d4a049c0af8015016e02f46268b85077a3ddc352812702be02f405b8b7b01121bcc37b87f10fc61b6c381906b170e2e448908b9b22722e0a5c8c0890dee1f8c39586f30fe21d04373822104d617cc4a981f90776000c0df82bf00c62e6411d8b5a970f2e7c5c38b9117ed2e16352812702be02f405b8017202641b25c0c147179218145db8bbf1766102c2ff809f028e1a9404486f70fc61cac5ca82bf185207cc2f981bd1d8d1b1e1dc82bd0d8e1b445bd88611e921814352812702be02f48918399203a2e045c28fe497871b6c0234b858d4a049c0af80b722463a8404486f70fc61c0c5c28523090e42c40854b85a246022437987f10e361b6c75086a5024e057c05e8f8b02c2105c5f385c920f62f841a881b097031814352812702be02f405b8399203a2f0c04486f70fc61c0c7508b810b922f948b88b9297032e145c08c189d433df45d64bc3974a2e34627811709221bf2430cc2321963022363cb8f057a0ee487c8bc30d4a049c0af80bd016e005432f865305a22dec1cc865d189a1b1c29188610a3d1b1e1dc90f9057a2f0c5bd86a5024e057c00a80b7017a31341cc901d01121bdc3f187031ed20ee415e90f917861a94093815f016e2dec1cc901d0d8e3a847bb8221204617d48174ea1a1e62e7c75090428d8f2f0c5bd86a5024e057c00a80b7017a31341cc901d0d8e41c48a18fd4989b1a9410f8fd297870e6480e814717922ecc2ff857f028e2edc04f82b518512dc636981f487730af40a381270d4a0ee46268b711662449c5de8f8b02be024405e8bc29d7b1f3437c832897470afc0884b71857a0ee46268b71024e3e2c5bd86a502be02f45f881270d5a184c3078091178619042c38bfd171e2e2e5d18fbf17152f0e357904096e32fc40a38127176e2ef45d9809f16e2148c24c8b951786065c7dc4b71828e049c5de8b71176a07145db809f1fa22f147fa8ebc89cb13943ec4c4d87720af409386af0d4a31347c5815f017a3e7c5988091208302b40c24f9f87723e7a7ebcbff174a2e347dfc2bf022e3dea5c7c197031a2e5a5bdc09d013e2f42363c36b080e2fc4352812702be02f405b80890de61bd437b87f10fe61f8c36d86c70e061cac5c78b7b1ed32e6c5c1904122e12dee352812702be02f405b81c5001a00845bd82bf1ed12e3e352812702be02f45c74f9f8732196c32986130c1e16cc2d14c4d87720af40a38bb7177e0954309856f227617fe0c68bae87730af409386a507fa106421284231eb23f441dc815f002a02f410f8f3d0bfe2e8c3628b8a8bff0af435281270772057c00a821f1e7a02f42128fd1083217fc4ab856f18993cf689a9149181131368278c4b227630925f3cf59171f2e1484a8b9c8bff1a9409382bd0772057c05e84251fa210647ac83fd17e2022437987f10db617fc7ac8ba7212a2e3a2ffc2bd17e210647ac8f3c8773051c2128fd108323d6421183fd011a2edc5df8bc1177a09547df8f9f079e0f441e9856f17762d7401d807704420d3482f42bd828e049c35283b9057a2ee45d08c3902be41fc00b80bd1712045c2ff825d0b9230c41e683fd082610747ac8c3703323ed22ffcfd7057b0ee409386af0d5a0af42ff86d10ee23134302842907920f348b680908bff17fc1dc82bd024e1dc45f3506d975a306c6038c49032e0afc0e2906b0e0a1f3439681fb0ade0eba809c6a5024e057c05e80b7081617245fa8b85173a045c15f81090e0a1f3437c8089013a2f3a7eacfd10d4a049c0af80bd016e318483591090e0a1f3437c901301112f9e0a38127177a2f245b08be68bff0ee415e8147024e3f5429184870bfe0edc1e483cd079e005c1b183731e5e2eec5e48e9d004a103c1d1876f8ede1dd22ffc2bd024e3f5429184870a3e0e641dc90f90cbe194c32e85ff05a2218625384cd21621a94430832f10c517fe1cc901d028e2f245d98bbf0c0a15fc1b590af07462ec43be81bf0bfd3f561dc82bd024e1dc47ea50238d4a049c0af80b71fa22eb45f28c07057e410c809c09d17c11dc635786a50ee118160a39162857b181415e83b90da23134352812702be005432f86532295315e5ce8f85179d31360a3812717822f248929076857b051c30290131fa20ee409386a521f20af4626902302be005405b80bd043e315c2e4906d1dce4494622506d9fa63d6420a8c42a0472f0420a8bbca027051c09386a5082e1b3420e8bc11896057c2e48015043e304a15ec3b90c0a049c15e91250d87316435c8c54857b3f441dc90f9024e1a94361815f002a02dc05e821f1fa6027415e90708d870ff40a386a517922ecc83b90e5043e2d740de80950d8518161dc81270d4a18148098fd120da1b44891902302be02f436891231fa202841fe907101121bcc3f886db220e17247e5c6b91f95441e0508bad22072e4c84ac021227141c68b38c1aa0db18148098fd1077243e48365013824e2cb45b0841d20261724621506d81420ff409386a52046057c00a80b7017a087c7e98ee717fa2e8c5c582bf022e3f3a7e9c3fd1fa6022437b87e30e0641ac2e48bff174a2e445c6506b975a2e4c5c88c069fa70ff40218bf5173a0afc0448fd320a1) (ReplayFast.packedGroup 6 0x2f045ae83d305a22e5425582bf0922299a02dc00d02ce108c212805b1709059e0b3860e80b7016c805800d0d4a086c11090e5215e082462383bf0d96023435285ff843e13960088052877f045c5a582f3822e2cfc5a68b3d1666097c01483d3013608368708062801b003402dc05b0bfe2ee202dc19303222e82006c20d22c60bcc27285cb028e00345ff8ba518a2071405d82bf0d7217f462781fb0842148c39784870f5e1c1c088400d828e0e642e180af001a0ad435b400d85ee0ef42738ea10b920efc05d8c0718c22cb40e28523090e0cc408887050e061f343f186cf0e721c3c006821302a2007402d822102c201cc5bc44e585e6083427285cb8bf230c2272c653041a196c2d382f322c6197c16886a505ee13945ff8ba518a240cc15f8a4c89cb0bcc106916305ee197c32982d109ca170c30284170b95181605786530d4a197428f8523094e13340288031005e407c1ae8b7d119a0cac46a45cb85ee170c2e586050d6f0adc5cd4605857e3a822e5c08d0d5e1ab435283bb148e3e3c1fb45c3822e1b7a272c83f11350bce10691630cbe194c1688147022e2d046058c1117ea2e7460d80af057e102c179839916da1084291848706620d2e5e780971f1e2d92179cc1b1656196c32986a5181e169c82a8a4d05df0bd417884e90d6a30f2106c65f0ca60b4408b834b17722efc59c8bb5015e21ac5d98b95057e172c2e18b270ca61a9432e820d177a12ac5e2849114921adc17782f309c90d2e80586af10ca2dec21186050a3e0d2c2914b7b8cbe194c1688147041a2dec5c2cc311703139c61b4b7b841a1b2c80582f707fa1abc2a082c116f602ec5ff8c43189e0ca462f4b7b87fa1a9427382c1180a2f7c62080bb057e029452580890dea1bdc3f987e30e1a1c0c0a881a90211226e08b8eb490cb045c5a08c11015e2194435c423012121961068742907f02bc7a34729822e2d2c36fc5c916a9181608b8eb50afb02bc0484329989602945ec42bd986602945e9422d822e2cec0528b4c842300bc75f4147828e096c12c8bf8828f15f4605412789ce301208bc6a5024e045c0a38341068a0d1c159822d057a40dc108841d0ee108b608b81270d4a0d041b08605022e08b409386a5068a0acc1a083470da21dc41948211084a0772302d037028d0ca60a38fcd0b924172108c6a5024e057c05b8f8b02c2051c1088f8503322f7a108cb97031e2eaa106c4250d95051e08b8127041a08b40a383b91ed5051e08b820d065208b409386a5068a0acc1a083470da2051c7c5815f0e521dc40b080b7083e315c12e81dc828f049c1068117065208b489286a5068a0acc1a086d11dce051c5de8bb5172a29ec0908feb01120974108889b17910ca60939056841b045c09386a5045a1b441a08345068e0acc1068f5922b60ca47c5815f16f6058405b900b18ae17240ee420d822e08b409386a506821b4436f83610d4a1814093815f016e3e2c0b0811720ca0d141598341068e010c3578771216242e462b818504ba084410681dd107e402c212807104e61504432886b20ea21a2302c6a5022e049c1a081470c0a2ed41288211176e402c44dc89b1dfa183a44dcbc1175e2e5435786530d4a19742128423178a12ac2a0913317791b7e08b822d024e1a941a086df06c21ca6352812702be02dc00a8f8b02c2045c3b890b1011a0ff47c98089170a2e5a36fc117045a049c352834505661b440a38bbf0c0a2e5409086df176e3fb41fe8407224e2ef236fc127022e1a941a282b306820d1c0a3900b175e2f041ff80890de61bdc3f887e30e361c0c0dc810f0a4a14ac8544609859a43ba194c09d028e2eba15ec89b022d08b636f8117828e049c35282bd045a2ee460e8ba102be2dec00a8017016e02f408b8c311dce0f341e58c2f07fa107c209841d079e087c2e38c39186e06643944117828e08b45d08bb90d4a049c0af80bd1712045c05b8015057a2dec1948bf90da2302c79e85c918721b0c30486c5970a0222361c3fd080e449c6174329845a2e84194860983162f4a194c2bd045a30740a38ba117721a94093815f017a2e2408b8b7b206a1b6c3f887010de6094c05b808902160ff420484870a4630da116c2bd024e0ca411686d11e7a0ee45c78ee7076e051c09386a50c123d5c5de815f002e0f3420e8fca8c13049c352860902be2dec00b80b7017a0f341e583fd082610741e786c30d8a1ca604486f30dee1fc43f187870e061b1c5d390ff18a91b1e30d842e8d8b2eb43628b928d87309c35c8c2a8c13051c0938bb7172a2f2404f840f01121bcc37b87f10fc61e1c3bc8609079a0d8c1cd84870922148c5e24609828e2f242078bb7013e104c20e8bc1202e2f121dcc41f216a2cc2116cb8f057a2fc41948ee7076e051c09386a5045a3f6c5de8bfd013e057c05e8b8a845b0af41948bf10772049c352860902be005c1e6822d08261074361460997e20ee41db814717922edc5d98e9d081e027c1b643b99dce051c093841f208a0f3400b83731e5e2eec5db8bbd17662ed4012809f00921b6c3f886f30e52022480184010ade15e45e086090c562f1a194c3b917021b447a483b917021b4430286a5024e057c05e80b7002a0af45bd91230d8e0ca47ab8ba5171a045c7d68b858dee1f8c381908886530ee45c086d10c0a1a94093815f017a02dc00a82bd16f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc46a4325822e2d0c7d782f58d5a1a947d1821a824f014402d8faf024d0aee30d8ac6824f0034028835f10c21abc35686a50496060415d872f024e00341af8bf105ea105c28f85230a4a233a17ac00d00a20d7c43086af03020aec0e28bf103260bd43f986f50b962f8a17ac2f70e6a1724109822716f10aee356824b0d4a306c5958bcf16ca0d440b288b311aa13a42ee831105ea1ad415d4127801a0d7c192874311362fc4302812680a30144352821f037a086c1108209001a2fc40c983bf17fe308c5ec835101463d9c84f8f60877f003402886a5043e06f400883bf011615ec0298117167e2cec81c8351213d15ee00881171f910efe35686a50436087c0e4824f037a08841048bf10326045c7b083bf084a024405486b716850efe5f88193077e1adc05480910832049c0c98bf10bfe1bdc3f1872b0de61fc43a0857b0ade182c30a84e717be028c88846b7822e2cec81c83511ecd014600680510d6e045c5a5808b06be2f647c782108d6f0144045800d0cbe194c1af82d10d6e1ce417b8f8f022e1a9459f8b4316762cdc1a882bf14851ade006835f00a2023c309856f17e2064c35786ad0d4a092c0c08a4705ee1adc37d872f979a43c45b146fba0060714397872b0f5e1f8c37d873704260ef4113906101111ade32f865305a21a945fb8bd121e61adc5b44a4797e230245fa8bcf173a0d4405182bf225d20fe7c78742864b0c940934051801a197c32986a500a2308c60882f705920d6c8b2834d14851c36352811716961abc62785110a0e29fc540870d0a7d08466088c230d5a1a9487e4051842210640068bf10326045c41f8b3f17ee2f34058835101460ef42738089180a1bcc28f87f10a4a1c6c0db81b902c605940898b8316c600dc028483f801a0d7c108841917e20c9428f85230a4a233c056883f05ee291c7c781170d4a2cec524c35114f1291e0068211064a0d7c41f82f717a20d3c3528a78907f106428f852506be2fc43528c09179e0d440518a790326052c41f48cf890e064c35786ad0496060446782f7038a291c5248b5f044e026410983bd1eb9292635280a31f82089c1de833116b5291e17b86a517a22da40b2834f11a9233e0c98c0916ca2f3c0b2809906a220fe0db8ebd0e411d8e37c8088864b00341af8bf103261d0c19283bf09ce2f7c1a880a3077a022437c87cd0eca233a192c05908520c923a1c6ad0d4a092c3a183bf09ce2f7c8788b76877f139c6134211907e003410886af077e02a401784e70ec63012467c2b5226121961ff903e907f00341088bf10d5e0efc054802f0c0a1d8e212851f0a461514386c4cd00a1181605481930e860bdc0e285ff0dea1fcc386873504260884810816102a202ec16045ff8b9630945ed8c55014643d22e5c3ff0112029c0528bd0877f197c32982d10c0908465f88193022e2cfc5a68b411686029c1ff80890df21f343b28193022e2cec1a89131057e2cda006c6a5001a061c1088bb9177e2ecc12f83bf22c62f2485790e50436087c2058bb116ba088400880290b96083404b8bae8b97045c59c83d31d622f021dfcbb304be2efc0c3808f0d4a402c3098bc10ade0ffc2e590e5043e2d740de83be8b972efc8058bc107fe023c309856f1766045c59c81870b96026c4328b5c8b97097c89f4211822e1a941088b450b961d8c60545cb8422172c1088117168a003404586a50bfe051c108800d011e184c2b7900b18662fe46188117168a20fc5b58865805e0c8a41fc3ff211a061c1dfc09b12a50bce7a28c2c8423003408b865f0ca61a9417990f904222d2c5ff82d1174a0afc1df8c110ec71b3c10f43bf97fe31440c3865b0ca61a9417b81c50c0217d42fe8a4f149a07ec2cf872f0c6e1ebc194909284230bcc87c86a5042242bc872821f0d9e045c5aa8b3b167a2ccc2058029012e0eec812421185e6016c108865f0ca60b443578181077e0bdc2e486a5180e2f845bc8bad057e1ade0b288cc877f1a9460d8b2b17ea2d945ce8bcf057e059417788cc8647022c02942f3801a061c047865f0ca6184c307856f05e62ffc12f82d1174a02ec15f832305ee07140fd872f0e561ebc3f18bd90e0e1c4c3b1810902a2069c89843238d4a304410d82731e6e24e2179c00d011e183c80586af0cbe194c35686a505a22194872821b07ee09cc0c082f30d6e0afc5cb8b5b107e059419188a085e70bcc0a583be90cb197c32982d1001a402c0458117028e181439c82f710ca3e3c59f4865856a071404786130ade402c0c386af0d5a0bcc0fd83f1077a1cbc01d87af0df6022475f822c8e73022c08b8f8f1681181635786ad0d4a0fdc0c0873905ee0bcc41f82bf18022f343028b62907f1a945cb8ba70c0a2d6a39ccc13179e2fd45b28b9d07a6059415f88d28c0b05941e988d885e71a941dd8a4680b7045c2e18b40801b045c352800d043e004402d8ebf1671016e352800d043e004408b805b1d7e2d1202dc05b0d4a003410f821b0442439485781930c0a1c3c367811705e62d2a387c0b30e0b105404842f3822e2d5420582f28c0b1a94006821f215e439410d822100b6064c30286cf815e1392365c2f505e21ad43ec4605a03a045c5a582f302ce226a1dfc6a5119a0c9c46741678166052202dc00d21ca1abc32f86530d5a197480583f702ce1094211805b178a2ef45dc8bbf1766) (q (ReplayFast.packedGroup 6 0x2ee45da825b20162f041778bae85e70a9449a42ef831a029404486f30dee1fc43f187870ef20e742b7860b0c2618542129105178908462c48fa083df003436881ef042230c460585f9183a2f4c05181890da23cf402886c3185e0dac04486f70fc61de41778419221e184a177cb31084a2e02108c1ef06be0034368811705de2d2c5ec8faf04210bbe00681ef06be0bcc19482ef0bfe02c41af86d11812306c5e783511f1e2f3c59586af0d4a06041df8b64864b0ffc2058c5885df00340f7835f05e61b4419482ef05ee171c19280530d5e022c04685230a3e1514266805485df1ab431e86a51812306c5958bcf18260d4430d82ef15050ca600681ef06be0bcc0c986d11e7a014419484190c1e18541a585ff85ee3ac42e3c6af0d5a1a94018802f203e00d45be83f9077623621a5cc09179e311c0518f62865300340f7835f05e61b44598808d084a20fa179c6d1022e1a945a08b4316760bdc52441ef83de30c400686d118160bcc2fc41ef85e607bc00681170cb6194c1a58b4b06521cbc35a86370b3a08040088eb086530d2c08b8b4b015e00341798c510da230440c985c718960ca420280890c0a02bc37a86f90fe61f3439a8765218a17fc87d46058da2304408b8b4b03823f9c5f6434b85e607bc006865b0ca6181405786cb06961c3439786b50c6e1bea386c5c91eea2f821a5c0af0da20d2a365c00d03de0bcc30286cb0e5e02bc38687378c6e1ad2397c417015e1abc3568053002600bc01a8b611d560fe428b84448e1b196c32986fb8b3a1b3e27282008d97003436881ef05e6181405781930b8e1ab436586b50c721b3c37d842100a6163c380c013075d1bee80e80888d9f02bc37a86f90fe61f3439a87650bfe09e411090c50382014c01985c917e517fe0578193068e17fa365c6d10b8e1ab460d8c1308161b2c60786b50c721b3c366c58f04011b2e1b580890de61bdc3f887e30f0e1de435a8615211d1ad6057835d05011816368805a85e707bc006811720161094028860f0c2618542b78605168a30c43618c33057a30bc057836b073a1dd43f88787085e0f441794605801a07bc21286130ade183c30a805120161b440c986051822312c1948c4304b6100404486f30dee1fc43f187870ef210cc86d83a08c0b064c00681ef084a184c2b7860f0c2a014480586d1077a02bc302835d04f20884365825b0d9a1ad45ed8bd701360dac5af839d214a1ddc5e587f303821cd486246b5a01602bc7c786b48d9b096c11086050326185404486f30dea1fc43f987870e6a431400181c1077608342178bef047e2dca365c6050da22f3c6098c0f014a0dac1ce87750fe21e1c21783d11e8a303235bc6b517b6026c5af46b5814a025c5b94605880e0ffc62245ffa2620acc2e5c4e503fd0ef608b8b41045a2d345a4825b07fe0dac80741ef970a003436881ef189e304417b916b189e2f6435786530d4a197480580510a82312c295851109562a6a192c4e7064a30620f7c00d0da20d7435284e717be306417b834f129501462119126801b01445d98bbf001a2ee45f88bb70d4a2ebc0c683510146172c0f791631792102c04486f30fe21d047b39111044217cc8a0821c83df2ee41de81ef014606341a886a51f8e08842ff821b176917fe08b8b39044e3ebc5ae45cb801a01445db8baf01462ee40c68bb317e22f147fa80890dee1f8c39582b5211516fe20c860e8af715bc89f44e9806a3ab2028c05117f2003460e825318622f4c0c480a309d230e484280890de61fc438d8741170a0d5413786150c3630cc75b852516fe04cc0dc44e9983a2f4c0c48bf904a60d542738c370af6423408b8b45186602c421280a304a6427c198861509d115ee60e8bd30146172c37987f10e8207bc13744e98146062408b8b450a3e148c2928b7f090e2e8405d811f02161c043f8871b0e8206cc135816102ca08848108b6a8663109430741ef884a1854307412789d21f62028c051001a2fc40c9865f0ca61a941af812717fe308c6288bd906a2028c1688ba5057e290c17b86010bea304489b8fc6824f049c045800d06be014432f86530d4a0b440f7821b043e15ec5e68b2917a22f845cb82bf069a0cc22bdc22117e2064c2bd835101460ef47b3433189d21a9430241ef8cbe194c168835f17e2218419881ef179d0cc627481930d4a0d4405183bd1d42022437c87cd0eca17fc2e485c50b7e2cac5fa82bf0662290c33d91608bff064c6038c1b057e44c2192c4e7057717246304127801a01445f88193022e049c5a58c2318a22f641a880a3057645ac62782f500b20c9428f86b50e421f3437c905901110c961fe86b68577308c5ec8351022e2d2c628835f0d5a1a94608821105ee00bc054870d012217d420b863d1505049e006835f00a2049c19285ff05ea0aec1a68be116522f3432f86530d4a0b445cb82bf09d218162e285bf0d96290a15dcbf10326045c1a880a30c0a301c59f90470576147c7c686b48577301c32d86530d5a105c210863d1802169c15d460581460d440c9860508161ade352821b04423d9a302c0a306a2064c08b8b550c0a147c29184870d6a1c7c3f18703175a02ec5d146b58a4a02a40178ffb0371181635286cd043608847af45ff801a01442ff8faf113517fe1af86af030217fc2738bde8bff1a941a88f3109ce2cbc5bb83bf82ca) (ReplayFast.packedGroup 6 0x1aca2e8c5f50ba12f2e3cb875c979315342b24bc78f6214ba5e2c68d099212925e0c54f003513be28384ee977f1ea45dec79708c92dee2a78b7a97771efc3fa4bb98bca1aca5dbc27306c12ed62dc869c976709cc1af4bb1a13a1a5a5d7c28d06092eb6139863c97570a1c17e4ba5870a15925d1c417088202425d0c45109e11f7e00781ec8f773bec04845818b021eec3ef4b9d8362293c02f4b9b807601d25ccc3c9079a0dcc7614b97a0621dda5cac36b17270e745c8d01b00912e3e24887e31dc204425c6c027012e2e245c5c0891f561b9a5c4c16d00bd026612a835121260c8c199406381320f540158062970f13e40c24b85804a0e7480d8046970717bc1fc4b81811a183a5bfc05f149e06ca5bec0af1e892dee2a6801a96f3026c01583d700c52dde0578056964f2c9c6014b738226015a5b6cb6d080610347294b6d9cce100472a4b6b8bda09325b4c4fd0d650df61be837b0ccd2d9627b83f096c70afc7c083bc96bf0ddc1cb4b5d88aa11f25adc423075d2d5614582aa96a713fc2ff4b51816630fa5a7c4030ed92d3600f83d71697011c864806096930ae40844b478c5a09f25a2c6350d65090612086b29687025485b4b4182f61aca59fc4fb0d652cf61a1829306152cee19b8090967306840b34b3783423b4259ac0f9020202fc1554b3386ca0e6a597c5e70d652cb60208396949f40c438e42f9949e0be2595c4250c212ca61b883ac964f40241d04ac79efe07e254dc2b90ef12a0e1eb806094ff14b40d94a67882a1112318c6310d65293e3ac87f4949b0dc424c83ac9493108c28e4a4786ca0e72521c7870859255e7d5877883df02ec0c486eb0dce1bb47ec81ef0e4204240a881b105660cf617683470679236605683ed00ed0dde1bb83750ccd091612286b291a701147bc8778919f40a435d489b8ffa21963db852e90c300cc02742cf82361de2163c2c70cb20b3a402d009073920060ca8f868fff025c81247f9807e3b123fbc2531dc91fce0c58fba8fe3100c88247eb84aa44423f1c4091ff11f7673d8aaa8113062c04447d5831645723e6c18b1fc11f26200839c854f19b415344698cd611a2233c66b08cd1196335846488c719ac23147c38fd61f723d0c7eb0f411ef63fc87f68f071fe43c147b98fc61ef23a9c7e30ea51db63f8914e8ed71db43b5474f8eda1d3a39fc76d0e7d1c663b687188f6f1ee43db47ad8f721eb23cdc7b90f351c5e3dc87168f831f543e447bb8faa1eea3c2c7d50f091efe40287c28ed31da43e047a38ed21e8a3c8c7690f211ebe3d787be8eaf1ebc3ab47558f9a1d52390c7cd0e411c9e3f987268d57200435547fd8ffe1aaa3fbc7f70d551f863fe86aa8ca31f8432847df8fbe194241fc2f70326096c199477981763ea23bac4fd1e151d9e20a90a28ecb1a1479243078d4a0c1a184c6a506110c16352830480a30edc0284743822e412a2dbc6830b6d1cf61bc8ed88e73045c5aa4735822e2d42397c117169d1cae08b8b4c8e1b045c5a5470b822e2d22381c117168d1bee08b8b428df3045c5a046f7822e2cfa37ac11716791bce08b8b3a8dbf045c59b46cb822e2cd2361c11716651ad608b8b388c13045c5a24605822e2d4a2ffc5eb0d6517e63ea873c8b8f17bc124426984aa028c1a882688af742cc0d843bd83260afc863434b805e3d0a194c017075d0c8e3d787668583027c88542bb85723dea028c00d0cbe194c304800d06463d54352834500a2051c00881a100a6226a028c00d06461a941a2818700a20aec0178f5500a50aee00686a506460d140d08187011e0aec5d98baf178a2ed48b18b5d04b23fd430980970af50aee19186af03020034352834503421abc35683bb0582139c5ef8c0505762ddc15c900b02ca0fdc4694051822e2cdc59f82b900a10c8e32f865305990bbe0198ee883df1fc43854051822e2cfc5a082590b9207bc5aa400d80a20bbc00685c7064600342e386af0d4a3e2c0af80bd1e6a0612177c65f0ca60b2c1ad8117168a2d0c59b834d06950af605188650a5a3e5c3794089817204540844051801a045c02885f91689014604486d1001a197c32986ad06ba0b2c8608f5303fe093402880110156014a028c0890da2003408b8b4b1682014436f42bb85763062028c1171676063436886a500a2402c1de856f0c26255c047801502bd051e352821e811300341778c31022e2d142e380af17a62fe45d0865f0ca60b4435786a50cba013c04490e5043e0054797815d033e061461b835d026e30d434f853f094a0ae473e852914ed022608b8b450b8e02bc027811317a62e840c58bf9028e302c2e48c39201630cc15e83ff01121bdc3f187030e560ae4194810885df003417785f99d7e171e01886af0d4a426a1dfc0331d7d0ca605b80071e5e07ec047907c85df045c59f8b4b16762cdc12f818d057e07bc5aa840b0b922d047bb90af21ca088459e8b33012e00a41dd820c83df045c352900b169a08b41ff80890dee1f8c39581ef03f606f40e2821f168107be08b856f0c16184c316842316a615e45a4400d801a1b440f78bbf22c601445de840706d60bbc194434b856e24e2194c6d117722ebc0c68051177a2ed412d8bb70146022437b87e30ef20d441af8329038e4562194cbb70da22ed43568bb10492088c48742ef83de2efc00686d122c601445de836b080e))) (q (ReplayFast.packedGroup 6 0x7ca89dc4252273068428f4f8f807a03fa6d8c31d063e268a66cccd91f1e36c263bcd15190a046463b4c6f89ea11fa092cd15024a04b463751378d16152c2ce513592ee16ac4b95133815e0a02898c30b046a3bb2897d12f140e0b8c436512f85c20b944284f2d893a3cb2894cf7f021d15ee08e80bb02ca025c2bd51278136101410651238cce0ddc890c55300353a263388e890d7544661b88eaaa2270c2c1a24b5b8b0e2d6a888c1cf0431443e062815e8bef04bc04e80448af7062c1a7857b0bed442e20e851ea213195432d8661220f3c8c1005105807601ca881c4b3096e12e458850ff806a013a87ec013075941862bf9060a1f713fc0c250f589f6120a879c45108c52ff62288bfca1e314e428d453b8a761aca7bac1ed0ad51cee109873b1ee92e7604b8b9ca1db3b841d150e588be199a66cc16d02c63362870c19921b7124408550cb82da025c03050c989fa2f62863c565218b198424150c1857e1f3285bc54b0ac910c636a8430a16b17ec1958f469697046c04e8b4aa167196425550b1813e094c3b686fd0db60004022451d8d1a1472857c11f031606e284cd0990df1325e028870c98db325c1ea8c6c969705945a550a98a96159a853c6610caa129a7dbc5bb0a9615aa2d2c25f1f6d16862d286550b4142960c58ca49697007c5a550a39f5604225f9c45509f62fca84fc6710d7531ce15f825f1ca931c62f7807107f5319e0c88f5e98cb31946398c6302ca31c2632cc6518ce05a46454c6582da058c6324b938016000c5c9509d8bca15921f0c02507c2011a84dc6850d3942562278462970b0d945c2508f824a31f2846c11d18dd422e63e811918e53456097812b02423452844c6bf10cb219440650858d0e1a7283fc23504f141f62f681e720f7301415550778bda15b283ac54b0b451dfe370877b0efd41c612989528577048415d506d843e0a4c183506b837e418613081f4a0bf10b45fdcbfb0f15417601a8054a0b3004c00c8e8309013e462c78f509dd3073c11c82188e270234309471186e60f1a376c18d069e3e420a8cf2303fd017e17b822700be054400080071dd1017e38987110e761bb4862800300bd3ba61288ee8a0af0e043335055817e004414780f6a0a30e5401e856aa09f10f42a0504b83022e1c05e815ea08f107c1c083c6a08b1f043d5504188aa40fe3468666a06b13e42a050338bb2141c80f864d0c9240962e690239ede1aea810c60b03b9407e28385d918c2400a80bc6710d2d0f6e18f83da9813159c2b2804118110f6e2f1805d0fc21e141ed50138d1a1282804c29101c20aba801c50709d53ffe2f7807104953fee01d807a9ff3135434f4ff58cca0aaa7f5c67f0a921f627f2c66b05120cbc7dc4cc99fca333c1e88cc89fcb0f4c1ea8d8c913710ac44d4fe184fa0d8276cced90a6130062658c009fbf3a1c35e4fdb8be21af27ebc66305553f5627a84c517b13f4e692816519553f363348fb89f97083c2e74fc988a211923cfc681020a12cc06684930f3e11923cec74f0f393f062dc86a09f7f1f4c3f04b95880e2e527ddd0290d793ee618882f89f5b0ac47d4c3bf06c13e8e28384ec9f3f1ac40c046d98db211927cbc2650c492ef65de87fa9f27300c2314f8f82d2339a7c5c1cf04013e1e88e8f7902113e1601d80768a3b115423e84a5094e108428e4f818bba17f43de88071e8d0be62ee820f05f107560ea81d70ccd3df673f84b50a0a1e9c3d885309eeb09448494f6986ea11541cb4f6388163ffa7b0c57f07413d7e05d86fc9ebb10243b64f5984be066c80a4f579eae149c2968de29eaf392c2958de09eab02ac11b80769e93067418181569e8f19e435e4f438c6e10542234f37846a3cd60e482169e63005c75e8e8301f1200e40187e49e4b0f4c1e88cb49e1b188c36b87ec824732f40918ca4972310045c883a09dd3089c7744f0b807a03f2774c05f214e084a66bc3bb19ad3b962cc82069db31edc3fe4c89817202ec6534c81991217246404ec783220544876810a9d8b010400d4ebd8aa23ade34586669d6b09c42f78ead80d2092a750c56b0bd617b403d4e9d881e15cc1ce4e7d811a1b3a73dc61b04dd399e24c84210765306620d8c189cab062c7ef810e9ca7173c1908209060931863d6880d0f561f042fa85cd0c8e1aea121c24318bf02ac03b4c57866a0a4c18245138a26180435d4bf589fe2fd262ac4470a81314640385490fb5313e6208360989b420c0bf4c4b86a630ca623ce870d75311602981409887135c3514c1189ea3042620cb390a8930fe27c8c12987b425c6164c37889e12bc2324c2d889e30b261ac44f095e142c7868464986712bc2859087186314c4617c7b7101930b6257908708ca1e5c4044c2b89f214fa613c4f50d652ed627a847c82031a1c5da40fb8202003c07d4c238bea1af260dc6610ac930661bc83ae982717b43594c118a8a14fc1b08b3906b9303e2f28640981b02b403b4c0b80760f94604c373072d301e2dc86a2980b198c2b54c038f361ff2600c6850d3d13ce28884f297ff113c5fec79508c517462ec85d097f3079c1574bf580e206125f9c38f09052fc634684aa97df0a2c5e74bed88aa12025f2cbe50acd2f9e74b823097cb196c3594be38fc21f042e94bdf8cc2159c2b2804106ea0e5a5ecc45508fd2f4e1c7856a979f1a341654bcd8d4a) (q (ReplayFast.packedGroup 6 0x19b48bc85a917c62a340a58bab0eba1d7c3b087e90f821eb45d084f1162e113422990170baa2c242568b130d1212825f1c967151a052c5d5875f0ec21f043d68ba10baa2c4a51ec4cb11fb1a1425048f18a9219e48cd4645834a08241db81d711e227fc4618a2d02961764321c8fd0c8619142e9904509e123f63fa8be30f4a4582478c1a503ae0edc47848f58ca61aca478c8c10cd6286c2ec87f50f4a2e840a589fc83af1b241e78221043e004400a801903ae072407f83cd0ad602340478437083e0f8c1f280530c7a09cc35983410d961cac39c90f90c121b0c7e88027224d0b4610f81d70392159a0d5c21f00320f320d2c3b70d4a0b4447e81ab034a3a448e2831d11e9069635281a511e23a4418e903311dd241e22884bb237a408c3d448f18d4a3a448198a16834b1a9448381a5063a23c20d2c3cf11923a440d2490794820c7448341ab85a208241db81ab0cda28f48bc8ada947b06ac33682d111fa08241db8a3d22f242dc3528ee7076e3a448b980d111e145ce336917308a2468c23287930f361e943f791bd202e16a416b913714e9468e25d8ae6a2e711442898b1f09762efc8de4a3d8cda08241db917915dd144e33c85fd0baa144c3e083212345144e22885490cf217543e387cb0f861eb41418a3d174106ae16888fd04120edc8cc8513035645e45164513a2f223220d5c3b704120b4447e919922e61a941e78e9122f2069651c86710976141c8de87ad0f4e20343d8909f0a2614c42978603034a06ac88b51cb8fd216a480b5173948217648b94f018a923c028dfc64f08c905ae22887c70f961e5c3d6816a941f232c18c8a0ea16f107c30748f5a37e23d2811c79705461192575d1bd08a212ec5df416b974205ac2324a3d828a0c1a4b3c5b50a96259a47fc5b5216d23f635286b309ee0b4410483b7239228f433688ff11fa40cc8c08b130cf21754283902291ff4724104866d15d6461457385d122f21f1c3e587c1063a1eb440588ff17423d1c2a4867908a2051419087c305060c1a575d033237a1eac3e085d515d5470e2a48be2947b08248e28a172066470c51e51c98b6a3c128e3c6790bf61aea8e2ca2d206628a28e1d1bd208a17528e0c0b30501259e341859c928f259c169894693ef17d4374479f93ee216451888c5145214443cf51bfa06623e247ecb0f11fa23d28c2c5f50bfa2c7a8c0c5f50bfa2c4a47ec31d22f11f7625e918485a33b9c10483b7079e18542c2918107fa10dc20f8bcd09ee0f9c1f1863d0c7208d42d485b905a215ac2d986610caa12ac26c87dd236623f48c6d18715ba12d456a48fda31a06b447990170fce1e9c3e285d51cfe23f28c6cdf919ce37bc6fa86030136143c88b47dd8fba46fc5628abb231a2b028dfcaab202e1f9c3d387c50baa39fc55e42d18b5228342b585b30cc2198c32a91090956284c1688a16a31b14448c642d194660c8419582d113e946f62289002941b282c5068a0f0d37114480184bb0d36405a8ddc52b086146e600d829b236f117433351b585c22c428d9c2e115d146c62888b18946745dc50e86710d2e3d043f385fd0f4e39fc519518d8bfa3a228c1c45d17e146061e6838106e634c41e6837307021a942b2856b047646041ef9182a30318c41fd517b814e445a698c2350ad5222e09d8d3122fe463440d481f8272460463b881f11223df44454819827213843ee8c7710de20648bd8872a35f18c42b24a27918628a45178a271efb06b47be484f8272282c506917f109d16163528273235e0f341bf8381179a0f7c31e864117660bfc33385850c2546be21b91ad883e18f28d5c30f1755466e8cd85d58a9217f42ea45bd8b7a1aea8d4c1c90ad5469e3cd87ef202d46962fa8f40a347202c35e51a1827228ec8bf885ea33f0e4c8cec1e90ad5466e3e187c6a33319a43358a2ea32f17ec7a348df861e0c7446f51958f7a1f9c80b519391920c4c5015191897623ca8bcc5d10bb22eea4fdc8c10632281a45fd17913f60c4c45f518f85ae0b8c414517b81a245ea8c6c0d1035a34ba8c5c08b043e00540ab5189817a03fa8c3c4bb095e2b8a8c2c4af10f5460e31e86410b66184a8c0c125112212d4445517f897a31da8bec5fd1539236e187831d11b545ee6978d550a56356a82fc30f063a0c5446a4e478ba22322698c4ad1c8e149c2968f5708c234c2723d05f1c8e14a46ef517986320c3445e5177897628728b9ca411776174282fc4611aae14a4696504b8142417a73dc4f92095017e12a805e96ff025c5bf477f81421dfa5c8c0a71cf52e3e0508b908a3b132428e4b6383322e3a3fbc25f16c50b0612982c0813f027c3fb416f862605ba819c5f5206531862ec8c609ec3103c7b04a8381362a0a7a1c0b31e851e7e227879e9d8f02ec76350a1816642825c4c027171113ce22984f2969b026c5a647f1814a1fc23f5c0a30fd545c60cf910aa2df067c0ac50cb804e432a638c4ff18e145b6057827ca2d70cac789516983420d0a76bc1171dad459e352815d002e056c04783cd033a00328b2c19f221d44262c19108a2c715fc5b851618c9a13c2526c4211499457e190835ea2bb10ac297515b8cb20c128acc2930591455e33d86baa29f0ae489f45a5823616928a5c6650599434601990d0a2930a34183514386ca0e7a134c22304d1450620f860c96e32e4c5b8513f837e) (ReplayFast.packedGroup 6 0x231620f8f7482d713fc0b543df87be1d3c5e389ff07951d3e2898bcd09f213dc47f83c88a27104c3a743df87be19ac1db8513178e0f341e58437083e2f3431c84ff0b52231451988bb12020c6c8c8890494670a7c47748c591961a6c46249a3901a1f12289c51304e628042de83c88a2719ac77383b71346144c5198ac5062a16f41e48afd083e176c78187f523362c82519c66b1dce0edc2de83c9083e3c0c22891bd0a0e1eb440687c515922c0418a8ea28f8b17f433c86ba8a2728cc3358ee7076e16f41e483cb083e0dfc1c08f03181216a451f85db0f8a12b42588ae515be144c1048a408f8b405c17087e70f8a2b0251fc2e1155d28ce1db829e93470edc2de83cb070230242d48a1d0d3624ba328c4511f2516f60d2816a853f1144338866b237a141c57589070f5a0a7c40685bd0ca1241e33591bd120e3a7a445c01904311d3e21d83c887bf222c18e81610cd63b9c1db89a302d61d3c5e38bcd079a0f7c20f8f031eea27542ee87f50f7e3a545764a23828a0c223a7c9ff063a03443358ee7076e2f1c1e6841f1e061d3c5758918941f0b5c4d2474f8bba1fd43a787bf09763a5457249fb85260c2c513815893470f2c5e381610792104c47fc41f175a0f2c00b808f14f20dcc1c08d311401222e35289fb111605840b589a30d6636c41ef83e31eea23fc1f349a38d4a27ec445816102d6268c3358ee7076e1fd43df8bc7179a0f341ef841f1eea283a4d1c5dd13462f1c2dc86b3079a0f7c20f8638941f3c0c74a8a3e91170f241e58413083e475c0b083c90796005c20f808f0cd63b9c1db91d30792107c209888b1eea283a445c3c907962f1c20f8ee7076e1fd444587bf1445222e1e5801700320f2420f8413011e0edc53c820911163dd45198a3e93f705844fd91d902d60edc8ea831f239547564fd91d902c205ac8ea866b1dce0edc3fa87bf178e0f3420f8f031d2a28628eac3b70bba472e5e38bcd079a13dc1ef841f23aa267c31c87a90976472a8ecc3c90796104c20f91d7975a2f1a8ead1bd133d29e60ac8a7893f705844fd816b1d5b2f1c75683cc93f70edc77381610792023c20f83cb002e474c0ac89fb07960dcc1c083c9083e023c3358ee7076e1fd43df8a231e0615ac8ea8343061208244458a18a3ab0a4c8988a0094473a547818a22a3a7056433585db1e06288c289820914f329e418451d1892232fa8e7c29318ae0cd434391110591473628586baa3873dd47828612a37f15b42b3839317813df616b8a6e8f8b1f1474a49058bba1f847be85a90b66465448251b58cc63bb28d6c68b0599468626786850d413f062dc909a967b1a147e0474f8cd61aac3fe91950e9e1e6c2d4846508d2193c1c28b3d054d3e4e3358f92a3371efc74a5193819e206a8c1cc57066a456a8bfd1bf054d45ce77e8360a2c310ec31c515ba222456287cc4290be218e2859c9d713c6176c7e85057807201ea811c2d714c926a616b89a89fe7196434e4fdb86fe415a7e8c7e11efb1f0474a4f758b7218e2781c5b31416168489b8f529db30b5c4d34bc78032004c5e34ead811a09e45004e958a9217f42e64e478bba176c4cd4c398b523f6c31c4c03862a0c6c4df4be785260cd41834be380ba2f9a5e3c38106e63dd25d5c3970ad52e86170895e9483404c52084a10686456a59ec1db0ad92c2632a85649467152c2d985670aca07a4506c3730035282e2a585b30acd280620991ac9117176c8e1484f980611a2425c6890b39207e35282931d7920662858ed88f3f24c42fe8f4687cf107c309416b82d60edc7738a3d179a13dc1f383df07c6092c12681e91032023c51383cd002e0dfc1c080ff148215942d485b30b721e7a40cc16b147a2f3427b83df07c60f9c125824d03d2207c0f083b714022cf41e08639003616e414d83bf0616462458484d91032282c42791a1125e04e48bf88151efa215a40fcee7076e0c1418486650cc60a4c14d91890aca05642d485b30b7229043cfc4d9077e1e7c40cc819103e206426c888b23651e7e09c84d9141628343cf8a3322fe0cac4254b3d883e2802584cee723060d0a40fc81f236929e60ac8b3c948329040ce90b3061529068598304944f0a4c19d83049417289c5054a3d8d4a09cc124824b07ce0912500c14f1d5a02424ffc4f7179915ee35a86090de61b0c2bd86de91c3104c22441ab811a06aa46fc08d0799237634485a691b713ec5e648cd9d0611f423f83731187037c00d48ab8a2213aa3e5c67b0a2240b23e3c3cd08260fea3b0c5f50a223a223afc08f0799151e2a389fd061a281a2a3c315061e29e217ecf0305f905ae0b584ff00e2151c3af8ff302be06023afc08f03551d763d38bc68d4f005c00980fc8c8b10ec2a045d588b6006a2a3c1a502d50bc652090331475075e33e832b0d79069627f8bcc82d73b9c10483b7034a1b2480285d502d6236c18e830f03ae151c2a488e112ce169c4718653120e3a4446f41d788a20c3c18e86a90d4e174c3e387cb0f5a13ac8de851111be237474a8a3d11c619c43e19023050a12b480988cc82d7401410483b703ae464c16885a902d6230c45e8e470bea40cc3e588c50f5a3a445d082f1187105ae3548209076e0c4c4ff85d10bea40cc3e2816b14021f4425684f70a7a10a431045d5834a40147738209076e191433681d705a217548bc88aa8bab)))) (q (q (ReplayFast.packedGroup 6 0x26f457591cf13b2269c33d8453050a1aec40388090fb61e842a48ef913ba21143418ff8938313f48c8464789de141c33687e10fea1ff43e08e870f4a1edc4e083df0f8a0eec53482098bea1aec36086470c920c842e784ed0412288a534cb0323922bfa4f6c5b50d41270627e85eb1dea0fe4214852f095a11f424286610cca05d47768bd2911713f43528f1d09e613bc7b7888a90cb142c25a8865213d26b6132915e933b40a484f488b89fa267418a831b111626ac4ce831b13be0eec4f49183135926ae81983bb1391222e4de83bb11152676283866d0fea3a1c84f83df0bea0eec4be48c381ce0612455d0970d7922267cb835e8c870cd48ac455d89fa19842a7854d1186120a279c64311120e3c27984ef135619b427e855d0bea1f843fa87c11d0e1e943268afd11560e541c684fd0d4a11542638bd901be2f04342801b0532199a2aec38f135619b43528afb16460eec35987e10aba1f0474a8f05163d222627984ef09fa3dbc444831b13da27bc4ed8aeb07762672444c9ab0cda13f444485f50fc21fd43e08e870f4a193457e8aeb11572be428891568c9b17d41dd8e9b2336173410483210c9a0c240a28e8c91132bec59183bb15d61fd458d87a5115521ce2b291b50ad9174620c844889e713bc4d584f3071e0e542e886438636273a2e8c9ab0cda0b5c17188730c8622241dd89c10fc21fd414987c11d0e1e942e8488989fa29a44448c57066a039c0c28f5506b1190e57d8a7507762f9c62b81450412190a4e0c3bb22f21f843fa82090f823a1c53b8304935717642ee89ec89e713f427983150636270416b82e313563ab442344f38ce213bc336887309e60b5c3f087f50f823a1c3d28abb0bea427c35e851106422b0c53483bb0ba12b0e62b820922223a6c8ac868d15f12aee8ad8a7489e717ac16b84f3128521ce33682e305c221cc5618f090bea1fd455d8e870a22427a575c455098e11f2557ce870f8928f60fe89678b46167c2ffc423075913be27e8a3c87030e0420e91710a3e068477f4381853a05ac1db8ee7070213bc2ff8f6f0792107c4b389e98a0e40cc4ef8aaf13e117fe277838102d613f41db903313e6222c2ff89ad85ae26b2445d0330cda1a944e286b3062a175c1ef44ef8702177418d866d076e0f7e3fa87a50fc21f0428384ef2006051432686490ba640b41048aea87033b9c0b583b7070217fc44589ab13da0b5c4f783df133b27a4466c4530a223184275488b82d60e042ff8ee70cda0edc18d85dd0fc21fd43e08e870f4a222c1ef91c91d2a17448c28b190cfa144435d488b8cda1fd43d28e870fc21f041db85d105ae263a2e8c5d114e917fe62b85ff11160f2a2ffc38f0bd613ce4828c56870313f433686a5076e3a7c4e089ed062a17642ff83cb0032004c1bf8381119a1f843fa899d098e1f0474387a507c613ca74fc66d076e0c6c2ee87e10fea1f0474387a51d3e17462fa85d12336173410483210c9a0c240a284f089e717448cd82090642288c2794a778642466a4cec2d3133922ae22988aa933b19b43f087c10d4a0edc35985eb07960dfc170899d103e29da74fc31b0cda17743fa87a50fc21f045618e95163e152c74f82d314e93a7e35282930d16236c3338b1b089a22aa539c2931d3d13ce19584f314e52ec626a8bb0a33717d42e686470d79460e3459182a3231a942ff4f218a163c828adc33506b943e61b983ca988f1fd433c85fb0a16311a1efc45507bd3dd63d087a89edf17ac0d24ead98ae0cd407391110906195c8ac4bb181ce121247ec5e91799236e3528bb087bf131c47e416b82d60f7c46d85e9182313f45e648db91b60f2420f841307be1d3c04783cb002e29e42f4837307023042751c5070f893a7e8ad83049b630c5418d89c68aa71a2c2a986669a6300dc0558072963b14442838b1c982315ac11a863c87bf236c1ef83ca93f70a4c4fd80bd06152f1e10c830a97630a4c8204bad8cd22ec2575c3210611236e0b585e711b52ad62698c1094df17942a585b30ac928f62f28bcc94531a24333499d9d2a2c82462c413083e18fa2dec68b22450f7e2f28bc682d70f7c2de85e702d516f61ef83c90826107c2c2c5e51ee90f8e35282930d0e199a1efc3df076e16f42f28bcd148216141f184f715d626744828c571452279c58888c5162928a648a85dd147924164828218933b26745148a2b118b17744624a418bca476251ec2d7148116162f38585147929065388a6f118b141c51f474f8bd22eb22dec3df076e1794462874f156a141c52085bd15d626fc55b8b018bba28fa520c5e51dce0edc1e48aad083e176c7818a3f156d1d3e46283df14821d3c2f283b715d60b845888b150a0e16f451f85dd13cd2bae2f28ee70a9616cc7818565083e0e2c1e6474f8bca3b9c1db83c90796107c5e38f030e9e0b845888af7162a141c557c5db147d112e225901694832904462c5e50e9e2312520c3df14523b9c1db85070bca2abc2de8bc7133a0f342ee841f14812abe2f28ee7076e0f2450f841f0bb629067818a2b147f3a547b787c4946713e40ac830a918b1794756406789fe019a1efc5e507bd05ae0b588c493ff033c23249058a9e46a2480c671237a141c25d869b0f5a1e9c2d4880d0f6223fe35d90f90a5d0f7e1ef88ff118b2f1c1e683cb086e231247fc3df02d72f340b583c90826) (q (ReplayFast.packedGroup 6 0x1edc3eb46bb877627a2326cf6f0b7216d41c091cf0cda1ef4403864d0cda2be2326c64d14b2141c35d464d9d462bfa1efc42b15b5075e4b881270412075c354831b062a300c2838f6f137a0eec8de9033147e1ea44e289c30f2e16dc53784ad070a43ca0ebc64d128e268c326897103ae0f7a4e4ca3115850f7e33689c907021ef440383df0a0e0eec3e28ab122d629aa4e4c209178205141c089258ffa1eb43de880710e70f7c2838afb07761f1457941d7934619344b889c9041221cc0a289250cda1ef43fe88070f5a141c57d87c5230229c40eb8ab6939317ac4d1864d12e2049c104829315d6051449285eb05262bac0a28a390cda141c3fe87ad14d213b422683e2934719340938f050d4a049c5dc84ff12e2082408089a30cda2f9c63085db0bba141c22882850cfa26f44ee8c5122d5268e33687bd0ffa29b440387ad028a19b41ef8afb0a0e0eec556916b14c9251e78281268c9b19343e8c31b062a26ea326c1270b723dbc2d489710c9a19b41c087bd0fa2251c2fa862108562a8c58989c88c9b08247b781270b6a16e42d489710cda0a4c326814517f919361c087fd0f5a2bec32690b30776275a492c9250bb2177457d850713e21eb44d14b1384ce17d4311464d8fea1efc3de87d10c9a46045898ab71b63099c3114bfd824e1a1c149830b22220b325e0ca3105262b0e7768bc7176215a2536c5e50b723fcc57548738bd621cc1c98ac2915717d445546bb8bea19f435d4a0780ee02ac1b049df883a0f1a4d4cbc10615266e28189de920f152c2b449018bca282a326cf810bfa152472945c58bca15b2093c127143a049c7b7892f0b8a24a41dd90331436179448045c5824e193214fc04103d9049e14f8f6f0412266c4d48127063627542e286a9120d171618d8ed8824f2ff43ed866d0fea3a1c3fe87ad15f6281c3368a6d07be19f42838285024e171435d4bfd97fa0b5c630c5db0bba269a5fec2d714b2241e1dd8906935328d4574499b93362f9c5fe831b1352279a5fec66d17fa2be457b4bfd8cda2be48114be78bb617744eb499b9efa2c4214fc209053e27e47b7864d1336285a503c3bb2379266e8cc8be722b6281c4cd4be79c8e0a4c3fe879b0f5a391c2288afb0ca211940a28385019228c4776856b0d6205fa326c20914250a7e7b7829f22b608245f387db0cda0a4c6d887fd0fea1eb474387bf15d231845fe8bc7002200641cb89050bca2b4c3268aee97fb1ff43d68bfc98c31f6c33687fd0f5a0a4c1858bfd828a2bea5f3c7db0cda2c444f38af706362be214fd15b053d2f0648282191763004400c8396963f405c5fe87e695d728c4776856692bb152c75b429f9ede2bac1708963053e257257dc4511f45276e2ed85dd13b529a62a7854d14d10a7e1dd829e95d708245d04ac3946217ac2b2856707163bbc5344a77871615aa25ec4bd1105279625d84bf10f924962ec85dd13c9248649082db1249128677384a0947313fc2f5801300da0e4c3e344bd897a2ba251ac2d7128528c6331854f178d28262288b1093f3285c8bb8a1293b344bc466ca1d11060b7c555476192920b4c4b4455d85c20b5c49c4125824a31da183d18d060d156600a845f13b113be183918714ea22448818b0a860f2b5c57484b115bd0bc61d685a08413157418382f1071a0e5410484550d0a13ba104c307071e1a9427e82f11772110c1ca838d041214644668a1b0a0e289427989f91cd611ac53489d90d06182c2fa8e7089e713f407384d508fe195c7fc42f18aba0bc2277c9d914d10bc61048307071e13bc17884f31e1213f435286b30ab2236c3b044f3919a28242794a2588562842503ca1d1332281c33485e3062e2be2504ca1d096a28524cdc99b062e28222e7c5490be6173a510c999062e281a3aec67717590c1e183855d851a03cc1564307860e3dbc3ae84fd15d61a945dc8209119a15744fcc851096e2852260c4c11435157610484fd060e2bac3528bb91ede2334279ca1b142213cc50a4307841213f418384551e12120c07984ef1ede0bc42ae8761942e13043b0885c8abb236c27e8455090603c42ae430789fa28940738afb060d1d8616e89f8860f289407384fd060e29da260c9ab12510c1e1048a2501ce03cc2778f6f05e213045618a35028a16a418383210ec123365188a2114720eec4664afb8cca29da57cc3bb07bd28d63308ac30ad2051477644c18982216425c8a308ec30bc43b090170fca3a1c8d2908714692b0e512844d041213bc0798f6f158624cc49483bb203d130626084b510ad2b0e5188a2114722b0c1dd851118c12b0e7468a20944b13f42428a2509c12aee055827c944b0824783892685e328941dd82f094ef138423e4761946228ec3b08a3894eb130425a887a94d30a6400d8155178d288e43e84b915bd0a6614c829b003513ce21583bb09e51f1e3e383f88e230e3c38849df8bea427a4ecc6a50532153c33349ab877640ca445c4d50d451d7627e8bb089e714143ae8e7e8413222c10443818bb617742ec89de84130e0427984ef071e19b4104831b1356274a104c5070fc21fd41ef87c11d0e1e941dd8209071e2b424e0c5490bfa394c7a343818702222e27e85d7179921162ee85d913e51f6e2ed85dd13c1191e2da8ec88703222c27983810cda13f428384ef0c8e0c5418d89c113a617d481983bb13c2) (ReplayFast.packedGroup 6 0x37c0a9503991b24352400cc0b007617940b0807100ca079c11d823f048a0e5c778863b0e1a003437c8f830df60dc459b89c10d6a40e4128870b0dbe1cd43798113080e2002861d0fb0442236438885b30bca282c01d910303c6430c32051578cb20a2c7ed815106e2168a881c5e5141607b43b081cb038e46b287dd0fb1221237e7538fdb11bd43ee38885b30bca282c038806503c208fc87d9102a2931a2c890d01f0ccd440e2d9863f088a10542d0913703fd43ee30384450c81435686a8640a18700ec055807707163f6c46f801a94af295c55c4f75815619025eec4e301ae04e25d0c3711fb529d67ef8bdd1271295e52b8fe51509288e53a8a2288c7405c3f387951742118c2278f7512c12e865d0892a8d7f1a5c3f28e870a0e1afa822c08b068140a61938f8091bf037415647118e22435446f50238d1a46da7ebcfd70acd39fe06e801a91bf1c4473f837307ca237c7c24fdb851e0a4400d4f55871a3d5273fc7110bca39fc27f8fdb11b218f280fc295203d3f6e79586b29cff1c4446c85e51f0a3146389863c91b300ec46c48c598a212f2388ce7f0ac208fc7ed8c0b118a1c427edce7f047e15840f081e700ca01c401d8faf0bca3f6c8119029071a4114859c0e7027141162708f06a0530e141839028a067106422250298a8e25b44b585db0ca1408e2f2902308aa2f7a811c7610076408c8148f0913b140a6346839706e212aa811c5e52006190280fc2970035400e20b84449fe714444b74fdf86560cbc4a54fdb962a18ec795cf2b00193e8e0ba81429cff01c487c8e7e9eeb0b844964f5581e63c7273fcf751cfe3d5407989d89efb1cbc3594f5589fa17947aa4f759cfe00ec0388faf0bca0e5c00c8f7d1eea08047cbcc970d653dd601d8071072e00647ba49a98a0e26a27bec17b0562276225ec4bd15b93dd610f82489cff179473f84fd01ce3d567aa86b282a7054c0bf4f55801a430c0bf4e7f8bca39fc124803b00e23ebc1cb80190402325c3598faf1e8f05ec09c4ac18bfa2b0273fce7f01ce3ebc09c4f1da0120abc147801a9cff00ec0388be9072d29562fe8a54956739fc4974875956621d2786c68d08ba0a5c33349438a0e250a783c4fd1d06006c06f847e9e03256c77cc2e1124d3bde55289f905c225da77ac0e505612aae33282c8954f2fc426c4aa595562a9425d8aa6960b0d341a78dd09353144458248938a0e144444947dd8fba26a2777c68f0ccd3b6601f839701fa0a2c1bb4eb792d2252416c883c9d5b0b9416d882894a30cac1938a50958b141c56240bf817e03043334ea385c2256a74fc4ff17053a6e0af817c9d2b44d44ba4a4b850e0a145254e8d8a0e24ba73fd1b312c51a6e540869b14f9394e04880651cf5318628b84aa9243177c5d647618aba1d8449a455d8aba248243ac87515712ace55984b1156612fc4384ab3956612e443744b395ba220c2598ae2957f31847664875957e12cc43a4c6197320f0476a4c51939612fc4214c39939a12e44214c31939612c44e64c038d12167a5fec2d510792bae3408453077614445758f7509d52f061dd8e68962f049c58ac4f90d650fae1f585449627022c1a14b0b8cb21a7a57fc41f01212bae2888aea95f719c43f3880718721a5a57cc68b0b3d2bce2fa8f0d202d2bae2298ef6958702348b947a58f4a1fd2311d0730c452ac62819034955b02342914a7189ae1a7a536c45108a62c2a21ec43d086a0242535c2dd10a129a630f902e94cb1a243338a398aa244822a9c553003528c61c48482943f1a2489144ed8c9e13b249fc95f05b624fa4f8c68d059927ae2f383fa93d3116c75e49e3838a1cee128873a93bb029c30d8257205d1f3e7ef87ce80db01b487d49d798621afa4e9c0e709aa11fa4e4c41f1fb60f322e6d0450b99270e25284a70842147a4e0c17f030200dc07e45598032156214fc29f0ac926a656a84b710f121ce56f84b310f91f5e61689ea8f83023c22247ad88b63a9a3d5c7d70a5d1ea63d8880710e5082620e83c883af116c333417788260f22093c1d702ee049c4b882090f5225b20bbcf6f03ae049c574820915ba1f6c1468177138617942d989a9028a2bec3d587ad0f8220344e08aec82ef0a3435289c91386179435981770559270e56989ab15dd1ea62838451051a12ec26087a910122bec78f814506424522260c7970981269e58a85b3162d1aee1a7902c8983251c23241d783ae1aec2dc8f6f134e130450b49bd943e0eec8e249a78d4a0a3415582ad1dda157c0bb86b28f4b1e9427649a381de07ac157494781920ab247fc4cf0d411aee0eb82091ede1aec50b8a111c8e141c1dd8a3f1e0a286235dcf110c9b1a74351868509b5075e35d864d04120a7409381d712e20c6c35488ff0a0e0eec51f8f0513c523fe18d83bb08a226ac4e985e5237a0c6c3d487ad0f4e1e5c40687b111fe2734257887291ff0c6c3428f150d4212b423280cf108521ce33d850b11fd1aee104829d024e3dbc0eb86bb0cda082414e81271ede19342ed87f50f4a3a1c0eb8971028a3c14439464d84120a7409381d70c9a25c2492c50b238d19367828f6f0c9a051435dcff313911936842866d124a193418d89d70d76269a492c66d17ce31842ee86bb95f6114433e82851e022772326c66d1249075e09381d712e216e47b785b50c9a0c6c35d89128faf))) (q (ReplayFast.packedGroup 6 0x1f943ca8e8708d226a478f486789762a223e2c669232a0c444e747ad952245f45e0479f982a083c5474205879615341b9856a82f713fc2f2802d01aa282c1ae8321024e1e7c2d4817b04091e7e81f817512e20be4192c4bb12d905d681f817513b61e7c54f89ef064a28ea3cfcf41232a45f43cf87ac82eb40fc0ba82f8864b282457e8b21041e0a1c192479f86360c3c4da417b8bca282c27f85670ada1534778839702f6184a3afc01100322eaa102c4ff0bca159c2b686390c76153477880b3088a0e5c0bdc08f007e3a6a06ac273049d00b62f2802d01aa08140bd84f9162a1d7c32f803903ce424481490351d72137c28b851522e508162f284fd01e61acc32e865f0906268c1578561071e079c03b8c0d1ee905ee10280d5005a3ebc0bd81e303ce00e42f2879f0d66197c379821d21221be4271872f097a2314107813310d212ec433479f89fe01dc0458ac282f703540bd875f8bca1acc32f82aa82f705ec158420581aa17941468bcd02f60ab206ac02d040a2edc06a471188122db2192c3bb11e1081601685e5040a13f4359865b064a2f4c520802d0bca13f4359800d0cb615ac01d8bd312c90c9601685e5040a13f43598faf06ba3e6c86f86f9007218543798bb706c207b403b8019038e1afc1e786f7192e1ad412c8f73079a3b5c0c4872b045a0ff48dd4205805a3ebc2f2903f0ebe282c10284f909fe05ec5db835d06c20c840558f850ada16a43e28711064a27e446284bd05c60c6c325cf8110710c9681f8325131e0be63ed89d50a0e2a3c188902d0c960be2192cf41202e1f94743879f05c62942102c5e50ebe282c0168faf0c2a1acc32d856b0ace00ec605800d0e1a3e6c1028525176e0d848148077043618b464b872b045a0f3c37c8739064a080412e86bf206e10c2102cc0b001a194c32e8faf133e1cbc1838361192e081419c89c2933f302c386800d09b2138c5ee848702263e0c3798bb706c21ad446c821b0c5a062411686f90e720c9436f825d1ebd1d7e01680390ebe13fc5db8a068ebf00e40168faf0bca1acc3af8bb706c207b48148019038e40d476a8c968ebf00b42f286b300721d7c520800d12cb3e6c5db80768ebf00b42f286b300723ebc03881ed002a00640e386bf0ebe05044e0475f8cbe13644f8835d06c23e243af8c968f8b04e427147ad8622267a37fc21b21311afe00c801502be3e0c0478155879a00320a9c37f078d00b60a9802d09fa055407986318906118633282ac848b3a0c2414155805a13f40a985e50ec2091424186610ad600e40aa424581ce27620aac4830cae199474181c7059900b62f2802d0d4a05541468b410559082e12282e5112505e634d90230f59055601686a50bca2c540a98a6f01aa05543b0829302f215ac08a86551f160b320bcc76105263bdc55985a904760c14190897702eb19c435f415580d617942b2856d0cc615342a7823b0616055400d4115861605e45e640d58d4a179458b402d82a629bc7d785e50c2a05844b2863109f21f1414e8b150cb6197c2b589a303c640a410e872b0df200b40ba80e50d6a151481a86f3045a137c73384870e161b7c200811d12223b1c1058c66805b1c0c365802d0e5e1184544820f139500b638186cb005a1cac2928161206a1bcc1168e670e161b7c20080b9022a10cc06a86ff0f111f1631889651f5e1f1425689d909f215140a180e320511f1631881530bca1f142b5865b16291f162f2815314de18c427c8965007207b481480190a9e15942d485410a8a140c3e288cd099a2ab403b8ed507e12ab60458aac8f8b3be43e2503f8cda4662814c43b181918c631881530bca118c83d803911bd3f7e10089f09c7f138c3974e1d88420eba703c49118cd2b1625684a3060d2abe4a5866914a60cbc1448fb9121d251633482db121624dc4a28a57862e40a234dc28b207d18c600c8965002617940a9854d0ad607b42b28a6f1f5e08743188307154a116c861869b067e3c6c145868d118a12f433382e50df2083c415469b954a295c531869b1d6d298e16d8a6294af0c1c7d78f1b05163c6434684bd02ea199c17286f90c121ad417b882a8c63006400981ed1f5e430c3189103067d29561728f4114a317f441c46318032004c2d490c303da29443188a5514ae271a52ad0170fca3a1c1228e891e3e3f7c52a409f9c7e027c15a8e068d37424432f8ea48c6300642d484ff21f6435410e8faf1e363c6427181750e5e18c41f883b7158a1a6c1228e3f1c3a0bdc6e1409f993e387471a809f1c0d29462d48faf22be250c52886091d49250e80b82db0fca25144a18aaea2bf3ebc881cf1b09c61cbc75250d5a1aa147a87dc43707820fc286ac503033e08040bf82c701ca3adc80b8ead1d121f9452a8e871fbe3c4a861cc0d00ee2c060558c50958b271c5628b01159140e602d870c92cb054c83e84628f8b405c3f28e870f8a2592500ca010791118e4ad8ef912ed054e2f281530d4a2da40a986a50bca2c542318126a06725b4616897094c7296c52f84bb14c5118e0a986a50bca2c5401d807100ca0e5c2a684630ace08fc400c641206618ea231c1530bca158476e85a9007601c41cb86a5162a0e143b0829306ee1a34183846312ed1c460bd8142848b141c4b1415380763ebc2f28711141616cc86184f9207201940f08245100242f41c6801b0122) (q (ReplayFast.packedGroup 6 0x27e62538e1d094927be80f902290970eac303884a93ab195c32c80c6815302a403b49a38a9a0e342b24943960a388c1aa8dda927315b42b3854d072d23362a4902490d3198c32a82ca8faf165c333446788a2119a3cfc1a10681017e34585a2805b00b42f2805f10d2079c76e82ab051e42ea3afc68b1d0644822dec54f03c2159a25ec03f01f9082e2a7875e83af116c1c140d78d1a075a06ac0d7018d017e10589d5005a035402f820b1e02230c466420b80be0354016820b14de1f5c3cf8939097a0e2c531822b1d6d12f62f28a0b14de01042a585b31de22f7c4d182ad2122250c8338eb7097a1cbc2de4939805a035410587d714de017c49c89ef0716298c1158eac93df24e4172802d01aa082c3eb879f0bca282c53780410a9616cc5ef812713460ab48488943019220ac41b883314aa0c9c61688349347197c8ab4939805a035410587d70f3e29bc02f89a30716049c531893893470354016820b0fae1e7c55285e5141629bc02085b31de22f7c54a8f1b051616f4271894580aa1cba3ebc5e5141629bc02085b30ec205d40f6864f8d1607f4166420b80be035401688690f3e25144d1820b0c9e08ac2718eb714123c62327c9450fb600b406a88690f3e049c4d1820b00be27bc2718eb705162d5478c8a630192419c2a6872f02f21f5c4c283170cd61fec3cb8465151e193c1938fb893df21a402f85e51521082e1058f1b0979268e4a280d5005a21a43cf8ab9138e19ac0938a850bba2a241888bba91bf07ac46f4945955e0b9433480d5005a21a43cf8127128a3c6c41c882714ae20aa3cfc5e513de2c5432f89a3055a0aac848805501ba078c361879f001a144c4fc8a0d1d852826833872f14c615341c58a0894c72d540f1828b1346298a557c0d512b52a56093893992722442548d0910cbe1aca544cac9138e2a142fe85491f952a0e0f68a81838e27c2531ce7f0309295634485e5141629bc02085b3072e294e5ef8a518752129a50fc28b1d791e7e462879f0df508be107822e941317948d783fa940f115450f4a018df61e7c36149f98792072c50049ef8d4a2c524eac5e500be03cc4f7896513a927be241866112ca120c2b584591d4d27561ca88df1ea925961c684570905252e34491b68ebf17943af47d79372279c4f789c7064e1f5a4a1d09109c508ae0728184845308ac7088cf9045237fa115c943044608ac678494399da089c6fe493992be252c7f289388dff1bec00686ff0de9246e1e3854d1811219e2d08c030e790bc660182f08f8b1acc85f81808417298c4bb405f89fe13e427e86af01aa17944ea8869123607ac02f84ad060e28244fc85570416281c25e420b89fa13e455283070d5e298c04fc28b02f1017e4bb886710d2246c0f1821d03d6275427f84f909fa1abc06a802d0bca185402f85a917be2004320863b13f2022c04680b1208a29bc2a58a0922ae237c4b2851f09b20ddc75e85971d5a082c04f405f90ce21a448d81e3043a07ac4ea84ff09f213f435780d5005a17940b087c514de16cc5048ef11002136428c808b0126411471b8d0f1bee387c73a815f1c82063c02f8dc48f8b21a443384f90f8a0b944a18f1b14aa0c9c41547c589f213fc4ea886701aa405c3f787b714a21f147444a518bca17c4560863d08523cfa504c5e514de16cc2a5868917be455c3334a0781ca04f23e2c5070f8a2a023e0c08b0f8127e640087130c75276e020856493ab13fc27e86af01aa00b443388c510d2246c8668965136a3c6406e82c71ea229bc3458ed8936b3adc7568a5305ba21b24b2d09101ca0a4474d47c593b61f1248dc0d510ce21a42f28a0b1dea2d5475b8945155d2316822827890d30354231486789f2049a0e5c08d04f1035601685e501aa13e40e540d5805a03542f284fd03951e7e7bb891b044e1be214fc02b1505035601685e501aa072e3598181030a41941ae41758cc6072c14f40d5976e21a427f80d502ea1e7c25e88c513ca219c1b083110cd2076c1328be7041e3a62433c86715291e7e0ba84ad01aa0c961b082f9877e05020bac86909fe0354016817503c625941ae83610642085c13b89b50192037419289f909c6263c4ea879f05f127e60f1832103d6138c2f289f917be281c53390030036404c2a68565070a25b423487931d0e3fcc78f4a078bca2bec3ca801b12da15345d2846893f316a42d990171e821f947438f1f0a0e276c3e2917c864b00b4434817501aa07ac4b2835d06c226d406484ff04ee0c842718345011e068446f844507920c94271898f0a0e316c17c43258cd215342f2867115f61e5419286390aca17c41c286bd08d23a1c5f389cb15120c443fa43258b5216cc31690170fca3a1c78f8507064926d60be8f192105259684880e5052225924cfc19d02bd05d643484ff01aa17943ef899f1e16038c0f680190a9e0e5c53785650b520d741908174933f03543ef8869005a25960be815f11e306741ae47df802a1f7a434cbb7024d035601685e501aa2f34359865b0ad61eb60c081850d7e02f4832803f141a0032192c9db0f8a1eb20bdc4bd064a25c206ac4ff0bca00b406a8a0b02f63b74102907b05562d54158835d06c23bd47eb83850aaa199432c80c901de0c8431b84e30b5218b45d5834506e206842558ac510d2276c3d687c515d121a64348add0cd60be2434d01715f6) (ReplayFast.packedGroup 6 0x32bc1118cbd197632a4296801916b20eb424e8543123147b624f83ad011a014a8e8cb3723a1479620691ed197d1cee05080488a1b029c30f8432844b103c3e490010742089465c850d0e7632fa887c57323ca3a720b5c16b083a42fa593c2b306720cd4654910f0316047464481088e7f0474654432d985208c615c8ca48017186c05381db04c215fc2078b571c46002c3a2878b168209ac2198317065a177428786ab205a1cfc33d867d164e08c2005c57f081e4034829839d001641828f6c401181632ea8f5c0a3195147a665785c923cf3b9c65c51e385ca01323dfccbf0f0b063c654478187fe0db2160c2c119491cee30d80a708021cec1ce900d0f1610cc2929171194e0624654473b86c63b522e9ce7f195d089612b861b014e1004112911686df3e2c657422586d60d941b7800b014e10045ab85db07b21e043c287bf0fc2174c1128fc7061a1cea3dcd1e30f722d028f2d1e10ef91ee630d8257014e478c13583170ae610043dc83a10efa40343d7878b202a16bc2ee8433065a143c81547b98c36095c05391e304d60c5c2008b570f721e2c80a84330bba143433d832d20591ee630d85730f7216b28f1c5730c36029c20087450e9240343c88e9d07421b1c219836306d6142c1e78cb913be32fa46bc77d0dc6235c74e51e18f5e16b28efc26f23bb0d5465451db9e7232d28ecc41721e1411e200840f1976330c59b9047087e2e028ebc5c919711ae635c8cbea3ab185c30c8cbb0e1e32c28e9c57f06ca103c1d151cf9e72472e2f68fb6a11f01940c24c8f85563c6401e80f8893f126c24b8666893b127424f8f22826b04d464781211ad504d609a908ea38b407c5e74d538d1a12926a4cf251a910f568e28d5307aa32ea8e2c3d707a232e28dfc22919b2250c4594bfb81422fec6ed51bd8236043a895c423225546ee0c5848d021d46de200852d086546d605c8fcea36700fc07f4ddb87a2376a8d7c13b13b146a60688810a34f3e2c7a8824c977f10443f948c78dfa4064004839a91530c2c0ce83049043208447b80cf118d06be0d791a689d711445df84ea835f22a40d781a9114122a64b181a71151469e41b882d035a2042845c0c302ad3c4e18b83191169345668a8f132115467e29a86b2a33b135c267851882df06b40b7519b88aa28a28ccc38523093f4e30791369d4b10a46074533885614ca6d4c44f09621192692c451019a1192691c5e5184d336666c8d228b9b0eec2ed85cd09d51da62f78ea48b631964331859c812b007c2d880950ed21b9268fcfd31a3d05a666d8da902d23492640c16919b931fe6408c7ea32305940d9518da1ce349a8c3c5eb237d46162f58564a307036c264813ea18b13ec1c790c5160945f62f68395233945e61269177815601d28b5c54f03c22c122d5c6690b563efa8b1c31f0f79457e3588638a2af13342a251418a56063c0dc42ef85de0d82881cfaf077e092a87dc3ed173500be0178142a1bf23ec06788ca9d8f029c76350d58cfa0cbc1898fbaa197169c0a882c30ccd430e24c873ca17f0dfc1e65099817e006a117c311045d42362f681e7215141262f68566a06f13ec1c7847c93df27bc00d4c7d8322062463e502988aa409634684a69fe713e40ac40a98d62092a017c02f01513f2e0aa837300192f1622a8bc49f673f5427a84c5007e11f242ac66b0cda21527cdc62d22813e062f5856c9eef13f42414b6588762d9266ac16d02c633527bac25f03f12aae32b8aaa9ecf103c8b14095812a0122693c18d014a0d9a690cd211959348e65e8d2302ca34ba402c40f1009348669081651a4d3d9620781bf100b0d944024a4f812e05b48658a4f0375321608e812f026632127afc1cf0b1208027aad1670d693d0633b867514b93cfe045808f088d3cc614482fa9e2704a468a908c9df301041c6801a9def10142078d009d8f095c7b28b409d6f02bc1b04c3b831630ea756c18b023a30ee61d81089d3f09441118f669d3702c402b4e99806607b42f685649d132164285885694ff029453f4e7f839e07fa720c41b06f20ed271bc28b007a0ab2711d019073a37fe00589529bfb1044202852e9bef33e480f89f09bb70ffc2174dc583fa07b2687cfdb003603641564cf98aa20ea42d14cf1889e12c48d3846495030a2c5408fde99db03cc78c4c6f8cca19642524c5b89f60fea624ce8308f9305619c83588c4717d4338835d0642308c40586d70c45128676a84a0981b0104506497d8bb2176c4be46c7814e1b1a10bc1ed1e1e085a605c0b103420522481c40712052f760c8810a97a706647d94b8b9716432a5e0c5e7167d2eae04a801f11a52e96331865505991b6636c8696972312443bf4b898bda43142b545138792179c2898b9896db16641004b4184ae2e42160c2b905811c462818710964301c474f49d389fa274a58bc5ef233d2c162f58bd29593025c5c445bd8bda16f235fc6a50d7d2b163438a70958731240ee8ee700190fd600c8f308133063404c43f387ea1ac41f948058afe20148304ac18e5a1b84022800303e91dfe08d877f1dbe1f54004800120912ae61388090956700fc77880f8955f079c1274aa5807e0e5a54ac4d318dd0d5e18b826706ad2a4618987bc924316ac4904a8989a614fa531c1ad0a61295e30986389007200c80b4a5590660b8c4954a0b8a0e3c4a504c08f0c1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ac8968221048d1ae6631809d0fe6329c0cf86b919652d5e0e38b6c954302740c3808b09221034550877f04c6095412d8cbb198632c4657862f164f08d413e47f399662c9c3f98cb7081e2d5a3f9c14503462c9c0478c6316b22efc00c81c7093a32ac1da859b0fe63c8c20590bf19712efe05d8cb3164e318c5ab8405081632ec65c8bbf1956008c15b88d2978718641374bbf86f2061c0478c6316b23d4c1598f87196a01047598a0d203e165481183ac96af02ec0c382b71f9d2c9e04785a918c601fc12e826304ae32bc6598cb1039e06740d08ca9194a329c6448cbf023621a46558023008a234c36d82b31f56081c3ea90e1090e32dc2ca8b290ad121a67a9833b1e6d1fde130857512a61db40018bc28a1f09841fe8421082a106c65f8cbb197202843c0850f08651f660d08ca9177e32fa30ec1cf195e071c655861d0b322e3c8e88cb68c3b073c65781c71956121c00c861d196e12442468cbf197a2cdc0d0833d23f602d23acc1cf195e071c6558487003209746618577166e32fc2488cb70b32187621183b48aef0974661825119622e3c19e45718ae232bc043807f0b5202cc048870f0832104c65b8cc3197215cc1b5857718c616b66528121203515de0e783528ae3094412e8cb11986123e059906e86a702bc1008053006600d448341c380461cec37187af0386330c30b85730b59070e011873b0dca1e4436d8f9d083e109465c8cbf2002240c24785770ae2070c13fc7f11951070e04680230e761b8439086dd0e4e2d5c30a861d19521cb41a3835304fe1f6411081c303bd1cb6050812f22811c56211860c8c2332d41b2910e86df05c46598401065a32b42b786cf0ade0cb46568ca9014a062c0578cb106aa3a7c1b7432d9952029408e832d0ade15fc2bc8cc319821d0465c8611015e32c41298355227e476c3964611883e2cdc0488cbf033a12446538c6704a63e6c658432d837e32a4052811d031607dc3968edf23b6043c1968355092209846588cbf198602bc59b433382e232cc654811d03160ccc65686110e5a3b7c0878109090e12444348c888c2306fc830913f03ee330c12984190c2232c2199cca9023a0c8e0588ca903163ce40298c0b196a004465f8365040212442b790ed021d0a8688482c516b20b0c3338b7d196a0d9415991e5015e32a408e818b0e8232e41ce877b1dbe043c0848b27092232248998279197e067c20e814e82e31fdc65d8ca90316047420080a523b232b415b834f0642476c76887071fb20c8c3ab871f23fa0ba417381b9036232bc150852b039e05c40a2906d03fd05c60b887151d0e1d648d5833304c6427a768cca90316043c0848491191232fc3b1819f04aa098c6588cc3015e3b428edcca9014a04740c58edf0e42043c08481b1092202dc644816122de32fa8ecc2b7037e097c7b681f28fef0adc654811d03161cdc65681bf04be07cc3fb872d194e3b7c0878487092221a665f819f23b11cde8ed80b119520d3c19081db070a172c43492090e6e32c41ac856b0bda243c123d111048d48261c281db0ad1479e7f38caaa2f744fc6554ac7958e043a8b4c197057e40548219053000e07ea817c61b22f5305e661840f0816479c65b4b8f8b3232dc2c48cc1012602340458b8f18c602c42be8cbb195232c4200861f04a2088c852902e971f0704049802300921b6c36e8b8f0e4e32c411181de971f02cc65d8b8f0802101465b859919852e3e65480b31976024c046808b1f563e74011856f182e32dc5c787c90e76121c00486e10e424824041825b1966329408d8491021232fc15991690a420d1c29281b8a4131fcc6524c17816632ec011873b0ade1b6c3718f330f5e305c65685990b1e330c66086170b59305e0e0825903e90cf60578c63195202cc65d8093067a32b460b92090401305e04980af18c632a419e8cad182e32dc9058200982f32a40578c630236062c0598cbb01260234045877f0922438c2438cbf0db61b943b6879104ba330c5958615182e1482905c019011a0eba904cb5907fe10042018cb9196e32fc24e8e40867b062c12c82ba84270944111912d067a084a903c121021d4556201915497d30c0c8b281a1068a2d6416182c506fa199c2ca8e1c857b0c0c8b281a1084202440498b59057a32c40578c6317d2462e15d8cac97d339fc7c5868b0586165433342bd860610840d08091057a06ac65c42bd860610840d08091057a32f424c8be907590af6181811f057a05848c55205890e09849028fef229e32aa902c72d1dbe0ae40875203800e07d2900c58f1cfa0eba308c56f0af218443168cc08a37146c65f51ff831a09543b6501b873a406c02651fd84b6405281ec253207a32c28fdc41921e147e639e8cb89d8b0ddc76251ef96b2438c0228cab003a071c012801b06ee32d23a0c0a507fe47bc6588f5f0e8247de8529014a3df10a41db8b7d07e63c944b54741a01a1d048f78cbe8e8342947af83ff014a1db43a0836b201a0e742b783551d8e09bc661861516553d7e128825304ae32bc6568f5f1985029e1298401014e47d6212841f197e32e4654818f202a40348f751f3822647c61aa81b8a3df240c8f6c491194909ae65880a704ae186c7c5826b048f088c6574225844a10ca0e9c1c7195613940e8cb59002200640e981d123da073c0ed808d016202bc6588247039e) (q (ReplayFast.packedGroup 6 0x32b40038cbb03f2097c0e98cb722d2121c5ab4187800e32ec0fc81f1021632b40c3836d04be32cc0ce8bbf194a329c191c04d0db63eac54d42b78fe632aa0fcc0a5195107c62b781f118c632a40e98cb7021632b4047808b075e0ecc60c8013090e32e40278113194a31cc659819d0342329c2738cbe83e315bc0e98cb7030e023c0f883af06e2447c65a41f1821632b412f81f119662efc30682b683a732940038cbb0802042c6568187195202940fc8491197e06840cf8cb31912097c15f8fcf0226046c0e98c6283f3001c65d8ca9014a10040fc8cb3033a329c191811d18cd0c8e0858cad04a632c40fc8cb3000e32ec6548401014a1dfc631810b195a0efc65582b9065907e60038cbb19521004052877f18c607e465e808b1da107e6654848d000e32ec200810b195a061c052852d023e07e43848fd921ce1e443d1871f07423d8421691b7098629fc0dc85df0632405412985aa83f3047c0858cad23760c8c0fc4007877a001c631808b1e723f9c2e2800718c6022c0298013001e3f9c1de91871e7d0ef6654810b195a2d642c88cb104a6028c1de4591811e022c31b827d08923a4c79f43bd99520ef408e8ca4877b0ef465f86cf0b210ef6652819f194e0684659810b195a0afc1de8f7f0c391b3e2068737196d18760858cad000e318c7f7917a8b23061c3b18edf194a001c6318fef1956042c65681870b2232240ce91d9196516460858cad030e2d22003c10b195a1b3c659819d177e329465380071dbe2a6a003c00719821b3c65981a1197e2efc654809d0b2232dc39b81870dc2438c655861d0ec51cde208840919861cdc65c461d821632b412c82530c3916463678cb3033a329c654809d034232fc6528c89177e001c660810b195a061c206849121c242c47038edf196209643708caf21c6164465546cf8d9e329239bc37916b51b3e0858cad04be061c654809d057518766578cb10b2308d48504007800e139604e8ca8891718bc2244007800e042c6568187091632dc2bc8e2304be32cc5df860d0645122e5df810b195a139465f8007030e023c5ac87f71986122c65e861d223a438c0228cb5195600740018b2906e23acc34484970ade1644333895320e20a6412c8cb11e6e32ba30ec10b195a1b6c8268fab1eb232cc0ce8ca51536329a245c10b195a139465f804d0db641347d58f59196606746528ca7091632245ee45a583aa087a003c08109ca32fc2068cb7000e1b6c2048cb906f201340248123003a009465a873d07ba2fac3e044e5821632b40c381a10b4907e615f8cb2800f3ccc7d58087021632b4272856f03ea07e40038ca5057e32cc0d08ca9197e1f54204848723f113967d58081021632b40c384e50b4b32cc65285a5195113960ce81a1195232946448cbf0faa10242438e4119710e7e047808b08910c8e0c3819d0342329464490db197d0b3e12b8bc2856f067465482cf1949074e0458056821732941cf8cc303a60adc08541d38116074c5b9832283a7074c65b861d09c9074e6608737056632a41cf8cc3194a061c0e983531962028c12b8619023a3e1c1aa810f04de3f0c38344e586461cdc1598ca9073e330c652840f09ca0d4c65880a304ae3e1c72a44e581161392191c737073e330c652808b0eae32dc191856f0d9d1d5e0e986cc821732940c38c63177e32a404e810b197a1d5c840860d9dbe1b84026439f8c1a18741cf46b98242318a30ec73f19491836045801100a632a46318ca50236042c3068cbc8217318c04e811b10d2330c1cf81c7039e32ac6578023008a1b6c3718fab1f86042c65986b904d239fa085c187033a1874644810a90d3318c08d809d030e2e1415b901b0002008c7e78cab04ae09745508cb110d232ba80dcbbf030e027415b88d31f6a329c131819d19651d5e6318487197a048c245848d197e32dc0cf87572256329c6548cc1198602747c882b711a6008c6554f8781163e1c7cdc13d00ad3e1e243808b16ae32dc2488cbf034232cc768c17123cd2d5e047808b21fa014a39bc08b0b950c8e207808b1e8a32d41598ca916ae32ec7f78cab06461cdc6594b57881e0d940528b57073a32cc3bd819d03423b7c6448bd3197d0e7e100858916da32dc2f8839f105d3a7e770810e8eaf068465286b919510e7e66081ff0566061c652839f092232fc0d0819f1966329c65487790d721c1c7ec83531f861d5c38f8cb101460d543f582e923e6187c432439f83fe329415982010ade061c08787091dbe439c3708e9f18c6012c002839e9d3f07fc1a98ca9196230541aa895a8c1b318c0c381c71956008c3068cb3033a06846548ca5191232fc04e848b22a60112306cca9039e32bc1908c63038e32ac011809d008a1b8c7e182691962183466086b9194939fe660860d19612efe0978ca8970b103c208840b196e32fc8618cb88fb312441d042b78566022c0ff8e7f038e32bc655825d056e1f642728c62856f0adc659460d811e18b42c4860c96af061c131840f1caa124465f819f19123f3a550c6b91982318c04e8f911ea232dc2b785891986103c5c287f38ac232d235cccb3056e1ae46618c63013a061c3f98cab0046234c0228ca70db6067c7d58cbf237a121c248912b196d1fce35c8cc318c602746598b57196e2a840268cbf0db6067c7d582cf859e329a123cc6319660d4412a809d1ea6) (ReplayFast.packedGroup 6 0x2668f582ed195a005443481fb013208e46574869800632dc652800707fa10040488cbb0162318c8608ca88e0f000c65b82ed195a15fc652870705721ae2383cca505da32b415c87068e7f400465c4707800632dc2078ca5032200141768cad0afe30a235cc003196e329405b8007012607e40488cbb082e104c65f8b6319710bb6176816a8c1b031c22e8aac85db05140018cb7002a001c17681ff05660a5c063845d0b360ff420688688b3732940c884a5800a02dc39f8fce85db15bc0018cb7194a02dc00a8007012607e40488cbb082e104c0ff8cbf19720acc5b141fb85ee026604c8ca8808f105465d400380063294023800305660bb2023c2b91959000e0018421197e32941fe8199082a32ec0fc80b7000a3f3c089808d001e013c35c4003801e000c65d80471d62318a023c0471962005c1d6845d090e0ebc65280b703f6126465f819902223b7c09091eb0ade32940028b59158232b42cd85990186330c653841118cd07ee0238cb123d6005c1d6845d1dc61294091860d16ad011e0018cbb000e2d24059906f182d000e00b83af0ade0eb4652800503f22dcc65f8499197a2e3c6318b6f16ae048c65887071dbe2ca47b886e1195a011c00181fa971f061c08f8ca896df005c1d68b73197e12645ab8edf02461b845b74b7383f2005c1d68487194a001405b81990806410a5b7d1eb00992ca600a800716522d225abcca5016e121c24c812302192d266528005016e001c048857d0126318c654811b03163f3a594c77f16da330a1b6c41b08460db2563cca902363dea550c4e518c52a6e003809303f2201604884191975166e2ca859b0ccd0bb600a81fe84730bb410f416b802a0802002c805002a07fc40280051986097465786c904c632cc1818ca7002e003c14c8007018e05ac65b8f2d1dce32fc2738cb882d7005c0078805000a330c12e8caf0d920a641318cb30606031c19a82571962444411a82af047232e41e6816b22e908e600b800f100a0014661825d195e1b2414c826319660c0c063845d194a0acc65382571962444411c8083016e2d642738cbf0a32096c246919f1979096e54d8110800b201405b8015000a108c212841f196e32fc65c825b040e0acc652849117a62a6e770890284b7001420f8cb9084a32fc4028017001e2d6412d829909ce1f5c0628ca684b700142b7841f1972109465f8423196e02dc00a8007043e32bc12d8cb3068a254e1598b6319490016402808700fe005c0078015000e2d640488953043e32bc1288cb10afa318c65482010ade164c2cc8b8f196e32ac7a982b3229216b409780c5194a00144698ca692a7201400b800f16b20a644a986130faf164c3eb4953802e001c062845d079a329c65c84e710d3148c65f4805802a001c656826104a609646618cb1195e201410c814f0c1d20166568259195e005410f82611986107c65c8425197e0964657825f19660c0c2738ca68fef09846618007083240f23f9c1cf00320ebc6618caf0836475a398c18f22a9143e2ba826103ea1cc43c8850e8f9332942b787c9195a073c8f447c98f46098420281f9037a405482982b903f51e8e0c58ca88eff1014207858d19751d8e1598b128013065c82681f923fa32bc36d8f9d00121db412f8cad1f1615bc2cc87c9196d1d5e0fc80468e6f065c0fc80050002008c0848cab0e123f647a890e70ade1f2465b85991986101413190148d9f103c7fb461d8846001c2be45ab995a06fc65b90610e62439c7b085ab23da32fa2d5ccad196e06fc8309053081e098465482bd197607e48fb43338166001c8378cc316fa32d47f78cab066632b40df88050b1b1c3c65b4333800e02cc8378cc3057a32fc208805300263fbc655863722da16342e59201239e0acc65b869f06663292098c09d0262011a254c78503f2103c12e876d0db616ac30e857f195a3d44254461d84ba103c0fc90108b5707e41b390e70ade1f6465244c3868e07e4654818f1f1a1cb2196c27d083a0cb465c84c3077916468b290ca8987107465c900121ce1b940fc823509532dbc65543bd8b9232ba196c0070ade0cb46568f8b012232bc212841d06db475c661432d8ade15fc5958cc2857b02c420b81f1800e02420e9c0131d7e32c47af8ca901460de465c8371196a32ec1ea83ff03a632f4296842d0f0e42943b641d39ebe32a40518e67214a161c661861b228d061e0c3837906e232d40e983f307aa25aa0e9c187000e074c0588013027a013a0e9c421093243c20c3c421195238741d68499197a32940c38cad0b32163c6618cc1057a074c0f88cba83a710140e942bd800e095c0fb41f181623ce47f3890683a7062c0fc852d0c2e12a20c3c1f1030e32ec2108ca9000e074c12981f78afa32c20e9ce1d0ade10841d68487194a062c0e98cb303f244f46338caf057a329a0f8cca908420eb4652818b090e38742b7808705722b1a0e9c2bf22523dd20c3c421000e02c4048410b995232940c59204800f001c65d818707fe32e42018cbf03a632dc08590c31979042e0858cad000e32ec0c38403197e06846598ca5057e32a40cf8c8903f214b408f834f1875061e0038cbb03f207c4654818718c60cb46598ca5023a068465f852b033a3224653810b195a0ae454d8c3b0e0e0d547b88cb1077e32ac0df81f6865b001c65d81f903e2061c6318ca50216))) (q (ReplayFast.packedGroup 6 0x8020fbc0c3198205c42b78573196e15d465680531cfa1c020b8c17103a732ec79c80b101863f9c483897282e305c465b80c319821ee465880af0c2e3d1430841718be205c40618cc1082a32ec30b81d3196232a42108cbf082a32ec29580c303ee26444c6915f0a8107de04680c3077e3d1448341d382e2106c65c8ca9084232fc0c78415197614ac0618cc10c2e07e41fe808d04ae10c47a28f2482e3001c0fb8ca903a632fc0b88cb3031a0d4415e8cbb080a3b1c65d41719952302c65d90a5080a05c20e9cca9000e10440c78091016232ec0b8c3551d8d042e8f591de8187030c65d81f9195232940c5810b19623d7c0b88cc3057e32dc2c38b5b1832004c0e98cb900aa32fc7ae852b0e3647ca15fcca9194a0474417810b19623d7c6528ca90316030c65d81f908021db438d82bf092232fc243817119861d0465c841f000e47cc2928520857f32a465280c3197607e40858cb11ebe10040c588c6830f10040c5811f091a231a0b8c10b196205c406182bf197505c60618cbb021632c46548ca5031604741aa8187197e14ac19e87231f862d02085cca9018632ec0fc8ca5031602bc0858cc3080a0efc02980571956004c09e8171196e480465682b904c23db489f4171818632ec1cc81710b55042e0618cbb1952001c30e82ed196e1d0465c40c381623e6c65282bd197e030c6588353196e12442d48105066618dc2dd8cc316ee133c4c385fb1311030e06185a9020a330c6528ca90162047402980131d56480408540c39ebe47ac2d4810519863294654811d057a32fc208818b196e3ac42488011006a406465a91d306ca32b41d1856f018639521a9c41506661c0475f433da3d647c2176c41f0af90a862448ade82e30e646528171201a0a8415f8cb08583100452342a188022df405783bf0b9632d465582b306ca0dbc1ce4171994a001c1608cb10afa02bc1df85cb1cfa32ac2b78171054232ca160cca9194a062c20081f904ae405215fccb71952095c20081f9057e3f0c652818b2125029e6548401083e109465c8cbf0e8214ac2868cc0801732dc656800b195606fc0538cc320c2414c3a282bf99520d545a0400b84a607e41fe800b23ea330a123c0230f0a3ec211cccc3083e32e42128cbf06d607e41fe81cf195e09443c29015201a47b41cd42318846106c6618cb90402073c1de404983f632fc20181f916b23d446558023028a108c20d8cc3197208c4660861700922fec36d86e5196a3eac3c883710866149c65e83b1090e125c24d8ca51e46066410382b3240d08c63f986cc83f710845ac816b076a1274100416b803208020a2c007021a0242021ccaf19620514659812f00850516128812f214a0acc8f58003058a0b0c6528fed06aa47bc1fe82b3000e1b6c3708fab0e42043c0dc84870a4a142428d41319ea232aa021ccb106aa010c1908359027220b2086cf5119563e2c657833d1949042e0858cac820b3304082862b1701041620c81f082070b046314099888e13dc224404b994a048404c8cb7040215bc0038365004a040c661877f073a439c372804a820715bc0038103091e32ea081c1f9080216b204cc1ff194a0b0c100868b0ade000c0038b5916da1b341be8cc319820d4c8ea8c630e1e006c0908cbb003a1d5c040d1e10dc5001600381671952318c658811b010202140028cad013232cc1a88103056604142928539187606e465e80010e3e4134098410587fa001c28f410398c6046c123409998c60014656913b1952318c08d83fd000e14e421e8ba3197a04ec59585990b2e32dc203848d10f632e40a984a6800b020404280870575000e0038017000632dc04c8ca7000a0ff42068407080232fc65c8cbb078e10f48b84005828a32fc0fd8ca50f4632940028cad0572129465240c38566080a002c145197e026465380c50186329400280b7002a2d640fd8103020a330c3eb820705661e8c8214105820608c40018cb7194a02dc00a82bf18c605ac2b783a10ef63b7c0ff82b302420432081cca50472040c0828145197e07ec25242bf8132329c0628003196e005c007801516b207fc10091490b0633041a987b9196108e66528145197e07ec00280b7002a1e8c3624231828a32fc0fd8003196e32940038cbb082e32a4048818b0162318c08d8231090e12348788cbc8463329400280b70df907ee003809303f2024420b8cba828b00540a28cad20d205146568ca50332000c65b8491000a02dc8218015221a1ae20a2c231000632dc0a28cc30afe32940cc8491000a02dc35c9042828b32a454d8ca50332000c65b8491000a02dc08e86fc8133000c65b8ca5000a06441768cad0f9a32c40fd91eb0ade026465f8491081a0d9c8738dff0745026604c8cb30f9a32c48f5823903f61c1c66182ed028a27540018cb7057e101c2008cb91976411c7ee85a2857f026465987cd1962001c8f582390122051400b800f057e0acc1a282990c190afe3e68cb123d6166a04cc7cd19620bb46568ca5057e02623e6c70719860bb46568ca5032200140038a9b047215f415d8c6284731c1c6618ca50322000c65b800507fa107c2128367197232fc873836b222907ee65282ed195a0ae465882ed195a000c65b8ca5013232cc0fd91e518c61f3465441fb9962026465991eb0e0e330c6528191000632dc00280b72086124465f8713166d) (q (ReplayFast.packedGroup 6 0x3f0c135820104720242024c047014e318c2c781fb197e100c0fb8cc30fe6095c10382b30f0a3fb46524047814e318c6588081198202740618cbb008e32b42c78048808f001c0238cab021632bc0488cb106da0272085c0c3197632c404e80811982029c631800701222c9c2b0841b0c2a32d465c802517f5011e0618cbb19620274023800702161b6c799906b10d6330a085c0a718c6008c39d40c39962001c382809d83e232dc0408cc103361ac40e1809d028a2d441408cc31976059c65685b3234d02760238081014e318c1a380c3195a32a404e8cbb02ce330c212810b197e07143bd416784c2074204ec0a718c632a404e83fd000e04140b384130fee330c65f8cb9031e405480691ed1ec507460538c6303f23d9a085c105083e1cfc65d40c383861ac48d380811982162466181c304e6011c1fe80a718c6030c65d81f9065a32fc6528b911951030e0038167082632fc65c810b0185070e040804707fa33040538c63168e09f466186150c6e32ec0fc86d317264184656914d1956008c39d86db0dca3e743c89001086632e420e8cbf0a5632a20cdc081008e32dc66080a718c62d640cd8cbb03862d1c20f8cb92002439c372873b0046090465541c387fa32dc0538c63008e066c65d81f90da62e4c5ac8cc320c232b40e18cb9083a32fc2548caf1dd21aca0e2c7210e59070e65b80a718c6066c65d8cc3010233045ac83b7084e0cb431986b2833702040238cc1014e318c0038167082632fc65c80c302e3009401182b68187026436d8f9d0fc6329204cc0a718c617dc6544047808e32b42b780811982030c0a28cc30afe32dc60c8171197618dc7a18eb3082a09ec04c8b8282e3020466080c3028a330c0238cad0afe32dc2b78c191972102c13080a718c6001c0fc8171012209e42108235197e091c65541718102330406181451986011c656857f196e15bc60c83bd1971051631682808187011c65680811982030c3168637198632ec130857f196e001c3bf80a718c6024421084c3197d030e0238cad0ade030c65b857f0c16330a061c0810ade011c65680c31976001c60c8091084205142118cc2828b32fc65c83ff014e318c13084c28187001c0828cc30afe1632023c56f010233047a88f8b008e32ec31b8b6b04f9011e2b7808119823e2c65780071f42330c0488047196e029c63184a9197e10748eb4081814e318c00380810ade030c65681451ea232ac0238cb70ae6330c24781c2808f029c6318049008d030e04080070aea15e4661886b196d02060618cc3000e02040cd8cac810305c40618cc30b52001c04883fd010232dc2d881c51976105c2b88cbf014e318c3c284e5202107160538c6300062d640fc81c519563d4c0e3868b1d8a32d41608025037b439c372873a8103000c003870f074e32ec040801d0f92006a040c0a718c6001c3878cbb0c2e020439d4171814e318c00381bd195a05147a88cab02e2071465b870f009232ea0e2c0a718c6008c5ca8cb90826070e0e18cba837b030c66180070337024413080a718c6001c1fe817116e232dc3878421083632ec65f8cb90c2e1e042878195033607146538cb3195e0c0c79b81bf195505c60538aa08187001c2478cbb0122107c65c8423196e400487386e503f2030a085c0a718c600040118cab12a63d4a061c0a718c62efc02640a7800e05c466181bd0ade030c0538cb103a2181c04840a7837a15bc0e980c3037a15bc0858cb702e2330c00384010122107c0538cb90f160dac86c40c3994a07d465680c3198202bc65880b11976187c0858cb70802024c0de856f1952000c0c582230a1a1e2c3c78787201a3f0c1ce82c107421fac1b58cb519661db465c80350eb22832111c171198602c465d80af1962024c0858cb70186330465485250a5632fc1118255227632ca111c18b08021db430f914483eb042c65b80b1197610040578cb1012606f42b78ca904a6088a0dec10b196e030c6608ca9037a32b42bc81f5012602bc0588cb11976094c2008223a14a388a0fac10b196e030c66081bd195a15e40b88cc31952001c0fa82231962123c1768cbb012232e4200842506d632fc1ce8ebb0fe1088e08581711986001c0488419001632ea0fac10b196e030c66081bd195a15e40b88cc3000e18540e88cb10c3e20120e8c10b196e05c46618ca9000e123c17682811976024465c834703f21004212836b197e0e740c7852b0ef64034390878b037210b408990ff1e4906f66548f8b04023d448528caf002232ac029810b196e030c6608093015e02c46588cbb04a2088c2008a6882170af40de810b195607d40e88cac83eb030c66081711986187465882bd016232ec30f810b195632a40fa878f1f861fac659878b20a647ac12981bf04de07cc1a38762821706f40618cc102e2330c30e8cb1057a02c465d861f1ea232b412981f50f1e3f0c08541f5837a030c66081711986187465882bd016232ec30f91eb08460ccc1d741bd818633040b88cc30c3a32c415e80b11976187c8f580030ade16646568253057e1d143a490530f2207d40de81bf195600cc00d833386e20de465a8ddb19710afe0b88cc30c3a32c40618cc10b3232b412982bd016232ec30f810a857b05c466181f7884607c20b8c0c3198205c42b78575195a04c40618cc102e215cc65b8575195a15bc0fb81d183a2) (ReplayFast.packedGroup 6 0x3b6a261c18b023a06e2254c0972321129627b8544893b195c8a541f58caa198c32d81f4893717b460841a58bde069224bc2011ea2153c2b3448f8a160cbc816448ba076295a19ec5fb0679122687382c083a3177c0e844318a960cc42ce41d983fa0762213c66b1779106e27c8c4f06b9102e0a587a4881313e42a244078a962c12201c34d0fa50ffe35e87b30c490f4e2f78bcc877b132c59e43b58d2200b21d8c31f0ff50e9e27a8a88874713dc322439b8b6a42121bcc5d915e50dbe2fa85fd16490db620c848a86d71a2425343679a1e03a478c4233863e017474b823286a7178c8b1433d8f9e1882199c32d097212fc56a432d90f212c443d43238fba21cc56b42fb8fbe3e3a176c03f08f23bc407e42cf8b720aea15fc287061e0a9a061c293066a030a15ed10705990aee2f28566856f2c2c155426b8bf609aa13fc33505262f3a0b3cf3b02ce407c541426f95022d52135cf4f0d8109a631486b284bf3c7c12dc8070eb61e9c27682fa84b30964459830d1161096618b831111a9094e20e9150848f19ac4274241992a0f4c64942399992362a11ac37d075908c6008801501f108964108225019a034442d4225911a032c5154223879a0fca0c1c03d0072060a026c20f0099085e06085d484270a2c50f8552840f2dec0f3804a83f7079c78e41f9817a05620fbc03700e907d61be83b0810b079c3588085180a0aba0f8c6531d81079625d8bac83a72dec2b441d1885618820e7c5e71d21071619a82ca838717a4139864083833f6c15741bd8ad2198c157419b872243d20bcce3716a905c62a883a90b39059e01e8033027d052614589f0828b0a2c2a58179120104d63348fbe826317bc127412389ea151208dc017002603da08cc119019a033c464411991f2032c516410d821a346c0958c82821b04640908c7482173bc47f94105820a35b40908c90820b04bc08e8c868207195c33282ca81871a1c16540b586620772053cc850269027622a9036813313245ec4085871a0e5423d8f1c81030c7c2f18be2809b17642e7404b8bda15aa024c20f1c3d010e0d085208017079407a82ae8013198c32a82c8800f0f9487c4005814a2d3a001cf53038e3d4413e8a6f00823c640f6400180060acc0028cad194a00040058f53195615dc2e94003994a029c6318ca90236000400580930006001c0048cb104a209546578cb3009a009436d8957194d00260028cad0002329400580a718c6000c5ac810d001232cc0218caf0aee09746558cc31ea6071c2cb82c30095010e0048cb3000a32b465280a718c632a408d800b0126000c00381cf004a329c469801d004632ac11a82168013002c0598cbb000a32b465280a718c632a408d8001010e020c04982630e6e330c02286db0012428a002c0010006001c12f8259196632bc0028ca7004b0c0c0af4005994a002c0538c631952046c0498322800302040538049001602d40028cb91952027465b8ca518c6010c65680010db63eac799873d1832121c2b792030fa9001665280a70816102400240019952010c6568ca5014e318c08d8049001602d4040809d196e024c0228025000232d475991190ade121c5608edf0fa9010e65280a718c6046c0248cb10086020404e8cb70016024c0428cab038e3e447728cc119861d1c0814085994a029c631811b009232c4021800b0126001c87186db0dc61ccc7e18085195e09a404c8cb2810b1b8c7e180491962010c040809d196e002c0498e811d16163c6618cc10c320b3c3f58347162632ca024c081010a32940058093014e318c0598cbb020a462a021c081010a32940058093014e318c1598043158e32b2021c2b3013a32dc0428ca50016024c0538c63018632ac0828cbb016632a408d90e300923fa402186db19123f0c7d5810f090e1d9c660810b2256330a085c00b020a32ec0598cb11952027465b861908221fac65f8be91965041604e8cb70806101465f8cc30b3207ea081c00b0126477416740c3813a32dc0e380a718c608042cc8cc3170a048c09d882e813b32940538401081e103465d80059986001465f404b808e012c65a4081994a029c6318121194a1e8c04040998382084a040c081195a32940058093014e318c7da800100463f3c88d8caa810332940058093014e318c654818b057500960538c63004a0262024c1091ef2438a023c1c71d89002e0058cb7010207c421087be8017002c042808080170124656800b197602740538c63008e094c8f58b70813b15fc2bc8105198502060238049195a029c081400b8732011c024800700160242024c007009232ec7f18cb9013a020465b409d809232ec00387048103012465d80070102052465f4081880e012465d804723d6029c6318081020a330c12b878520223ec42b78023026102061b5804723d6029c63180070122106466185730c32235c74e8fc30f5e439c16785af0dca478a024c047014e318c0038049198202440408231196e1ee46618239084a107c1038cbf19720acc3c28ca50922096c48180010379020666080470c3e10a41328081196e166431f8974810315bc023861f0f72330c212841f197e32e4800900d0f1609fa024c047009232dc040856f0b12330c04e80a718c605c439d409d8c3610048f586db0dca3e743c882248103012465b804704ca029c63180071ea232ac011873b0dc6)))) (q (q (ReplayFast.packedGroup 6 0x186c11e878106b21c8a11ec03300a63d440e381ff226e157c2b08a6f0b6a160c34580b1011a3ebc1618f4b2196035c74184d91d86054c11c8ad083df00cc0298f510b06071c0ff868b0162024c046808b20b63ebc5d48da71b3e35ac207861b027a1c1c1aa81ef0586021c1bb83f304722a8c8b98ad083df1e046c281ed031a08847e3410f877e35ec7d7810f0442444466582271ae5043e013803300a602c4049905b1f5e365c6cc8d651996365409b861b1a322b241aa8fc50ddd009e82d81c703fe0acc1df8faf004e1f748888221021e07bc11e82571a0a39846f68b8d026e354211ece2b1b9e33dc09b8758821f3d440e381ff226e16d408741ef9b32095c6bd410f877e009c3ee803300a63d440e381ff226e160c888823d0da21a2c0588faf01060e72043c1c703fe3d44345905b05861f5409e4083895a0a4c33380d700c73a0c1838aad0a85009e013806322221faa031c033038e014c7a8905b03fe44dc2c1868b004e434478d8561022602c4049808b077e3ebc3c08f4b21963a1488887e300c6097412b8db319de383c6e48e0b02ca07bc14f406380c604dc78c40639c7209447104027810e020c01980531ea2416c0e381ff226e15bc08982b301620efc7d782210fe61b4411e80270c06018c12a810f04c60c0c6fc81371a66158405c8de509120422181cfaf20b600cc02980b1038e07fc159822104c63d442c1868b0ade0efc1818137017e390c1aa82c30faa3b141ce83f30f7e0cd45514303856615841818b8d011233fc244c4890e110c0e0008d4d0e1e0b02131ce6f1be6342c09b8b8d1ab1043e04380830226043a031cdd30e8e1fc2013c7f30da20884041806304c6095c18180331ea2416c0e381ff226e160c3458113077e3ebc6bf8d771ac2331c09b82c32196345c06b8e830b6a009c0b684d90a4a2dfa181c06304ae098c01980531ea2416c0e381ff226e1fcc11e86d10442021c2c1868b0ade044c05883bf1f5e12b46bb8d7d0ece0b0c865813d0e0e1f541b18375073a08e4181809a80c70efc6c0905b0fe61b44110808701063ebc12a87f70066014c7a8905b038e07fc89b85830d1615bc05880931f5e368c6688d870586432c09e87070faa0d8c1ba8d9d04721bac0318d908fef044c09b8d6f19a23474013816d06aa2e723f9c22120b6071c0ff82b3077e3ebc3f187eb0fe6097412b8dc919de38445c681371a6d1fce3f882511c4233cc6e58137171a34ea3f8ce3919f6374c09b8b8d1a851fae1df87ea8fc73d440e381ff0ade416c08983bf0fc61fae3f58d7504a236023f5c3bf04ba095c6b847e3810e020c087c2b3091a43a408747dd8fba38b412e8e0c8fbb094412b8e188fb33e0c3dc90ca881b06642488e9f08191f5e0c581971bb11f56333837f0e0d1f4e3e487cd030e393c1eb8d108f9b39141eb8d048f9337941eb8cea8f7f393c1e88e688f733a3c0fc4753880a064405d86fd1f9e02946e742e781460d54261871f0ea60b9a3d9ce351c5e139c6dc47af86aa3ab23d6c02b02ca2e723bbc2c10eee4034818878b16f2376c68347a79cb6450c72447a58d1a129c853865d0cca035a3d1ce570c3638aa3cec3650f19035e06b89ee8eaf1d5c6e9479197c22b0c0c38c588f1f25044b082db13151e36207900e8f0b1c1c09e47818d160a2c165477f82c245ba3b3cd7d1ac214b46bf44a98de20d9a1cec6c90495026e1ce809b014a33121cec6eb085a1e2c3c6900d0e420e742548d891996018c6c94763913a22b416d88a08eb7152c74c46f186fe287a11cccc9047233341eb8d9a8dd71bac378900d0f220e742168d970a5a35923accb8d1a7d12a67158dcf1b6e33dc29684a88eaf061c71643518eae12341a88e288eaf360c2468e3c8e93265448f826712d110ce202861b08651d1e08f848d21d11d160608f8e816b02d4006474188e63b3a39fcf8f236615aa39dc6871ff11cde1f78b9a8e670c4c18788ca8e471c8c554472d888218f2391caef05c2286a38acc7d1916062c63d416ba402163c0b5470f972e2de2180c19d0602422a30ec61d1d951c1e01890988e0b0c3c45847018232208c068885c8dff2a4418f89b28dfb101481746199cde186471846e5933e05f2371c667055a030476246db84a24052369c0b308911b362438a2315d212dc44146c789ee10ec32083f701561b02362ca2315c51b061fb910507e11ae681b86611609191614b80c68133115404c84c90aee172c1b8847c8c67176c57a425f8a0e097a315c5171aa5189600b801301fd187670e90a684bf052c12f46179de246ca308c4551769032e30890df019a032c517461191222094068885e8c1b19ac336892a8bd3176457a45d5887619022e9c79d054d169632c865f0cca16922e7ca35142d172e06d80eb003512a60c484a88b6317846d841c5852e0712206c40d0fb1061e0528186823f047c8dd45af8cf64732117c5dd045d16b620286c68b571a943d6436d81660db20f8c4f703e1166e2008b328b2f08dc55d41718d1205c22c6c5990e29161e27d8a308afb3e9c50045798bce2d922bbc4c9205115d63448cf88ae713dc827457188aa3eca2a9c6530cb6182c2d184230c1d154605690fa8a4f3bc476c451b8ce62482287c2970599143620289dc8a1319a48ca44ed8d4a1bfa259c68d18c10cce19984b289cb179478144cb807a) (q (ReplayFast.packedGroup 6 0xe343af40278066071c0ff8053095a416c7a8868b000a164c1df80b1011a2cc42c480270eb61e942b181ed011601841bb878480c312b4149901f052e3b2409e89a31f1e394c1834027895a1a2c058828b01ae199c7648062800b071c01981ff00a63d442b7905b022602c4049808d01160efc7d791370b06009c2b08089095a1e940028061010608f40438d791ac6186c39885231b1d021e16081ef201a331c662878b0a5a10ca041c4010566061c246840d074240343c58087085a020c3e44087895a14942908ce903de3d5a041c433085a37341eb8cde80c312b43d2868b0ade044c1598093011a022c0308d691bbe37cc5ed848d06ca103c206878d18ce37c43eb8daf0a42432c562808322c9018625687a50d1615bc08982b30126023404580a9010e14845628eb9010602e4246811f0e12439c03087a6817315bc6d18d8d0f3a06340c48d830b223572043c4ad0a860a8404340a9856614942948521010f3684738848d00c3103c72a40058066071c0ff8053011212b43d280b1011a022c0028de700c2149429485211cb1018601980530162001472d81c703fe022425687a5011a022c03084110a463962030c03300a63d4482d81c703fe44dc04480b1000a36546f3818b004e160c34581130566024c1df8e550eda3f3c7f8871b016e02e46de81b3215e353c0b087d906a10016019805301123ebc1df80270162024c0028ccb19c6341467b818b0a5a3bdc36a8432800b00146cc8005038e07fc1df8f51226e1584537855f1aca018430d8d7a80c3001404480331f5e071c0ff80531ea244dc2b080b10a5a36241eb8ad11d862b9a002c089095a00cc0e381ff20b60efc0298f510d1644dc2c18561004e044c1598093000a37b46e78bd71bba101430d83d7005610bc88b87530f12065c6d690311bae018486581610f7204f2002c089095a00cc7d781c703fe416c1df80531ea21a2c89b85830ac2009c08982b30162024c0c5852d02a6021c3e987571c8a1e446a8802b017e0d543d790af01761c7438d8dbf20620014030877f1cc5021e7d7803300a6024c0e381ff0566416c0898027077e3d4489b856102a60224296818b080a3f3c7f8876d016e1b9c38d878714fe42bc0b08087086634fa043c1c703fe0efc7a891370ac2021c888822116f20d547124087811212b40198faf038e07fc1df8f51226e158404381ed1f1e02a46244087811212b401980531ea2071c0ff91370b061a2c3c087d91e96021c6da85c91b750226013803300a6416c0588093077e3ebc08780890212066409b8d031c5637a4730818b06aa1e8c2028fc70442089c8888e168333022408780331f5e071c0ff905b00a6009c08982b30162024c0cc8ce31a0a00040c58ef7236906660848089021e009c01980531ea2416c0e381ff226e160c08982b3012608346958ded17ae02e42028fcf032e06646eb82631bd508360848089021e00cc7d781c703fe416c1df80531ea244dc2b0802702260acc049818b02a635446a28d3f080a0f5c015820d0442089c8888d3882a7062c05c8b8b1f9e10143e641098112043c019805320b6071c0ff82b301620efc7d78e291a02395c6f381371a9e2e34110822722223852044c03300a63d4482d81c703fe44dc7d783bf012602c4159868b0b06009c2b0810f01120424089825502a62f6c136425599ca342c000818b04a909b601980531ea2416c0e381ff226e0efc04980b105661a2c2c180270ac2043c04481090226054c6968df30172103c7e781990fae37c4131c2c301ae2ab20a9d05b0226071c01981ff0566014c0588093077e062c0a98e331a82095620791b482a7416c08981c7006607fc15980530162024c046808b1f5e054c20782630442089c8888e1a82a7062c72a876d1f9e121c248871b017209546ab4109822604dc7188c531cde37bc05f840f06aa062c3b68ff11caa1c6c6e0849103621dfc73540898802043c013803300a63d4482d81c703fe44dc2b781130566024c1df8faf03b6054c14f8303058210343bd877d201a3b7c3908fc30f16022409b8d1119ce2dd41aa861b0b5a062c0d8826d0db60202044c5a902260acc00085b514de02e4044810919d6065c30d880315dd0c0e14f81c71f5e00cc0ff905b077e014c0498f510ade009c087815302260acc046808b19fa338409b8302853f071c7d7803303fe416c1df805301263d442b78027021e054c20091370b061a2c08982b3011a022c0f7829f026e0c0c5ea8d2901723f3c0cb81991baa378c865849515590c0e200818b1caa1db47e7848709221c6c05c82551a950a7e200811305661e946f0818b1caa1db4248871b1c960956290852506aa130a0a9c153026e38e46e88e2703161e720a9c1130566054c0008cdf19ea12240444153880207bc6e68d3d031646d2087c03300a63d4482d81c703fe44dc2b780b1077e3ebc08781531ac2331c6be8d7f026e345c2b0816d1af20a7c5cb82c082a700cc0298f51038e07fc89b810f0ade02c47d7856102a6368c11eccd11b2207be1eb802b06ca1dbc16041538066014c7a8905b038e07fc89b8027021e07bc09b855f0b6a15842c1868b022602c4049808d1f5e103c11e8ba71ad2333c68d816d06aa1bb46c182c32196035c74184d90a4a3b0c5278153047108f60878f51038e07fc89b802703de158453785b5077e) (ReplayFast.packedGroup 6 0x1d7c00d8e830b961e168b380c68e8b010434585a9072e1364183837120ea001439787f9027d1bbe02d8691000629bc48080410a961a2c01685a9071e0e2c26c830712ce407c002872f0a3225743a286ef035e37d23a2ca6f120201041c5868b0b52152c02d896703fa006c348838f060e13642ccc005088b1cbc05f813e80b71a440018a6f120201042a5868b0bca16a43a9805b0b3215ec4d1845511b60f1c8a48fcb208a2004222804f0682325c31c81a117e207f45b645998b521a2c5378901008217942cc89a308aa13245e2901f138606845e745998d22016c2d4800314de2404020802d0bca0e5c5ef85750752207c002836b154e1e7c5f7813b8c2e04e202dc5a90d16152c3a9800314de2404020838f0716407c02d84e302f61e1c3528fcb0e5e4114430405b94de2404020838b203e152c2d4868b0ea6000c0168bcf00b602c478680471bed02c62f286a50d5e0f341a08c0f07ee08fc866405b94de24042a580410716407c5e7838f07ba3ce41f6843f00b6257404f80ad0e8a04ea02dc70d0afa18bc83f805a815b152c34585a91e1a127c0239074800729bc48080410a961a2c2b785e5056616a400180ad0162268c4b381fd000a1d7c00d851921f242f438680b70e6a0eb43858b630dbd02c60568a6f1202010434585e50b520e5c5ef8ef109b20c1c1b89075000a1cbc4ae821305862ecc0ba40ad94de2404020854b0d1616a41c7838b09b20c1c4b381fd000a006c39780bf1e3207b40e183e91771000e53789010082152c345802d0bca16a43a98785000615ec4d1845522923f2c19c8efd0122190405880ad0af915ee1cb8bdf09c615d42cc8170800729bc48080410d1617942d48df703fa001400189a32306006a001c9010d1629bc02085a91bee00142a587530bca0e5c5ef83a917e21e2460781c322e609dc81380030672067c2bd87f88f131f0428f47858b521a2c2a5875314de2404020838b0f091e1e2a5868b1e1a011c1664785a03e2f3c3bfc33922e513ae28884ea8efb176c1dd8fd08ef71b342f383e70d8d1dde18e80d1084d1b5661680c90271096612c86d506260c7c4d7476f8e62356a3b6c93105c620e23b3c45509551d6e09e814100623ac2091c4d302451d6619c835c8eaf04e47a284828ea7181c1d5859c8e8f024419c8bb28e63224c1718e8c8e47022c046851e8e3b049c53c447f8cce1abc23f4711992e15f2387cbff100d1c1e1c290948ddf3b3c63b88928ddb199425543f580260fd2375c6b10a6e18e22eac0f50ba91b9e27d86e708fe11f41c485ca8dcf13ec22b8e830b960e44242405f8d16259c02f845706e22ed2371c29305951b6e4b784b112d91b5618c82588d9b179c8b045998b320daa362c4cb0905154e2a981b48c2b02f40ae461184621e92301c5e304651756070801a8ba708fc73d4327864e142c4eb45ad889e03442e9846485b7256c16d893a8b271f445104591842e28a2296c45b14c914ae4cc82e310850cbe05e80f884830904565425b86260cbc50585070296096a294c5e70ba913c627a84f08a43131430844f1898a14fa12fc31304bd129621d84a48987141c2888ade898301c427f818089130b74431441b883630aa1efc3df11d50bf64a6891112de228c4b58289041e0bf2136c48904da27f2150c95b0542249a254ca0f1331125642182dd13490bf61dd845302960bf4278449192760b74417448d81da3c621e8c2d5127508e611c8121036706cc63683d107ae31aa244c30f063626c2049c0e709fa134c0c2854511b2024a219c4b9159910be80f82cc885b092412680ab050110460ce817e881b03348c9440584620aba1efc8f3096223b21d0c31d063e26621cec0ab00f10d4616c893a819b034406688508607113c25884c085cf3c4c472831f13750b0612e876c846b0a2c11a42a185be20ba067c451019e174c4ff429fa31e29ac4fa426d86220c3c4cc4263829634945e58f3084ab17bc038824c84830f7c56b423d8d9a1b12113c5eb1d8508362f38ec283770e2479341b583fa2be20d9c24118d106660f385ed1fad065e2f58e90831b0d141ae407d837601f40da41898a021aca0c3cbdf17e104c6038813082db03cc2308f7682d70a4c1a04169896242520b1c8b9063a26820a9c0ed0562047e1b0810f877e04e2084c6630cb2197c33281510b4502ee1888313116902e631b836081532a1c2158a8c813717ac1c784fb218d024e27e8484811302fc23984ca810f153c0e3856680c7018c68f4083854a3a32031c16902da058c66940619ed60032013c3970bd642a2002c033038e014c0ff905b011a3d44002816b0b2a009c1b8901f075a035c7a591c4804f1a2c3ad828b0f020d9c7a5837c800b071c01981ff00a63d44345856f20b6044c15980b10126023404583bf1f5e00142c98b31004e018414e828b1e36035c3338e85155a3ea40318f0f06ce1b8c254813706c61ecc5c08bc70c2a08840418e571bd2365c72e852b05cd020e0418711081a141c6cf82390135020e73587771c95018e0198053208a1e02030c0051ea216240e381ff210a00cc0e381ff00a63d440028593077e02c40468b310b121d6c030868b00c62d7c161835908c5018e01981c703fe014c7a880050b260efc058808d166216243ad806120b61a2c2b18faf0716407c38380d7027a13644e48ecc80c3))) (q (ReplayFast.packedGroup 6 0x6d45c085d080eb08bc2fc87988007000c2f286910b5202c427a89a30852061c2de8e830a2607ec03a81c313b107ee2ea81fa80eb000c05881870876179427a84290d2200b422080750b52268c13a85bd1d061e1c289c5cb152909d61398fa70d65061e2d485e50162268c23d800304ea02c427a8691030e151426989d8830f16a42f286390c8213d40918277086e061c24b8513083e3e5a289c5a90bca295a214c00f072a084e10987dc830f17942d489a30d1629bc480854b0c0e0244020818703da0f9e043896684eb000c21d8691005a10a42f285a90162268c27a8275070a15942e282130cc2153c3ef85d5090509d633488a312d60f6c48842138b52268c2b286610cb61954362418788aa131431540b18d2200b400185e50b52061c2de80b1042608045db85510c8209d41f3907f0a263bc452b808f14f20d041634513830e16a42f280030d2200b405882130a25154600181870d2200b42d480b10426179421c85510c2618ea2a8c003087211040c38691005a16a40588213176e17942de820107ce079c7f3891b192e14ec2898617235d144e2d4879087cf000c0c38691005a16a405882130bca09e63ea8566842717942d48bdf0b7a29bc2a5908d1de2185c02d8c09103e087c1098c0f0aa2092a109c5a914de0dc489b8607042624043459075000a207c13a862f029e09e41618b371d7a1abc2a04279a11a0034609815d04f204fc09287d284f314d40d142138b52070c220874681631b3429480b107ce09cc79581ce816314a4139843b0d9a29bc48086070716073c0588154830f16a42f28691005a000c1098187181e18ec21c8612830f16a43bd801900261794289893903da000c348802d042619a40c3835d0396295c220907f175e09643be41878d2200b40c380030426144c2d485e50ef6004c49c86db0a9a42741c2801903da09e419085e50cd20ce478c83351dfa032421c8afb0f2a200423486a90dfe22923bdc691005a000c10985130b52016c2f287d484f309e40e5844114ad144e0018691005a084c2d4877a842716a43458a6f12020104289801707160dd41b883731e763fec40f9075226e084c0028607001a15f43bf88c48a2724042a585e50b52016c36685290d8e181c81385128f470b8c49341878d2200b400185e50b5220b43eb86390f4629243eb85e514ae1dec28a81868faf1a342f2843b08722f7c3eb853917e20ebc7598bc8905b1a342f285a91202152c3a9882d0c82213c1d4845b103e3cec25984ab05162f3c77e879e909f24042d485e5105a1904813868d0a961d4c02d8b990d8d20b62d4854b0d1a1d4c2f2843b08822f7c02d8091075212ca410cd0d193e36945d58dc2900b34346e181651be920063ca87bd08d22f9a3fbc1a113851fce10080088fe30ce416347eb8f0a45222ccc59905991f5e2f28bdf0c3a129c84e837100b510fe34689f880b7179484e8b2d0acd000e02d87870006123402d8f008007016c001878681032444451808112d5000e348800300b617942d4843f0faa42742b38141077e3ce432047bf800a050221fc02d0bca16a426c843f0faa0a5c149828b0ace1cfc3d7c7a7058e41147f381388f4f001409c447b96aa3c640708ea680b7000c3d3882f0f5e016c2f285a9134610dc09287d520a2427480f847a80b716a4348802d00b61e9c3d785e5086e1a440bd872f03111ebe3d380030d22138c270868d0bca16a45db87af0f7e0a2c0ba47a78d2200b4001805b0f4e1f5a3f1c6950e5d1f5e5db85e50b521f5c0a987d5213a159c09e817508f711ec47a87ae8fab198c3ea47d78b5217945db87d705161ebc32981888faf1f5c2b689390c2e00d409f47d785f604f23d3c5a90bca000c5db87a70d221f5c26c477d92d61df44b947dd8b5215b42b3839516f51f5e0a985e50f7e05d43d786530caa427423ac4750d651efe2b6856708d6196c33187be8f4f09bc21f86630f4d1f4e43682e110a118fe2d487d280b718fc02d8787905e0b944ad4437a0b641742b6405b8b5217943c3805b02af0e3c60d903680b7000c31f805b14461e1c348802d079e17942d4815702f23c641458c8f00aa1ebc28c80bd0e5e1954359909d07de130c6e18da51a1a327c5a58df482af2edc2f285a901f61f5c1c5839320ba407c09287af0caa159c3ef81ed21ba021c62b82c7067210dc0ab8c0f204e1f6666c881a8faf3e042b281750fab19543d747d380362dec1c5909c8fa33a9c2a6809e8f4f05d42b347878c7e1a442f285a909c60e3c2b2865b178118fe3d3838b0726000c02d86910bca1e1c26c863e8f9b1a443e4c4d9028518fe2f2901f0f9216a40a0875b00a60efc389863e8f9316a42b386610cb61efe32a82bc8f673ce41df8c0e86cf078c1b347af892e0b323d3c0030b521e8e2f287918aca1e3632a878b8cc6196c33082bc8f13142c53147878b52268c1c7809b0aca153c2e5461d8a9a187202dc05b07160e4c80f80030bca16a421f46efa03e006c06b845d0f0910fe7ef808713e110de21f84370121016e2d485e50aca198c7c081cd1fbe000e348802d0bca16a43458a6f1202152c020805b0dde1d142708a230006268c4b381fd000a1cbc3af400380b61a442f2802d14de240437787451446138400180410b522f7c77880550e5e084c4ec47458082152c34585a90e8a268c4b3901f03fa) (q (ReplayFast.packedGroup 6 0x4e2056c0770b52152c02385ed0aca4234001869109b202b421b80b107161a9c1b891370be2049443d887710fa2204215886481631a4403b84d9060e16a402385ed015a10dc397854b209207a484685bd01621a2c159801b229202fc0628519024a1dbc4498dc31b4a327c73580210142234a056c69100ee136402385a90a9641242f685650d1602b41b887bf20e902b6348807709b20c1c2d4854b008e41240f485bd0d1602b203bc0470b52152c82481e90bda1594345800300ee11544d1838f22920f2c00681fb0fee354a0fdc5a90a9641240f485ed134611548a48565071e0f2c00685bd00361abc80f868b08f2021c37780c717e210441d587710c1e3dac2cf4077808e16a42a5904903d217b42b285bd0d2201dc21b84e302f615ec397838b13dd01de34a80470b52152c82481e90b7a1a2c03b87a5075202b600d901f0b3101de02385a90a9641240f485ed0aca02c434580031bee01dc32e865f0d5e2f3c0438bf107563b9c2c68f6b047e0ea41fb822e810f293421840778b52152c02390490d1607a42f68565000616f478680ad003619941e940478d2207ec02384e11446021c14580770306416c0f181eb0e5e08a6741895c80ef021c14581fb008e288c34884e10d162d5482d872f12ba01dc1bb87411e3101de023854b010e16a434881fb16aa07ac1458a2309c2416c397895d0162000c8c28235011a01dc3978f191d9e1bc410ec82f033f08e44b5408783f6011c511869109c2152c34585a9010e060c82d8f3b0e5e259c0fe90d30832159435884848307152c34585a90ace241c3568395071a28f43af4087800607ec0238a230d2213842a5868b0b52021c82d87df1e761cbc785896703fa07b40208565046a023413e89270d22175c170911109c204940c182cb0642067c136831b18ae21020cfc6690d26224c81641838d220b0c1ad89d8810f07ec0238a230d22138405880030b52241c2a585670bd61a2c356852720ba021c89b90751702444413e8f850452049442140878b52241c2a585670bd61a2c356852720ba0dc41cf8967004e17fc0469111007609f4114812512262124423842b0c31011e0fd854b0d2216a4023828b010e466c35689a308f5021e2a584e302f62d5482d872f013d011e2a5868b000616a40cf87df1e76011c22a81830ac6010477c9149010e154a0c1c5a90aca1ab435886c4808f07ec0cf905b0d22138c0bd872f1e761f7c2a5868b0b52060c2b1804102ea4524023849c830707ec0cf905b0d22138c0bd872f043a09b40c1421d8d160a4c0938a731dda0cec742895c8307067c79d854b0b52159435885d703f6416c34884e302f61cbc3ef8f0b124e1a2c33487fb0e9a0874226866502060b34092899f03fa29540f687770306204210ec6b11e16076c2a5914912ba00e41418185054e295417191a8833f152c2d48567120e1ab40cf838d23360a5420c419f83f616a4483854b0ace17ac34580030d22138c0bd819f226e41d45c0911104fa3e14114852a833f0eac2a585a90ace1ab40fd89070d161a440bd8f0d070a175c001819f0c1e167c88882c312ba113452a8f9304da289c1f4419f8b52241c2a585670bd60ea41cb803b0d5a07ec34585270d2205ec2718bb10d62000c539821d02060eac6a9851f030a022c0cf827d182a46fa0fdc0030d2216a40fd86ad05ea0f9c11a808d1fce108c0f181eb06ce287c74184d90281108e17a85a9000607ec35683e7046a3bac04785630d62175c2a5868b0fbe3cec4b390d30846120c1f4826d08920c840814449898640aa211c2f50b52000c0fd86ad07ce08d40468fe70d16152c79d896721a61f3211ac68b073e3cec11a8fd287cf07ec17a86ad0a961a2c2d4809f07ce02341d58fe720ea434c09c43e998ae1c721f3c0030a9616a41f3860f18050f9e17a81fb0a961ab404f90d30f4d0bd60fd85eb0bae000c34885a9120e0e145aa83e7011a09f47c282f507d200641c68375103e086418384d904da08a432889ca87d307ec35685a9120e1a2c17a854b12ce07f420c83e7011a3d141f444198a960e543af43e98bd62a943e643e78b52241c00182f5073e0dc47e942f58b52241c345800305ea0dd41e9c371075b10c45f8439f875a3f4a17ac1fb0b52241c356854b1e1a0bd4013901f140d0bd62d48907007e00d409c41fb8a961a2c00185a92152159402081fb011a09f47f3827503da0a2c78d836706ee01cc1b9857d001909d62a5868b010e06d4211907483f716a4854854b0aca010434580030d2207ec13a87451e3607b479d83e684eb16a4117860f02e108be020901f072e2f3c89c8bc483f716a4854854b0aca01043458691071e0e2c80f81fb060e259c26c81fd0b32006a0fdc5a92152152c2b280410716407c0fd87df08ba3c6c06c87ea83f716a42a58565215201041c5901f0d16006c04382cc82ab07b404389f112cd02c62a580030d2216a405885ed0aca3ce42d4854b209207a42f685650b7a061c345839f08861b4c22483ed07d20e3c1c5901f00360554271817b0e5e452405f80c502fe070e63b87d882ab1a2c0e183d3068205545e780bf0f91070e75a82f5017e04e2058c0030d2202c20c3c415083244da058c54b0d1616a422185eb230a42a41c7838b1e7202c4753836709c605ec39780bf1e3102c622185eb2152152c8c2804103da) (ReplayFast.packedGroup 6 0x4942248a6f0bca000c0b482fd0be209b433482d71d1a26720bac6a50532466c17e86071dd610a41824169920229bc2f2854b0b521a2422a84c902d205d423f41698b5217944d180890f661cba013c0270b524234040c169124d009e4b6802700b7000c16d40278616016c0018081004e0a2427c80030d2216a446f836108363d4c13e8575015608ac26f4289927624443348127129a0a2484b8fb8804f0204185805b0b52241c85483850bd63bc401380ad0006049c77a82b113ca032412382dd0622125216ec48914890206185805b015a152c334834303b62444451808105ba25ac1bdd07304650b760f581e30b5217ac1e98e911a1e416c1f3408187420c2c1a188a30cd22444001893b03d6078c0ed805b0a961a442d4897109760b744178d0f07a602044b5807b08860dec02e842b0d4a0a347878d090b2213621a1c00306860c2a1d0c05b12e9009e013801306ba0d8476e8243133e3e7a1a1c5a9120e0aac158803f17420422185c30b0869009e0138aa500762e1a056c5d901590c2e001830b00b6000c25483a10686286a1d0c00305ae29841a1c5dd0ce219a43de880711550c2e254831b124d0c0e1d088b5063623020b4c00302b30b5c49d405b800616a40ac805b211a157202dc15900b6000c49f405b8d2a240418181e302b229bc1c28691005a179400185a90d261d8c1ef830b03fe016c3c782fd046a05a42f886590f263a1c1d88eeb175e3bb40ce834280b716a448081e303fe29bc2a58575084611ec02d43df863e0c64487430b80060564348802d12020c0c0f18a6f0082152c18586a5051a3c3c7768591017a136407c814104323d145898bae8617000c0ac869112021a4c5378385067e3cd418584d90f1e113c0b48f930f263a1c53a83b10b82384a1d8ca750d790c2e0018901060629bc020838508320fa422c85dd12150c0e0ac843485fb3d4c2a84159976e25b44808a6f00821a4401685e5000616a417e830b02b2078c0ff85510c0e3bac2148bae85fb24045378691005a179400186690b520ec40f181ff05fa12c418183df0aa229744e68a8b0be2177486a43038b52000c48081e303fe29bc0208691005a152c2ba842300b611ec687817a85fb16a400185e512020ec40f181ff14de1a44016848d0ce208d432986590606123c7488911129a0c4417e448f8cd224444b7894d12e21774188848e860726942ee83028aa318e488c85a0876324042a580030b523cec02d83b1095a12ec25285ce8a270c742d641598bca1f7c86e81751dda0c1419b815888930b5c72343b1800629bc1c28449076112365db890114de1a4401685e500061234185c6a50d1201042a5830b03c610641bb91b886171a942d487df21ba05d4532830b060a0674742449d863e0c6c45e448d8b52152c3448753120229bc02083850d2200b400183b107d211ec1cb8f530ae911ee2f2838b079a1b1a1f4c90114de01041c28691005a000c224841907d202ec22c85dd1132096c48c4459928e091a1f4c90d113e17741f4444985ae24247f289228763242c49b85dd06221942181c66914b6269452e88d106060ec221ac0030ab910a619b91728847181c1d585a0883316a4084841187523f6a114c28b03c607ac11441638a9616a44d1856512ce07f40b143d3871646121cfc0bf01f10d9e2f485df0c6509d601c803d030908d62a5907506e2259a0dac5dd0bb6244a0c3c7d116a9060e22e843e82c70e3420c4125871e461204cc54d08ae3bca043c42b1111017e2ee8848808f0c6c1878163024e26da001c00300ee000c02380870132017c09286ad030e0a2c4ae845708b23a9c0c141878006021c023809900be0f4a092c54b0d1616a485489a30aca10dc4b381fd08320f9c84683d280bf123426981250bda152c27a85a90306017c2b190d30909049627a85a9134610a41cf82751d06144a04cc4f508aa13147ea857100ee2ed42a5838d2292026483387e2813316a404c8bc5066206d2043c00300ee021c02380030d220d9c09286ad0d6216a4846854b0d162d5404f84df046a061c29e84210861049634580870b5242a4145854b0aca0d9c8468691086e0f9c4ae809f06ee3b3c26f8125105d0f9e3528f350df20dee488820f12990d9e34580870516011c00185a916aa078c0f583670d5a1ac44ae8d0f06f644dc218860f030e15021b3c5a90a9615941c280871e36423402383e706ce25b448888a30db617841f4c31f0ca10f9e5aa84cd0f7e05221b3c00312e90bd661186e90d7905561ae8c410a7d021e0018077124e0d9c17a80870bda3cec3588003124e011c2d48ea306c209f404680b322ae0e7a043c2f50b52152c2b280410d1605542de8087072e0dc483a8005008e04e449386171d4613e43598361047e16aa043c69500820e2c80f868b0036152c02380030b521664266838b09ee1a2c043839f086a15020aac54b0aca01043458f3b02ea055217ac2f507a7249c1b3c2e3105d0bd62d4854b2092011c001892705ea3a8c1b0827d015e04e217ad0a90bd61ac4483868b154a0dc489b8431170215040c38c5485c313340a040478006011c03b42a78bda2aba117c54d0a9e17520fdc78d23090316045827c816302cc13e40ad8bba247203bc6911d29011e2a5868b0b52011c2f685bd211a41242b28077015a268c4b38419000a146439a87310b96))))) (q (q (q (ReplayFast.packedGroup 6 0x182c0fa8e091cee3d9472f461d803e07ac30e83890921187630a801f0d220e2426f83330e5e009c78c828b01f203044ae860b13ee39da30ac01f071216b419786910b76152c34884df06661cbc30e85908bef3ea42fb4389871218542fbc2b101d217da30acfa90711162e15880e905560a3c2c543898c2a0e240a04677993e39ac6868e4b100a2d321c4c1e706c20d7409c8eeb04fa0aa41c4808b0d310e260f3801f027203641c4859f070212b4013915b0ce2079c362438983d6007c34884d906ba04e406c81e706c209f45bd8ea70166023404582a901923bac81384ad03c6009c2b0855f0b763b0c3548f8907121acc5198b990706113435e86770702009c362c0bb17591af652d8f410db11aa60f3801f0d2213641b0902704fa02cc2af85611d860e04256802722b602ec284469983f2444a00fc01f12ed1a5614591ac80630ac401885f79d6e014a2c5c5990716343a1c4c58b033f0df400d401f833e007c1c483610d3a196415582ad007a03e405e9131210a16b42c84389833e007c34e8659055a032417c835d064217da175c1e3181906ce0fc9130833f18cc7d48388803f007c2da834705560a3c5aa8203056e197c158829d0c2a16b426d8b35032e004c00e803f006e41ec35886930a82277c0cf81b312d5067e0cf82ea8d2702c41b0461585562d5476e865f06c218542c845cf927625bc4b58aeb105d007e2da801e86ff1de436f401f83ce007c19780218c56164200fc36106ba05040f181eb03ce09f4687808b2142409c17c855f0aae158434c85cf1f121acc09c82a90cce14041bf83f28003008400f80008bef40cc4b742eb85d61d443aa8f330dc217dc0228b4300fe336c662914f19b90ae663f811d0572323231fc03f00820ac21c4c2b7026e0ac20cdc4790712066a319d06720b60ac2317c08d1fc107fe7a981ff0556415415845ff8a0e17fa315cb5505161a1c313cf510599187678c847b0d1602fa30cc3bb12fd185683e85ed03ce07041388c130e6e2ec476e90ba85f30d8426b82f9056d181e36983608bff144458d45f98b4e432c7a98ff48bd31eac31345d18662432a2cac5950599173e5aa828b03c6170610082cc801741f423c800a8b5b41f40f3842988520ac22c8c36106ba03141a245338b060802157d1a315b5095e5bd901f2081091633986751579081e1038b88831f10ac2ef81d10a6645743138dfd04ae063c7ca420783d209120e0c1e7038203a406c8207071616420e0c1e70bde0abc0e0866314ed07060f382af0382198c58b45a583ce16922d5c5db175916962f582ab0cc60a44147856b07160e4c00d45a19f5e2df41274085a2d61b9a005c08503ce002c5fc8965072a3f6a2cfc3d31d4e13c22ccc5eb1f6e3e020cdc19b05590ec61d882ac8b233f6c155458d9f6e15b22c3c4e3094d15ee0b6838d08690cbe040828d1dba3c3c5e381eb065d15d607880df16f5158e4af8da912c110362ee85d9138904663808119111d0336066840d1181157618c8317116d08be582822f2189002e80482070096198c005419b8cca066a2a9c54b0c39154632c86ec89e30f4c8c3449d86221272106c43b041912a61ba87408047008c2fb44958d5e16aa1e9c54d07a50bfe17f85a4891f115c2c3448d83162e7a244c68d1bed00960ce802488f70a2c647445994de472a224c2570df9028e05191fe886b237c0494429807e2cd2211c0f3219110662a5919a8817102c4df831114f9102e18b830d136510163ca870687d326fc18f88e687b71a2433183db1fb50f9e33186590cca0e0c85b85a687bf199c1bb847315490f6e1d485a6876b3b9c12984aa876319942c3819b851e17540cd8fda8743115c2ea40bb8176227c18f890c808f049c0238a0306222682040c1e301010dee0d0834484eb09d41afc23f18bd0d0e22985110815016e02d88af062222f20abc5eb02ad0cde82f88be829701740a58cd68617348466a8c811b5508ce28391b084573ce42be416986ba0684255409385560ac40778fda810f06842514077843201da040c28f080901de19b8bae80b70c7c1898996804f016c013807680b70ed402d8081010e06d40018669114625ac16d89110bca16a47eb81db06f5016e2d480030102179402d8490810f16a40cc405b9fae07ac0f1863f002e343a013c081004e16a4846402780b6009c001830b010e08cc013800301260a7a043c169015a19a4119812704da1f8436b87f51d0e08ac01385a90532021a119c027000608cc185c153092108ce3348169015a0c0c3fa8e870466009c115800305ae0a7c50d899b074d08ce2d4802702d20a643348303015a1f8436b87f51d0e08ac043c67705ae285c50d8a110bea308c19080868457000c49d4169804e29bc1ca890102d2078c2d485e5134605d20b4c69100061d8411586950b5219a40018691005a009c14c8a6f070a24040ed823302d20a7a119c9a511a229642ee823307b6099475242fd955a150214cc54b02490a261c6828f0ba908ae48080270bca13d45e68f3514de1a4401685a9000608ac17e828905310b762be835e8533000c14f428982460e9c220862f166e0d62115c5e509ea2f3453785a9134624042a586891faa13c43a980890c2a145c32f91131f9505d67ed85d5055905a60138a6f072a16a42f289a31202152c00181751202009c0a985a90a96) (q (ReplayFast.packedGroup 6 0xbac13a847704d20c8c0908811107a20ac12f883684ab0d8413b82550f82007c1ae83451e1e122c0a985008917122c23b84e28917299c80184a284730c8c05d848b0472176c3ae883c891725ec489897f0cfe17745d644818a022ee2238cee70ca6197429c84aa8317062c36f4423884605ec39743db8c1627dc1eace951ced0c4e2a2853f01662d1417fc417088d0bf65fc81e7062509d623c8ab284c70dc452483af0c720236046827c84ab2d1422142438a2e145477e422992ee25cc4b589750176146a0f7c1e30a96066e4a5852d003505fe1ea8d491a8d05b634485d10955039641389151132242c05d82631219008632c83db075244ec3b3401f803e3eb4010401f8042007c072906681df2d5476e83448043007c07784ff06ba008478c8f0f1899008600f816d01de08a406e817f03ce167c7b785b5004105fe1ae836116aa024c76e8019043e09548418efb04f903be00f822902fe13e41b080ef03ce07ba077c24301de2d540cd424386c213e41588275170d07be34982fd04f9066e1ae83611dba0aac32f8b150486420c7cf417f803e07bc17f857b09b505b617f801f08e213e41b0835d03de137c079816d19da06140bf863f21de2c540cd824288e313640a984e085ff007c17f82ea882b0c84053807580ea220a1b9c28d0b210bfe0728142859f105430342b995de2b4c2158ae88453007c0f782290bca16e42bd869d0c9a194c58a4229805a007a0f7c0e50271074e2dc802c80ef0a345e3807703f106f64408877085621f20cec1bd01ea074a03ad1a51075007e00f81530c6601d20bac63f06e605d2090c2b9024204bc6b38d5f0b9235ba03ac01f00ea07bc15584f50cbe2ee40ce822903df007c17f807503de007c27a82cf176a19745dc42cf80ea007c167815309a21186248897686470c8c41442cf803e3c6407082cf003e0a2c0f7807509ea2ee453786530c4d05de0bb836083df007c17f81ee859f0e3475341ef803e01d427a863101c207bc5da84571d4d071e0e3801a83df0b3c00f846103de01d427a863108da134417c82a91ea611c474a86050d66156c777447180ea007c11381530a9611c485b821c88e3219c10e446183de007c03a84f50c6211b426882f9055214940a982cf044e0e241d9873d04390ece30589f7012a3a547328e511a26328c200802b07ae412a04acc9d1ce6342c013913501290e262a5895d0d5a1592167c19d0d2507be00f807509a2067427a82f9059e07bc2af8bcd0b2107be2af85bb0d6615bc34a87030e561b0c0f7858f0e150be68138360859f42841b04075803e01d415582b1051201d4155801f05f2198c33282cf06010c8e11c893c859f007c155866302a60b3c270430188fa1ac42b542f980ea0674114cb5501733b742c84099885617a203ac01f05fe01d400f815305f2138404c4075803e054c17c84e1047a1cbc2ab856100ea0aa41148bb908e2199c5e0819d03d601ec0f185b301720864347801f02a6138403a80e1047a27ec28c815d014e224c33b42f98452301c114801f05f21a7432c8655055a11e484e42f98b7208a617c801f060208a42dd82ff013301d407a81e3013205d2180c2f90452067400f869f0cb20ab407a86a30caa18bc30383b303c6157c2b0830085f3007c0f181eb05f207ac0f18229003e054c0ce84e10c5e0ecc30383230d3a195c32a866f015a0e241db838302e90e264fb897312e225bc28588cc864707ac0f1862f0abe155c180c361204e05d4741838318b60f22114c361003e08a417fc04103c60be61c6817484530be400f8647204e0bfc0a982290d2a08f42e742299ea608f4397822885ff13ec79384570bd61f1a17cc01f02a64724270419d803e079c2f6819c858b20dc41889ab10750676155828f1dba42ec0ce824905fe0d620cec2ab056203d43318b0522ed01d623084808093228c4b6891112d619ac301401f803e012416283890093067482d8075033a007c5db8d1506c20d7478782ad204e0bfc180865905f21a7426f833319b2209440b8813004e012217cc075055a19641418f19003e3c3c1ae830106420d84813819d1a2a2edc31b82f906460dec2a143238b72137a17cc4db06461a7c66c8825102e3f344094075803e06740648361176e0d7413b832f0bca01d417c85f71ea60bac26f81771e0a122a2fbc35d210a0ce426f917308723b4c2a142f9833a136c175c0a7105d01d613281db0b72137c053887b10f2210c441807510c506762fb86a9003e0674162c2ab0cc60aea0cec1390282007c1b08bb70552036406481db033a0be416286290c2a3bb400f82f904ca2edc30e42c5803e0d840ce86a901b22edc1ae82c505d605de21d86350a7605dc64b42eb8bca18e2162c277055200f47a98f51058a0ce42f28a6f05d61b1c5af90bd0121067626c835d0d7a06740fc46bd803e1aa4782908506ba2edc77582a901b23bb4889903b0c2616142cf87c08d531aa41c4c38905611aa61b08389021d1a66333854d09951876488896f12da25344bb807580ea36a21c4c389019216a44b7896d19e225da30ac35d028213648b3819d1fe61aca1c4c5b9003d00c67d48030856f079c15b43438b6a0802189c6632091080e331804a83eb0c4c1a1408187f60f2200fc3890c660e24040801f0d220ccc01384df0c2a18745aa84291c0a15a44838e4d0406) (ReplayFast.packedGroup 6 0x3e2415585171ea640d42388c9680a3002c00f80490cbe424415682ab01e6021c84d85b903ce0144024408789c6108a024c00b003e021c0f3907d1d523b74155809306e2196402440878016007c0438fc10059021e00584350a9a007c75485911e220a34333868508c101261ae84ab03420632005c0870cbe0aac0f38049010e197c15586af0d4a002c00f8c01021e0be479a86c305ba1be404680951dce003419c80b116c2150204acf550a4a1c2c1a386f30316025c0b2860f036e1ce438d840f05810126043865f0556194c32e801f05f20124773835d02d23e22043c361010e002c00f809505c21a3414581791e322d541cf82cd0a963d4204ac4c509ea148404a83eb0d65021e1b0800b003e0b840058087017207ac00f827302120d740e780e503de03e4197834481f30ab40f5801f001609cc08480f9002e2acc7a9839d011e145c1e383af094605dc10e40e584e6007c00581091d520d741908c010cb2198c14682a9068a345428b816918de09a4256909d0b52039405d883d01df20c42f185088173007c005808702120d7476e82b1055603bc81d86650cb2145c63784cd166a004c4808144810f021c0f3836101723c3c2c840b9810e409c005801f055200f4046827d016604240cb81ef05c22acc05c4109898a13d40aa40b9980216ec292852107660ca407c408786c2002c05c8e930556007c1ae80950b5a41f42668269010e03ba04ac4c509ea0c4a005c01f0016194c32f82ad012a042478a87650d3a08c41a182cc82130254005865f055604240f3810f8cbe0aac17c82dd0d4a197c1558f350df20be43618f550de6059408785610c0a000c45d820f11c5043e3618f550cb61ab43818565005618dc316872b0e720f5c300825d0ffd042604a800b0cbe0aac0f382f90c5e1b0c303872b01020ce428f87350de644047aa40818d5e1ab40068fcb01010256005865f0556007c04a82f90ca619740248ee70956107408482dc812b002c32f82ab03ce002c028c6a50b210126006870d0afa3d4c028400b803e012478a86850eca1a740058f1902f20a2c118839f0a660b32005c049078a007c02486850d3a1d9478a800b0ac210a2005c049003e3c543b285ad1d52002c2f586850d3a41ec2ab83730ccd01de4a689771146097c4b84049803e01245aa8a8100920a2c0bc8b5503de007a024c361012a01dc00580491832043c15882ad204e09a40a883f2821f012404a82730016179c03b8d31021e04840a8c63707a63aba090cc1907e61584131410f812a01dc00585e70556198c134856a8093025403b8049003e0eac77e810f012a09cc03b801f0d1201240058d310242007c1d483ab0d120aac332866304d20544111863706da0bc204ac077001602541678153183206741b883af03ce18ba0cec2f907e5054e2dd82ab0cc609a48c2409580ee007c1d4823900ee0124005801f012a1a240904095855609a42cc407786c2025400f80771e1e0ab43328659064604260b48efc80ef0254139810903c601dc0a9412185523aa434c866701b2138c2a94109803e3b7415586650cb212ac1ae81690211025604a85bb0016067409082ac833b02542dd800b0b3e0364230416d811a1b4a090c2910b3d042681d851e812b007c34480490242042415682ab007a3d4c04a8015039a06cc2d1862d06c1042600f86890212198c1b0835d0c5a17e2090c01f0092002c090816d055a00f40f1809482db002c024812105223a9c08485611ea60f9a090c01f0d120aac332858b0b0d025634482a9042e299406c85868093002c1d8800b009213ec59785bb01c2167a024c01f045e0a3c5f9400b803e002c5aa8f1902f20a2c34680491e2a1d94842839f059a160c7a84049803e002c5aa8a81003e002c5aa8f1902f20124090828b0d1a0df404a828b0b2a0e7a090c28b208203845bd404980162d5400f8a81003e002c14581791e322d544f48049012b052406c81c68093095414584188017002c024801f0d0a1a743b2855f031101260058121003e3c543b2842920fa18bc15884430eca3c5459a8013078e00dc10e400b86c20254090800b009216ec76e8199045102560058361012a0ac4024c1db04ca079c0244095803e152c04a803d0552078c0cd4095803e0aac23080e90822007c090809482a7253449d88a304b625c204ac2ab0cca152c010c16d06b9002e090800b0b76008415882ad05221202010c121001616ec1b0801f01ea03848bb8b7b00420aa4144819c804316ec22a82ab1d4e0e34779849f0129002e0a981ff00160ab4158801f03d600841ae400b86c2007c090800b051f0aa420c400b85560a3c00f800b07521752005c2ab0cc6007c344815303fe115425385a700160234307422992da25dc4b884bb045100860108fda89170ea408444819d4e268c3588964812b16ec2218ea7071a0ecc4ba89f712d610ac3058094824304841e2cfc1003d0c8e81d835c828b3bf41d781688243007c090814504dd0956271861084730ac415682911d4d06ce3448a390b4d043e15882ad06ba068408784e318dd048624083610242023c1ae834501de0a34787808f036504861b08153003e115412a827704e60e7404881211e1e0ab432c866302d20f141348bed095a427453785a9047109a631f8ba082430d741b0827304ee054c0ff8255073a0c8459d83c90436))) (q (ReplayFast.packedGroup 6 0x4d20ecc92905ae24f20b9c2c71e520802099c339238904b6099812d02e507561178360839b295425884bf1069060e00b8182838b16d422c41bb88ae06ea0dacee7001a108489c86af0342148c24c86a502aa1e7a0d9c38f03f505be2ef889a8297152c3ea413f863a0c3c44f413588a61732087c31d061e205a058d02517e213343914077839a00247804059882e043a025c68d08ba270a01bc0370465011e2648058805f19c42d540278fe615aa004c047095a09543488361001200b402580270bda09c42c68f45051e126c1ca838d036608dc78380150389009e02384ad06c20024348802d009609540138381024e086c03b84fd005e288c0a2868d17b20e541c680df203e3c1c5bd81d9046101de31182ae809710241588c2a80130d840238255039a1a4402585ed04e609c42c68b9b1e8a01dc09f81d50366469c2dd8335001101de1b0804b04e21a4413985ed0b1a2e6c12a8077184e1a940d9407784aa0d8402582730d2217b42c6827117362ec48ad90ba8097095402583110d220d74190807680eb0e541c6825680b311545e285771c3a154c1c683008097012c1b084f5008e12b402c80b10a89016605781cd04aa016427a839d008e12b42f2890105e20a3461c828900ba1b0c359405985c2240417f404b808e073413481cd008e0c0c0da836104ca12b4013869100b20c1c2a98075055e179413b804a80b3011c0e68361045e30c418181b5073a009c02c89010c4605ba02cc04706c208bc132802700b205bc03ac5f5026901660e6825506c208bc8ad820b04021fc4334835d02b6290419087cb029500be073802f028d012e2b58f45027d011e025836104aa1a44016805900ea110c02385ed04e2126c2c68f45072a0e3485981b3046e407c0e280151e0e138410284190e561b7c0de811d0de508162dd8278838b096c00d904903b216ea0d9c5ed0b1a09c47a2824d03aa16ec168419789fa03c40c2414789fa230a03ac3610d22012c016805905fe13f40e68027015e07142f686b304be0814397800d05da0c8468a807480b31a44025802d06c2099401380470bda09c42c68f45070a2ec40a381b3217601644be90170fce1e0c3ca8379032d06ce348804b005a095402385ed0b1a3bc43528293066a08542a5868b179e06ca10ac5ed0b1a2ec410085bb0013002482441478bda13e458a8be5092a051c00382118df21c3464b82110b85011e348804b005a0e041b08265039a009c0e2850906f2011a0e2c3610d22012c01680b1206a140c013831906b9012e1b08255038a152c18b827100962e6c7a2831f03ab17b4126854b00961a2c8be838d042a42ec3648205192e0aa40ea431f862e17b40e2854b00960d841388b9b049a09545d8915b043d0bfe1d38123056302cc17f422f856213348558140838b0d8412a8691045e0c5c2f6827304e216342dd8b9b072a41242de824d0caa087c0e28b7a86330c844014317839a0954013831706230cd462b9111058d0b8627a83a7024614740598417088e179431b8311092e1fc2117c36104aa1a4411785ed04e60b842dd824d234e412416886550c8508be11781cd004e0c5e338805b036a2eb2117c2550d22315c10c8bb10a9e08ba10ac6a5042a1d7a189c4f50a8215142628aac80b7016c24e831d0e09076614a81d886230e9c4aa8122861b1154264868d13850bc622a82f117b10be67ea8455098a0bc608d843e85c316ec2c6803b12710b3e19a821e8563133409e42ab805a16ea154c46f0d650a465dc85ba851f12b4147413f895a05ec30b813e851f05040bd428d903612e44764289886621da134ca5504c712fc4174261963e29520cbc2af032e0eec1ec425f89fa012c2ba8b8884b717b42a78b7b00d642ea12ac1cd02b2249a075c91712f20d4c45340af89ea02bc02b8f4500a6134c0758484848b098489342399f1610b2119c21f012908c62dd90670c0a0f7a026c827107220ec026882a839b2d540e6422f8ad215ac2f285ba845312dc790421d95ee01744f3420f906636a441a405f8bb2017a0ffc5eb036507be06c80e90035073e1e98434839b002c16d41c780720d7a0c7c823031e20720a5c8a712f2052c4a8419d833a27842ef89f2836f134478b41b3830e15aa0cec5e30bc22c0a0cbd0f315e906361c685d4830f0ddc8724179841a01ce03980ab012d05de0018bac82d3000c0b441658cd21ff45d687170f361924339816482df2b6c2588ae082d32eb43398675048a0b9444a416588ca23dc55b8a9702de2c3204bc7130e59021e0438097138d054e5e3815303f1025e043809682a708644544151884a148a07cc5f5112d03ce07c80f2824321841df8120828b12b45ae823c8243110432040f581ea3122087cf3f0a45042647083f881f30c4418b8a8481e726e418689c681cb17fc2f98232817319648484097863222ea04ad1790491024e2ae83e8810f0c7c18b88e880a313d42a0404988a2109a018c5fb1f75007e33c833c801700c400f800b00922d540bc805109f20d841ae8339010e1ab43e280ab06be024421e85152069021e78c80dd030d014600f8049001633b478d8051010e04040248b55003e002c78d8ced00a2021c8428f1906c21a3414581e70b6a02347a882c9192e0ce483287bb0791014600580491e3203740c3801e8093002c00f805108360d841ae80490cbe) (q (ReplayFast.packedGroup 6 0xd841ae84ad064202ca046c00900ba00c455a86db015a00c48ad805b02ed0176018912f0062002402e841b095a0cba02ec031011a0c0c295800300ba098c3388bad01de178c494405d860614ac0018669018a0a2414685e300ba1aac38c812c818b19c42958bad01de391a046c031011a0024181867100061a440628263024a2eb2062c1fb09ee179406281b306010236018808d0a5609542f086710006456c02d8bad039a098e25680310012098c52a84f5055e0bc20e6c5e10cd21aac38c8289051a0174096c12d105d023600484f7006217ac5e6805b0a5609542f086710006023404e8a5504c62eb2046c00909ee00c42f58bcd00b614ac12a85e100061a4404681cd0a110236136808c806300c400482a1158a25da0e5d0cd0396148a171c515078639ea168c935115a1ddc4c242af8a9613d47ea8571098a148422a809d0236419c07b914921f21f7c0aa84ec84db13d42f58407071e0de413690270f8d09b627a8300826b262c09a897e844f3f9c7a28e7d174a15aa106c3a3087617941068ecd07163b520f2c29705a106ce21d838f044e409c7ad90c4818b11041894031806225da046c5bb036500c60048101069e02340048ac5036e3c5c25681010736030c600835d06420e04306805b12ea00c40248348806308941e28030811b0024080839b0bd60d8427b81b71e2e300456280c5011a2ddc29185730a8214ec021835a813b131404e41a991f6180c57b40ef85c60c6c07741678a0a05ba023c5490b99008e26e84ef01f6032c61b81a91a5d00260118463078e0c5400187a3105e09fc1368009005a011c15785090bba2442004c0ad062a19c40118463078e1e8c417827f04da25c4001850903ca12b40b380090d7225b21e3c31512de25c433a8003096a1a5c3f28e87212e421a18ac02312ed012e19c804a85eb19c411e86970fca3a1c17a82e3143628544928a1885eb21ec440892510fd0ba649782e3106d04962ee852a8137026c2a78124858b1a2c53785b3120208d40208dc4855f1794256817b02ce24042a9818303031cfc09e4105819603ec1744047855e2404023409b87a6172c04d404d8e62112a011c971004604044ba4023809a0e6c0118687020a18342c9891112e606042f08c470b5223fc4b741819222256c4b989270bc2060213ec50702d9088e285816c830319b418a416d8a5e30bc8e341058e7601361508023873604040118105210a15843ef8f3b0d0e456c7fc8f1506ba0c847a8818106c202340b6827d0156088c1e38c97009a1b9422f84ca830300cc21741058046421478b80c320b63cec3ef855f0ac20d841ae8f51018a02340b68321012202ac11183c70702325c0c08f0b0dca345402d8855020906061ae8321098e2da402d83e88047040434380230eb2060478a8ff922b60d841ae827d015606141c0832107be09b41f3418180461d6478b80c303020d8413e80ab030a2ddc1ef8381095a09b416287fb0f2e34540648fc912d9061627f85eb0f89060606180230eb213f41b0827d015606140c080df02bd008e0118f150d0e3fe48ad835d0642013602d80ad0c1a1fd474383c505e9008e061836116ee008c07d8d15009904163258826809b215402d804c808703ec36590210bea0462011c62f06ba3c5c263804306c22ddc1a386870d220acc3c58b050046130c08240239126008a1f4c3e70cda249a1f3c3c5205a03947dd43df8cd60f7a026c05f177601321efc66d13790f661c58393203d0d0e343839508d60e348904327930a0d0c4c541af835e263c4b483c5047a262c193895887af182c1b78e3a845320f44c788ad0452262a1d8c0c518290a1e1ae8277166d033e14380ce869f030c3ac8361157639ea1a4c8a5130207d44a74343985a0d3c61a433d895e0cf2151c3b1054630f219ec33d0692312a18ac3150685091e187824685bf0b7c49643c980d2024216fc83505be25821e2c6790cf6261a1ddc5190e690ece3ac80710bde1f121d8c50b0cf6425c81643af906e24bc16f896282130424221439f8cf219ec583439d8d0e0e4600a837d8402143a094cdc7025234d202bc0571d3631421adc35b011a024215fca2f057e2a620d4c891162206a447d42e9963a356a011c44305d206f43aa8df11c06326c370802286f3046c24741c98496093c0e482ce86ef146458e8443057208f42708e6a86e7196c64b8ee7216e2372180cc15087a1504189830086db0ae473642f9898a106c17c41bb8d0e452a078c1bb1e0e0e44078848486bf1f3c2d8431d8e66281418e88e286a728bc1878a98868b1c3c2d743438cf217ec3f084031f750cf633d850b0d762062197c00306c20d741908339016702cc55888028653213442b81f510290c8e744885922ba214a059c0b3012210e413e41778ce205da18fc2e5041d0c5e14a831183fa27c2180d0070d810bfe48b89190f12226212dc25b06810b86131820485a3117406342b189f21f12157cbc50aee108426491390f7e0b1a154c50f0035065e035819684d31a2c145847b018246b416585890b1e160c86586a51ed64114140425b8116311212bc2e50589095641d82e3126508ce27e80e7211d08c60478612845f0d04081421580e213fc5fa8181017a12f2105c6a7097a1f1a036c0e300d9081680b87e51d0e19c461189ad06f107ee26f84a4806f00dc85d41358a22) (ReplayFast.packedGroup 6 0x17b408f858d016e3ebc00283bf04960b3c16340b7822605dc0f485ed0a9615942b7848700361bbc05b805b1e1a02f41e58f910b12045c38586df203a1c54875411f84fe17b430b81910d1a0e5c22d83a917e2047c2b08430823f17b42d08138820b008407d80130a960e6c04d80190d1a00242f684e3010a16340f486ef08b62942042c4e302f61a3400485ed1de202140f4856114a6006a013c36f04aa17ec3b640138136008400480230136006401080090bda080402d80131e2a0b1c2dd81cd127203fc16791030271004e00c80090bda026c0108013004e01541ae80430311009e07d868d0bda080432181e90ada009c2d4860b21760c841a5801f13ee04a408280cd054a284a082cc79025e34ca00fc1bd107220ec2ec801e8027041400985bb02f6138c1ed4013a10a1584009835c820b1a342f682010c8606441cb41038cc2196c2a6811e814307a40378335004d026e00c80210012026c1cd80a1062e09fc089809b0206026c2a58b17073617b42c6810508b60ea431280b100a604e2082c5ed0a96159458b901f238a27c40cd85890d5e3dac11f87c68207152c58b856f0d1a121c159838b07b2006c8e2819b043e117419c83b51e9a1c3475a8f550dbe02443bc83fd07561c2438590e71ff90286004854b162e05ec27180550e5e028414a864e8143152c786819b003619941d4836a8137028413f8f1500de16ec2de83d30135028605085bb09c60f4c0c181b281431a342f680c300de01540268295027e02848d382cc81430f941f78ec100860032026c06f04021fc402d801b16f60e2c02681d7074a0b1c04882cf1d6901361e0809103563ad2011cbb1027d006602680190736152c3458021060e136401180a10c4a04f2042c4430109028600485ed027a2a9439f80bf0b1a143c002872e810b01dc15c8d5505e63802011c4d9060e0d1c07d80ef0046000c52a8255202e1fb43f786d70f6e1e8c22181bd0646063c0688d54809b00242f680190a9600841cd830709b201340c0854b0d1617b42878445000a16842cc404d87361364183854b00122c5c02a810301de03ec1e7836307a616a428c80b3010a04146ad8c9f009a04ac05083e082070e6c26c83070a96002458b80550e5e4524081851901660c8408281638006200a088c5ed0aca15b432a81e90551012e4bf89950bbe0b42013c13f0bda009a00cc021022200242f6804b06ba004c7d485190a02058a009c013003217b41678094809704442a680090bda0e2c2b58fa90222012c01081778c4a04e2088c04b004200242f681110b7607240e68397161205da0e6c5bb0b7a17b40f4858d0ace080401d86550c8642ea0e4c5bb0b7a136418385ed056606cc007814b04f204f42b291890402143c3298fa902261acc1f78519098620820d9c5bd003607a4278411180420024343811102ee07a40d981c58bda1e2c2b541b3a2b617b4008819183d200ec85d4177872e05da088c68722b600240378111072203fa037c5ed002207a403790ba82231a1c004901f022205de09f813386fa006a088c519210a17b42b085a10222020e365873501061bd2088d0850aaa1584343839d03fd012e01084db1e2e012c011c0ef1316008c3ca87b10451021627784dd0a320414001826080973c5c077800305e9008600480850eca05dc04680210aee0c341d4813280431d940bb808d0a96115434680212292407c08884a108fe003402580f6804305dc2a5845502360ea44b286af004104460bb8765011a01542a588db08aa121c2f682b32292407c35791671eaa06cc23c80f70b1a04fc2b280b700b6087c5e786df0b123dac7c886f906720644088873904e208fc3858a7b1fb2097408486b7202906ce5f981e50886006c39581e100ee0ae20bbc7650189047e346901f057903162f685bb0b7a268c046809b8036080402d408d8bda07a41ca858c810b031404680090bda026c08f8085064a1632042c0850a9645f42f690f902ee3a0c23981e1028716840a141778a9645f41c6901f0d1617b423f91490b9607840fe83610b42325a08fc0090136152c8be868b0a3202342f6811f002a078414a916b027e01dc2d0846b22462c7439a411f818a026c00485190bda047c23b813702c7130c39a86b282af30541ac83c90391047e096854b22fa17b40ab838d1346047c0e24157a03e1d7c3c2801a824b0d741b083391571026e0468009018a026c092413f8bda153c0f0856a825b19848be8e82824b17b42dd85bd1346172c09e409b811a14648ad80c5095a16ec04d8125163a3a342ff80030ce204fc2ec8bac824b182c22185bb024a000c1b782b91ce1049630589f71cf1031604680090bda146405980c50d16138411e8c5d02c639d4092840700ee0dda092c54b22fa15840f0875f02364162062c08d0166031428c85bb047a055c73a800306ed03be174898e818b023427040b38e622c72046c0090bda14643438ff907360d741b08b770c1627dc2619021194237ec59f812f088606f4738405d8a32141439a405b8d1a143a018c38f04bd00260188f0100ba00240ea805d0062002404680b3156a1b6c018807700121a4402e802d156a076c8ad805b0006405c28487e70e961e545f38e4722fe034445140b38012023416280310d2200b410683a30bca01cc00983931daa15e2046c0090062000c1d8808d0836)))) (q (q (ReplayFast.packedGroup 6 0x41240f48489000a16f4346813900ca085c1d483ac809b00742318013003e002401285bd1fbe199400e80111e1217b40a585650d1a41240f4813306e2008c1498385176e2fc42819025095a076c0588fe7027205cc064832112e2013429787b10f6a1d2c3ca86d708d20afc4c1918106ce000c310404d82c60ae2012c01d001217b402685b300c63edc00e80090022004c00f854b027e07a4231868d00ca0ea43ac802480cb407c00d89f101ae117406a80052171018e02680130022007c00e80090bda15842d084630ac20e142d9856f1e121a3409c827f051e032407180631ed20e5c03b83a9057212ac281806515fa2a7c5918b111476177c1234065a07e14bc3d8879508d2269c1a9816f15ed018e2f6807109fe1254359404d80220074155401f8012007c2de801d13b22edc009868d0bda004421b804d0a961594032844300c61cac78680750a4e0212032c5ed0a96159414c8214809b007c00485bd003a27645db8013039a0314271817b0306006c1e9844300c63a54736401f801200744ec80130bda004401685bb0a96007c7db81e920b60134221806300ca1cac271817b1e1a326407e8d55025620ba032c009002217b4009801d13b200b400f8fb703d2013482d813f0b76152c27e820701be006c1d481d700ca066c104855080cb110c3958063837a1e8c15c404d80e213fc6388b210212104c1388156803f00740088009005a16ec2a580130ac2417400f807708860ae43958f0d00ea12f45d88084803f17b427f840709c605ec7be401d80261a3434e80131e2a0a8400e85b512e2004c004813f0402016c00880c3003e1d9478582ef03b6040478b804d088612b4031810d110209f443f4063837a02a4120803b061e033a01dca251435009622d81d7221612aa00fc13f0bda15ac01d806b020500761508011001200742da8f1705da41742d4810106ba0c8468a801e803b13fc1d940138026118c1cd8013003a118a010c5ed0f210076842801105561a1c34f810100c60c842d48021002600242f68011095a1354032802504ca44cc14091c100ce00744b8402580120044010868700ca018c09f82010a1e17b403f8faf026e092c012817c80ff1a1c0108009002207142f6807f010608ec04c81150202008400984d5095a18344b8854712ea25ac0b3896e8133197c7a38c1281071a1c09f82010bda092c10f8293059901fe038857d16a50196004801100421354080868700c6004c2f685550ac208e4287807f0502022c032849502d6061a03fc6870262093c1248bb100d604cc1ba83e3043d018e00882ab0012018c163813f0401018e0108013001200441c285611e2e04042f682391556274c256897112ea01764b9896d12de01162fd834480430a84009c013001217b4010868b0a96011426c805d00c642a42b287bf0469018e0088013001200b42f6806306c22df41df8fb680c7004c02284d902820176009804509b200242f6805d086e0baa02ec0090022004c022805d060e16a4016835d01660c641bb405da2b60c1c26c806f00aa1cbc5a940458042152c0088013001200b427e808d008a039c0a3877512ca3ebc7d190b922921d7c235813e808b00440098009005a08f427080b30a32011422183771cd61e8c0de404589fa45ac07840218022004c004802d0b7616f402284d900ba08041b0802116fa050202ec30709b200b42dd85ed01de10dc3978b5308863a5417a836c808b00b42dd85bd039a17b427e89a3025a3c1c00d84e101b608cc3ab4013801217b4008839b0202421478b85a9095a1d6400984f306c20d748ad8125003209941388321044e0074022866b15ce2b3c2ef805d098609aa02ecb19146e2a7418787ca808b2c344d48af1161e177c135401d803a1b5457084c3159a177c04c401d8a0e0e7c120908880273c5c26d8b69032e0154305801301ca1ce200cc5ef00e213fc3e2401387762da2008c01300220404231401180320a5400485bd0026004400e83110b75007634682950b7a07842f685b504720b32008c019052a193c00c80090b7a16ec343869f001200642de85bb027e153c0088013003a2ec439d8343075e015402e82de803b002400c85bd027e0a540f0854f002a00448b580ff0b761a1c26d85ed0b42467404181fe803300743458013003227b423140198026011400c84cf08c5011600e868b008a27b40098462808b011400e839b09b1011600c80130e76118a010c5ed0aca1534088401d8032004c00485ed004200743468fdf0f160a5c39f8463099e04f200ec013003a118a000cc650002011201dc5ed2175007600e80090032008404d85ed0a022f3200ec01300321a1c00e8009004217b43c5856b03d204cc31287ae803b026c3438009003200842f68617003a1a842b08142803b002400980190042026c77886870bda02dc35282931d8a2d7c11c803b006a45641268f490c2e044c11082b3003a07a4451804598ca0c2c03181bf03be1c943938f330dba07cc03f8044816f00640098337095a0024010809b07be0e144ba85d90ca20d2204dc0190d0e008c0048013004217b43c58b170ad604cc3128139000a3f9c16682c705264112011c38b072604ca010c5ed025a1cec2dd808d1346006c2e5864522ce052c09e84750ac90066150801380122edc00480210136008c009809b0032008400481050736) (q (ReplayFast.packedGroup 6 0x1364117853b20c63b341c085090e92008a00ac01300020044004801904f6419c1cd801d002a181437d80030e910056009868b0a9600041458011235a07f400e8b55007a00841cd80c90012257405f819f074212a42cf91370aca16fc19886b112b614f412b8014803b00840008013051600448d681fd0736419c004801904f6162400e865d0d5e1cbc030833302ea11f200ec0010516004c00891ad0b5200840fe839b20ce0024345895d089a0e84199801d082a1b8a00ec33320ce032400c80a700be007433885090db2102a00ec0f300390086004800100260a2c00891ad03fa0e6c833801904f612b426f8ced0baa063423683f5103e0e2437d85a90e9219c4010402596a23ffa009c0250002004c78d8b550516189c3438ced0012009c43a82e50659009e5aa8f1b05163c6431380030cde032467686970fce1e5410782e50ac50096000801316aa0a2c3138687005a00045aa828b0c4e1a1c00480190049008e0ce8087009223ec4f381a9043a2d9a00fc9930a9204d200ec0491309004e0008019003a0044064800b0026007c33480030ce21b6c01186970fce1e546d480ea8047024c5f38508802b0c9c57440138002002c00c8013003a00440f581e3002a0a2c07685d51d0606342e086530046009c5da84ad1a4616ec4d185d705ce05a2013c0ed0006416c11e84e104020b1c1908803014e224a011c1e305161704329800b0032008c69180258b7609ec3a48e9507ad008e00580ed20b6415c0d7823d09c20804163833b03f2146458e80a7100a2092010c6970fd219a405d80ad0ff500762f580110002004c0f581e3002a006400e801f004203640f7859f071616ec0bc80010026078c0088019002a007400f800b0ce2000c064828b060e1a5c3f387ef0f2a1edc0a9825902ca3f242ee82ff137d0086001800b01920ccc26f905b202e1f9c3ca831f014e21bc6d48870803f00544bb401d8bd60a2c27d88f50b8100660f38b54802b18ac000401396aa0002008cf19000100260058001802200045628463001217b4008800106ba0ce41a381130a4a0acc009816105622c547d786f3217201f435a871f1fb20dfa009c0090bda00440008361156a004c2a58015003242a42b283bf027500660048011000217b48ad8013002a0d841388bb7156a0d1c562822100323edc0f483bf047e152c08981390c4a1cfc06091491eaa1bcc38186c321ae1eb200cc5ed0ac22ec45cd90ba802b17b409283fd06ba0ce41b0827122b62edc1a381130a4a13dc037843d1826014c2a086f3045a107405a8abf031606e42cb871b05821be2009c36104e22edc55a8ac50b76073401085bd00a604ec0f88022800300440048001002630044ec85ed002a42a400c84f906c21d645e685d2803300440098c01001217b40008015215207a44ec8bb7086e16f42a5801901f61bbc22d83a902e200741989012803b03ec60085ed004a009c3658003019500560048013002230044ec85ed000216cc00a84f906c22c543ac8bcd16ee0dcc32e82e30b1e2fc200ac0010022004c60085b30b52276400485ed0a96456c00a80fb003a007c09f8fb703d2416c377845b0752009c80985150249009e07d8c0113b217b425680250d96046410280ca804b1acc29a8bf0803f40fc1c2856100ee26544bf80cb063a177c3fe879b08ce261200ec0fb13b217b427b806f0d660154365811901960b8452a40158bda02742908fd50ae2158407b8015006d004e00080110012004c84289d90bda42a48ad801d06c21d642e9401d8022004c84280010d1600242f6854b0aca08d485481e913b2456c21b80190666137c00e872f16be0b0c1ae40198bda42a40f4854b0aca16f427a8c2713460a64096865f22ce006c063836104ea0552009c0010d16004400485b513b217b42d9915b0026106c1b0835d162a1d6473d84df015e0064379865f047e0b3436f811d00ee162407c81dc802700042da89d9001200442f6915b0b66004c19984df01f6007400f8fb703d216cc7db905b13b20d741b0833922ee056c0e1401f8ac201dc536804a803b17b427b806f128a1aca009c5ed0b661a2c27a8c27011a197432f80550026007404a86f90ac2120c08d91ad07961624394401d8cbe1b4416640138cbe17b43458407071e0de48d687c70b1208fc7b582ca8003004400485ed00021a3460089d905f2004c2de8437176e08040e687f100b6190c081801b02be159422d8371003a13e44e0401d85f21a341ae80430d6612ac29a84a6802730040094001801217b40088001086e42144ec8bb7003a0ccc26f80270c160f5200ecc27004e182c39c4001801200044ec8013976e16ea000c00900221a1c0db8001187e196c32f82a10bda13e45e683610eb239ec00c823f059a15ac5d8820080030a8400881b701f61a1c34f84ad020200242f680c3000204fc100835d0642004c00e81db03d2155c82d804303760b3429d8283203e34541b08855047e007c720802502fe046411285d90cf217ec7dd810f0651009640e8887110a144c429401f87060edc43c887b019a13aa00ec5ed0ad6198c1664013820206dc27b8ec101423d340214001818606dc07d810104420acc2b0905d00262ec4778820102ba34541b082711736000440d4013836e13dc760804306b9004600e8011005a01340098009004a17b400f814b0022) (ReplayFast.packedGroup 6 0x1b0c64b802907ba401476b872b0e72065412240078d4a0884003806907da08dc006870d0e561bec00b8739166e139c39a40178be2186c286863d0299001632d8b17004a17b4002824d1d42171c0038b7d0421001635785ed0ac2005c002824b170644941fd40058056009481385ed002e01a4110801b00621abc2b083f1076e008c0028faf0df63d5437c86090e5608b43a186f705ee10044f140058772001439c4023a04e3cf4357856107e23b9c01185f10df630846128bd1183e3e6460e800506ca349c5fb90e70d9d00c6357856107e23b9c8138aff03ba3dac5498031184230945e8848d183e2fdc2bf80a50f3900c60ee802300573ebc0c586f280470f3c7d784490e55006e7b98022802f17b43578561011e006c00b83cd07e2008e7f790792071006e2f68561004a006c015902700620d8401140318cb619747b98fef07061c3437c839920f2172456140238ac2409c35783f1076e00c48b38561204e0114352802303450116047808b0a3244e42438f3d1fce1d0c38186090e561bcc200918d0b3500c604586af0d4a0f3c29285411fce1e7c3a186fb0c121cac379822d0802028c521402b8ac21abc01283cf0bda092c5c183fb20160edc7f787390d861d0c3818f550df2103c015825d0ffe1bca012c5ed00e200c45fa84c1017a06943b48185133e196c24a86bf011e02042b2821f004900c601884c1008a15846388fef1642104c03884ff0bda1acc16e88f1157100c62d284ff00e217b40188bf5098202f4024806d16f615ac24a8ec080932fd426080bd00e213fc2f6820a808b0f4c0d98bf5017a130201fc1e712720bf401f9076800700b415381f71736000a021c56b0d5a199a01dc32b127500de245819a804f009c010803a804f009c0058927006e25bc78a8048806f47244ba8027006e01140268043105e135c4b84043809625cc0228347095a16a4021804f905e13544b640438bf6249440586d703a220343db88090f42201c3ca850b0d020a14336844f186e425402184930a6205b406980d106d2041c052838703621c843b9404d92ea00dc2d4869f0cae01340248973124a17ec403880b0f2a1b5c0e8896b206e25b461b80c9027901360228487009a20bc34f8657206e25c40918059074d01364b6897312ea00dc0258285089e19b42d485490085012e000893a806f00ec01b8049905e011600083d08077009c0058926806f009c34e868512de195435184ad1e0a002c4ba888b188600dc50c8a13142e17ec1118345233200ea01bcc4311161a7434286550d4612b47828975006e17b42b2838500ba25c201bc0270016222c3068c430d3a1a144b7866f1e0a25d401b8ad915ae272c2fd850b0bc20c6c467403798861a74342896f0caa1a8c2568f05006e175c2f0856513a2273c1c28044806f3c1434e868512de310c005888b0c1a00dc1518ae4806f1a8c256869d0d0a25bc2278c430016222c306877700020a8c4e788ef0636049c52f8a4b1fd5009e0138927006e256a021c5fb0cfa1f0c2c08809056a465a01bc00105a624ea013c0011276000416d897512b60b644178977004e25c426b8a710d4619bc341832b0b5225cc15b85fb06be2442013c95b004e25cc33f82d9105e25d419585fb216a202c40786d70ed600dc2d481991222099c2f0835707fe06b421588a3039e25aa01bc35f03a224440e0896a804f000416d895b12ee0b6441789750d061a7c26a84cf12da25bc33585b5211a24442f0833c8047000419f402192ee00040ac401d92922ff449a401b83d2078400d40198bca00642b58f3916fa18f200ccfef077e18f200ac5fd15d9004e00089b48023264c30c8a3e8013000416d400397f2079c101400180020a2c004868d0026005432e86a50cb61abc1568b55003a006485681e300160084011800314de16cc425802d15663f2c46285288007000400480150d5e1974346828b055a004c352801d16aa078c0108023007a002c8568019002209ec37d8749000618141348435075212cc01383410591009e000828b00121a3400a8b550cba196c156803d00261a9400e80110d5e078c0108023001642b400c827b0df61d24001860504d2037421a83a909663cbc35a856103ae3ef4385821b0df20944159858906821ce4304840f069a064c87b883e8047063426280f4804300040048013002a1974346828b055a2d5401e86a5003a42b4008802102f638fa010c0010012004c00a865d0d1a0a2c1568b55007a1a9400e81e3001642b400c80110d5e1ab467680e1031a0514109825914de1bcc13d86fb0e920d542068508803b002c5f7814903fa1e7c0f783a917e1005600980090002152c04f8b548027002413780008023013c0028f4b0591002600080130012004400c8a6f0b66005435290bd1f96231460788d904550056009800105160044537895d09520ab2008c0090002006413d80130d1600448568b550d2a001437d87490006181413d85891ed61e02008c0130d1600041458015002200244ae802101d23c6c3dc80d90032067c00e913716aa2824776822e80430a2c327401d80120004009868b00220054145895d215a3c6c0f787b90de22d542af81db0b520a2c4ae80ed01d23c6c00c827b1dda096400e825b004219c436d8943081a2eb2010c84511e62b8c56e8a8f0cd607d200ecf1b04b203b4064827b095a))) (q (ReplayFast.packedGroup 5 0x3c4aa874f000a082447e8341001a304a00cc993008e2b4a00bc01b0bca00ac008800f0bca023c0d08bb30032007400b8a56803b001410481a1001a003c5d9801c8033003c0d08bb30022179431d8231002f423423140118b72006c00282090bca00ac0d0800d239208c400c863a801f006c2f2800f002216e400b85b7039614e43204017802216e4007801b0bca072c01582310c75004e0a889550c79004600780170036140c2f280130396004432085390eb5004600285b30021003e00d80150bca00c401b85b906ba07740d089550c7a0004007837a806f00c42f286390a721d6c014403180362ab459b835c802f005c00485e5006214dc32082870dd500c6002801b0412179400b802b034200345dc402b955a255476940178012002c2d9800500ee1a4400d8aad005a01e47f380450062005c11881508037001410485150056006c01b82430c26005a01bc3bd0045006e28b8ba30d1229bc2a589010b66145c00285e51da61904055801b006e3f544d18088806f01042a5839717be2ec479d869b006d00ae28a85170bca053c0158441219e025a015c5150a2e024200ac5f10bca012431c85b3005600e40218019002901262f8802b0072010c29b8b44803b14dc60990cc803316e42c286eb1689003e2f28bcd09ea09cc002800f00923bfc0858904801f179431c85b304ee09cc00586b309ea14d419a868f0ab2086400e80530032003c3318a32803b050400e40438be2001410481b5001a2ce42c284e5002900e6002820900ee00e40e383bf000d00e600280770d22010c0f38038808700240028077077e179401886390a7205040144031800a01dc31b800b0bca2c541df8001053e048c17d8138805717c400bc5e50c76001431e853704121cb421c80170b6616e41484017801a06840484005874610ec00b802d074610ec27b85e50062240435988f50cba196c32f80050086094c0154031874610ec27b85e50d662afc002902700621902024c30506120a6c7f940459482001a008c7db002100e61398462806310ec2f385610b6627ac01c80728057179c1fb8b010d8100a6014882e803b000414f801c8053012c012800b05aa249a012c00112b60d44417401b8b6629bc480854b000e3ce400d4023801225da00dcc0f077e0aea00bc5e50b72161421291c2800b196c01285ed000a0f4c8248565002e409c1f68faf181e1bec39586050c3e25d200bc01716fa3e9200bc65b0ca6001c77383dd079a107c31c859d13ee1ce2003c00d0e2200047a940058d4a001400381e1043d001e35280050d92009432f865b0ca619741e785ed0442010c1c585a11eaa1bd437b8007049e) (q (ReplayFast.packedGroup 4 0x2c0048025234225da002c04b004e179400182d705aa20bc4bb89711e2a16e4351869d009e25bc25686550f52101484e4003801e001c002800d0b52000c00880131e022edc1814013800200bc0ec4003800612b42a180070c6e16e41b080228023004c006400f83a6001a006c0070b7225da003c02900020044269800509ae179400386550ace159400a8397001a0b6c4bb4007800a179400884d3001e159c2b28015072e001c006c00b176e3cea003c5e5001e1594002801109a600541cb8c090ace135c0068463007e00b403d80070ff204e2007c01109a600142f2800f1272153c00b800f0a9e1534004801109ae006414e84628033004426b8d0f1439005e0058bb703d9003e00785e50ada00f40068138801f004426b80050082003a00ac9db0acd004e005800880230504006c003000a179400680110026159c2e2865b0cc6195401a83a716bd004e2f2801100660efc320844100a500462f285b300223f9c1df8096802300142dc800f80ee25da006c5e5001a16cc5bb8056801b000c00285e50242159c2e2854d006a13a402883968007004400680050342003c5d9808b0026000c2314013802e004400685b30462006c00a80050072007a006c01b002e16cc00880150a0600142f28151002600e400684f514da0062006c01b02a2) (ReplayFast.packedGroup 2 0x28009000e000400480270af6000c34e80b90c99001e2dc802680030004002c005124d000645180090016256c0008027004a044c2dc8003001a001c351897112de00ec619804e801b002c4ad8009035a069c4b88c43105d0026011800b0042249a003c005124e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42935 : (runProg 6 (evenMask 217) (s42935,get4 s42935 0) p42935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h75 h80 h84 h87 h94 h100 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u67 := (R (R (R (R Z4142 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u69 := (R (R (R (R Z4144 u20 20) u36 36) u84 84) u100 100)
  have u45 := (R (R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100) u109 109)
  have u53 := (R (R (R (R (R Z5134 u20 20) u36 36) u84 84) u100 100) u117 117)
  have u63 := (R (R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42935 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5333,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1984 7),Z6432,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u53 Z2839 53) 63),Z7557,(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4846 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5514,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2186 u122 122),(R Z6758 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨Z492,Z5040,Z492,Z492⟩,⟨Z1485,Z5745,Z1485,Z1485⟩,⟨(R Z2396 u109 109),Z7017,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3422⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5148 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z6116,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R Z7247 u75 75),Z2635,Z2635⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5366,Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6508,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2899 u64 64),Z7684,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4908 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1299 28),Z5578,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2236,Z6882,Z2236,Z2236⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u28 Z554 28),(R (R Z5073 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5845,Z1553,Z1553⟩,⟨(R Z2452 u127 127),Z7055,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3472⟩,⟨⟨(R u71 Z751 71),Z5205,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z6200 u75 75),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2662,(R Z7284 u75 75),Z2662,Z2662⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,Z5415,Z1115,Z1115⟩,⟨Z2076,Z6628,Z2076,Z2076⟩,⟨(R Z2930 u128 128),Z7792,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1360,Z5633,Z1360,Z1360⟩,⟨Z2261,Z6899,Z2261,Z2261⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),(R (R Z5093 u20 20) u84 84),(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5984,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7123,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),Z5240,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z6276,Z1898,Z1898⟩,⟨(R u53 Z2723 53),Z7388,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3800⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4801 u36 36) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1148 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6708,Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z7829,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4974,Z476,Z476⟩,⟨(R u28 Z1407 28),(R (R Z5677 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2293 u100 100),(R Z6938 u80 80),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3355⟩,⟨⟨Z652,(R (R Z5118 u20 20) u84 84),Z652,Z652⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6048,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2602 114),(R (R Z7191 u75 75) u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3595⟩,⟨⟨(R u114 Z897 114),Z5266,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1954,(R Z6348 u80 80),Z1954,Z1954⟩,⟨(R u62 Z2787 62),(R Z7464 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5341,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6452,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7628,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4852,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5522 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z6763 u75 75),Z2194,Z2194⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z514 u3 3),(R (R Z5057 u20 20) u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1497 u94 94),Z5758,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2406,Z7027,Z2406,Z2406⟩,Z3430⟩,⟨⟨(R u7 Z707 7),(R (R Z5162 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z6136,Z1743,Z1743⟩,⟨Z2646,(R Z7265 u75 75),Z2646,Z2646⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4753 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5375,Z1082,Z1082⟩,⟨Z2030,Z6528,Z2030,Z2030⟩,⟨Z2908,Z7713,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4914 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R (R Z5595 u36 36) u100 100),Z1322,Z1322⟩,⟨(R Z2240 u75 75),(R Z6886 u80 80),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u28 Z558 28),(R (R Z5077 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1558,(R Z5894 u80 80),Z1558,Z1558⟩,⟨Z2461,(R Z7074 u80 80),Z2461,Z2461⟩,Z3498⟩,⟨⟨Z771,Z5212,Z771,Z771⟩,⟨Z1805,(R Z6220 u75 75),Z1805,Z1805⟩,⟨Z2666,(R Z7293 u80 80),Z2666,Z2666⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4781,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R Z1124 u94 94),Z5422,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2081 u100 100),Z6652,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2940 57),Z7811,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4949,Z440,Z440⟩,⟨(R Z1389 u92 92),Z5645,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,(R Z6909 u75 75),Z2272,Z2272⟩,Z3320⟩,⟨⟨(R u45 Z606 45),(R (R Z5100 u20 20) u84 84),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u28 Z1607 28),Z6004,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7147,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3551⟩,⟨⟨(R u65 Z843 65),(R (R Z5247 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6292,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u53 Z2735 53),(R Z7423 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨Z289,Z4819,Z289,Z289⟩,⟨(R Z1203 u20 20),Z5457,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2162 u46 46),Z6723,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7839,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z480,Z4989,Z480,Z480⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5691 u36 36) u100 100),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u45 Z2313 45),(R Z6943 u80 80),(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3373⟩,⟨⟨Z657,(R (R Z5125 u20 20) u84 84),Z657,Z657⟩,⟨(R u1 Z1669 1),Z6060,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z7197 u75 75) u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3613⟩,⟨⟨(R u114 Z909 114),Z5278,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1961,Z6368,Z1961,Z1961⟩,⟨(R u126 Z2813 126),(R Z7470 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4733 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5352 u36 36) u100 100),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u7 Z1997 7),Z6472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7639,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z4866,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u121 Z1271 121),Z5535,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6790 u80 80),Z2207,Z2207⟩,Z3071⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z5061 u20 20) u36 36) u84 84) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u62 Z1509 62),Z5772,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z7033,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3446⟩,⟨⟨(R u7 Z716 7),(R (R Z5184 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨Z2651,(R Z7271 u75 75),Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4757 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,Z5383,Z1101,Z1101⟩,⟨Z2054,Z6580,Z2054,Z2054⟩,⟨Z2916,Z7723,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z367 71),Z4923,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5603,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2245,Z6890,Z2245,Z2245⟩,(R u126 Z3207 126)⟩,⟨⟨Z564,(R (R Z5083 u20 20) u84 84),Z564,Z564⟩,⟨(R u63 Z1568 63),Z5950,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7079 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3506⟩,⟨⟨Z779,(R (R Z5223 u36 36) u100 100),Z779,Z779⟩,⟨(R (R Z1815 u67 67) u100 100),Z6240,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),(R Z7303 u80 80),(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4787 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6672,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7817,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z459,(R (R Z4954 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1393 u75 75),(R (R Z5660 u36 36) u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2280,(R Z6916 u75 75),Z2280,Z2280⟩,Z3324⟩,⟨⟨(R Z620 u5 5),(R (R Z5106 u20 20) u84 84),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1614,Z6020,Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z7157,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3581⟩,⟨⟨(R u65 Z851 65),(R (R Z5253 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z6308 u80 80),Z1925,Z1925⟩,⟨(R (R u53 Z2743 53) u61 61),(R Z7440 u80 80),(R (R u53 Z2743 53) u61 61),(R (R u53 Z2743 53) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨Z293,Z4829,Z293,Z293⟩,⟨Z1222,Z5468,Z1222,Z1222⟩,⟨Z2169,Z6732,Z2169,Z2169⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7847,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z484,(R (R Z4999 u36 36) u100 100),Z484,Z484⟩,⟨Z1450,Z5710,Z1450,Z1450⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6978,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3380⟩,⟨⟨(R Z677 u46 46),(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),Z6080,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2616,(R Z7227 u75 75),Z2616,Z2616⟩,Z3633⟩,⟨⟨Z935,Z5304,Z935,Z935⟩,⟨Z1971,Z6392,Z1971,Z1971⟩,⟨Z2825,(R Z7480 u80 80),Z2825,Z2825⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5358 u36 36) u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2013 71),Z6484,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,Z7672,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4904 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6874,Z2220,Z2220⟩,Z3105⟩,⟨⟨(R u28 Z549 28),(R (R Z5066 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1516 62),Z5797,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7046 u75 75),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R (R Z5196 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z6180 u75 75),Z1765,Z1765⟩,⟨Z2658,(R Z7277 u75 75),Z2658,Z2658⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4763 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,Z5400,Z1106,Z1106⟩,⟨Z2064,Z6600,Z2064,Z2064⟩,⟨(R Z2925 u128 128),Z7729,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4934,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1349 28),Z5615,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,Z6895,Z2252,Z2252⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R (R Z5089 u20 20) u84 84),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨Z1585,Z5968,Z1585,Z1585⟩,⟨Z2485,Z7111,Z2485,Z2485⟩,Z3522⟩,⟨⟨Z783,Z5233,Z783,Z783⟩,⟨(R u45 Z1876 45),Z6260,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u114 Z2703 114),Z7349,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4792,Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5443 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7824,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,Z4968,Z469,Z469⟩,⟨(R u28 Z1400 28),(R (R Z5667 u36 36) u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2289 u100 100),Z6928,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3337⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5113 u20 20) u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6032,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u114 Z2592 114),Z7166,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3589⟩,⟨⟨Z859,Z5259,Z859,Z859⟩,⟨(R Z1949 u46 46),(R Z6328 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u53 Z2774 53) 62),(R Z7456 u80 80),(R u62 (R u53 Z2774 53) 62),(R u62 (R u53 Z2774 53) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4839 u36 36) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5509 u36 36) u100 100),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2177,Z6747,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7852,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z488,Z5018,Z488,Z488⟩,⟨(R Z1469 u61 61),Z5718,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2390 126),Z6988,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩,⟨⟨Z687,(R (R Z5139 u20 20) u84 84),Z687,Z687⟩,⟨(R u65 Z1698 65),Z6100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7240 u75 75),Z2623,Z2623⟩,Z3645⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5324,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1975,Z6416,Z1975,Z1975⟩,⟨(R u53 Z2829 53),(R Z7485 u80 80),(R u53 Z2829 53),(R u53 Z2829 53)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5337,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z6436,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u53 Z2840 53) 63),Z7558,(R u63 (R u53 Z2840 53) 63),(R u63 (R u53 Z2840 53) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4847 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z5518,Z1235,Z1235⟩,⟨(R Z2187 u122 122),(R Z6759 u75 75),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z3046 121)⟩,⟨⟨Z500,Z5048,Z500,Z500⟩,⟨Z1487,Z5750,Z1487,Z1487⟩,⟨Z2401,Z7018,Z2401,Z2401⟩,Z3425⟩,⟨⟨(R Z703 u94 94),(R (R Z5154 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z6120,Z1706,Z1706⟩,⟨Z2643,(R Z7260 u75 75),Z2643,Z2643⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4748,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5368,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6512,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2900 u64 64),Z7701,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4909 u20 20) u36 36) u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1300 28),(R (R Z5587 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2237 u75 75),Z6883,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z555,(R (R Z5074 u20 20) u84 84),Z555,Z555⟩,⟨Z1554,Z5850,Z1554,Z1554⟩,⟨(R (R Z2453 u109 109) u127 127),Z7064,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3473⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5206,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1791 u3 3),(R Z6208 u75 75),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2663,(R Z7286 u75 75),Z2663,Z2663⟩,Z3732⟩⟩,⟨⟨⟨Z141,(R (R Z4772 u36 36) u100 100),Z141,Z141⟩,⟨Z1118,Z5418,Z1118,Z1118⟩,⟨(R Z2077 u100 100),Z6632,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2935 57),Z7793,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5635,Z1378,Z1378⟩,⟨(R Z2267 u36 36),Z6900,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3317⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5095 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5988,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7127,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3546⟩,⟨⟨(R u1 Z819 1),Z5242,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6280,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u53 Z2729 53),Z7392,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4814 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1149 7),(R (R Z5452 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),Z6713,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2962 121),Z7831,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,Z4977,Z477,Z477⟩,⟨(R u28 Z1410 28),(R (R Z5678 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2294 u100 100),(R Z6939 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3357⟩,⟨⟨Z653,(R (R Z5120 u20 20) u84 84),Z653,Z653⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨(R u114 Z2605 114),(R (R Z7194 u75 75) u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3609⟩,⟨⟨(R u114 Z899 114),Z5272,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1955,Z6352,Z1955,Z1955⟩,⟨(R u62 Z2792 62),(R Z7465 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,Z5342,Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z6460,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7635,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4859,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1265 121),(R (R Z5523 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,(R Z6764 u80 80),Z2196,Z2196⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z515 u3 3),(R (R Z5058 u20 20) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1498 u94 94),Z5759,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2407 63),Z7030,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3441⟩,⟨⟨(R u7 Z710 7),(R (R Z5163 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1744 114),Z6144,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2647,(R Z7266 u75 75),Z2647,Z2647⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4754 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨Z2044,Z6532,Z2044,Z2044⟩,⟨Z2910,Z7714,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4918 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5596 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2241 u75 75),Z6887,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R Z5078 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u63 Z1560 63),Z5906,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2463,(R Z7075 u80 80),Z2463,Z2463⟩,Z3501⟩,⟨⟨Z773,Z5215,Z773,Z773⟩,⟨Z1808,(R Z6224 u75 75),Z1808,Z1808⟩,⟨Z2671,(R Z7294 u80 80),Z2671,Z2671⟩,Z3738⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z4784,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R Z1126 u94 94),Z5424,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2082 u100 100),Z6656,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2941 57),Z7812,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,Z4950,Z452,Z452⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5653 u36 36) u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2274,(R Z6910 u75 75),Z2274,Z2274⟩,Z3321⟩,⟨⟨(R u45 Z609 45),(R (R Z5102 u20 20) u84 84),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1608,Z6008,Z1608,Z1608⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7149,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3564⟩,⟨⟨(R u65 Z845 65),(R (R Z5248 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6296 u80 80),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u53 Z2738 53),(R Z7433 u80 80),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3808⟩⟩,⟨⟨⟨Z290,Z4823,Z290,Z290⟩,⟨(R Z1205 u20 20),Z5459,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2164,Z6725,Z2164,Z2164⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7843,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z481,(R (R Z4992 u36 36) u100 100),Z481,Z481⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5699 u36 36) u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),(R Z6945 u80 80),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3375⟩,⟨⟨Z658,(R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100),Z658,Z658⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z7198 u75 75) u80 80),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3619⟩,⟨⟨(R u114 Z910 114),Z5283,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1962,Z6376,Z1962,Z1962⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7471 u80 80),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4734,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u5 5),(R (R Z5353 u36 36) u100 100),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2007 71),Z6476,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7656,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4869,Z334,Z334⟩,⟨(R u121 Z1274 121),Z5537,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6857,Z2212,Z2212⟩,(R u28 Z3080 28)⟩,⟨⟨Z546,(R (R Z5062 u20 20) u84 84),Z546,Z546⟩,⟨(R u62 Z1510 62),Z5780,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z7036,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,Z3447⟩,⟨⟨(R u7 Z719 7),(R (R Z5185 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1757 114),Z6168,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2652,(R Z7272 u75 75),Z2652,Z2652⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4758 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z5385,Z1102,Z1102⟩,⟨(R Z2055 u36 36),Z6584,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2917,Z7726,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z370 71),Z4924,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z5608,Z1341,Z1341⟩,⟨Z2246,Z6892,Z2246,Z2246⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨(R u28 Z565 28),(R (R Z5085 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1574,Z5956,Z1574,Z1574⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7081 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3517⟩,⟨⟨Z780,Z5225,Z780,Z780⟩,⟨(R (R Z1816 u67 67) u100 100),Z6244,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u114 Z2693 114),Z7332,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3760⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z4788,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5431 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6676,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2954 121),Z7818,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z460,Z4955,Z460,Z460⟩,⟨(R u28 Z1395 28),(R (R Z5661 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2281,Z6918,Z2281,Z2281⟩,Z3326⟩,⟨⟨Z626,(R (R Z5108 u20 20) u84 84),Z626,Z626⟩,⟨(R u28 Z1618 28),Z6024,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2548 121),Z7158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3583⟩,⟨⟨(R u65 Z853 65),(R (R Z5255 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z6316 u80 80),Z1928,Z1928⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7443 u80 80),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4831,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1223,Z5474,Z1223,Z1223⟩,⟨Z2171,(R Z6733 u80 80),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z485,(R (R Z5000 u36 36) u100 100),Z485,Z485⟩,⟨Z1458,Z5712,Z1458,Z1458⟩,⟨(R (R u45 Z2321 45) u61 61),Z6981,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3382⟩,⟨⟨(R Z678 u46 46),(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1692 65),Z6084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z7231 u75 75),Z2619,Z2619⟩,Z3637⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5310,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1972,Z6400,Z1972,Z1972⟩,⟨(R u53 Z2826 53),(R Z7482 u80 80),(R u53 Z2826 53),(R u53 Z2826 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4739 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5360 u36 36) u100 100),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2016 71),Z6492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z7681,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4905 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5552,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6875,Z2223,Z2223⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z551,(R (R Z5068 u20 20) u84 84),Z551,Z551⟩,⟨(R u62 Z1518 62),Z5799,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2449 u109 109),(R Z7048 u75 75),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),Z5197,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z6184 u75 75),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2659,(R Z7278 u75 75),Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4765 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨Z2070,Z6604,Z2070,Z2070⟩,⟨(R Z2926 u128 128),Z7732,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5618,Z1352,Z1352⟩,⟨Z2254,Z6896,Z2254,Z2254⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨Z1591,(R Z5972 u80 80),Z1591,Z1591⟩,⟨Z2491,Z7117,Z2491,Z2491⟩,Z3524⟩,⟨⟨Z784,(R (R Z5235 u36 36) u100 100),Z784,Z784⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6264,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7377,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3789⟩⟩,⟨⟨⟨Z259,Z4794,Z259,Z259⟩,⟨(R u7 Z1143 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z6689,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),Z7826,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z470,Z4969,Z470,Z470⟩,⟨(R u28 Z1401 28),(R (R Z5669 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2290 u100 100),(R Z6932 u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3351⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R (R Z5115 u20 20) u36 36) u84 84) u100 100),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6036 u75 75),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2593 114),Z7167,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3591⟩,⟨⟨Z864,Z5261,Z864,Z864⟩,⟨(R Z1950 u46 46),(R Z6332 u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u53 Z2780 53) 62),(R Z7457 u80 80),(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4840 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5510,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2180,(R Z6748 u75 75),Z2180,Z2180⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z489,Z5019,Z489,Z489⟩,⟨(R Z1470 u61 61),Z5735,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2391 126),Z6991,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3388⟩,⟨⟨Z696,(R (R Z5143 u20 20) u84 84),Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z6104 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,(R Z7241 u75 75),Z2626,Z2626⟩,Z3647⟩,⟨⟨(R Z943 u3 3),Z5327,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1976,Z6420,Z1976,Z1976⟩,⟨(R u63 Z2830 63),(R Z7487 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5338,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1987 7),Z6440,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2842 63),Z7562,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4849,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u122 122),(R Z6760 u75 75),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z3047 121)⟩,⟨⟨Z503,Z5049,Z503,Z503⟩,⟨(R Z1495 u94 94),Z5754,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u45 Z2402 45),Z7021,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3427⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5155 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1712,Z6124,Z1712,Z1712⟩,⟨Z2644,(R Z7261 u75 75),Z2644,Z2644⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,Z5371,Z1078,Z1078⟩,⟨(R u71 Z2023 71),Z6516,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2902 u64 64),Z7705,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4911 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),(R (R Z5588 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2238 u75 75),(R Z6884 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z5075 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1555,Z5866,Z1555,Z1555⟩,⟨Z2454,(R Z7068 u80 80),Z2454,Z2454⟩,Z3488⟩,⟨⟨Z762,(R (R Z5210 u36 36) u100 100),Z762,Z762⟩,⟨Z1802,(R Z6212 u75 75),Z1802,Z1802⟩,⟨Z2664,(R Z7287 u75 75),Z2664,Z2664⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4773,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1121,(R (R Z5419 u36 36) u100 100),Z1121,Z1121⟩,⟨(R Z2078 u100 100),Z6636,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2936 57),Z7802,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4945,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5636,Z1385,Z1385⟩,⟨Z2269,(R (R Z6902 u75 75) u80 80),Z2269,Z2269⟩,Z3318⟩,⟨⟨Z599,(R (R Z5097 u20 20) u84 84),Z599,Z599⟩,⟨(R (R Z1605 u87 87) u127 127),Z5996,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7145,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3547⟩,⟨⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6284,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u53 Z2731 53),Z7393,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩⟩,⟨⟨⟨Z287,Z4815,Z287,Z287⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z6715,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2963 121),Z7832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,(R (R Z4979 u36 36) u100 100),Z478,Z478⟩,⟨(R u28 Z1413 28),(R (R Z5688 u36 36) u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u45 Z2306 45),(R Z6941 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3359⟩,⟨⟨Z654,(R (R Z5122 u20 20) u84 84),Z654,Z654⟩,⟨(R u1 Z1663 1),Z6056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z7195 u75 75) u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3610⟩,⟨⟨Z907,Z5274,Z907,Z907⟩,⟨Z1957,Z6356,Z1957,Z1957⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7467 u80 80),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3885,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u53 Z1027 53),Z5345,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u7 Z1995 7),Z6464,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2874 u87 87) u117 117),Z7636,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4863,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R (R Z5529 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6780 u80 80),Z2198,Z2198⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z517 u3 3),(R (R Z5059 u20 20) u84 84),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u62 Z1504 62),Z5769,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2408,Z7031,Z2408,Z2408⟩,Z3443⟩,⟨⟨(R u7 Z713 7),(R (R Z5173 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1746 114),Z6148,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2648,(R Z7267 u75 75),Z2648,Z2648⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4755 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,Z5379,Z1089,Z1089⟩,⟨(R Z2052 u36 36),Z6572,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2911,Z7717,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4919 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5598,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,(R u126 Z3197 126)⟩,⟨⟨(R u28 Z562 28),(R (R Z5079 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u63 Z1563 63),Z5930,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2472,(R Z7077 u80 80),Z2472,Z2472⟩,Z3503⟩,⟨⟨Z774,Z5219,Z774,Z774⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z6232 u75 75),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),(R Z7300 u80 80),(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z4785,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R Z1127 u94 94),Z5426,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z7813,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,Z4952,Z453,Z453⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5654 u36 36) u100 100),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2275,(R Z6911 u75 75),Z2275,Z2275⟩,Z3322⟩,⟨⟨(R u45 Z615 45),(R (R (R (R Z5103 u20 20) u36 36) u84 84) u100 100),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u28 Z1611 28),Z6012,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7151,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3566⟩,⟨⟨(R u65 Z847 65),(R (R Z5249 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z6300 u80 80),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7436 u80 80),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨Z291,(R (R Z4826 u36 36) u100 100),Z291,Z291⟩,⟨Z1206,Z5462,Z1206,Z1206⟩,⟨Z2166,Z6726,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7844,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z482,(R (R Z4993 u36 36) u100 100),Z482,Z482⟩,⟨Z1447,(R (R Z5700 u36 36) u100 100),Z1447,Z1447⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z6955,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3376⟩,⟨⟨Z663,(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100),Z663,Z663⟩,⟨(R u1 Z1674 1),Z6072,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z7199 u75 75) u80 80),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3620⟩,⟨⟨(R Z911 u84 84),Z5295,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1963,Z6380,Z1963,Z1963⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7473 u80 80),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z5354 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z6477,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z7668,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4871,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5544,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6858,Z2216,Z2216⟩,(R u28 Z3091 28)⟩,⟨⟨Z547,(R (R Z5063 u20 20) u84 84),Z547,Z547⟩,⟨(R u62 Z1513 62),Z5781,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2432,(R (R Z7038 u75 75) u80 80),Z2432,Z2432⟩,Z3451⟩,⟨⟨(R u7 Z720 7),(R (R Z5190 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1758 114),(R Z6172 u75 75),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2655,(R Z7273 u75 75),Z2655,Z2655⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4759 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5387,Z1103,Z1103⟩,⟨Z2058,Z6588,Z2058,Z2058⟩,⟨Z2920,Z7727,Z2920,Z2920⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4925 u36 36) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1346 28),Z5610,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,Z6893,Z2248,Z2248⟩,(R u63 Z3229 63)⟩,⟨⟨(R u28 Z566 28),(R (R Z5086 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1580,Z5960,Z1580,Z1580⟩,⟨Z2481,Z7094,Z2481,Z2481⟩,Z3519⟩,⟨⟨Z781,Z5228,Z781,Z781⟩,⟨(R Z1817 u67 67),Z6248,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u114 Z2694 114),Z7336,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3761⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z4789,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),Z5438,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z6680,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z7820,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,Z4966,Z461,Z461⟩,⟨(R u28 Z1397 28),(R (R Z5663 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2284,Z6919,Z2284,Z2284⟩,Z3328⟩,⟨⟨Z631,(R (R Z5110 u20 20) u84 84),Z631,Z631⟩,⟨(R u28 Z1623 28),Z6028,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u114 Z2589 114),Z7163,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3585⟩,⟨⟨(R u65 Z854 65),(R (R Z5256 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z6320 u80 80),Z1931,Z1931⟩,⟨(R (R u53 Z2745 53) u61 61),(R Z7453 u80 80),(R (R u53 Z2745 53) u61 61),(R (R u53 Z2745 53) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4836,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1224,Z5491,Z1224,Z1224⟩,⟨Z2173,Z6743,Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z7849,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨Z1459,Z5714,Z1459,Z1459⟩,⟨(R u126 Z2386 126),Z6984,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨Z683,(R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100),Z683,Z683⟩,⟨(R u65 Z1694 65),Z6085,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z7237 u75 75),Z2620,Z2620⟩,Z3642⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5315 u36 36) u100 100),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1973,Z6404,Z1973,Z1973⟩,⟨(R u63 (R u53 Z2827 53) 63),(R Z7483 u80 80),(R u63 (R u53 Z2827 53) 63),(R u63 (R u53 Z2827 53) 63)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z4740,Z35,Z35⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5361 u36 36) u100 100),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z6500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2890,Z7682,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4906 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,Z5567,Z1288,Z1288⟩,⟨Z2226,Z6877,Z2226,Z2226⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z552 28),(R (R Z5070 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1519 62),Z5800,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7052 u75 75),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3470⟩,⟨⟨(R u71 Z745 71),Z5198,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z6188 u75 75),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2660,(R Z7282 u75 75),Z2660,Z2660⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4766 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,Z5409,Z1109,Z1109⟩,⟨Z2071,Z6612,Z2071,Z2071⟩,⟨(R Z2928 u128 128),Z7777,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4938,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z5620,Z1353,Z1353⟩,⟨Z2255,Z6897,Z2255,Z2255⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R (R Z5091 u20 20) u84 84),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R Z1600 u87 87),Z5976,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2501 u128 128),Z7120,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3531⟩,⟨⟨Z811,Z5236,Z811,Z811⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6268,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2720 53),Z7378,(R u53 Z2720 53),(R u53 Z2720 53)⟩,Z3795⟩⟩,⟨⟨⟨Z267,Z4796,Z267,Z267⟩,⟨(R u7 Z1145 7),(R (R Z5445 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z6692,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),Z7827,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,Z4970,Z472,Z472⟩,⟨(R u28 Z1404 28),(R (R Z5670 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2291,(R Z6933 u80 80),Z2291,Z2291⟩,Z3352⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5116 u20 20) u84 84),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6040,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2598 114),(R Z7183 u75 75),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3593⟩,⟨⟨(R Z885 u20 20),Z5263,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,(R Z6336 u80 80),Z1951,Z1951⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7461 u80 80),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4842 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5511,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2183 u122 122),(R (R Z6749 u75 75) u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z490,Z5024,Z490,Z490⟩,⟨(R Z1472 u61 61),Z5736,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2393 126),Z7012,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3390⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5145 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),Z6108,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2631,(R Z7243 u75 75),Z2631,Z2631⟩,Z3649⟩,⟨⟨Z958,(R (R Z5328 u36 36) u100 100),Z958,Z958⟩,⟨Z1977,Z6424,Z1977,Z1977⟩,⟨(R u63 (R u53 Z2836 53) 63),Z7508,(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5340 u36 36) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1990 7),Z6448,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z7627,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),Z4850,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R Z5521 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z6761 u75 75),Z2189,Z2189⟩,(R u121 Z3048 121)⟩,⟨⟨Z512,Z5054,Z512,Z512⟩,⟨(R Z1496 u94 94),Z5756,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z7024,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,Z3428⟩,⟨⟨Z705,(R (R Z5160 u20 20) u84 84),Z705,Z705⟩,⟨(R (R Z1735 u36 36) u50 50),Z6128,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2645,(R Z7264 u75 75),Z2645,Z2645⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4751 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5373,Z1079,Z1079⟩,⟨Z2024,Z6524,Z2024,Z2024⟩,⟨(R Z2904 u64 64),Z7708,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4912 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1313,(R (R Z5591 u36 36) u100 100),Z1313,Z1313⟩,⟨(R Z2239 u75 75),Z6885,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u62 Z3190 62)⟩,⟨⟨Z557,(R (R (R (R Z5076 u20 20) u36 36) u84 84) u100 100),Z557,Z557⟩,⟨(R u63 Z1557 63),Z5890,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,(R Z7069 u80 80),Z2459,Z2459⟩,Z3489⟩,⟨⟨Z770,Z5211,Z770,Z770⟩,⟨Z1803,(R Z6216 u75 75),Z1803,Z1803⟩,⟨Z2665,(R Z7289 u75 75),Z2665,Z2665⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4777,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R Z1123 u94 94),Z5420,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u100 100),Z6644,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2939 57),Z7809,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z436 u75 75),Z4947,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5644,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2271,(R Z6906 u75 75),Z2271,Z2271⟩,Z3319⟩,⟨⟨(R u45 Z603 45),(R (R Z5099 u20 20) u84 84),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨Z2507,Z7146,Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6288,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u53 Z2732 53),(R Z7410 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3805⟩⟩,⟨⟨⟨Z288,Z4816,Z288,Z288⟩,⟨Z1197,Z5455,Z1197,Z1197⟩,⟨(R Z2161 u46 46),(R Z6716 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7834,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z479,Z4981,Z479,Z479⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5690 u36 36) u100 100),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u45 Z2310 45),(R Z6942 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3372⟩,⟨⟨Z655,(R (R Z5124 u20 20) u84 84),Z655,Z655⟩,⟨(R u1 Z1666 1),Z6057,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z7196 u75 75) u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3611⟩,⟨⟨(R u114 Z908 114),Z5275,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1959,Z6360,Z1959,Z1959⟩,⟨(R u126 Z2812 126),(R Z7469 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5350,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u7 Z1996 7),Z6468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7638,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4865,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R Z5530 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,(R Z6789 u80 80),Z2200,Z2200⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z518 u3 3),(R (R Z5060 u20 20) u84 84),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u62 Z1507 62),Z5771,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2411 63),Z7032,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3445⟩,⟨⟨(R u7 Z714 7),(R (R Z5176 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1755 114),Z6152,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2649,(R Z7269 u75 75),Z2649,Z2649⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z5380,Z1098,Z1098⟩,⟨(R Z2053 u36 36),Z6576,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2914,Z7719,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),Z4921,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5601,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2243,Z6889,Z2243,Z2243⟩,(R u126 Z3198 126)⟩,⟨⟨(R u28 Z563 28),(R (R Z5081 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u63 Z1566 63),Z5942,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7078 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z777,Z5222,Z777,Z777⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6236 u80 80),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7302 u80 80),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4786,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1128 u94 94),Z5428,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z6664,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z7814,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,Z4953,Z456,Z456⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5656 u36 36) u100 100),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2278,(R Z6912 u75 75),Z2278,Z2278⟩,Z3323⟩,⟨⟨(R u45 Z618 45),(R (R Z5105 u20 20) u84 84),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u28 Z1612 28),Z6016,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7153,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R (R Z5251 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z6304 u80 80),Z1924,Z1924⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7437 u80 80),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨Z292,Z4828,Z292,Z292⟩,⟨(R Z1207 u20 20),Z5466,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2167,(R Z6731 u75 75),Z2167,Z2167⟩,⟨Z3018,Z7845,Z3018,Z3018⟩⟩,⟨⟨Z483,(R (R Z4995 u36 36) u100 100),Z483,Z483⟩,⟨Z1449,(R (R Z5705 u36 36) u100 100),Z1449,Z1449⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z6971,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3378⟩,⟨⟨(R Z675 u46 46),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1675 1),Z6076,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R (R Z7201 u75 75) u80 80),Z2613,Z2613⟩,Z3632⟩,⟨⟨Z917,Z5296,Z917,Z917⟩,⟨Z1968,Z6384,Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R Z7479 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5356 u36 36) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u71 Z2012 71),Z6480,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2884,Z7669,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z336 7),Z4901,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z5546,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,Z6869,Z2217,Z2217⟩,(R Z3092 u64 64)⟩,⟨⟨Z548,(R (R Z5064 u20 20) u84 84),Z548,Z548⟩,⟨(R u62 Z1515 62),Z5786,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,(R Z7042 u75 75),Z2434,Z2434⟩,Z3456⟩,⟨⟨(R u7 Z722 7),Z5194,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),(R (R Z6176 u75 75) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,(R Z7274 u75 75),Z2657,Z2657⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4761 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨Z2059,Z6592,Z2059,Z2059⟩,⟨Z2923,Z7728,Z2923,Z2923⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R u28 Z1347 28),Z5612,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,Z6894,Z2249,Z2249⟩,(R u63 Z3230 63)⟩,⟨⟨Z587,(R (R Z5088 u20 20) u84 84),Z587,Z587⟩,⟨Z1582,(R Z5964 u75 75),Z1582,Z1582⟩,⟨Z2482,Z7107,Z2482,Z2482⟩,Z3521⟩,⟨⟨Z782,Z5232,Z782,Z782⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨Z2697,Z7346,Z2697,Z2697⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z4790,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1139 7),Z5441,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6684,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7823,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,(R (R Z4967 u36 36) u100 100),Z467,Z467⟩,⟨(R u28 Z1398 28),(R (R Z5665 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2287,Z6926,Z2287,Z2287⟩,Z3335⟩,⟨⟨(R Z646 u69 69),(R (R Z5112 u20 20) u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1630 u64 64),Z6029,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u114 Z2590 114),Z7164,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3586⟩,⟨⟨(R u65 Z856 65),Z5258,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z6324 u80 80),Z1937,Z1937⟩,⟨Z2772,(R Z7454 u80 80),Z2772,Z2772⟩,Z3831⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4838 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1228,Z5492,Z1228,Z1228⟩,⟨Z2175,Z6744,Z2175,Z2175⟩,⟨(R u57 Z3022 57),Z7851,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z487,Z5016,Z487,Z487⟩,⟨Z1461,Z5715,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6985,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3385⟩,⟨⟨Z685,(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100),Z685,Z685⟩,⟨(R u65 Z1695 65),Z6092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2621,(R Z7239 u75 75),Z2621,Z2621⟩,Z3644⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5320,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1974,Z6408,Z1974,Z1974⟩,⟨(R u53 Z2828 53),(R Z7484 u80 80),(R u53 Z2828 53),(R u53 Z2828 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5363,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2019 71),Z6504,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,Z7683,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4907 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1291 28),Z5570,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2232,Z6878,Z2232,Z2232⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z553,(R (R Z5071 u20 20) u84 84),Z553,Z553⟩,⟨(R u62 Z1520 62),Z5844,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7054,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3471⟩,⟨⟨(R u71 Z746 71),Z5201,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z6192 u75 75),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2661,(R Z7283 u75 75),Z2661,Z2661⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4770,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5410,Z1114,Z1114⟩,⟨Z2072,Z6620,Z2072,Z2072⟩,⟨(R Z2929 u128 128),Z7791,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4939,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5623,Z1358,Z1358⟩,⟨Z2258,Z6898,Z2258,Z2258⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5092 u20 20) u84 84),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5980,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7121,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3534⟩,⟨⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6272,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2722 53),Z7382,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3799⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4797,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1146 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u109 109),Z6700,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2960 121),Z7828,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,Z4972,Z473,Z473⟩,⟨(R u28 Z1406 28),(R (R Z5673 u36 36) u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2292 u100 100),(R Z6935 u80 80),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3353⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5117 u20 20) u84 84),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6044 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u114 Z2599 114),(R (R Z7190 u75 75) u80 80),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3594⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5265,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1952,(R Z6340 u80 80),Z1952,Z1952⟩,⟨(R u62 Z2786 62),(R Z7463 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4844 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u87 87),Z5512,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2185 u122 122),(R Z6752 u75 75),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨Z491,Z5037,Z491,Z491⟩,⟨Z1484,Z5744,Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z7015,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3413⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5146 u20 20) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z6112 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7244 u75 75),Z2632,Z2632⟩,Z3651⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5330,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1981 7),Z6428,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u53 Z2837 53),Z7518,(R u53 Z2837 53),(R u53 Z2837 53)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42935 ok42935)
