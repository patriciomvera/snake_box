import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s42290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 972888577166475338) (lf 90117)) (node (lf 123156108132508) (lf 1080949679992815644) (lf 123156108132508) (lf 123156108132508)) (node (lf 98531217821735768159698950) (lf 131955086458956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 138000521297968) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80999653353768227677749252) (lf 98965107064884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 9150620980841263448104) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198023) (lf 1117004865827848268) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 5534689831825006821388) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220629) (lf 954857684640038936) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 123157382692916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571222) (lf 8855473106447699329120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974943) (lf 693636811356061718) (lf 974943) (lf 974943))) (node (node (lf 102814874558611) (lf 1080989262411497496) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 8412670160794827784246) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340830) (lf 137998642053140) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260715) (lf 8191210140623480274976) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 15369314467) (lf 9150359772062875484200) (lf 15369314467) (lf 15369314467)) (node (lf 13289160840) (lf 136353804124246) (lf 13289160840) (lf 13289160840)) (node (lf 7315742821) (lf 1130522267282505802) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 868363) (lf 253963) (lf 253963)) (node (lf 102266259734699) (lf 125355869110316) (lf 102266259734699) (lf 102266259734699)) (node (lf 6107586579) (lf 9150593983432754987092) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 7453160222693544607756) (lf 2007269) (lf 2007269))) (node (node (lf 954862087049461892) (lf 954863182198259736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309031) (lf 8265105214304626065460) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 137998776573974) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 8855211860285916020764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015844192430) (lf 8855473083357955145782) (lf 105015844192430) (lf 105015844192430)) (node (lf 1153045214564942040) (lf 1130496975293464602) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 792724800862027814) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284316078212) (lf 9150422822457658785832) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 113263389532354) (lf 15435907174) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584178279) (lf 7010429355525432049672) (lf 7584178279) (lf 7584178279))) (node (node (lf 1695919) (lf 7114276871) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 954857686116761644) (lf 1433647) (lf 1433647)) (node (lf 121510599237843) (lf 8412724221582542372950) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 855760900383555596) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 737304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120623157) (lf 8486529193584326639668) (lf 8120623157) (lf 8120623157)) (node (lf 12765570287955624935450) (lf 1130500272620437512) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 972859988790345750) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 7822257242551085383708) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8412634134196832010298) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264581) (lf 137999447359520) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293511) (lf 909823887121399856) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666230281) (lf 1105944) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 8855392010868080934952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990904631520952460) (lf 1008918473160212556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161841) (lf 6494001586253917896712) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805715081) (lf 85769020735512) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1035922479409578028) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1035951066443415642) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 761917) (lf 7010456383720266088468) (lf 761917) (lf 761917))) (node (node (lf 5972893717) (lf 117653784674328) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7969903251635556663322) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 918820091930968092) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 1026922976736215098) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 855777395541000234) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 909831585313407038) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286727) (lf 3424613) (lf 999917871512141912) (lf 286727)) (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 14430101703) (lf 123159530176596) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860028456) (lf 138001460625470) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 112711552868493) (lf 12483354682) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747504683) (lf 98967589650476) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192781) (lf 963886875604074580) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 6272559594774731063308) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 1080958476085461016) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 9150666047623862812768) (lf 1777753) (lf 1777753)) (node (lf 210014640521278) (lf 7010483406417541988374) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 102265185861787) (lf 1117019159478976536) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107373) (lf 1008906378532306998) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7453376406470775062560) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 12148121769) (lf 6863008542915004121128) (lf 12148121769) (lf 12148121769)) (node (lf 1663051) (lf 868442) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 138003205521488) (lf 7584194637) (lf 7584194637))) (node (node (lf 647199) (lf 16644104312) (lf 647199) (lf 647199)) (node (lf 33538393350187) (lf 136350985551916) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134467) (lf 9150611997831264501844) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 7010456379322219577356) (lf 991351) (lf 991351))) (node (node (lf 47830836387863) (lf 100062672109592) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 9150548929844295155764) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 138000521404464) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 7305766419586253045782) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 810733700873879580) (lf 88521223397517) (lf 88521223397517)) (node (lf 860289795624386718) (lf 9150666024534118629430) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214430691488) (lf 1130512368456482842) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195197) (lf 7969849217236121141290) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 11275026472) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 16643981418) (lf 1679437) (lf 1679437)) (node (lf 925799) (lf 6493929528659879837704) (lf 925799) (lf 925799))) (node (node (lf 2214731789) (lf 1117015860944044043) (lf 2214731789) (lf 2214731789)) (node (lf 401455) (lf 9150548925446248644652) (lf 401455) (lf 401455)) (node (lf 121510599237781) (lf 9150593984532266614870) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 868376) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557105689) (lf 8855473082258443518004) (lf 3557105689) (lf 3557105689)) (node (lf 6510321755) (lf 137997836746760) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 7010483408616565243930) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 954865382698156090) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418583777348) (lf 1130496976098770982) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3342667) (lf 999895880608383024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061028098951421958) (lf 126452897726488) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288670247) (lf 8855401018067335692328) (lf 3288670247) (lf 3288670247)) (node (lf 1062970472097415308) (lf 8412724216084984234060) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663525040) (lf 7305703361494888349704) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1204243) (lf 11274616856) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 9150666019036560490540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 1080989262411497562) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056413) (lf 7969714097152671875092) (lf 2056413) (lf 2056413))) (node (node (lf 5972893705) (lf 117654858416152) (lf 5972893705) (lf 5972893705)) (node (lf 11584825526706189451290) (lf 126456051843126) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 972862188887408666) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 918820093004709916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 8855473085556978401338) (lf 14295801989) (lf 14295801989)) (node (lf 1108012517094375590) (lf 1130514568553513002) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490135) (lf 8191327250706466537534) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 1080949679992946716) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 131955623329876) (lf 127008023109831) (lf 127008023109831)) (node (lf 59930564976683) (lf 138001460822078) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 774704907479523460) (lf 14362402902) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 1026937269984641108) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056403) (lf 7305577262904345001996) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 954862082686615576) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8412634130898297126964) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1117018059967381604) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303889133792) (lf 8191075027137100775446) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 18143888236565) (lf 92369446043676) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 1008906379203444790) (lf 12684992669) (lf 12684992669)) (node (lf 53332555800657) (lf 1130512368188047382) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326257) (lf 891800694129475616) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 15369412777) (lf 8412535045109425029160) (lf 15369412777) (lf 15369412777)) (node (lf 58829979607107) (lf 126458870415456) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 138003608305758) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 963886877550231636) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651596) (lf 8412634126500250615852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972369477) (lf 1080980466318524500) (lf 48933972369477) (lf 48933972369477)) (node (lf 974951) (lf 7010483400919983849484) (lf 974951) (lf 974951))) (node (node (lf 84023517546404981246148614) (lf 954865381221548056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 98963160776756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570708) (lf 138003608412254) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 855766399552307222) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 810733701947621404) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 12482986042) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 137999044902938) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 999892582073499690) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 11275157544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 8412670172889455689804) (lf 44535388921869) (lf 44535388921869)) (node (lf 876647) (lf 675614717875765256) (lf 876647) (lf 876647))) (node (node (lf 3288473609) (lf 756690501989793816) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1080958476085837868) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 9150611998930776129622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956299993) (lf 972854491232206860) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 48930482233367) (lf 1117004865827602456) (lf 48930482233367) (lf 48930482233367)) (node (lf 1405189058061565992) (lf 102266795671606) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6510321749) (lf 666609718516678668) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 7969714100451206758426) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 9150548933142830039098) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 1103490771497566246) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 8191237178713918963774) (lf 3244369) (lf 3244369)))) (node (node (node (lf 756683911430455428) (lf 1080956277062172679) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046766631) (lf 1080956277062582312) (lf 7046766631) (lf 7046766631)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 140753663525040) (lf 8191210127429340741640) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 3422773267) (lf 1008898681950502936) (lf 3422773267) (lf 3422773267)) (node (lf 97318524526761) (lf 102266661453876) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 1117019159478976602) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105565) (lf 7969876226739257507860) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 131948912263192) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 7822338321638029361206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338079) (lf 1130488178797658132) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 7305703374689027883040) (lf 3211559) (lf 3211559))) (node (node (lf 53328528744465) (lf 8486457122796149047324) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311429) (lf 9150666026733141884986) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 138000118644778) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 909834883848290372) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 94569274638376) (lf 15235080355) (lf 15235080355)) (node (lf 14564253833) (lf 125358687682646) (lf 14564253833) (lf 14564253833)) (node (lf 58830516477995) (lf 138001997496390) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 918828892453707908) (lf 15436144742) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 117110136283269) (lf 1035926877187244056) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058197) (lf 8486457135990288580660) (lf 12685058197) (lf 12685058197)) (node (lf 53332287332377) (lf 9150666050922397696102) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 8191102048734865047574) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 9150341751067296202780) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1026920777712959542) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600452128) (lf 1130525562327777302) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522869) (lf 87967910199328) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 15369347205) (lf 837761895707918376) (lf 15369347205) (lf 15369347205)) (node (lf 99740291233317385788735498) (lf 126459138850916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 630578719991365640) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 1008923970718318603) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 1035945568885227606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 720652913172807692) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1116994970222805016) (lf 118209782145171) (lf 118209782145171)) (node (lf 135252212498582) (lf 8486511179185817124916) (lf 135252212498582) (lf 135252212498582)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 891795194960723990) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615939724) (lf 8264961085922410414108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13356277955) (lf 12483117114) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 855771897982861344) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 882802289357127728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 8265060171711282511912) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 9150539935839179931724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 843855) (lf 7010483398720960593928) (lf 843855) (lf 843855))) (node (node (lf 5436219409) (lf 918820090991050776) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 1080981565830152278) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754200461528) (lf 5903633724897170210836) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 18143619751945) (lf 1035944469373550616) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638710399003) (lf 8486340043499488362550) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820701) (lf 1130488178260787212) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 792718202181648410) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 131951865233436) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 1080966172667232314) (lf 15369543875) (lf 15369543875)) (node (lf 7986798663) (lf 1130522264866586662) (lf 7986798663) (lf 7986798663)) (node (lf 3391829) (lf 891817186803892286) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 12080021511) (lf 614411) (lf 614411)) (node (lf 57727649128457) (lf 8855464068462118993960) (lf 57727649128457) (lf 57727649128457)) (node (lf 647243) (lf 1035940071595622476) (lf 647243) (lf 647243)) (node (lf 974899) (lf 7969903241739952013320) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1116985074618007576) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 112162266251316) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 1026943867457142880) (lf 135804653068487) (lf 135804653068487)) (node (lf 1941725) (lf 972858889278717972) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 123152416636952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124085) (lf 8486421108292781178934) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 1130500273425743892) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326247) (lf 792721502327144480) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954589) (lf 9150548916650155622428) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 123158993305676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 1130514568956166192) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375457) (lf 972886378143219782) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 999917870841004112) (lf 155653)) (node (lf 1008894837821505680) (lf 8412724189696705167388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893165251) (lf 136353133035596) (lf 13893165251) (lf 13893165251)) (node (lf 13282196226605860044900) (lf 1130511271360757822) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81000833945388945089052676) (lf 1080962875676033076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653513) (lf 1080956277062713384) (lf 11879653513) (lf 11879653513)) (node (lf 14966972619) (lf 9150666036628746534988) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 94564040146968) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 9150621011627589025888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974911) (lf 7969687076654419230742) (lf 974911) (lf 974911))) (node (node (lf 102815008776339) (lf 1117018059967332376) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094009373) (lf 954863183674900534) (lf 4094009373) (lf 4094009373)) (node (lf 123160269275294) (lf 1130525562193559572) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440941) (lf 855771897110446112) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 12148121763) (lf 98967321215016) (lf 12148121763) (lf 12148121763)) (node (lf 118760544960648) (lf 15033172058) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742797) (lf 999910175803162698) (lf 7315742797) (lf 7315742797))) (node (node (lf 385035) (lf 16107044871) (lf 385035) (lf 385035)) (node (lf 102266125508770) (lf 126455380754476) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430150867) (lf 8486529211176512684116) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 675616915288408076) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957683957892) (lf 1008906378532012056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309015) (lf 8412679166894570913844) (lf 4228309015) (lf 4228309015)) (node (lf 136903762043093) (lf 137999045009434) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 792716003158392854) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 9150359765465805717532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015844192414) (lf 9150620988537844842550) (lf 105015844192414) (lf 105015844192414)) (node (lf 1013431976714764448) (lf 1130500273828397082) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682362589316) (lf 112161460944936) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 13826097355) (lf 131956831289446) (lf 13826097355) (lf 13826097355)) (node (lf 925803) (lf 7969660047360073564168) (lf 925803) (lf 925803))) (node (node (lf 927837191354318982) (lf 136348502523994) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 8855392013067104190508) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 8486511197877514797142) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7969849200743446724620) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386419851398) (lf 15033171992) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691323417) (lf 1026919678201331764) (lf 3691323417) (lf 3691323417)) (node (lf 12765561280206010400794) (lf 1130507969201946632) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 82470352060438) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 837755299711893532) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1130522264463933472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342663) (lf 7969903263730184568880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 196619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 9150539916047970631720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062962225558880396) (lf 1026932871938129996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7583965233) (lf 7969741112153366380552) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879456905) (lf 1080949679992307736) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 123152416637018) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711431637323710524) (lf 7969687075554907602964) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214797321) (lf 1008923970718318616) (lf 2214797321) (lf 2214797321)) (node (lf 32439015923739) (lf 12214550582) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 972862187813601306) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 8265060165114212745244) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 8855464078357723643962) (lf 15369609413) (lf 15369609413)) (node (lf 135255434215622) (lf 1130507971483648042) (lf 135255434215622) (lf 135255434215622)) (node (lf 3359063) (lf 972881979022901310) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 125358553464916) (lf 15503843527) (lf 15503843527)) (node (lf 7315742819) (lf 1130522266477199422) (lf 7315742819) (lf 7315742819))) (node (node (lf 112710479093893) (lf 102261695397895) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827026571307) (lf 100067101294636) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843418129) (lf 8855401042256591503444) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 1116987273641295896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8855473108646722584676) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018097) (lf 7305631311597431685142) (lf 17249018097) (lf 17249018097))) (node (node (lf 102265051635858) (lf 131948912394264) (lf 102265051635858) (lf 102265051635858)) (node (lf 12685107357) (lf 1035927976699183158) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 1130496975025029142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 891800692518862880) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 11611218053) (lf 100066832859176) (lf 11611218053) (lf 11611218053)) (node (lf 50032947060803) (lf 16107044954) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194605) (lf 138003608223824) (lf 7584194605) (lf 7584194605))) (node (node (lf 647215) (lf 16643981323) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1035944469642133588) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 1080963973643681816) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 1008905279020679220) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 138001460928574) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 855766397941694486) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 8264952078723155656732) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 112162668904506) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 8191210146121038413866) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 123156577386536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 136355548954736) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584145455) (lf 7010438362724686807048) (lf 7584145455) (lf 7584145455))) (node (node (lf 3288473613) (lf 1080990361923141643) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 1026915279752085548) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 8486529212276024311894) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147497) (lf 891789697402585100) (lf 8121147497) (lf 8121147497))) (node (node (lf 1677910037) (lf 16107044888) (lf 1677910037) (lf 1677910037)) (node (lf 8120606761) (lf 1080962874132480052) (lf 8120606761) (lf 8120606761)) (node (lf 6241869909) (lf 1130522262853320712) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 7231844337501482516506) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 9150539925943575281722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 1130500274633703462) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 972874283515314224) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9731907717) (lf 10470088732) (lf 9731907717) (lf 9731907717)) (node (lf 26940786663433) (lf 9150548923247225389096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8486511192379956658252) (lf 1695823) (lf 1695823)) (node (lf 16175169712) (lf 7969786148149640167432) (lf 16175169712) (lf 16175169712))) (node (node (lf 1543675923) (lf 954855485616750616) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 100067638165556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 1117018059967332442) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056381) (lf 8191075026037589147668) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 1080981565829988376) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 12214681654) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 137998105182220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293473) (lf 765699904562872352) (lf 3293473) (lf 3293473))) (node (node (lf 1318945) (lf 9150503880653881835548) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 9150620990736868098106) (lf 15369543813) (lf 15369543813)) (node (lf 135255433986214) (lf 138000118448170) (lf 135255433986214) (lf 135255433986214)) (node (lf 3359067) (lf 972881980096708670) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 1400995) (lf 1116978477548781596) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 136353669906516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181459531) (lf 1130512371275055172) (lf 7181459531) (lf 7181459531))) (node (node (lf 918820095555379332) (lf 1106010) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884532267570048622602) (lf 837764095804915756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771728) (lf 1035944469373599828) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 963869282075574296) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187605) (lf 8486421107193269551156) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348761) (lf 9150666049822886068324) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 720658410730946582) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 7527028272577902870556) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1130514567211335702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309875) (lf 909815091028377632) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 15369314437) (lf 8486322021404397453352) (lf 15369314437) (lf 15369314437)) (node (lf 99739700883462732043010058) (lf 15033253984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 5460866824533992112136) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 11068532865973856059404) (lf 8486421102795223040044) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 46734814781461) (lf 1117009263874359380) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 7305631306099873546252) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279848181766) (lf 963872580610506776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104465886920854) (lf 1080962874132348980) (lf 104465886920854) (lf 104465886920854)) (node (lf 52233044189259) (lf 1130480481410842632) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 7453367393773962166294) (lf 3260685) (lf 3260685))) (node (node (lf 6936696433977169445004) (lf 100066027552796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5570617411) (lf 123157785346106) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 1130494776672829472) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 8191327239711350259754) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 131952670539816) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 8486457149184428113996) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181492303) (lf 5903651732698609958920) (lf 7181492303) (lf 7181492303))) (node (node (lf 5435957257) (lf 774704900767711256) (lf 5435957257) (lf 5435957257)) (node (lf 385063) (lf 8412724198492798189612) (lf 385063) (lf 385063)) (node (lf 9003002017000365523092) (lf 1035945569153761366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284696) (lf 76972793921548) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677910025) (lf 963886874261880856) (lf 1677910025) (lf 1677910025)) (node (lf 1405189058061467672) (lf 7527109351664846848054) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6510321741) (lf 1103463281961631756) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 8191075029336124031002) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 125354795368476) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 1008908577555562554) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567)) (node (lf 3293521) (lf 882809987549134910) (lf 3293521) (lf 3293521)))) (node (node (node (lf 106507) (lf 1080956277062172683) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 1116985074618417192) (lf 57727112241161) (lf 57727112241161)) (node (lf 663631) (lf 1026932872340865100) (lf 663631) (lf 663631)) (node (lf 974965) (lf 7453367386077380771848) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 1035920280117379096) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 7822257255745224917044) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 131948912394330) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105533) (lf 7969885233938512265236) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 136347495645208) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486385306) (lf 918834385582129206) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6376087639) (lf 1130491477332590612) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 7453277327278972731424) (lf 3227943) (lf 3227943))) (node (node (lf 10625473221738958618640) (lf 954848890023739420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172895966150788) (lf 116561923440716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1130507971886301232) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 909835981749305414) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 7527046293573482151976) (lf 15235113123) (lf 15235113123)) (node (lf 14564237449) (lf 126458199326806) (lf 14564237449) (lf 14564237449)) (node (lf 13355929156955920744490) (lf 1130525565549002822) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 139271) (lf 15435874315) (lf 139271) (lf 139271)) (node (lf 102816082649251) (lf 117659287601196) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 666609717644263436) (lf 958549) (lf 958549))) (node (node (lf 810733704834072708) (lf 98963160465432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134153036538004) (lf 954862084163272756) (lf 134153036538004) (lf 134153036538004)) (node (lf 66526426865689) (lf 1117024657037197418) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 747680008495218710) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025429) (lf 94568469331996) (lf 33537051025429) (lf 33537051025429)) (node (lf 11732412989545260630046) (lf 8855464076158700388406) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490649) (lf 137998776467478) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211577) (lf 8191327234213792120864) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 15369412741) (lf 8486340035802906968104) (lf 15369412741) (lf 15369412741)) (node (lf 113813212455107) (lf 15301689444) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 7969624018563054534664) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 1035945568885194763) (lf 1695879) (lf 1695879)) (node (lf 11611234445) (lf 8265096202707324796972) (lf 11611234445) (lf 11611234445)) (node (lf 102762974708232082422267924) (lf 117654858448982) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130791) (lf 7305703363693911605260) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 13690830872) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 1008905279691817012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033349713947) (lf 1130491476527284232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7969885235038023893014) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 8855256896282189807644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130507970812559392) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 891809488611885104) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 92361661284363) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 8855355982071061905448) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 963882477557563468) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521123394619293742) (lf 7969714090555602108424) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 9731940489) (lf 963856087935844376) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1026915280154820652) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 1117010363385987158) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 7010438369321756573716) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 116555346771992) (lf 2214797333) (lf 2214797333)) (node (lf 33539064422427) (lf 837769593363054646) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241755165) (lf 720652914045222924) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 7969786158045244817434) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 136349911810076) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 1008908578226700346) (lf 117111747289283) (lf 117111747289283)) (node (lf 7986798631) (lf 1130525563401519142) (lf 7986798631) (lf 7986798631)) (node (lf 3424597) (lf 909831583702794302) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 9150611973642008690728) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 8855473095452583051340) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 972852292208951304) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 819749693805658136) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 116560312827956) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 8855464099248444571744) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941693) (lf 8191327227616722354196) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897477251082) (lf 1080987063388209176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124077) (lf 8855355989767643299894) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 1130507970007253012) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162411) (lf 7305766425083811184672) (lf 3162411) (lf 3162411))) (node (node (lf 123705863938193) (lf 1026906483659063324) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 125358016593996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 138000521101360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 999907975907491910) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 118754235842640) (lf 286725)) (node (lf 123156108132496) (lf 1008892085552283676) (lf 123156108132496) (lf 123156108132496)) (node (lf 14430036163) (lf 117661971955796) (lf 14430036163) (lf 14430036163)) (node (lf 13282160193960349040680) (lf 1130512370872401982) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768366002312) (lf 1116985074618548264) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972615) (lf 963886874530332756) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 5903624713299868942348) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 1008900880973791256) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026295952) (lf 126455917625396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061472918) (lf 1080987063388291168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986733119) (lf 693636812966674454) (lf 7986733119) (lf 7986733119))) (node (node (lf 837756402579759250) (lf 126450951569432) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658617006051033448476) (lf 8486466144289054965814) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1008928926440472734) (lf 1130488178931875862) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 15369347235) (lf 810740297943646248) (lf 15369347235) (lf 15369347235)) (node (lf 14497136776) (lf 15301640282) (lf 14497136776) (lf 14497136776)) (node (lf 7315742765) (lf 1130525565817438282) (lf 7315742765) (lf 7315742765))) (node (node (lf 647179) (lf 16107233392) (lf 647179) (lf 647179)) (node (lf 102266259726498) (lf 11543593004) (lf 102266259726498) (lf 102266259726498)) (node (lf 14295916739) (lf 1026937270387376212) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 7969669056758351577100) (lf 2007221) (lf 2007221))) (node (node (lf 954862087519248516) (lf 1026920777309929496) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691307031) (lf 963869283418030132) (lf 3691307031) (lf 3691307031)) (node (lf 15101272279) (lf 137999850315814) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 7969786155846221561878) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 98966515908636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015844126878) (lf 1080963973644107830) (lf 105015844126878) (lf 105015844126878)) (node (lf 1153045214564941984) (lf 1130507970409906202) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 1026919682631024772) (lf 116559507521576) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 13691871426) (lf 136354877866086) (lf 13691871426) (lf 13691871426)) (node (lf 7584178255) (lf 5682272789415183171592) (lf 7584178255) (lf 7584178255))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1008923971389489238) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 8191210129628363997196) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 15301640216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120623145) (lf 8855464075059188760628) (lf 8120623145) (lf 8120623145)) (node (lf 12765570287405265141786) (lf 1130512367248523272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 8191327228716233981974) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 8855274910680699322396) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 918836585679126586) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418583777378) (lf 1130525562998865952) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3195211) (lf 909823888732012592) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 123151744958471) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8265105207707556298792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 112157300310092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454063665) (lf 747672311913824264) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1116978477548142616) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 1080958476085968940) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 1117015860944044122) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105595) (lf 6272613642368306118676) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233353) (lf 1026938369496236056) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584834534455804051498) (lf 123157516910646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 1130507969470382092) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 84669375315994) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 8412634117704157593628) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 9150611983537613340730) (lf 13758931077) (lf 13758931077)) (node (lf 135255434215590) (lf 1130511270018580522) (lf 135255434215590) (lf 135255434215590)) (node (lf 3408215) (lf 999903577189777470) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 8855464061865049227292) (lf 3422904355) (lf 3422904355)) (node (lf 15503909063) (lf 126458065109076) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 999903578733396030) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835717) (lf 13691314252) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 8412535047308448284716) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 9150548947436481200212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 837768490630152216) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 918833286070501428) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 720658409120333846) (lf 17249018081) (lf 17249018081))) (node (node (lf 102265185853586) (lf 136347495776280) (lf 102265185853586) (lf 102265185853586)) (node (lf 12685058221) (lf 100062672404534) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 1130500273559961622) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 7969885240535582031904) (lf 3244337) (lf 3244337)))) (node (node (node (lf 873787397950718084) (lf 3506547) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369347241) (lf 7527091329569755938856) (lf 15369347241) (lf 15369347241)) (node (lf 58829979623499) (lf 16643981402) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 16845176912) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 954875280248963148) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926672416811) (lf 918828888023990316) (lf 59926672416811) (lf 59926672416811)) (node (lf 963886882651390098) (lf 8855473099850629562452) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 1116992771199516696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1026919677798596660) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 138001997799494) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 7969849206241004863510) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 8412526031313100505116) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 116560715481146) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 137999044706330) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 855777394668585002) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 125355600674856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 954875277229064268) (lf 51132727140427) (lf 51132727140427)) (node (lf 925775) (lf 7969669054559328321544) (lf 925775) (lf 925775))) (node (node (lf 5435957261) (lf 131948912394247) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1035922479141044268) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1026938369899003990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121032793) (lf 891789699013197836) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143619768329) (lf 16643981336) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120606745) (lf 1116991671688314932) (lf 8120606745) (lf 8120606745)) (node (lf 6241869901) (lf 1130525561388253192) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 7453205266386399789082) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 117658213859356) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 963872580879171642) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130507971215212582) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 999895881279586352) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11342520453) (lf 11275395112) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128487) (lf 1035920280117788712) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 1008918473831350348) (lf 5436465227) (lf 5436465227)) (node (lf 140753663525040) (lf 792708308187611144) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1812111379) (lf 963862685005709336) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 7896026217641687826484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415303) (lf 126450951569498) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105589) (lf 7969786154746709934100) (lf 2105589) (lf 2105589))) (node (node (lf 32437673631771) (lf 1117010363385823256) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261226) (lf 131953610063926) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6510338139) (lf 1130525561656688652) (lf 6510338139) (lf 6510338139)) (node (lf 3326241) (lf 7010555469509138186272) (lf 3326241) (lf 3326241))) (node (node (lf 53328528793625) (lf 8265096193911231774748) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 1080966172667363386) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 1130522265135022122) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391835) (lf 999903577860980798) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 1859747) (lf 9150666010240467468316) (lf 1859747) (lf 1859747)) (node (lf 14564253893) (lf 14362034262) (lf 14564253893) (lf 14564253893)) (node (lf 7181459499) (lf 138001863278660) (lf 7181459499) (lf 7181459499))) (node (node (lf 918828891648401540) (lf 15033491552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267569981440010) (lf 9150422824656682041388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 116555346821204) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1126035163149254866) (lf 666609716033650700) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 117108525670533) (lf 1008905279020367896) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074901) (lf 9150503893848021368884) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882073) (lf 1080990361923174502) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7010510428015306260502) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 7822176177757792567324) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341815) (lf 9150593966940080570422) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 137998776270870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 972865486348484640) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 12148121733) (lf 819747498272145448) (lf 12148121733) (lf 12148121733)) (node (lf 99740291179273090748661770) (lf 131956428636256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 7231754255613330292744) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 117656804606038) (lf 1695889) (lf 1695889)) (node (lf 11068532865974057410572) (lf 918828889097732140) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 720652911562194956) (lf 974903) (lf 974903))) (node (node (lf 84023517546408279781031942) (lf 102260621656088) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135252682399910) (lf 1116991671688183860) (lf 135252682399910) (lf 135252682399910)) (node (lf 51133398212635) (lf 1130484879457419272) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 882787995705966614) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 7527091322972686172188) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5570650179) (lf 125356808634426) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 1130496975696117792) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 972870984980430890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 136350717116456) (lf 127004935774371) (lf 127004935774371)) (node (lf 59928820162629) (lf 954875278302806092) (lf 59928820162629) (lf 59928820162629)) (node (lf 876623) (lf 7969687068957837836296) (lf 876623) (lf 876623))) (node (node (lf 3288604689) (lf 837755296490422296) (lf 3288604689) (lf 3288604689)) (node (lf 516143) (lf 1008900881645305900) (lf 516143) (lf 516143)) (node (lf 9003002018649834291348) (lf 8855473100950141190230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140754200477940) (lf 8191327223218675843084) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945346057) (lf 1008922871206674456) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 837769592289312822) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 1130484879725854732) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 720660609754202138) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 126454307012636) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 1035930175722438714) (lf 13758931139) (lf 13758931139)) (node (lf 7047274535) (lf 1130514568285077542) (lf 7047274535) (lf 7047274535)) (node (lf 3342673) (lf 7969885257028256448574) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 11543830572) (lf 221195) (lf 221195)) (node (lf 3288670217) (lf 9150593959243499175976) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 8855464088253328293964) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 882780299124572168) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 92366090600472) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 8412553066105004310580) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631447) (lf 136347495776346) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007277) (lf 909808493958610964) (lf 2007277) (lf 2007277))) (node (node (lf 50031738707987) (lf 1026943867054456856) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 8265060179407863906358) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087631) (lf 1130494775867523092) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 792721500716531744) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 8855392004271011168284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 117661435084876) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1130511270421233712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539291) (lf 972886377069412422) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 11611218083) (lf 774711501998358568) (lf 11611218083) (lf 11611218083)) (node (lf 14497136836) (lf 14362165334) (lf 14497136836) (lf 14497136836)) (node (lf 1941613) (lf 138001997692998) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 868359) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 11543461932) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5704933395) (lf 1008922871877861460) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 6493929530858903093260) (lf 958517) (lf 958517))) (node (node (lf 954848892909928580) (lf 1080962874132037656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 8855392017465150701620) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 137997837049864) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 7010555464011580047382) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025421) (lf 8412490002516081475612) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911309471) (lf 9150611981338590085174) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 1130491477735243802) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227961) (lf 972865487422292000) (lf 3227961) (lf 3227961)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 810742502202294404) (lf 837761896781660200) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 113263389532354) (lf 131956697071716) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906480301) (lf 5534689829625983565832) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 123154362794074) (lf 1433759) (lf 1433759)) (node (lf 11879686285) (lf 8412670155297269645356) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726246480931749908) (lf 1080981565830021206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 792710505600253964) (lf 16712130775) (lf 16712130775))) (node (node (lf 819742003734659206) (lf 14227767320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421737) (lf 8855446060660679245876) (lf 3691421737) (lf 3691421737)) (node (lf 12765570287955625001034) (lf 1130494775062216712) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 891795196571336726) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615890572) (lf 102265050841116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1130512368859136032) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 8191246178216592326704) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 100064618266648) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 7896161319033439420456) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 8855401037858544992332) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8191075019440519381000) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 1026906483658555416) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 8855464070661142249516) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 7969669061156398088212) (lf 893021) (lf 893021))) (node (node (lf 1677893641) (lf 1080980466318344216) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 112162400469046) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1130491476795719692) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 7969849208440028119066) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 7822338307344378200092) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 8855446063959214129210) (lf 125907840311491) (lf 125907840311491)) (node (lf 6912794663) (lf 137999850209318) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 7969903271426765963326) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42334217707533) (lf 12080021515) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653543) (lf 1035920280386322472) (lf 11879653543) (lf 11879653543)) (node (lf 647239) (lf 9150621000632472748108) (lf 647239) (lf 647239)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 837764092583575576) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 117659824472116) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571270) (lf 9150612004428334268512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1810621) (lf 972858890352525332) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124061) (lf 954863182601158710) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 1130512368053829652) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195179) (lf 855771895499833376) (lf 3195179) (lf 3195179))) (node (node (lf 88521290514576) (lf 1035913683048022044) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736550504384708614) (lf 126457528238156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454227497) (lf 1130522265537675312) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440993) (lf 972888576092667978) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 122052770775120) (lf 548869)) (node (lf 123156108116112) (lf 9150593952646429409308) (lf 123156108116112) (lf 123156108116112)) (node (lf 15503777987) (lf 14227816532) (lf 15503777987) (lf 15503777987)) (node (lf 13282196226605860044840) (lf 1130514569895690302) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 95118293082253) (lf 1080963973643681803) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 9150666016837537234984) (lf 1400875) (lf 1400875)) (node (lf 122059683872966) (lf 8265105231896812109908) (lf 122059683872966) (lf 122059683872966)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 94565113888792) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961228892078224) (lf 12080463924) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798001593970114710) (lf 1117015860944126048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 778303) (lf 6493974572352735019030) (lf 778303) (lf 778303))) (node (node (lf 86871888846994) (lf 1080990361923141656) (lf 86871888846994) (lf 86871888846994)) (node (lf 12685107381) (lf 9150548930943806783542) (lf 12685107381) (lf 12685107381)) (node (lf 122609909481630) (lf 1130491477466808342) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522861) (lf 882793493264105504) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 15369412771) (lf 8855247895680004816936) (lf 15369412771) (lf 15369412771)) (node (lf 14497120392) (lf 15435874394) (lf 14497120392) (lf 14497120392)) (node (lf 7584194661) (lf 138002266128458) (lf 7584194661) (lf 7584194661))) (node (node (lf 385055) (lf 16643981319) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 675616916899020812) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1035927976698888216) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 8855401024664405458996) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 138000118751274) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260681) (lf 792716004769005590) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 7822230220953321111580) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015575691422) (lf 1116992771199942710) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564909216) (lf 1130511268944838682) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 855775195645329446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631073924) (lf 117659019165736) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 13826089154) (lf 16107044970) (lf 13826089154) (lf 13826089154)) (node (lf 7584178223) (lf 5903633718300100444168) (lf 7584178223) (lf 7584178223))) (node (node (lf 1140957193) (lf 123154362876000) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 963864884297777196) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 8855446079352376918102) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117028512710705334) (lf 855760901994168332) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619768341) (lf 15435874328) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120623129) (lf 9150611980239078457396) (lf 8120623129) (lf 8120623129)) (node (lf 1810525) (lf 1130514566271811592) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 6493974574551758274586) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 9150422815860589019164) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8412670162993851039802) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 137999447556128) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244363) (lf 972874282441506864) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 123151744958475) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 963862686348263464) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1117004865827717196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17181843692) (lf 7010555456314998652936) (lf 17181843692) (lf 17181843692))) (node (node (lf 792721505079361672) (lf 819747494782369816) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62125695672337) (lf 1116987273641803820) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 125351439925338) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056429) (lf 7010483405318030360596) (lf 2056429) (lf 2056429))) (node (node (lf 5972959257) (lf 1035945568885194776) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051482) (lf 125356540198966) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 1130512367516958732) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 8191327230915257237530) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 8486421093999130017820) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 1035930175990972474) (lf 15369674949) (lf 15369674949)) (node (lf 127008761233574) (lf 1130512369530224682) (lf 127008761233574) (lf 127008761233574)) (node (lf 3424599) (lf 104460584615998) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3178857) (lf 548875) (lf 548875)) (node (lf 6644129827) (lf 9150620974244193681436) (lf 6644129827) (lf 6644129827)) (node (lf 127008023044291) (lf 14227947604) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315742763) (lf 1130525565012131902) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 819749697295401004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 1008922871206723668) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 12080021528) (lf 117108525670547) (lf 117108525670547)) (node (lf 92484965266054652776169490) (lf 8265060178308352278580) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106603545) (lf 1080989262411546724) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248952545) (lf 7969714098252183502870) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 1117024657037197336) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1080963973643976758) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 1130507970141470742) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 8191246169420499304480) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 12148088965) (lf 7822239234749645635624) (lf 12148088965) (lf 12148088965)) (node (lf 58829979639883) (lf 125359358771296) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 138003205652568) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 1008918475777507404) (lf 1187975) (lf 1187975)) (node (lf 11068532865974057410602) (lf 8265060173910305767468) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 6493974566855176880140) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 12482723864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 1035926877187555380) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 138002266234954) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 8486313007608072929308) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 117660227125306) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1130525562596212762) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 882798992432857130) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 126455112319016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928820162635) (lf 8265096220299510841420) (lf 59928820162635) (lf 59928820162635)) (node (lf 925743) (lf 8191029983444245594120) (lf 925743) (lf 925743))) (node (node (lf 2214731785) (lf 136347495776263) (lf 2214731785) (lf 2214731785)) (node (lf 385067) (lf 94565114265644) (lf 385067) (lf 385067)) (node (lf 9003002018649834406036) (lf 8855464093750886432854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 909804095912099852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797335) (lf 1080976068271767576) (lf 2214797335) (lf 2214797335)) (node (lf 8120508441) (lf 9150666023434607001652) (lf 8120508441) (lf 8120508441)) (node (lf 6241869853) (lf 137997836943368) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 720660608143589402) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 10469720092) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 963872581952913466) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 1130511269750145062) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211601) (lf 882809985938522174) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11342585993) (lf 1035920280117379083) (lf 11342585993) (lf 11342585993)) (node (lf 2751782921) (lf 92366091010088) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 8855446073854818779212) (lf 5436465223) (lf 5436465223)) (node (lf 17181843632) (lf 7969849198544423469064) (lf 17181843632) (lf 17181843632))) (node (node (lf 1812127763) (lf 92365016858648) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 8855256909476329340980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1080990361923141722) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105581) (lf 7969849205141493235732) (lf 2105581) (lf 2105581))) (node (node (lf 50029725442067) (lf 123151745499160) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004373065261210) (lf 136351656640566) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510338135) (lf 1130485979774369812) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 7231916398394055458848) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 1116994970223198266) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 1130525563669954602) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440987) (lf 891820485338775620) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 6715389554328785485864) (lf 11476983971) (lf 11476983971)) (node (lf 13356277897) (lf 123159664394326) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 1130514570432561222) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828892453732493) (lf 15301927012) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082665643) (lf 112161729380396) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1117009263874228308) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349))) (node (node (lf 117110136348821) (lf 1026919677798285336) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716799950764785684) (lf 8412670159695316156468) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769429) (lf 1117019159479009382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 7969741119849947774998) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521691) (lf 8264898035527627112476) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341807) (lf 8486529194683838267446) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600517664) (lf 1130522263792844822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473717) (lf 999887084515360800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 15369412781) (lf 102265856147496) (lf 15369412781) (lf 15369412781)) (node (lf 99740291233317385855918090) (lf 136354475212896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177901) (lf 7453115184498247565320) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 8855355984270085161004) (lf 11879686315) (lf 11879686315)) (node (lf 102762974726248130400632900) (lf 1026938369496268886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 7969714092754625363980) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1008908577555300376) (lf 100615985488019) (lf 100615985488019)) (node (lf 135252682399894) (lf 8412724202890844700724) (lf 135252682399894) (lf 135252682399894)) (node (lf 52232909905995) (lf 1130485978969063432) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 882787997316579350) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 7822239228152575868956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6644392003) (lf 126456320278586) (lf 6644392003) (lf 6644392003)) (node (lf 15369789603) (lf 1130500274231050272) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 7822338313941447966760) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 8855392030659290234956) (lf 44535388872717) (lf 44535388872717)) (node (lf 876591) (lf 6493974564656153624584) (lf 876591) (lf 876591))) (node (node (lf 5436088337) (lf 10469212184) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8855446056262632734764) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 136905708437720) (lf 972854492306014220) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972893719) (lf 1026937269984591896) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399019) (lf 8412553067204515938358) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 1130485979237498892) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 765696606027989018) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 10469851164) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 102261695660090) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 137999850012710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 8191246185913173721150) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 954857688062918700) (lf 352267) (lf 352267)) (node (lf 7046832169) (lf 8486529186987256873000) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 909801896888844296) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 1080956277062172696) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 837768493851426868) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 1117024657037197402) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007229) (lf 7969903248337021779988) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 1035951066443415576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548349) (lf 8412634131997808754742) (lf 1548349) (lf 1548349)) (node (lf 6376087583) (lf 1130496974890811412) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 7969786161343779700768) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884619280) (lf 9150539909450900865052) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687883331) (lf 13690945612) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243881) (lf 1130512369932877872) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 108858631127110) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 12148088995) (lf 8855211866882985787432) (lf 12148088995) (lf 12148088995)) (node (lf 118760544960648) (lf 131955757547606) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194667) (lf 138002265931850) (lf 7584194667) (lf 7584194667))) (node (node (lf 647185) (lf 1106026) (lf 647185) (lf 647185)) (node (lf 95669055742114) (lf 123156845821996) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107619411) (lf 8855446078252865290324) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 7231799293808627335180) (lf 2040053) (lf 2040053))) (node (node (lf 954862087519248530) (lf 12214255640) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691405335) (lf 963869282344288308) (lf 3691405335) (lf 3691405335)) (node (lf 123709622509781) (lf 137998105485324) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 7231916392896497319958) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 1035927976967716918) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345441441) (lf 1130494776270176282) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277113) (lf 7969786164642314584102) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 1026919682631073954) (lf 8855274917277769089064) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 113263389532354) (lf 136354743648356) (lf 113263389532354) (lf 113263389532354)) (node (lf 1080994217999302828) (lf 5903624711100845686792) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695903) (lf 126452897726554) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 8486457131592242069548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400518164) (lf 1117010363385856086) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 7969786150348663422988) (lf 16712130743) (lf 16712130743))) (node (node (lf 963857191810515078) (lf 14362001432) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691421721) (lf 9150593965840568942644) (lf 3691421721) (lf 3691421721)) (node (lf 12765570287955625000986) (lf 1130496974085505032) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 909809593470238742) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 7527109337371195686940) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 918836584605384762) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130514567882424352) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 891809490222497840) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 196615) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 8265096200508301541416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472097464516) (lf 9150548943038434689100) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584161873) (lf 720650714149552136) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456909) (lf 1035913683047514136) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1026943867054456922) (lf 52232641372183) (lf 52232641372183)) (node (lf 892989) (lf 8191029990041315360788) (lf 892989) (lf 892989))) (node (node (lf 48929945329673) (lf 1117009263874179096) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115739) (lf 116560447045686) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 891797395594592282) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 7896125283639350624284) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 9150593969139103825978) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1130500274902138922) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 8191264200311683235902) (lf 3490133) (lf 3490133)))) (node (node (node (lf 42334217805837) (lf 1035926879402246196) (lf 42334217805837) (lf 42334217805837)) (node (lf 11342766217) (lf 8855473075661373751336) (lf 11342766217) (lf 11342766217)) (node (lf 778319) (lf 1080976068272013388) (lf 778319) (lf 778319)) (node (lf 679987) (lf 972852293282758664) (lf 679987) (lf 679987))) (node (node (lf 945840594210685075) (lf 11543085080) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1080961229026328744) (lf 12080332852) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8191327264458147414166) (lf 1035951066711900256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445858999802391134396) (lf 6493947550754970746902) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 102815008792731) (lf 125351439925272) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 8265096208204882935862) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 1130514567077117972) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244331) (lf 7969849211738563002400) (lf 3244331) (lf 3244331))) (node (node (lf 1008894837821505680) (lf 85769021243420) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736550504854511622) (lf 13691076684) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500738601) (lf 1130525564072607792) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490145) (lf 8191327257303536304202) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p42290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442c8638d6122ce44a28afc1bf074944ae87b910b218e0b8436d912b1ac24564894515b81d203bc8748da0a253377c065807305920b8436d8db507420e9419681bf03ce077c6c58def22523682895d0f722160b8402d86eb0dd21b6c03b82cf22b6459c1d083a5063a0cb405881bf03ce077c0dc8d59055645ac23f80cb055644ac6c3915f1b0945ae6e28daf22bf064c4cd512b80a20b3c03b80ad0e7a1c643a6915f025a44ac0778daea2bf052c0a78d7322a2457a895c051025a04cc00880ef09be44ac6d4905f1b5535666ae8d571ada356406a8051029e11fc8b4c0ef2295459e17086db22b1459602880d104ea054c05687390e7a1c4c38c87210e9a458e03180030259450e8a180aca2b743dc17086db1ac644cc8acc1d90749454601e8070a2670b3c03b82e10db636dc1d083a501920cb40df81e703be36346ff8da32253053c23f819321d543de02282e1224e1b9c37286db2252445c0df81e703c6077c0ec83a1063a44cc8a8827f04b219a487b8d8d22b2366a87bd15b08fe44f402890f71b6e368c6ef8d41029e03bc16780cf229545868a680aca1ef014489e82c922be053c8a99157054e19840488df1031e43da8afc0511b3a34ec07780d102a6452e8a580aca2bb20bc3a6515b9bfe38c48acc66122af311c8aac651188545468999150a2a7035486051518dca1b9c3348a510c86294a8a7c6e70dca19a28a6c74d228f20bc39e5133a24e011402d91472265452e39f9149a0a204b28a3c26700e209d413b8d4ea26744f46db8da31bbe36346ff82cf00a203bc0a7847f025a1d3438c873d226602b28a2c0ad0cc6450e3a082ed85da1e3e38d878ea28345046d781d11b0945060e481cd1b311dee00383fa80130b2417490c10f12002402880550e26362c6c8877b20be0a4489fc6171b2544f603a80771b4144ee06c80d11a9144e66d181c91b1944de0d790b8923b246c321891ca26b20f43a4513381ae37ea875c05121d544c6031912f815a42ee85d8720a25b19540564759903e1d62895c2cf00ee11e430b8acf05221df438b873b015a03546ce85391b8944a636d80b10749449e36d8217054944962e88400a2471b6c890c1df0749447e16f83a4a23b0b1402986db015a1cf438c83a10ee60c74125511ba18a446618e83a0a1bb43743b751178db643ba88ac1c90259444e0d490eca22320f43b7510f80ae01c2886c83f0ea9442e37586e70db60afc16f9106a2131b6c858c0b12161441e10982a4a20b20f43dc510388de01540e680ad0e721cf438987190f9a1ef4246856b07f1440605690ff8eaa20fc39d50fd83b243ee36d90f985b60e9287bc0770586035487950d5a1aa1d0287ac6db074943ce0f980ad21e342ec3b150ef85c20e92876c6db031143ae07780ad0e721cec39e87130e2e1c643b187550e9a07d40bc856b025d43a60ef90aaa1cf03cc09e50e58e9e438e40f8774a1c304b403190df8e92437641e8720a1b7429c1d050d990a2209a86bc7510416435612590d38e361dda868c18d0052111c06083a4a19f417c28350cd85c20ce2865c777015a1c6c3a050c98db6430a863c6db048f0b7c150423f847e007412350c58416092a861c0f90319430617490bf815a42f63c490bb907a1ce285cc043012142de02d82e1216b084412f50b380b60b841088260a16302cc1d250af9532143454d50ad81c201c2855c6db031942a62428586a14f1a2419c43a38db60e861d180bd0741429635183e10ac6133210cc2190d29428e34f852d0da51c7e38f883aa14315540f78596a13f05c40d0509d8d521c2284dc6a5063542360f383a5018216122ccc6e30b32423442150998d7e420284bc69f0e161b4a84ad0490059424e2cb869b09321ff43ed84b8a11f1a7c2518523211d424635a8708a11f045c267508d908a1fea415c82b0d011d763ae87db906e1f6a845c69f0d761b52844c7f310021e92843c7d70fd721443f550858fd62144418508381ca0bf2840c69f0da541fe270907d8fae1f8e42887e286df1b6c1b74795906e1e5283dc027005216f283cc6b90a2604ac271507785be0a7283ac2dd053d41ce2b1863907da117a838c59520df20d441b87fca0db1a842e786f9099941ae1099056a0d30dbc82b821320cf0b7c14f506589f613cc07f506380ae038c1418070a0c30f04282505f89020f04223505d81e6046a82dc2eb20b31dbc41e878886e71b6c1c48372a0af1b6c1b95055816202d42c147ab907a1eaa829c0b5017e07fa828c81f0e9d413e05d802ca09b1a642e4904b8dc6202441b8846a093085434a50478906111a822c0e103ae07f2821c0f7095941062af8464a07f076c2bf503d8d761b5a81dc56d0b3140e6079811c840f157c2344201840e02c4100503795520e245de46d98a5e1b6281ac69f0db140ce3dc9031907a1f32282c481087d13fe282868d09fd16066a385391a9915f62c080bf0af940be11d8227005940b62b386fea05715342168623205314f4813c6e30fd640964288840a047085c14e50219066201e4228806a03f1b8c3c28825109140762af86fea03715d423c8544a03315342168542a02f152429f501590a2213a809c0fd030d40468088c9f0a1a331a808c5110a2e322a807c383154d191e25284a7005919163228647015940362a4856b093e14f2805ca470a22292a367c6970d9d) (q (ReplayFast.packedGroup 6 0x462471347a190a21e828ccc325173d465e82f8e18a32b03540688d3aa32731048abc64922ad462e0e181c91b39462633085d5174145ee5d28649173d026e04d917a8e3300cc03147178db61a240ec83390751026e36d81e3223e026a2edcdd50bba385a04dc09b0012176c38c87171ba937d641f872e903b42fc17547178012417c38b47198012026c2ed87191bea099c40e8d2d8bba175470e48c19b3e36ac2ee905f1b51176e0f190c9013600242ed8d9f0baa36c22edc7190c2e078c04d80090bb646246ed91870e2f374c2e98ddc8bb71c6430b81e3219244f404d8df50726176c2ee918b0e2e0ab415488c10a6a463469691871a61409634086e3204a209a8c6d18d0e11464634b909d231b1b8c812884e91831b9c37288c0a23738648c38e2a8e2f082c02986170592099c36d82910efa1c5c3b8911aa1b3171434090d91009462e04d87190c2e462637386e50a722306324866919e51c660f190c9227a026c6fa82c904ce002436d8dc91b42014c2ee8de720be461c8c48de91bde11e40e68539015a1cec39e87170e321f143b988c12232092a460c5dd1bce417c6f48479002a194421c42e7808a024204dc1e3219237d416482670012026c82f918705ce23046e48def1b4237a423f80792312014c0f191871bde1b6c0e680ad0e7a1c641d08773063a093a8c4c0d91bd5230636d82df0542087415242e783c6026c8c390c91bea0b24133800905ce207430b91891b3e23046ed518980ee014c1058e2905221dc48a3c83f0ef9230600482671bea026c40e86170a7230a240ec07703c6461c82f90c91b56375471281cd041611fc8c4911c85cf01dc8c3905f21920b24133881d0cc6198417388c11b56375471281cd00a638a423f90ca919b451c3b948c18c2e38ac4668053231a2302466c26708f2185c7158077119a1c643b98e291bb9233639e80ad0aee30a240ed18721920b24133918b08f2185c32d881d0e321dcc4668ddb231f014c71448cd84ce1b9c3728669119a33cc714918d8a72367a8c5c077230e417c86482c91b56375471280531c5211fc0e687730e321cf4056918981b2387a8c3c485226546166ea8d471c52034482d517f8e7220f4396513b8076024287bc6db0c862f9a6f2c6eb0dd200ec01e81ba81370024344868f0bda37d437386e50136442c8638de50cda37ac33191569bcb078c864809b001237d413390f701b2032c6b5409b8012078c8648df504ce026c6f2913b21ed45d623c847d1c2d1c6e8ba8e290eee1c4c38d8d470f8245f28bac6db1b3e375430b83b117ce33b41fd81730ef71f0c38ec0ad0e3a1d0a389c76f0eee1c4c38d87210f821dea6f2c00922ea429c344868f0bda078c8648df504ce37928bbc71922e71cf40564de58dce1b943368d15a2760b2436d913d1b42379c6f58d3f08fa198c6778be902e6232e05687390e7a1c4c38c87210f7a1dee3bd80668137002485386890d1e17b40f190c91bea0b2413386e70dca1b6c04d90f70cda45dc4658d1519de2fa432a9173083645fc16f8da11bce37940b983ad230702b41fd873d230320bc3de517f83c643d28b9c6e50db61a2434286d31a3245cc6f886cd1bd945de33186611c5943de03b90a70d121a3c2f682c90dce1b943368e1521ee38a43b787730e261c643c4873d22ee198c70c8dad1c5611f40e680aca2ef1b6c68a8be9051a0baa87bc07705921b6c6eb8d9f1bb611cc33181cd1a2a2fa4056828d0e821e3c17550a780a601546e94e1580ee0b2436d8e1508e6198c68a8cef17d20a3417587890e261ce43b780ad1c5205cc6cf4e159bae3864714847d21ed026e06d800903c637d416482670136027c06c8e15214e375c70c8e2921ef1ddc38d87c107f60ffc1d884d71c3e120c2c350a783c6016436d8deb1bae386416f83a901860c74241824f1c3e1ddc1d8871b0f820fea70ac0d901360b2413386db214e43dc70a8deb1bae0b7c126916d84120a9287bc6db22e637ba853c0d91c56036404d82c91c2a375c714c20b0499385606c809f01361ddc38d87c11c320fec1ff83ad09b2385420d8e289beb099c0048dcb00a60b4c89590a722f6078c86491751b46377c10582851bf643dc6ff9177049a1ddc38d87c122da37dc1fd83ff075a13646fa841b1bf945b66e591770d1e1a2482f8df90bca185c29c8ceca1ef078c864805905a6014c87b87c10e361ddc8b6824d063a177409e81431bee03cc83250f7a256014c87b8485090637dc6fc85dd22fb0ec41fd517b8012436e36d90daa2f30ec426f8400a2ef175470051758db645ce16f82bb054145c62ee83faa2df009c152516d80a61b6c12590c50412377c8b5c2df0549457e8898db6a14f1b6c85383a0a26713ec2c350a78012429c6fd512b88f211f4894cdf920be37da853cdcb2216431c6ef820b05a6099c029831d04961dcc38c873d1ac601cc0668473015a06fc85390c91b4607346ff805300e611cc16987730e321cf406680ad037e1ddc38d87c10ee21c5c3e290f7090612146fc8df70c2e11441d88434a1ef11cc029858709ae13ec6fb85dd07fd002636d82e122be44a489590f705c21b6c8ac80089ab3054c8984009a216431c17086db07420e9418e832d03ce077c00491331ac5002637586e903720b3c03b82671ab20aac8b5847f00ee0aac0658008a2cf417c70d5129a1ee) (ReplayFast.packedGroup 6 0x493e0ea81df017a013c36d832923ae36ec067814d00c61c84391883d107e1ce43a4872f249e028c16282cb1be6378c8ec923d054a0a9c6b28027010249460c7818aa49f077c0ea8dbb029a033c0f08e0f037e013c9278d7b01d604bc26f8e0520be381c03c84770159493e0ef81d51b76033c0f08e0f037e013c8ea8d6500e602b4926c47708e211ec8cb8e06a49737cc1948d8ca4930b2c10580770e7e1dd4056865304a1491e36d82db23d9491636d91071bbd490e10991fea48301640f284eb027d48fe2238df88f871ecc3e1523d8db60ae4150517fa2fe02b291dc83f24731cec05650ff86c202b487f8176a46b02b491a848ca46f02b42499235a0621ce2919c033009e033c0c88065239b473408551df819e031c6d991df1abd48c607680eb1b3e43246c4522f9bbe0d846f9522d87b240ba8ffc6db242d47c60a491fe9b8747c46e1522b8092084411e522986c205da912c04f018e4892913c0b105f94896040806523521cc2911c0ef025948862a4849f0ad614fa90fc05b216948760ef90f8a4371b943738666a4331bac37486db05b20bf405880df031242ac07a81bc82bf057c0aa8d6ea42f0b5c15252158db64802909c741015a11c423b847b232e36fa3d1c8450f45484602780cf038607cc0969207a2ba1d9a8ffc1591b0d1e2e3c590c923c61a2436d83370672077c8774d718cc6311a3c5cd711b461e2c13b8db09ae347fc6b8878b04ce481c02b803d01c601c2903d2071a71483e417920d8f7a0fea905c689066948263ea87b30e6d481e6d8827b0f150b9e06f82bd05cd481687e8da2a3ff04043758685240a0c6c8ff471d8e3a1f52902c78b06922522901c0570dd61ba40dd8de52375480610b82dd0549246e470891b163604144d848e191c2040c08389f291c3256c08488e0a3ff1e2c34286890dca246c1a786d5169947f686481e123f71c1c6cc51f985b2097a8fbc6e31066211442151f5815a42ee85d8064a3e7006c01d81bd031547c68f88d8702ca34da8f8c15502a234ea6e1cd971b8605346a551ef816202dc8a8471f8e3e1f7a85ac2d92169478e5b5878b068625228eec8530fdb21143f64835906e20d28e9c7410159449e6d290c91b1d448e3f4880110b11f6642287d88f172944144c6db05121d1489191d3219247746f98d8f00a21e2c6dd81c323c602f405f81e11c1e47bc6f182a5224e00ac6e68447058a381c03c847722a547be23f91eea3c743248ee8d8f0f1636ec0e180511be61bac37486db031a0624013802901ea06f48f18de323de11ac23c84471c0d47be161807722a5478e8648d8f0386014436d91d9054a023c06082c10886381c03c847922a51e2e8ee8df30db607540c681892226009c07a818f1aca35ec03980cb006e0204397883f0f16478c15282c105d6479e3318e08a3c71bac37382bf154947861528de2a3bb43248e28689066d474e891828923a6477412c8aa50d0a1a24372822d0daa36c461d91e7188147766d291c58db647145dc51d38db62ee48918da50d120cd48e251c180a61b6c862824b22da3682891c745224647046d1474585121d1436d83a105121d148e986890db60e940f1827d06711d162ba87451b4a2a948e282f70d12464c12c8334a38b0e545b54745a1921a2419b857516d60e546c7832504fa3732144c2890aeb1b6c5dc42898db61d148e9912105110e8e359856f0e110a261538745218e3684144913d23a60e8c36d91c523a61b6c1d28d850d1206fc0f381d91b5e36740a7857523ba2e322bac0510ae615d4099874f103e1cfc3ba80ad218a033c6cf827f1a711d168f183a323c236921d1d1e307461d1418e91ef21920c946c751eb88f2381a8ecc6db23d51d16864831d23de363c02882a70d0a1a2437286db1b9a09fc108827d1a860a8c36a8df323ae054c6f180d10556018c6b2872323aa20fc6bd874501d647641a08c48a3df1b6c8e991ed83be0ea21d1d1e31b4a0c741d151eb85460a8401380bd215547a610482a2a3cb03d40c651e38726478c1ca868923ca1a1434486e50dce2dac19a825918821b546d88c490bea19c462351e78be231228f2c27d066a2daa8f1c395072647868648689066e2daa8efc1d52225477619c827d0011476e8e990f4a193077486451d98db647546bd810b031e06240c580b1003602428eac6db23a9475e36d8031006635946bd91d581ea06ac0c55123a246474e16d809aa3a30c341ca8366a26f037489b484f90a2213c84e51cd8e8a20fc3914a1d85c647048e68a1d0c86453c50f51cf9b42185c6d551cd85c6002413482771bb916062c08d38a39709a46ed457782e615dc6d751c981de467a8e3c6890db60ce48e2c1e30749470e0028066a3830b8c04d51a188f611dc8d0513b81b644ea874c0f521d146fe05890b8a37b36fc0e18d92a317462c6c281c11b0d45260df8db50382070c6d090c91b1519668a480530e7e1dd4056865904a146ee06d8070a37337a482f8de6a23b082c88e51b785be1b6c1528209223946d610585dd04a146ce02990c5049e17746f351b1905e1dca8d7cd8b1aee34fc8d6c149025946ae06880cb1a6546a641787248e33014c1358718a34f185c6ea51a5829a07ca8d1c47908fa46866ea905f1ba5467e02880ad229a04d28cec4d709be161c6ed519b81b202b28c4c6e70dca1a3c34486690bca))) (q (ReplayFast.packedGroup 6 0x49846f783611b862d6a930c1bf017e02f436d82a5054200ac1538447218211e47125235854e0a82871c2d1234202f486791c10eee1fdc3a08729234206fc0278dad01a611c4056800100cd436e6d8826f2342438c6d287331b62049c05e9251246a436a92ec2d3009e034405687390e7a20f441787890ee60bbc126865d0c8217448c95059a0b20bba871c0bd024e1ccc92890db1b62468438b8d9d04de438a928c1db03ce36ea91ac325246920a642288290d0148d68f080ef00ea06fc02782d304961ddc3fb87410ea204d426f8e0520be381c23b80ad01a63822871cdb10e66049c05e86db0e2e0e8418e82d3009e03bc8718dbf08ee01d40df91630eee1fdc3a092790159438e0df80bf017a1b6c82f84471b7a00ac26f82a5026a36d43a782cb21c6431286dce0f0e2e37126e1c1bf0ca2093c3bb87f70e8244b23c0c07506520b4409381bf016202f4027805f03b6436c6e192230e9e207c3ba878122c6099c1358db724ba0bf4909c20b06c20a9c14750db83b603bc03a90db1b7a37040ed81bf016202f402780d308de02b48cf87390e7a135c41e882f0afa1f343b9858922c6124c133826b0cba0c146db50db83b601d40df804f20be13a46df857d085e10b42c48dc101a648d2867cdaf03b636726d8c7331b66076c6ed80bd024e1c5c6e68689067646846cf80bf0db636c46e482a50056111c6ea853917631b6c5b18395176136c63998db303b6376c05e81270e2e37348d08d9f0d121b6c3488361176214e42b98dd5219e2eba399c733024e436a399c733242636c2399d21303d6049c8d081e9029a06fc0278d9f1b9a03bc911873324221d346af818f032220bc6ba87ad237e0aec6e482cd24930d841cd5213864a484a399d1a11b3e01d40a680cf037e02f402786db032607cc918876906c2207c6e4873305420a9c0188080a46303bc03a876502ed44be8978068a3c302f436d8209041647823b2c7570eaa20bc41f874d0eca04bc912c1f52433135c2c4857ca4270c8c6e651f1806248926d8c14d019e46840df921923e2368c9218da1059643841398db0a3e306fc90c814d019e013c03a92230e9e207c39f91f1242548660a680cf04d60b1487051f1829a06fc067921923e209cc93052258326020290cc04f029a06fc911874f103e1e0403a80cf016202f410582cb21c2099c17e82a724920a42909c1bf017a4914165912b015947c616990e0a3bf013c03251a1837e02fc05e86db03c207548f891fd24da484c6ed8db3234237248ec82a5054e009c015818b088e063c6ea8079029a49c48ef81f324221da4918881f1aea1ccc8ea80811abd484e8fe81d503c2432490a9277117211fc90948b98dd21a24372869100ee01e46da8de92372417c26f85070b4a37ac2c788b8a42748540ea81df037e013c9098de31b6a033c16a80ad23fa075490a8db5019e49b49285213a3fa054c93e926d23fa077c0df804f2426000c8eb812d059a4582909d27d24da47f40df804f0db6484c0c580e9025a1d3c40f873f2505484e0ea805f2432484c0ef9219250a063c93b926d23fa07540df804f015a1ce439e927f107a20bc91287630e9a0aac09992811b6d4a1616682c31be548660c79277037e013c90c927d24fe4a0e16780aca4ff49b48fe81d5037e013c39c873d107a20bc3b1874d025a04cc075927f250315bc0fa527f9aba47546b9527d83aa49ee067927981a6370290cc18f02d61e2c0ea81bf009e031c91282a7051602b439c883d0e42018c1339218a4ef485493691fd03aa07840ef81bf009e383c6e28def019e01dc1669277015a494639c873d107a20bc3b1874d24a149de0f0927588f2389482f8e1b08de38aa936d1fd03c2077c93683231c1d49ce30b8e24a4db47c405e86db24da46848838dc8a34347c493891a123fa07546d9814d03be37348ef81bf009e01dc16691f4a4e300c40198d5f23aa35d2937c04f006a0192936c1df23fa485492d831d02d61e2c05e80b704220994936861724cd49b6347868924d7417c2f152678646381a892c0bf017a02dc703905f088e381401583ab09be4494132525b8646378a92cc5d104c1493e2c78492a2db02f436d90c5049645b46c551f1a3fa075402f925923e2484e06791951b6d47c692c924f02d61e2c0ea81bf017a013c8f8826b1b6e4914924881f0e9e1da492851f1a49e07540f090c9037e013c92d82d121c247c40a68d731b8a47546ae807322c61ddc3fb9212a2c702f436d90c5049645b46da50e1809e458c3fb87770496004400290e0a4b3493c0ea81e1037e02f402786db24b2496c168926b24ce37140a691630fee1ddc862824b22da37ba8b1c04f0e521d448b1526ba4b2496c168924f03aa06fc05e804f019e031c6ae91d5247a35cc6da814901d64314934d0e50259499e92c870724b54996466824ea4b7493c0ef81d503c206fc02786db23ae36ec70780cf029a018c3908725107a20bc3a48767025a04cc074856f24b5498e6df905f1b79496e0c5818f03e949660ea827324b64964930d2431be1497e40f87aea4bb490c6da525b819e371a92cd24f02d61e2c0ea81bf009e492440f874f0ed2371c928c1bf009e1b6c0a6812d03e603a4928524f83be47f4194924f24af09cc70850f1815a43c40fb51fda192077c8fe8d8ea4ab0a9c17e525388ee11ec6c9905f1b21) (q (ReplayFast.packedGroup 6 0x185c8df82a705254a3e383928d9c0a383c82f85391c0d4a2e8dc85391bdd4a2630b8e06a50f03bc6c55283859e378a912d167029a48949305281829a446688c9222a29f111c8a783bb1c0549fe1738d56a3f744f493f817d01de47ea93fc36123cd42d619b90b4a4fb11242215279808e024293bcdb524eb064c1738d60a4a7494c156526d82920192931c149025d4986027814d025d49761dd8446a4a7065c1fa80bd016e1a3c344821104fa494a92cc26700cd494e2f18260a49b083c106923f8c624092918c197242a4684908d1cf0f15483e30b8438a34b065c90a81bf03ca46946c551e78e0e37ba8a7c73d105e1ef439c883d0e420eac015804f006a019c1fd912b84ce4962465c14d24610ab60cb82ad119600246f948cb855a44ac0cb9215055a377c16691a11b460d84694913d037e013c36d80ad0e7620fc3aa877d0f8a232c6fb905f1bf210c430b8bd7052a0a4c21a87030a6a14ec008820f041a18c40bb912587064092218c2cd06c2004c00a817d08620a52465d1a1032e485489e82ad1bbe0b340df804f015a1cf441787bd017e38042e983fb07560ec491f47af84f2193602788ca855b19348d08197242a44f40df804f001242f43d792511b7636946958de31c1e075c8678d8f015a03bc39d9125107e185c29c87550efa1f140be8179086e10e41b1835b0ab61c0400a83b7076a0ab414847af832e485400490bd0c9a468489e81bf009e1b6c86780ad0f5e1cf46ce8db5105e0d845dc87bd0c2e479a867c479229d1ebe0ed81d70c9a065c0049215217a468489e81bf009e02b439f881f0f5e1c1c8678def1b320d84191839aa3cf453c05f804f0e0e194490781db1b7e417c22391e71b79483e05f804f1c4a417c2238e1b23cf0eac1fd514fa4c211fc23e81db21c5450e82f8e24855b0ab48125125837e4934056873d105e1ef4703912520be0c7470284df233d19368a781970012450c8f39215217a46840cb9215227a06fc027864d04ea43028f3d1e705ca065c3218a51238a09648c95143832e453c004921523421b6c8a18c2b1776311c1468da11bc61c1c0ba8171072a37bc0f28d8b23e305349085143832e48548a78009217a46840df804f227a450c32a8c46a2db053491151679c1e07946c750db8e7202b2865c04f00d142f694282c71bc5348689e8da104161dfa399c0ad217a0bba0cbc73303c6065c322c2d305aa37320cbcd210e66078c32291a1032e376c7078daf219637bc1b0927521b5438e8b38e24a1b7432c6f7820b234236bc03a81bf017e013c056873b0e7a20fc417877d0f7a0a5430b8e2520be111c70d83ab22e1432e05e86538db6441a0cbcd210e66078c32981972196370c05e90e321b609ac92250e383c61c1c8f050db88fe06fc0278075015a1ce441e878903c61dfc38380bd0db6378c6f982a1054e192417550cb8e66078c8d087071b49065e329847f234206fc03b81971b3e368c105826b24b9194e23f8d21234206fc05f804f21961e2c921913d1b42473c056861720be111c39e88c10ca636a286bc0ad0e7220f43908066a1971ccc0eb81e321961c1c6dd50cb88fe34840df804f00ea02b40cb8739107a1cb439981e30e0e01d405e86db1bc60a8491e82a723e235926e1c7071b991cd63838de2832f348405f873303c6075c23f81bf009e01d4056873b107e1d543be87c5032e111c1d5905f0e7a20bc3de87351b6645c46de47358e66075c05f81e308fe06fc0278075015a1cec41f87550efa1f140cb844308921ce441e87cd0e0e38242c7848c832f01d423f81bf0db61cd43838dcd23c234ac70385390c2e2f5c148843708720d6c1b18701032d1cd636d87351b7536c630b8bd69a431ccc0eb927a8e6b36fc1b086170a722f5a399c733017a1b6c39a91071b151dfe865824c8e83034c6ca47358e66362416586451b32494c39a91a11b0a01d469081bf017a013c36d87411b2614e430b8bd70e021c1c1ad83631b1e1c5c6c380cf015a1cec41f87550efa1f1414884370872065e3188013076a0edc812819702f11d0639a80bf009e417c2238d91075617741fd87c10fee1ddc137824c8c8b1ccc0f28d890c8a09cc6cd46538756483a322c73303ca362439a91a11b0a01d40f38d8f05a2076c6c380cf0d120cec0df804f0c8a09343298d8d0bba364482f8d9308f202b439c873b107a20fc396877d1b86362c1b086170529194e39a91a11b0a01d46c781bf238a194c92e4735817a1b6c104820b054a362a322c04f0e6607940f38d8f234236146c481db1b0e033c6d8807505a21a2419d81bf0eee1dbc3fb883d0e821e2439a924b05de19148e2473583ca1ccc0ed8d87019e46846c280751b12079c6c782d1037e013c3bb87f70e8202b43b9882f0efe1cd46e18d8b04160d8432a82949b8746840f28d8500ea076c6c380cf017a1b6c150923d054e47c46ab4db180ea0b440df80bf017a1b6c8b687770ee61fdc41787410f5a02b41cd83611b160a9401584470f03364c2368d948e671a2409387331b62436c1c98329067609bc8718dc324c6031c3c0832905a206fc05e804f0e0e37fc6b68153247a488c86b8deea4c70ca413782d1037e054c870526188f211f49314dc38e6636c486d8329024e1a241c9833b04de438c02780d10e0e370c3c0c32904de438c5d8878116d5370e03a82d10db6) (ReplayFast.packedGroup 6 0x11fc0e680751c3e034c90692311bd21c1c70382e105b637546fc923f84d64472918c2df0e0e381a906c5391c3e034c23f81cd00ea025c02786db0ca637a416780ad0e7a20bc3a68773241a1c1c70383a900120c7419690fd03d245b46df520d859e025c36d8dd50e0e381c1d4831d009e09bc86251bf864237523d7c0d108ea1eba8bec46d009e45f28d2c04f07f54686027847b22ee46826b1c0d1018e358a8d0c04f241944ae0568739107a1f34247510384d61dfa875c3a51bc543561fc84d7027d42e60278209002a001410583fb00ce44ac6ea4765831e02d40c881931afe42e46b447418db60a461d28e06832f082c13790d5015905ee03a80d32205025e8d0809701a636b404b80d30db605ec0ec81db0522465c3a081970eca383c5e6ce2506c236c23b2c1970e82025c0698291232e05ec0ec86db0eca2f5c38392888ecb05ec0ec809701a6065c1b08e08832f065c04b80d3242a37aa3a0c291012e034c8cb8e1f052205ec0ed8197242a4a2c0ec928d055b0d8436d861717710a46348817b03b61a240eb83f50a0e076404b80d3032e48543a08deb05221b6c7048e2b06c2137c5e6429182f6025c05f81db07ea034c063805f1c5635ac29c8e1f08861174210417ba4f6025e8d09253012e36a482f9230812f494c8d08197242a44f40df804f012e0ab40eb81d903b6489494880ad0e7620fc3aa877d0f8a0a440bc817b250d0a463b2905f249a4464077817d06fa0d841b18d2b1c1e381c30b920f086e00541da83b70ab61c0491f82908ecb36446f38e0501de1d5e1b0817c855b025c8d08197242a44f40df804f0db61d5c0f381e5244a0ab43b2905f21d605ec3aa883f0e764964056417b82f205ec07783611b1d43ae0cb925303ce48948d09215227a06fc0279251234a02b2156c75703ce025c92986db21d60ab48df905f24b347ac1b0865517ad46fe8ba915b88e6465a156d0eb032e494c3ab81e7244a079404b82ad2342485489e81bf009e02b439c873b107a20fc39087550efa1f1492c905f223203bc0be83611b76381c0a69281241d44666c78d930862483a875c19724a61d5c0f3922503ca485492890ea8eaf025c8d08197242a44f40df804f0db646fc91281e3059e36d46c5915b029a49cc0bc8757105e1d3488c5273832e48548df82cf1b6a0ab40c79274a37f065c15692532522025c8d09215227a06fc02780ad0e7620fc3aa87c524e6078c8df8179002603bc6c88d8b20be483c6c951bfa37e417c15692772342065c90a913d037e013c056873b107e1f1439c883d0e42025c93f8d871b7e054c941920ea4ff417c0c791a1032e485489e81bf009e02b439d883f0f8a1ce441e8721012e0ab40c9927f029a4a0c9079292a507013c940c00700c946fe0c79253237e0ab293bc18f032e485493b52738e7620fc3e28755227a06fc939817b02f2004c92683611c0a417c9078e06a4e702c40c7924d24e638146dd905f0322064c7038d7b1aca185c02184370892024a939c6db06c249645eb905f24b71c1c939524da3ce378a914c7430159025e92991a1032e485489e81bf009e025c0eb81d903b64a34912928b25220d84056873b107e1d543be87c502ea417c0f4922901de05da914c8cb219f1c1c71248cb8a9e0d8430b85390a7610c41498295086a34c43818383249907a66cc85391b2505d63838e1a812f494c0cb81bf03d2079c0f28097244a05d492d876520be47ac1b08781219e013c465476583ca079c92991a1032e485489e81bf009e36f46c8922901de05343b2525ba42a4942912c2cf242a0b546f14175812e07a40f281e724a646840cb9215227a06fc02780ad0e7620fc3aa877d2452417c8d2817502ee0044077913f052905d60f48097234a1cf4417874d0e7220f43b181e70ad206fc0ba8361244a36ea8d2c739107a1d8c0cb9215234a36d2914cd911bce38140779228812f025c8679253031e0ab40c9847308f2465c949525188f246e204bc1e903ce065c90a80971abb0b54941409783d2079c0f28171031e494c15691a1032e485489e81bf0162013c05687390e761cf441e883f105e1d8c3aa877d0f8a1d34875925920be496c9288dbf0862185c21a8293089201fc15380971ab9496e0b7818f03ca0ab40df819324fe053493084d70afa16240fb5259831e46fe6de819305ce359a875d1a1032e485489e81bf009e02b439e882f0e9a36d46c5814d24b6488a0f4d2532342065c90a913d037e013c36d928b252249640f482cf015a1cf4417874d21d636649408dc4a1d746fc0cb921524a64a2c8d09259059e4a4489e81bf0a724a3c82f8dbf21d6364a947d2532342065c90a913d037e36f46c890eb829a43aa8dfd1a1032e485489e9253252206fc027928b059e02b439d883f0efa063c0b891bf031e46840cb9215227a0ab49299291037e013c9459259059e02b439e882f0e9a14e4947905f1b7e064c949c2e71ad14a3e0b781bf1b7a36442b99260a4b3065c9299291242a4a2c8d0913d037e013c0f1928d06c20b34056928f0e7620fc3aa877d02ee000c008828f054e46840cb9215227a06fc02780ad0e7220f439082ad016202f492c82fca52311fc70d847922854a3e0c78197242a494c94581e3251a0b341b091a1227a06fc02780ad0e7620fc3be928f237f386c6e2905f0322064c7128d831ada)))) (q (q (ReplayFast.packedGroup 6 0xa54147854f0706183c814420fa4a60b3403a81cb009e02b439d883f0eaa1df43e2820d1a5e349402d873d105e1ef439c883d0f9a1c841b0816f0ad2030470f90b9052a0a3c153820f1bf24834154866307f6123c1d9902a841f01d40e5804f015a1cf441787bd0e7620fc3aa8739107a1f34390820f234a174c713420f816a030403a804f000e004c033817704ce063c3b283011b7e197493a9052841b0d8416681cb00ea14ec29a84310c2e10d414a8293089218c4008820f041a0a9c3818177031e0e0c03f90251a3e449602280989a4b0fd492982cd00ea072c02780ad0e7620fc3e2877d0eaa34946ea85db041609bc3bf4d258d120fd434785ed06c20b340e580750db614ec29a84310c2e10d414a8be7052618c4008820b041e08342ec81771a4a449293ac5890925486602783f924321232929c1cb02de01d4929927508fa456a93ac0970906161c26b844707560094015905f0726013c36d9277242a0a9432282d7015a1cf441787bd250e49d46e95287809e0fe293bc0970906160c2c484470756110c22484292372488c3dc883d0f9a12346f55253a4a611cc23c8e1ea4a70b540e5816f00ea025c02780ad0e7a20bc3de874d24a648546f492591bce461c2428d8b0b0e03bc26b84e9025e05546f65223812e013c9115259a42a37ac92c917ca4a705bc8bb924324a605bc0e582d500ea013c056873d105e1d3493b8dd9812e013c6e99187090a36242c380ef09ae13a409781551bb149de16a804f015a1cf4417874d0e7220f43c48393012e1b6c32980b90182161c26b9275230e13a46fe826b04260ba615182a705d137f6027924b1bfa36340aa8132a4eb1cf441787730e7220f43c482d5012e013c36d8df704d649d415382a3004e0824125831d065204f46c8527585aa0ba2929c2d500ea072c02780ad0e7a20bc3b987bd012e1b6c1fa923d1baa176c6fc826b049a093c1048015063a0ca415284011b2602e426b8142a47b01d402780ad0e7a20bc3de80970762194c06092238b0e135c1fc4a3b8dd21b9424285871476160a8e5c0e50b5145de16a80750396013c056873d105e1ef404b8de91b9246846f39187090a45dc6c551a18bba45f46f551778b0e03bc19484d7233d45b619490e0a2830b1c1688dca947713a42d4819781ca030a0bdc0ef0652467a0b7c68f0d121b6c0bd816f20be386c8d091411c62383c0cb81c102e6371487e8dff0012026c8e58ddb0bda177451d4197859e11f403a8097009e1b6c056873d105e1d340cb8ddb05c200241d490fd063a0cb46e2916d1b31065e167847d00ea013c10581970bba45dc3bf4e31a28201d40e583611c61483637286e70db6198c336865117d938c682f8e1b08fa0b3c02780ad0e7220f439e882f0f7a1cec41f877d0f9a38ac90691a50ba638c2906c2cf0756005422282950892190c24751a182f605bc82f8e1b08fa01d46f792151bb60b4c2ee920d0856383c0e591a0a41b05ec6f780d124a60b5c6ff51a1a42a376c82f8e1b248619348bbc26b1bfd05be0bd816f2283034c7154dcf8ba62f9a51ecddb0d1e1a2436d8e1b119717b4399c5dd17cd15de16b923c82df05ec712847900ea05ac04b804f0db605bc707842b1bde0b3c30b85771bb60b8400483a921fa0c741968dc502c645048b481e88aef05ec2158def059e01d40b586db032e37fc04d826b223a15dc51e419780ea025c02786db05b643f41d48dc5063a07040cb442b812e1b6c88f416f82f611e403a804f03960b54056873b107e1d543be87c502de48546f7861706c2232c14a801102ed05be0bd847900ea072c02782d5015a1cec41f877d1bb605bc6f7861706c2082c14a416f82f6376c23c80750396013c16a80ad02de37fc135842b0cc238c2215c2d50e6505be39d883f0e2a1ce441e872d02f601d402786db05ae48f415082a51ada0a9c104803124a20204215816f002d05ee6e7870702f6033c0698e09251200220bdc17b241a373c38382cf08fe073403a804f015a1ce439e883d105e1f343de91a100124a348bb8e08a34311fc03a81cd02f648346e78707059e013c056873d105e1d343de8739107a1f3404b86db05b249d470483a925120c741968163244636528b8c5d31c59373e93b87071b9e03440698e0905b637ea6e7d20d02f649dc38380c1088e0eec1d582c120be11fc0e68075009e02b439c873d107a20bc39087bd22e20b6c94391a10bba372c6e7803504ea019a8b8c04f251a45c46e652778e0e49dc947c0cf01a2034c7048dfb251343f46e052879c0a374c91f8df6a4ef11fc03a81cd02f61c1c167804f015a1cf441787730f7a1ce441e87cd241a417c93b9275a0be025c36d917724e949de93b8e18a503025c36d927f874a373293dc31d075149de1678097009e1b6c6eb8e09041617741d4831d04a149d61d28e04a4e70eec06f8468a2ef013c2b9856d07f212341d58449088905ee04b86db0e0e05ec90a90ef1bc505ee383847f039a01d40bd917705820b7c16b928d1b9a37cc2ee80d104d619328bbc65302f71c1c906905f08fe073403a804f1b92378c169817b24a645dc939417b9b920b4c945920d0182110c2238449075605ea939c77305a6025c36d83a9063a09bc8d9417b82f637aa92cc5d31be1494e06880c701a637ac6fd923d1ad549460188084a4631754713520d8a72) (q (ReplayFast.packedGroup 6 0x48da8b8c7cd092544e603a816b1b9644e46c680ef064a467a38dc6e50dce19b434786891ba637dc2f6826b0cc61c6a88dc6451505382e2c185870dd21a2437286db05b643f41d485a909d60ce2541c43d02de025c148858709ae027c03a804f0e8738148c384e91b1e382c07781c902aa1d06056914d025d10f604f8741087a1d0c0048e088e8710f43a0829102de01d4027847d119a42e43de882f0e7a02b40b9868907ea1a3c2f686e50dce375c33685dd17d110f63a0816f012e0a442c185890b0e135c04f8075009e11bc21e92150012378c6f982cf0cc6124c3e887d5105e1ecc3de874307fe02b40b9920c887b11bc3a0816f012e0a442c185890b0e135c03a804f21722a0c0b980ad22b610f2541c68907ea1a3c2f6911b150540ce0b586db0382462c6dd832d07511d06148816f012e161c2c187410dd21b946928525239529f62e88a7c8e830a4404f816f00ea013c23e8741206623343de882f0e7a02b40e09169251236ea8b4d0fd1c11233623e83f5012e161c26b804f119a43de1d583b1088e176c1ff503385a6375a466c47d24451d0604f829108fa05bc04b85830b12161c26b8075009e233421e87410bba40cc6e682cf21fa02b40e08db28e83013c148816f012e161c26b85830b12027c1fa88cd087a11f4344868f0bda01d43a08a82a0670fd436d85db0bba111c6e4802b242d2a0e23e90f714fb0ffc8198492887b11f41fa87390e7a20f441787cd0f7a12341fc83ff08920eac21e85da919b027c1fa829108fa1a2434785ed02de025c2c185890b0e135c03a804f07620fe43dc87bd107a20bc3e6873d092617643a0c173015a0b0416992808bb319743248be88523027c0b7868f0d121b9437384850522381469785d91bee19b4004809b0cc6374c2f6826b0e3729fc3288a828bb3025c06086db013e05bc24282911c0a0ea418e846b00ea013c87e8dbd0382058c2ec9215065a379c38d8d908bb305bc2428291013e381487e8dbd03821b6c060809707520c742358075009e374c169826f248602b446691b28523027c0b784850d1e1a2437286e7052238242ec8dfb0cda002404d8dd70bda17741358a7d0c8629fa2ecc09701821b6c04f82911c120ea418e846b00ea013c87e8dc10382058c2ec9215065a37ac6ca871b859e45a22ecc291013e382487e8dc1038211ac03a804f1bae0b4c2ee826f24861dfc1058dea8523027c0b7848308d615a403a804f0dca1b9c36d8741059e0a44336871b0012381c6958df30a6a185c3318bed02e60d6c05687390e7a20f441787cd0f7a123c8be844f0bb2463270ac097009e37e46ea85db04d638528adc73d105e1ef439c883d0f9a013c1d8917d07f2177426b8dcb0afa198c93a4291813e05bc3a082cf090611ac060807502d6025c02786db0e360a4470383a921fa0cb418e918b1b26054c8b44291852205bc3a084850dca1b9c36d861722b62f9c324866717d9456e34786890bc50a460b784830182027c04b86db052211ac03a816f0e820b3c0278173015a1cf441787bd0e7220f43e683b122fa0fe426b857d0b121924249471b82de1d041678483090a11ac03a816b009e017c34786890bda456c8b88dd50bb609bc38d517182de1a24242868f0bda027c06080970db6185c5f385dd24fd456e04f816f0e820b3c241846b018201d404b804f0db605cc056873d105e1ef43b99281041617748be825124f6381a3a0c09f0e82456c90a80091bc5456e0b786e50dce1d043368483090a11ac060816b0d1e1a2436d85ed1a2a0a8415390eb02e62fa488dc5dd241a372a5f4c6db21ee2fa2875d0b900ea013c91e8df91baa09ac331881ca1730b241698dca9a2b013c02f8ddf1b9209ac2ee8d148e83030404f80970db61d0490a90ea8e83027c0b78483090a11ac0608075012e013c34786890bda42e43a08bc5223615dc6f18dc921fa0b4c8d091490ef52f1637486e700f6114423286db178a19445e150b9813e05bc23580c100ea025c0b890b9041e446c2bb90f51bc5446e9218d60a17305bc2419053a48637a2107c0310762114404187310e5e20bc41f87bd0f9e486204fc16f012e083c06280d1018e034c6fd88cb06c2027c6978d25232e0e4c2b486890db6387c88d87651bae0cec1948e218c2e2d6a697c4851c31027e0b7820f019e031c0698d6b01a237ec4658361018a025c02f83f5013e160c69285750886370422e859d083d349602d82d90185027e0b78483013d15d670f86170ae9232e6b585771bd5027e10780d3018e034404f804f1c3e37ec6b583b10aee37ac106883f0f7645c41fd420d8eaa1df43e2820c8aeb0fd434786890db6232c6eb420f841e15d48ad847d0ae9347e22383bb004a110c37382d90186037c1034575841e05bc2418447012e160c22184490756161c26b9253059a01d40e5804f015a1ce441e87cd0e7a20bc3de92870b1212348cb420f841e15d42398e1e8aeb494c1078361085e15d2107d253059a072c0b78075012e013c056873b0e7a20fc41787550efa1f143a6820f041a385c8c384851b26161c07784d709d204bc0aa8e208ecb446c6ca430184e638020bdc1cb00ea05ea149c5890919083e92982cd00ea072c02780ad0e7a20bc3de873b107e1f143be875506c205bc2b48097041a34bc107858709ae0fe43be875500ea004c00a83b302ee) (ReplayFast.packedGroup 6 0x5bc16c921500b6027c03a804f1aba02b439d883f0f8a1c1c6f183b7229e381a032c16f05b2025c36d83a500c910de90381f6876f0ec4907420f82de025c16c90f480cb019410781cb147e1214702420f80ca05bc90a8d5d013e01d402786db015a1cec41f87c5041e34ac6f18e0520be12147038e0f076b185c88d8bd7086e0ed41db836306b61c04226844f2049083e0b7921500ca027c37286e70db61c1c0b6836117ae190c3338bd882db37bc2428de680cb05bc16c9215013e01d404b804f0db62b340e59033147e378c2418e070762185c88d8bd70f8e05b4417820f13fe1c946b281af1af600cc0ae8064959b05bc90a8d5d013e01d402780ad159a1cec41f87c51c06383c2418e070762446a701c16f242a357403a804f015a1cec41f877d0eaa1ce441e8721159a02d416c809f1ace0d840be80030022019c147826724a9359e90a8def09062f5639e882f0f7a485492c8de8959b05bc04f8075009e02b439e882f0f7a1c1c5668bd50ba638425eac04f015a1cf441787bd0e7220f4390805b234a0eac00383ad00ca380c108804d02ba00b40798d7a959b15a41fa86890d22141c6c784df197619441ff4a3f8396073470748cd8db60b6c45fc097074905be04b90fb02dd1e0693280ac82eb0b2c862416f82de05d470447439b9a1a3c34486db07ea17742f688bf19da2f54061864305ae33bc6f182f3051a2b32329c3b10bba460a0bac16f013e025c344865302ea11f470c905f230e0cec3c091a3065219545c6417588fe11f423c914302e9194e0e5816f00ea013c32987430c8a02b439e882f0f7a1d344668dd90ca605bc3a181cb00ea013c04b8645015a1cf441787bd119a161c26b856902f61d923a1c09f0d1e1a242428d2f1bae17b42ee8c268ca705bc0ffc7071c5505be23981ff1b9a05bc04f8075012e013c32985870b06135c2c486450e861a3c34483f5086217742f687b919da20f432191708ca7027c03a84850906381470385dd076245f488d87bb07ef20fc3e241ff88e6072c0b7809f00ea025c02786e90dca0fdc2c3858309ae1914056873b0e7a20fc41787550efa1f143de874d086207fc6ec805d20be461c274817b223216a451f917688670b5c06141ff812e161c26b80750396013c056873d105e1ef4218873b107e1f143be87550e7220f43e685830b12123422481ff0886385a0ffc09f00ea07fc228920f1ace15dc6f34431809e194a1fbc1cb02de027c03a804f090a120c32280ad0e721cec39e883d107e20bc3e687c50f7a0fdc6e98dd50762382c90c43f780ea072c02780ad0e7620fc3e2877d0eaa1a2434784850bda120c04f84311c2e0fdc0ff84328863027c36d843106c235b62ee8bd48863490c8bb416f813e01d4027816f1ada10c47078dcd1c0a073482f8e070c8a02b439c873b107a20fc39087c521ee446a6b6c47108da438a218c16f0c8a05d42188e12947f0b5c0cb443180ea072c02780ad0e7620fc3aa8739107a1c840e5809f00ea013c51f8d6d06c205f400184309adb417c39d883f0f8a027c03a87071ad9462e02780ad0e7220f43908067000a1dfa88ec2f90185446e90784331bc611442bb8d64a1ef013c003925700cd35b67128def086615dc2288d6c9c271c1c6ed4a3f8e7220f4390804f000e10c6137806687ef0b4405a80750892112c2288e131ace15dc0238de7242602520ffc1cb00ea10c49218de682df027c03a804f0d1e1a241fa846f03fe19142f6816f1c1e37340e685dd015a33b439c873d0c8620f441787cd0f7a124c2b7865282df07fc322846f013e01d40b58097009e1a240e580ad0e761cf441f882f0eaa1ef432984d707ee039451f8447004a00a406182d702de47ea51fc73d105e1ef439d883f0f8a0fd4237809f00ea28fc8d285db0bba10cc705d20f08a22a0e6e485771abd28fe1d890ce87ef013c23783f50e7a20bc3de86530e7620fc3e287550e7220f43e6872103961a2434785ed07ee110c22384490756123c32491a487ef1b9437485a508de0fd404f807507ee46942ed85dd0872376c6d98641249d0fde04f8075009e001c00983b107ee01940bc8dbf03de3382329c3f521ee0fe20ffc46f07ea027c03a804f0d1e1a240ff8e0f1b9a073432285ed0bba02b467687390e7a190c41e882f0f9a1ef4249856f07fd10f66b285771bc507fe23783f500ea025c02781cb0c8a121c05681ff09ae10f403a81cb009e02b439d883f0eaa030404f816b0ca647ea0ffc73d105e1ef439d883f0eaa1ce441e87cd0e42072c05a846f013e01d404b804f07f20ffc1d580070026111403281790892063c246858903de17740ff8db2887b02ec148c689066a050a0b7c3350289027e04f928f012e1b6c0b790ef150505be51f843d02de15a488d829100ea025c6eb8dfb1c321d94135905f0392387c23c911d236e37aa148d11b02de025c1488e0aa23710f404f8e052236417c8f54a83813e382451fc09f147e11cc8c580091be60b24541518b813e0a440b780970b0e160c21e8a3f08e6485426b80750dd21b9436d82d923160ea487e831d065a40cc2d484e91bce364416791c8a31728fc2399225150544e62928502947f10f40b780970522160c2c4858709ae1b9437386db08e6446c705866d2172026c38d91872272198c8c581c902e636241358a3ea317198c2398075009e))) (q (ReplayFast.packedGroup 6 0x387a032c065013e0a841478009013642e41808275009e017c34786890db628e45378651051a185c3218a6d230a417c2f64301851e05bc2158dea85d3135c2c3428f82de0c0403a804f054201941479215217a02b439c883d0f12027c85e82751852190c177428f82de0c041508075009e191405687390e7a20f441787890ee60a3c1748e09013e05bc32286db06c22f5c8cb91a7009e09ac1db8e2885d305bc704828f02de0c0403a804f0c8a02b439e882f0e9a0ba46ec8e1285d305bc1808075009e19140568739107a1e24150826b07660ba41dbc64905dd0ece147809f237210a48bb820e85d302b439c883d0f121b6c3bf820905d10a3e0b78065013e0a3a1b1c2a3054e2072147c6890d1e0fd42f686e50dce375c33685dd051e33ba180c1cb1c110a860b780651bf505be2398065013e1b94373866d0542026c380816f00ca0a84004809b0e36372c1808ddf05be4912180d05f1bf2027c30b830114dd0a8603286e50dce19b40b7809f00ea025c02786db076e0a841d992151aba0d8c0e580ad0e7a20bc3a686630e0e2f6439283610eae161a1d9c2a1076e019437286e70cda027c04b86150efa072c0e483b3147d1df632283b700ca1b94373866d02de027c03a804f0db61df46e683630cc6183c13585d1103a1dfc15391e88efb191403a804f015a1cf4417874d0e7220f43c483b702de198c38382ef04d637646ed42a1876e019437286e70cda05bc04f82a1242a1df41b1ce051bc6198c82f83628efb485403286e50dce19b40b7809f0efa1214107477d8db6379c331836117b10a861db80650dca1b9c336809f0c2a121451f809f00ca1b94373866d076e185482f8645018201d402786db0efa3734703866304d633cc40e8617054e0a846f1477d813e019437286e70cda185424280c10db61df415082a71c2601d43e2c04f04d643023bec16f013e083a30ac68f0d1217b430743b780ca1b94373866d02de027c03a804f1be637dc56681cb05aa48540568dcb0e7a20bc3a683b706b6025c2c384fb09ae13a46fe43b780ca12141ad43b3a266363a0b7c065013e1a3c34486e50dce0fd4336816f001217b430787c71b961774147c64319d905be03286e50dce19b40b7809f012e013c1d99215159a0a3c51f85870b06198c30784d70b1229f2147c3b3242a357404f80650dca1b9c3368acd02de01d402780ad0e721cec41e883f0f9a1f141478de30cc60edc247927d1c0d0a3e1d992151aba01d402780ad0e7620fc3be87550e7220f43e68721013e019437286e70cda2b340b780970c2a0d8414746158cc6124c38385890b0637ba1d9c0650dca1b9c336816f07ea027c03a804f0d1e1a2432285ed076602b40e5860f1be50ece1fa86890d1e17b437286e70cda025c39e882f0f7a10c426b85870766183e33187c6876737cc1adc7071bfd05be032809f0dca1b9c0b79215001219b4566835b039628fc6f184830cc60d8e703861719e50d6e04f806502de485400486e50dce19b45668d5d00ea013c05687390e761cf441e883f105e1c843e687550efa1ef445f828f06c20d8c1ad8d2b0cc633cc249848f0c2a183c3288553234a0ffc35983b320490a3e04f8075009e1b6c0be8bd90006004403382e5051d2b3636d922f17ae190c5ec48bf8dca1b9c3368de31bbe198c67987070ca237bc8be84831bd1113e6ff84df1b1905be1fa8065013e05ac34786890dca1b9c33685ed02de07343e386631b9637fc22785dd090633b430b8e148f8f33cc3288cee889f0304922416f80ca42e437286e70cda030404f8075012e013c36d80ad02de1cf44178773089e0ea404d831d236a372c380c66304ea29c2227c065217205bc1438075009e02b41fa86890d1e17b437286e70cda027c22787c70e02376c6e6848306c2456c2ed8be88f8f0fd4344868f0bda1b6c6e5922f1ad9113e03290b9089e370c380c07504d617748c5444f8e0e37ca0b7c06501821b6c0b5816f05420a94153802b07ea01d402780ad0e7220f43e69245089e43ac243444f888a11240cbc663091d05be1fa86890d1e17b437286e70cda3452032c09702de0194235847308fe11e47158e1f1a3e160a032c16f05b2025c0328197039645a4819419782de0b6404b86db074a065c032816f242a027c03a804f089a4894056873d105e1d3470487070f8d11366978e09041f1c1c392419782de0b640cb86db117d065e032816f242a01d402781971aba02b470487070e01065e032816f242a01d402781971aba02b4704873b107e1f14032816f242a027c03a8d67089e120c1db8e1e832f01943838e0880cb05bc16c805b012e019410781cb032e40ca1dac5872272160a107c20f00ca05bc16c805b00ea025c027844d244a02b439e882f0e9a0ed43e38e0f147638123e3c2d9242a016c04f80970db61c942c385831a3e1d5c1b08bd70c2e28ec70b475789ae013c6f384fb09d2362c6f680ef02aa04ba392c6db1c3637bc82f8bcc876b01d4027816f089a4894056873b107e1f1490a809f0db61c1c6958de31c0a417c1da8e06889b01940b79215013e01d404b804f089a3574056873b107e1f143808de31c1e0edc2c18d1f1c0d1c0639e882f0f7a1cec41f87c50eaa05bc90a809f00ea025c027844f0b0e160c26b8d1f07f22f540098756889f027c03a8def1c620edc712444d80ca) (q (ReplayFast.packedGroup 6 0x1b6c04b818d01ea03a4876818f0e2a432402780ad0e721cf441e882f0e5a1d341da83d324e2020415d8d5e87a701e43e243b5809e36346bc8acd1b950d8e0308097126a368c6d58da91b3e01e423c8363039e0a3c8c38d8486c709ac06880610f16013c36d80ad0e721cf441e882f0e421e243b983b51b0a0ca43c0824b0c8208241b143b584d6034403086db076a009c15182a705d6198c6d643b5812e0174027813d063a470c1254017860201843c58017242a24d4864871517aa24d436d8097031a03d486482d507ea45d402783b514fa37a21dac2d5009e01e40568739107a1c84030878b21921b6c04b818d01ea185c1e9405f9bf2185c6ef401787ea0c0403086451a3e432400b828f0f6e19643be40178602191468f86db012e063407a80e9004e1a24864871507ea1a4402f83b50c8a0c0468f90c90e2a1b6c04b818d004e03a407a805f07ea45d402788bb015a1cf4417874d0c2a0c043228d1f219222ec36d8097031a03a438a83f522ea005c22791d90f8b0a9c3e248bb8d221a241fa85070d1e17b403c8d931c4a176c26f88ba889f37e49258d8d089e01e48cf40179a3e432438a86db012e063401380e901ea017c1fa9175009e005c8f38df900ee082c2ed910280bf1b6c06082a500bd347e1fa86890d1e17b48ba80610dca1b9c6d58d9f0bba347c336839917d1347e2ee807900c2368c13580d1009e0c843c04bd9885e2ec23ddcd910f7635f2536c5370a66409245fcdd51b2635fc13587bb8652052487047b780c2025c3448691039e07141478d870b0e160c2ce85028e2b025c06780d122be358a00bc3b108ea01e48a086db012e063407a80e92192013c05687390e761cf441e883f105e1c8438a874d0ee60c9c00b86159b1235d48ce9262802f1b6c04b818d01ea03a4864804f0416005c0198d791ade09ac19490c4864f1b6c04b818d01ea43246ef8d771b160c9c6e4449d84ce0c7412f4431a50a42f46ef43d38e36013c6bb8d8b065700cc936432782921c62180c0610f16025c02786db06023694893818d23ae00a407a8d7b02920c9c03b82cf0c2e381c223846b09061c6c70781d123e90c9e18082a105ae378a180c0970dd21b9c1808327242a0b6430a89350886111c9398d24864f0c0403080970db60c9c195905f088e36a4014818c86570c9c322830100c21e2c04b804f0db60cac864818d0c2a03a407a82d707a6161c26b84310c2e37546c98d7f04160ca40a481310e9e207c3ba923104a110c68648de91b16073c1d943d385ae018414783b307a31c1c87143b38db6025c0c680f501d24324030878b009e01e423c86171b9235dc6c58149065204b43a7881f0e7e02b406780c71b6a444c6b0432b80c2025c6d4893500ba0b5c51d88be864f19141808061012e013c36d83b30b0e135c21884290886111c224802b00520eac1dd90ab1b4e367c460803508fa10043dc87bb0f8220f441f87f70f6e1c543bb83d307a2485c030878b0c4216bc691804f227a36841058e29236a005c139832b064e127486c44318602025c1d985870b060fd434486910862432489c4431a48624d21d9c30100c2025c1d98447005242ac45f43b3860201843c5809708620ecc30a82d724b6479a218c3f522ea0184147864506021e2c04b804f0db6034c5ec90c9031a185407480f505ae479c5368077015a1cf441787bd0862137c89f4bd981a60fd48ba80611b3e36ac2ee80648c2b1bac37486db0c2924d60309210876701846d6430186020ecc3bec0c100c21e2c04b86db090636b470f818d0c2e009c1528dea876707fc180c0c10176025c34786890db624d41d9830117b243240c680270efa49ac68ac40b090d0c06030893507660a3c32283008767030405d80610f16025c51d84830766185c70b430181a611ac0608097009e1b6c5ec90c9031a009c07480f5054a017c214905f2372374c6c88d7d00ee0ca40a4914a80bf11ac030878b009e017c03b80ad0e7a20bc3a686171baa364c5668d7e80bf11ac060804f00be0c046e48d8b00f20ca4056914d235d2f66030878b1b52417c92191ce94fb364c6bf8077006605248fa49358d1224d4864865901761b6c04b818d004e1a3c1fa80c10bc61df232cc6db0182025c0c68027054a03d407490c900c21e2c53e84830cb22f560e78d93179b185c6c5465985aa01843c58659147217748d34acd865246b232cc0d308d6030402780651baa0c046c986591afd29f686486db0182025c0c68027054a03d407480d30e0e29b2537c56f197129b6030828f05aa013c6f78ddb1b32360c32cc07704160ca40a48658947317746e4493580c21e2c92191cf1197120c45fc7071b5d1df6344833704c91d5e1688dc88c2b43b40c6802101ea1854061471b80c2025c06780c701a637046b591131b591c0626f92631b01185606f80e5037910ae1fc83b7a20a1c82150c061012e1b6c6d282a11bc50ece03080970db636a41508de68603018404b86db1b5637a4150d16f03190a3e0e781d31b3243246d74065809e01e43bd917c80c3019406880d31bf6018403280d3019e4a220b7cdcd0d1e1a242f68e050bba33b204fd10d0f75018603280d3018e034404f86db1bf63824465836102de018413e8a3880c3019404f86db00c224d20b7ce090d121b6c6eb833506422d52032c06502de11f423c8e1920be) (ReplayFast.packedGroup 6 0x24c17881af24050a46693868f0d121b6c6f385ed14722d645c58b9f02bf0d7c1ac853b0a6a1c0c309860d2049025e382835706ba29b2034c6e90dca01a49088291012e038c15091870602057c27785a104090c060349211012e0a848c383f500c20c04703928d0c2e0c9e7078dbb0dd21b942d28e090b1e338a180d18707ea484489e83d106c2461c1fa81270db611e430b888b17ae14e41068dc5107e1cec05680d70ec90a8614882a1208a379483142a18522038c37486e50542381c70287430a720c0470742a18dd21b94150870706023892150c6e90dca0a84180c5830b0e13ac2d442a186c2185c3838a3c812f025c0af840902be02d424385790409029e30b85d917d9025e034846b00c244f41509187214e025c7038dd51c2e029c056873d105e1dcc8df91b4812f44f403482a1230e429c2b4846b00c20c046e68e05012e194a180c1270db60d8419383011b610c9e2ba876486030d84344868f0bda429c23586db0c2e08345f3883f0e7602b406b8db30bba36f2150c48707ea0a848678e0685431b9437485a508d601841508e0f1bb63714715872500a6035c91d820c854314e422687071b76163c30b8ce28523005c34786890db634f46a18d4706c2185c5eb8581230e17b43998d4482db1494102415f80b20a420a4c0e30185029e70f80d71b7d025e70480d71b7501a6030913d002e34fc6f48dc900a611e404b8069015a37ac0668d610076418a034cde908f23724029873d105e1ef439a80691bdd025e6e48de30d1e1a2437286e7249a15a48c3816d0bda37ac51c83350cce37c4190865f174101a68c385871bce135c1d88a390801018603082cd05963732030c7571bc5017e18e8bb1237e14e41908dda802f1b6c04b801721de005c04b86db00be434400b8061012e1b6c034911f1b4101a603480611b46367c135805f20be36a4214815f01520274053804f11821c4c714405f802e025c36d82a1031a009c8b586db0542025c0c6801b004e4324034801700c21e2c04d805f0602444c8858a1d047a0c440a48617055635a20a4c6db012e063407490ed031e005c87490c900d2057c04e8d77064e362c019814923990c060af80610f16452430b91bc8543005c04b86db223e24d2034c15f013a01a20afc0170e36057c04b911682bf057c04b86db05420634014844701820c02150c15f00d2417c00b8061009e1a3c3448d9f1b52368c13582c5013617b423e85dd1a4221bc8db4069802e018404b804f0d121b6c16d90fd07520c7419c90c91b3e3674137816300d21c8441e876f05a647020afc017012e1b6c87780170d12057c15090c90e2a0ce492342a181a2033c00b8061240a36720afc017012e1a2436d815f05820ea415090c906710a860308d9f058a0b2c6d192431b41057e0af80610caa1e2a0afc01706020b7c0af807700f237a20afc0610f16057c00b82a106020b7c02f804f015a1ce441e8721064e185c91f8dd486031b6c04b83a5002d0a860af80611b4636ac6cf847904d601846d58079002e46dc49a415f919a005e0308097009e1b6c18080171b4a37cc89390c9031a1c54013802901d203d40af8e0720be111c2228e05018211ac241844905420a946ae8e0f00ee07441b180ac82bf018400b878b02be0cae6e6828fa42a185c6f141ff809e02b402787390e7a20f441787210e9a018c24e812c82bf01e40308017224e369436d8097031a03d46bd814921da063c180871523ae37cc38c8723107e1cbc0af81c31b7638248898d6508a2020a0afc301002e37cc03091271b4a1b6c04b818d01ea35ec0a487150e321c8441e87490e720b1403c80e9009e02b4097846b08ee135c2c38e0e802f0c040308097009e005c82f815f00b6485421881ff013a02a414784830b0e111c22187b709ae0eac22490c91b4636a41fc8dad0f7240c40cb41ffa0be10a403080970db607fc6d4818d0052111c24183d083ff025c02786db065607fc0c68715005203a407a8447088a11ac241844906b60d8c056807700e6362c6f78d61222622e21b1c04f0e721cf441e882f0f9a1d340cb8d950e0238aa0ffc061012e013c6d18d85227a034423e80ad0e7a20bc3de81ff088e0eac1fc84d709be161c6d7432b80c2025c02790c91b4644f4068847d015a1cf441787bd03fe111c01483ab21a907fe03088ca82bf005c82f830100c2025c027815f013a02a414784830b0e111c3db84d707560eec8648da71b4636a46cf803504d610ac033415f8602450400b905f0852018404b86db02be44a46d48dd301a243240c6826b01ea1eea0afc301002e025c36d815f031a00a42238659090607fa0afd141085201840278da31b3e230423e80d104d6462c389800d0499005e030878b002e485449a90c917aa005c90a89350db6025c0c680f506021c5486480610f160b54027815f1b2635fc6f48033029201dc896804f2175057e00b9215126a1b6c04b818d01ea0c0438a90c905aa013c03c815f08f202b20afc0610f1648545e6804f0e7220f43908617065635da00bc0170602018404b86e90dca1b9c36d864506c643240c680f50766073c0e2828f1b1a36446c98d87090a161c88984e90cda36542328d571b2e198c228815f129d0ece18080170c8a0d8c36d8097031a03d438a90c9076622fc89443b38c8a0c0400b8363076611e48ec82a700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x185c69f406980520fca030c05f2192005c34486db067601a40ea818d004e47fc030832705220a0c6a142918db607540c6802723fe03a487681a7222605ac8f190c906b61ba4373846506c60a446c9814b1afd0c9e02f806903aa444c0b590c90d120cec37486e7064e449c7038dcd1aca0c94704846508a238441388a2c864f1b6c0ea818d00360084072911302d6478c8648071064d0d8e0bc86e90dce11941488de91b26387c6b48077039e04b423980cd22c1083e1078bb0864f2ec400b86e90dce34f46a38d37065210b42328b5c80d3017c00b80691a860a0c00b83271a850d66071910e83d307a45d8406980be4324344833b00d20a0c02f90c90d120cec034832780ae038c0388301807a1bac37486db23e50a465d88bcd085a0a445ae42ad837a43b2148c3290c2e37220f4c42d03d20c8c5ae420f885a2d72106c03f20c507a66c4832116b905e602880531b1101a60b591e3002e1b6c6a386171a7e0b5c152802721560784148405f80be4854034921082bf0d34497406982be381c02f92151bc601a430b8df30dca1b9c3368d711c11057e372806900be485437386db02be083a0b6c2110481057e02f921500d20ab437286e70cda1b6c6ef8d271bd6198c6238c2b02be2eea034c06900be005c0b68d4280d301a400b8d4702da017a034c05f02da01a20b9c40d0a0505b637286e70cce038c14082d9060901a600b92150419017e34486e50dce017c0348da50cda0c02034c05f002e1b943738075064e350c7038dcd1be6014c162806923d605b40ed8e090cda0364331817306b2029a0b9cdcd0d1e1a240e48d8f230e17b4702860f0bba05cc5f4416d9be637343448e0f0a720cd41348e0f147e005c6a180e1058a014c03a8e0903d21cec39e883f105e1d543b9816d1b1e03bc19281790496063c8f081fc82db038402b86e90dca075c0a1820502da1682034c32700be381c6f98dbb03823734162805300ea09a47048df31b7603540348739107a1e2417786651c210d6639c883d0f9a038493a8204864f017c37286e70cda1a24180c33506021b6c5dd839516d90c0632191c485e30ecc5d042918e0e3532107cde906c22ee4321866d1775083636d8d3f0c2e0d845dc41e981b211c4056416f8e7e02b2053c46d233501a623680ad01b2035c6db405f80be490c908405f80be0d6402f80691b9a381c0b7868f0d12185c053833b1b1e179470885d52331029e0eb81e5064d017e344805f1baa029c19d8d930652414c34786890db60d845ad86510bca2d62053c05f060201a202fc069014e1bac37481e903b615dc0dc82870d12017c19d868f0dca1b9c23286670bca0d8c1ca842b0652375c5e28a82814f01a40f4868900be0cec32281db0d1e1a2437286e70db60ed433385e5041a0d84053420d9b920f4c2ea8df083d31a2402f833b02de0fd410685770d1e1a242f281e8841b479c1b0820f05e1017e03481e503ae19140b783f5037e1bac37486e7241608342bb84650372017c148420d80ea1b6c1e883610e0e1c946e28e2b08f2185c10680d7107e1cec44580ac85232ec4148817113650f4e0ed8075037e02c405b80171a7e37ac6da8dc91b1600ec23680d700a60ca43c0826700e10ed637586e90dce1b6c23281b907a60d84148842b0652375c6d983b51abd10ae36d8d871b2a0ed46ab43d39bd636d46e48d611b1611440c9832913690f4637286e90b4a1b6c6f58db5251637bc2c78b89072a2f4a1dac19308a226fa148c6db16b62d542168b5282df01a41488e0702de185c1acd2431bc505be0b78d8f0d120cec6e68e050bba1a3c2f6919882df373470285dd0d121a3c2f686eb0dd2049c0eb91671b7614e40b786171bc610f42bb8193037227f2148c68900d21a3c2f682911baa176c1da830183ca433a148c68906b20cec92186890d1e17b436d82910602374c6e48ddd06c2185c6e743598d1201a434785ed03ca0cd45d885391bb60c841ac43b58676364c1948b6886030ca418083611b150a4636d829106c23882034d24300d107a637286e70cce1ba423281e906c60ed419487c71bae197c6ee436386c60ece328917a86c72e2c5cf842d16f10d6636d85390a7614d46988d2d173e2d64309860d06be0d64381902483d31b9c37484650db607a46ca8d5708a22efc1ca8b72854345fc04240698d1e1a2436d80692422072c0e48a3f1c0e37346f18d8f230e185c2f68e0502de17740b98be680d3018434480690676484415083630766381c6e68d8f0c2e0c941e8432787ea4a3419343d181de082c02983f5171a4a34242858709ae04d43a7881f0eea09442ea8e1087671a2419d80610db60d841d98dd51b26014c10580ef06522d6c38386511c4a094424285870eee135c3fb875102690ece344833b07660d6e190835a841f083c1dac53903d20ca46ed43b386c20bc21b1c2a10d1201a419d868f0bda0d8c7038dcd1c0a363c2ee861723310d8e344868f0bda0a84908806906761b6c1b083631baa364c2ed832916b10d8e15092110d1201a419d836105e21a2434785ed06020d6e1918d8886031b6c1948d91179a1cca178c6db1c410a86908868900d20cec0308de31bd237246c5832908f20a448f384850b0e135c0bd84850b0e13a42c180171a7e015c37486e50dce37ac2d480cd1ac228ec150841708bd0a8601d80e3012a) (q (ReplayFast.packedGroup 6 0x1c1429e47bb8e5e48a439087c30f751ef682482408f77019c00383f88f730b142ea866120b609323dbc10d043e00b23dac3b903d11ece18e919e8f63135c3d7c5d103d11eb682482448f53175c3d3c3ad07f51e7e0f182ac8f3b0f8c24e41b1836202423ccc027213609123c9d1350a6d1e2e237872e8f0f00fc8874785863a0e9a3c0c3bf077a1a523bfc06321be14da3bec70b20691dde070803d221d1dce362833486a71b341a9476fa352019a0ffc05b03fd0a8603982a08ed3014c3bf476580a61e023b0c0790f5d019623a80648e270154389475f88e2493a3abc2c705dd05ee168817a8eab01548da447788ee45e23a7c0ed24651d3636d90688e93070c930474788de46922c0c07324a1005e00b85808db31a7c36c4067809e019a031c04f00c5171e34c85c682ef01d40bb424b80a6092a042c073010905f603a817c87fb01541fe43fb80aa0fea040c073010110d603c843487f301541fc440180aa10021ffc05507fd09460298250849b014c126424f80a6093a09ac051026904be028812e82630144098413380a204ca096c0510259020e0398082862f1a7418b44bb8d3612ea25fc69b097d12f634d84bc89731a6c25c429580ee0a5221cc079087112de34d84b68e8b403c4ec45c98d3217222e1c6990b85171634c85c485131a7c144474380b2454239fc83710551cf641b87e68e7720dc404460f908a183a39cc82f10211cd6417879c8e6720bc3a3472f907a436a392c7b50f4d1c8e3da87988e371ed43c347198f6a1d8238ac8010ffd1c1640087f28e0720043f4470190021f7a371c8010f951b5e400875e8dab209440c46d3904a202a2bac8510ae91a1642888148d031ecc41146598f661f52187c7f7061d194e3fb88208c8b1fdc4094619903e1e7a30ac81f0ed10e1641f83848c272134371461190961b8a307c8430dc5176e42086e28bb3212437145cf908e1b8a2bbc82d0d0115d64138680870b1ea41c2430f8f260c3a29dc36103960b341cd417580a605d229bc0ef00a2445229ac0db0076443a299c05b23f1135602b90ac89a71aec85144d18aca423a267c69f2079097e02d825e84cb016c132426380b6098a130c05b04c1133635184ce827b016409e414380b2050a0a2c0590289050602c8140827f016409f449d8d42173a227c6a309a9113635184d0887b1a8c26644318d46134a215c69f0da9104e34f86d686eb1b6c1ba43718db60dc21b6c6db06d901c6214807087a71aec84b43d1802e35321dac0171a950ece00b8d468733005c6a24363802e35021aec0171a7d0d6e00b8d3c86af005c69d432b802e34da193c0171a650c6e00b8d388603005c6a142f1802e353a156c05921cd0a4638886fe851f20943c241b580b2075c09e41b3836a1bf40d942898a521af4369420f8c720f8c22f41f38b3a08020f4c05d082505e60ed8586828f1fdc3d840a785a2014c0e59249014e4312056c32521c1029e3b9882f0f5901c602f86db00e20e8204bc56f158d01c602f82db238d01863d987c880bf005c344805f2192018419b80711a8e37e46c99267012e09fc51582771c4d025e344805f21920cdc03080711b26499c6fc91891ba901c602f816b0d12432419b91e300e20a3c02f807102d6449c0308df30d12432419b868f0dca1b9c6e683250cd21794708866105e101c602f90c900c201c40ea911321da069c0b58689066e478c5d8842f085a025c90a8431014e07cc191820e814f1bac3739215057e01e436d8d8d1ade355c6c5803701960aac0a38a9107320a8204bc05f02d61a24864833723c601c40ea91130dd21b9c1ad8465041d01c602f816b0d12432419b91e300c201c413380971b7637cc195816b224e070c028807923c61b6c19282c516c62d442179153054e0a348ec8de2812f01c402f8061012e09fc02f816b0d12432419b91e300c22ec4217807104ce025c03c86db02f20d6c8a081e9014e02f40df81e123fa0a241568291220e02b2148c1bf1b6635cc8b180eb029649a2056c6db01aa43040568b510e7a0a344178d770e9a0a42156c05f0dd21b9c8ea846485132ec436d8d29248a37fc30886190a6e14cc5a8835706ba1c1481240a7a19205ac8f181e906021bac37486850d1e1b9c36d90ed031a009c07a81bd0636023c12283e30b9d01c602f8061012e0c0402b80a7215602c403841f38dd21b9c23240a781ea0ab204bc68921920cdc00b8d431a8234dc05382c70646025c515921504d234f2053c07904ce05ac14490c9002e1a246a18d411a6e029c1638051039e465404b91d9242a0a9c19d8bd92181029e03c81d521da069c0c791132192005c6a08d37235634cc69a82c700a2073c01b81f301021cbc41f873b014e35220f9c017054e0aac8ec8d3e828f48545e6889c812f01e486480171a82465469b8d3b00a2073c04b8d3501d6051c0f981e11a9a11dc05687390e7a20f441787630e9a07dc096812f063a15ac5d841f3802e432469b805100f243b40c781f30ece1da4417881f0e9a1cfc09780ad09ae11ac23b85871a99025e00b8d3f1a82347437586e70db6475407a8d33057e42ac1558aa5153a078454886110c32025c6a642ad8602015c37586e900e246ec05882ac852303ac0a3812c80c3017c0b58061064e099c3a2828105210c9e030805b00be432434490b48523018490a80171a8e) (ReplayFast.packedGroup 6 0x20cc3ec84bea0db1efc8c0905122e6002c09750698b5e18842e250638d261a2c2814ee18d4a3b822f5c2d122d9179e2f5868b0bcd348e31e8d229b2307246c850338c5e172235cd0330a522184834815320d202dc0578861040a40cc284805d00ae418c83681590a5a108444783cd11221ae424c8deb097541b605d80b700b21614788484b802a00144255069816e02ec02c805720d21614727506990c2418c0958890a0c73c5c442505b8c661272829c549231940f624c84b6a067017402b8424a0631af4816c05d00b2128c2814fa582ae391a7d0c14f1c7938fe723814b1c7d3b660b1815d02a63b627a4c25121ca04d278bc05b00b21afc19c4d638722358a770c38f20593b3e83e84b69d63017402d8ea98b6617a274fd10f003a097a736c7270f7e4a0c1fc4845838a2112733c2c50ed102b60a980ac8e271c4c1264e65854a0a7c718c38906dd38ae169824c8edf1dbc3e84e29817e02d41024e27877610fa712c1c521e538861c5902c9c3f14e40be4e1b839203bc09a4e1980a207448e94e1781ba06a40484e158952384e1e486948cdf0b2c128466b8cd61bbc3374e0f839e04d2705c3910372479441b4957947637f248bc6d50fe1237648b895711ba041c4f74957820604244ab4917922e26b40828b169c131aac3674e078946381636286949c0714b48524dff8b5e170a6fec5610b4937ee35486ce896719ec25985c69a9315446a44df98b6612726fbc6c509f937ce0168647099a043c0fe4df18a9215b429e4def872218f404782be9bdb0f641f5802c80d3006c0344047808e0262408c81100cd37ae3eb8de98fc6138a6f3c559020a37026f2c5510d360c341ca8da29b7f188c6df4de38b5a1a648124ddf9bbe3a8c2258e9e9bbf11442298f349bbb3cbc1928fa497af0f345eb4d779aee165a6edc52f2101149e2938d2c9bb315dc38084b69baf18cc37f4dd58ace11926e9c2e305611e5e36987969b9f04040dd4dcd8d8205ca6e5c55d0a3e2f326e4c6130e32068a6e2c5af0b89370e24d84b89b83126428784b89b7f16bc146842d0c3536be2ec86d30b85368e1bd8da29b5b36b46d74dbd893615b48154dbb9dde06647614dad9b5a3b9c0cc8eb09b5f36bc7a44db78ada14fa6dac71f097136ce24d8ac7958e173a6d8cd2f096d27f634b89fc9b5f3b840cf8ea89b5b06440c98e8c9b57066475b4da985ba085c1304da7a1be04b26d2c2d9042209f41304da38c4a0a342ed87a106c9368610d86949b3f1bcc37686e51b3b1a5410d90569b331fec2cb4d9780ee0b0c8e94d958b3a16126c9c5dd07fd364607787409b1f03940ec80c29b1b03940ed80c2853b0b5c15b82130539362e0148d6f0c8e04726c4cd891cda09bc7d04d8984ee09a413a8e649b0f189c6ae4d85909e20c26c1c405005923062b0851f094623026c0c5af0b8d20be41783f882ab3a5c0aa8e809aff477429f4d7d81ba3a526bdc47308f23b3a6bcc049024105de0e480ef02ed35de38a86109aeb034c23687409ae70b7c06140eb81d603bc741474180a21d026b8c04d005935be2dc8d6d8d861a526b5c47d0ba60fea6b4c66305dd05160ee80f90289359e1c7909a9acb0b7c1cf430787260a1c1b642ff860e02cc17f4d638ace023c0de4d618dc2142c8494d5f86463c5a6aec5ad0b89355e24c850b0971352624c8d489a9f1b84285856f074635362cb8d4b8e2a21626a4c50b074612e43ed88549a8f17fc3674d458aba10f26a1c6bf024b1c2c215411f824a006c08f4d4187260e8a69fc3e1089d34f621e8d3b8d26127269cc2df074d34de21e8d358d1a4202699c70b0dfd34c631986709a5f1c043084d2d8d7a4202695c70d210134a62b685490b2d349e3ec88070b8619ec25b4d23811e11a2690c6c50a0d347e36283369a3b128c2264be987ce113a5f3c70f0dfd2f6638785a897af1f6c25b4bd58bb22f4e36a861a979b128c2664bc58ad242725dfc52b08792ec61c9836e971b1b5c3084b8b8fb215bc3fd859496b70f9c8364b598df61bcc33345418ada15025aac8bf16a7126c566c7ef158f1f6c25c4a8387c611a253ec115086129b62db85b5005928fe28b84b7079a11a2179c2f3223928f61c486fe917f152c45f4a3b83f607e40614a398a561682516c5db06161e841b449fda3ee1b3a4dfc30b06d124d6109829e919b20d440b48cb8b5e186a460c117099922fe24d854291770b7c1b591ec9173014c3e0918121a645cc006824c911701e423c872e90df03740614851803608f2426c443088e0eec103484b87f60edc0334849890a0754279901303f615fa423c2c905aa399a422c2c70735210e01a80d104f2019a420c2c7107f474c0a3839a907b032c2298039054120de2b081bc905f0edc8ef482d83ba03e40c245a7864604b22d1c5a70de2168a415c695209200b42da8244904f073c194812c904b033401c84570109208e3668606904314942d0481f89f604fa40cc0e503f90f0e1e283c30d2920563e183f8902701dc16690fe90234374126480b84de05d2404c6350ccd200602c81e301851ffe0f2813c8fef006c88747f3874a0e2c82b47e98ac61bfa3f3c361039605da3efc3e108bd1f5629084a321491f2e1d683f88f9300fc26a4733849a1cc600a83fa82170b142ea86610cb50206040810b0e661cc23e3c3250a6d020e22b80828f8b))) (q (ReplayFast.packedGroup 6 0x47fe21586bb232547f634e913d0c86194468551fb870227628fcc6491955478e5088109196106568f1869b032947de887841e93eb190c4fa4cad8c8619446804c858c86194465648cd8ada15bc64242f985f223348ebc6f10ccd4216367849b210946ce38291a1893637c28c3c02d22f312ac34a48cd887602fc05d88cd16ab1c3c33348cd8cd60ae423482f70db60e24699829720be0a1c21491b3119a46841f18b54a1cf126c8fb88be96ab1a748c391b522f238c407c8b550a12439c28b84ff184145e61c983a7234645e25aac16b16a9468617b86db071234cc8d048cd857211a417b86db071234cc14b828707c6478c8eb83a7234623328ebc3cd23c647e4718816b23ad47e65988b3b169a126c28b8df123ef421c25b51b3857211a414c91b2998715cc66151c381e60ce28d1c4ab027234828bcc69d236a468c1c091790d3a0e04084913d2385479e084810711ad23364668b0085f30be48f351f3a3e6341a17cc44707760bdc17c801f20be47d68878420a3cf0aec8f351f38ada33d2842d0851be1461e8c39178832b2bfc4d28b031602475c2b6913d032a066c77548cd9652423c4668b02a3db03648954b5596aa468a8f5c70b0ccd47a63108c2e96ab1a741c08109227a2d5461251e7888e0eec8f34d338d3e34ca8f3c46923cb1bc433851e3a30e46128ebd08f23ae2bea8f0c70f0b49476634186fea3af2bfc58188bf17a716bc5e987f0a3ab0b7c4ab51cf8c8630428e6c701107637ea8e4c52f0b41471e89e86431a2547162fd91aca387352460c51c18c862d12592c3a3164946fe1f18420a37b1a748cd4a2d8d3a32945168bc8a3770fc423451b9a36e44f43218cfaa36b46d48dbc38113a146d6617869d227946ce1f2802ca35f142420951ad8c1e46ae4198dfa86d3184c2ec87250daa0da28d3d187234b44f43218ca6a347276c1a58990a34331248cec34b14a1466e89e8643187946661c089d6a32f20cc367519583de25128c7caf106fa26928c4c69b160e44f4581518795f60e044e55185962e2c6c8c1c699227945fe1a08b66a2f745ec3138a0aa2fb0d045c149538a22254a516c627145945ee30f8621141945e6607913d1815269e58b89a715e62c6c34c86210b5e0df45ea513d8c4244f28bbc379145944f62d78bd4a2670de41c089bc9b931a6c1c081091b9143b61a08b6aa157346c3138d10a13f190c58443698c3619f42d7836915e9423e583862116052ca628b850b1651233658588cd0bfe288a5a7cb4f0c862d32466cb0b160e2c0c6fd85af119a186a81dd03b1686187c5a2503b8c4e18845a54e0b8ac2382a3dbc22f0f6d204e0e588128f3303cc3cc47cb88f61f2a736c0d31cd902b613780ac9ad303646b447b984da1ee2032c0d300c9387e31091329c0f0df484f4d95839a387a6c9c6a31c0d363e23e8d92810703340414d8785b6363a6c0c1db1b29169e0e785a68a8315242a04d578e1e19c23afc6350ce11d5e06b875e8eab03543ab474f859e1d5223bc05508ed05660ac874e9a47152481d4bbf8aba2efa3d9c1e121d91c5e0f081868db3159c691458183ae04fa1ccc6211b010d6e2f78d86863715446ab40c7818e160205bc70d0db1005e36d802301720a9401080b7215644f402c805706560c6c077805d0732009405d8447076611d4847805b06b60b1400b83d10b0e135c0e4805f0e2e46543d983a8a063148c81845278e1a149a8bac1e12025408e16e9022a2e30eec218516f8bba1c4a8b6c6f90dde28e28b4c4830885459e3f58542a2c7407c1595161820e37028afc5210879456e1c3836ca2a717cc3178d5ca2a3009c00d8242836303740d8514f8422098a8a6c72f001e0fe28a4c14d0bd5450e86f91dea2830e1c1b7484b84fa487a389c84b0e2519be105866ea27f0de4487513986fa27324f0c54b13c144ce1e78d80a25b44b489986290c4e31ca899d12d1a1e18b463f512d8c3e188c3108c749b772b043158cb093c315642ab89e09b5736ec7ae4191832236ac7a851299db239340a58e42a24f15742664e3d82c238f288ec981129e0f3c4ae511b8c4e361c2e285af18f1446636191178b66178a88ad057056e1d32889c6c509f60ce2854ccaf079e31f2279c4f32151441e2c98492a20700f481c50ff8426090287dc0cd08e60a8284fc54f213d43de34a878121eb16ec01650f3947615e409f5075842e41d2877c2d106421d92876c4830b0543ae17e8637060943a607281fd040a0bf418290a38ac20e4438790a2a1cf439c604850d186d439e2858511182543961088264a1c70b1c06c90dd8cca48da86dce4302a63b7286cc50f0a26145465047cb80ea015426c81cd0ef61f2a86ac62d0b8522c686a88b30a2222c286ac5170a1a22da868c309204938ae2ee8e2aa19f152c24d84b6a1930c7445d419f895a1a520c8c19f03223ab2862c4df025d42f62b28bcca17712743498430a173175c13682c501aa22e4200800f002a399a38ec05d00b61b042f440178ad202ec05b805d00b2015c01280210d221a2419584472156141c26f80171169124638e8490a16b017402c86930d16141a38fc71f0d9d00660108019071a0e4408d50ad84161da2853c2cb231d428e31b86fea11f015c8478362a12705440e181f6a11f02ec02d8057004a111c73bc071076538e673b84531c71370e2a58dc2a0fb) (q (ReplayFast.packedGroup 6 0x328e00d801f163b061c05f844694fb158c1f78a7c852f158c1f0811b0861022604485670722023c14b8b1d194606346bc81ba9b670de45d64ce786f22eea651c02700520a945f6c0c1088d2c7605e80bf163928fe1a58a4887e328fc57f429781120a5c1f848e1869a24f220fc34116bd0fc61f888e1083e190c5e7c34d12952d2e1a08b6291972f6c61246df8696297a1f8c8e1239e238436f83f1102f190c62546df91c2107c34e828708521e9440b8643233630f436f88ca91c3107c4708b1b869a25221f8c56707221b6c14c808f01762c6c1f840bb804a02ea470cc29181e1b6c1c8856720be10a44708c3318922c6e34f870d0dfd238624d856d23421fbc3f687db0ff623846238c490c92310435d850b183a481434985e290af12a401642978112107c14c8297050e10a45048b1b16962f3c5f68c0b050e18842d7861b10361b54382885719462d546044ca38ada150484e816b072639925f6c429102e2f6c5f0c34d12892f3e1c885670db634cc60986db0852205c5e78bdb8c42232a5e7c3910ace34cc61f4b4b96962f261a6894096970e442b386db1a6630b258dc0891852303c5aa808f08522bde57b81a118652bde1c885670db634cc62448e18b2e12e40f581011ac5107e470841e87e30fc436c441f883e1b7c143842915ee2c1c58d8aff102e186c2d791c0902f126c04783910ace10a440b881b0fb61c1445f816b0376040425e8b31879a1b6257bc41f0dbe0a1c5838afb16aa0e442b386db1a66023c2148aff145a28fe0d08b00945b2d1c5a58b3e941b09642f34a098ace0e4436d86a10dfe023c38786d907ba0fc405dc0bb088d26fe24e89b18792111a20fc8e1083d0fc62b383dd07e2111c01680b5017e060410281b891c30f8c36c441f850e10a48c491848343126c2b391a10fde1f6c51f4089811206841b4d133231d0686044828708520da40d0841f0f4a26c434e913d0c86329c5068af717c51e963218c2a883f02241b48c2913ae068482f8287085226c420f46d78d7a13f220fc41f02e226fc3d28705117e28b4658441f8d3a2fb45e48be10936042431385cf0bb61f6c3f584b9097a468429e8509079a2f6c2b98bcf083e13fc82285a283431a74900905f050e10a44d881a1227a1b5c32885e719451b5e4d881a108520a1c34e913d184a480482f86d70ca2179c50446d788520a1c34e913d15ee2ed20d0c287085230a45988bc913e605c44df87a50dae1c142a08c9d0abe47840f588e103412cc6614828713ae10a45dc8af782e222fc84489be95eb1c04406436981120da44d8c213054a030422389a787920eec24e4369850e10a44d3908f06d126b6361833486d31a6c2ed87eb136244f41b48af5165a05c44d649b195ee2cc44d88171117d2c76152802b088d2c6e58e8b1a96a7126c28b91a116a61fba17ccb431615022617c8089032b473c607408999ce0be40ca808919d236cc3218b83140230a424d908710661f6425c810913ad421e62090858bea38226d9cc4717064552674cc4b0c863122673c2f917a7427c5834b8387c637e24bcd00d210e0c6a044c19505f2417c14384290112190c4bc4b438702276a4bccb0913b20e048de408992f2311c5838c0f2332022461d91990d3a189c2fd91ad1403146c4a440898d3a157c8558cf51426126c08485cf0bb61f6c3f584b9097a14f428483cd0ae6336c27f84690b46075c04481fc93eb149427e497996861a744bc8a01234a0e044fa4a018d3a46e43218a0096a71f6c18a84b894032d4c5008a0c96a71a741c08109238e44f428b8b5319d125e634e8979196232746598c9513e632941c086270bf6176c8d687eb0a1214446f88c890682125c6fb8b8292f31a745e98d0719f2281468286270bf60e048d6851b12f12f4e5e98ce713fe284c8428a0a99cf1a741c08109236647fc28b8db3238a339a8ffd1f519e946ce31390ab168a339a5e9ccf323c6346c5a2d1a10936145c5664b43a0762d0c58e8b45166e2cfc59e8bd30a3624525a2c64316892f4e2d785fb0c36205c41a8dfa968b2ccc5a28b4b97a646825a1cb4d16862d2c5988b3b1636421635485170bf642128bdc69d227a274a0cac2f920be47fc05d80b5017e10ec0ca917b07c646ca8d3c5b323f945ee38686f105320a5c82f8287085245ec234807b011a00b4907909f0d3a48348d38643140230f2907cb07181e466434e8c47241e33e45028ce30c4e126c2ed8dc90fd605ac29e8e310ae60e9c8d18cc4a41f466434e8c2923421c1430886271875482e5c681a4a2f71c3421483cd22f6427c34e920d234e190c5008a0d19d20424907517b960e303c8cc869d079a45ec67c8a0519c6482c682517b879a46649088c290d3a468424d87ef0e0a1f6c30884bd021245ea908ccf323c6483e8d0849b210e12f20cad1ff016a1a7c17c83890db6417c21486ff0abe116c8d9819496a72d4c8d051b3845a46ca906c69d2371482e3138109093634bc25e4195850e047c0ca51f5a04e46828d9c421007e47d258ec6431639280634e86210b5e44f430d8381103646cc500520780aa0a82901d1f9196147fe90191fea40b1af429484fca4071bc422383bb05770aec23451ff888e00a400f812307760f2417c869f07121b6c14384290dfe157c24e8194a3fb1aec2f14195840210ac35d91ff032a47f41c0864313b1) (ReplayFast.packedGroup 6 0x2c4a3f9c49b0a961a6c35487f30c4216bc5128a9f06fe2b2c516c313204928962a5869b23422d4c81347f38a961a6c6178aa123422d4c312902687e31a6c54e8c2d184630941bf86250d5215442d78acb0b9e1cec18984b320490a2e5168aff15122c0c585887d10f22c048d0856d0a2e2d143f887050fda1b5442c87fb17b6195484e85970b2a0a2c0ad80d71c4906863f9836e81130fc45128089186e10a42a88a83187e2ca46164089834202242a58c228113068454180891bde0bdc92641a1885215445418089011e37bc0d082f7147d289682f8429088a0eec5128c37187e30b48d087ef0e76387c6014a25961e2894611849b185e2c345fc4a258d36145c5128b5323421c149278610944b30942d78bf7079e48ec2ff866b05ee29221f8c429144a28b454183f1168e2cd459f8b29a3421fbc39d8b31073128b62a5855116550fc62148a83011e0fc2512c38920be10a42218445249603041e383bb161e28945a38b15166a2cfc24d8a2d165e0a1c284924916512c3e2a585570aa23182512ca25166e2c3c595849b161b49fc5974a258a2e2c0c2d78a2509362cbc57c4a25961a0f3c91d85ff0cd60bdc5124b2f879e12dc596c7dd0da6387a049c09323d610a4333870f160e312461981090ab22d146144b238fd64682342cacf168a2b520cdc2872429024e2ac818f03362a0c04983810d36417c2148685164647ac33392730e1e2aa431285db0fd6194468191a119e12c8e3428559031e066c541809316aa10a433383810ab21a6c379870b1646188489e85db050e1fac82b816b117e30b2591c69b19fa2b7c6758b138c4a47d2588c0dd01211a1682f8559012604241c0819b031e2a0c56586850cce49cc3788ad30c4a4914284929695a719445514acb8d3618842e787950fb649aa4fac34d11fd1a1621486850ccd237682b9211030d232e3128aa08d0b0e0408485590d361bcc38788dd0c4a176c3f58685050e415c0b588bf18491a162ac869b0702176c3428109031e46d45a288ca91bb2b2c5a28ad28337110c22280c1005600a40cd829f017e063c0ce419b888a00a40158443017e024c0c780bb0712485c143819b0cce10a4387870b04720e042ac9183031e1a6c63b8ceb1b7a46d20cdc18f0886111401480bf0712485c1dd83c903361c3c15b866c833710a424e83810ab20a1c8c1818f22f6145c8da40938ab2063c34d842911ba18840498a8324ce176c3f58aff2342199c3878b008127063c2148443088a02d405f8029003e0eec049812303360a1c0cecb59242d066e2ac8bdb2306206c57f8705117e2be40cd819d079e3a3a46ec559031e1a6c82f842913ea2a0c9338b110b9e176c3ed87eb11ba199c939870f0ca22cbc8d08b3891bb15640c78b2d0936468459b855f0e1e168428488dd09712c463128a8893eb156434d905f085211141e38b13253e499c4d385db165a2c443f5849b205646843288573166e2d0459186c113e94a7e2228029005602ec11c8b029627188c92592730ca22c4a94ec28717b548de91b880ca53715444dc52998d860ce2922c69b0c261844391870124894a5e1f184692276109a94ac6a107c611a424e86930d1601144155293817a07f26d8c69b1b614a1e34d92870c214a461bf899aa51f15444e8528d81be19aa945c70b18914a261a488fea50f1c048b0528585f60bd406152838d8610aa940d075066949fe284841ca4fb188c931c69b24c6173a93bc63100fe3722709c3c71c2549ce2f3866b2232212a938c6c30bc549b635f842aa4d71a6c8e383170cfe1b3425c525b8c42496a934c70b2115499e1c18a88a4cb0dfc54c52638e76387a930d2610c5e18b455a526195b618c4639525b8c4a188c55841a58c2601fc38c81a4a4b330242aa89ca93db496492d89dd0aa627b292dc5550ab6313a92cc5570aa215644f1525593c2495292bc9f70ab6316292acbf30ab6272a20fcc13083e2bea91ed23d062d494e2f88e08a4a309642f452499bee4922927c6230c422fea926c34b1495492e3118621162149269099247874e0db2922c4b9248719fc18b523f8ca22c1291ec67f097948ee86a90211bf548de38084bea4670bdc33551ab9a4e46aa918c3c90b7948be57583451445489601482399bda12741e48239005945ee5fd8c3b0d3a188c5ea86110cf61c0425c810922f5488e17b86709a5f34bc25f521f8d82178a90cc6db1add475e2b78d769947107402084249507475c6518a8305cf0b9c3355217830e415a909d21306d932de24d8499196d48560b59056a4230e741b64ca399460e2404492112427077c82b521187120db2651c3890112415c6518187004e483e33582f7048548360ef8186a38f16bc31091c5a096171251ec6db147947061f086d8a313455405d856307120a648c4808f2372469436c51bd869a250a8dcc647087a13341dd91b3821e00b28d2c3bb099600b40c081baa32b16ac24e42bb8ac60fb415d5189853246548c4519b8ae614f28c4c5630d461b6c1c486ff0572462438851958a5646528ccc6b30ae646328cac0bb22aa191c2b1843d0b460eec223918f816a02fc0fe5189853202ec8aa86471c0545c6016811b22e146168ca89d2a2ab158c1f7808d811a11a2899c0bf074d0ae62b183e108d20ae4335506f8b2e41bc36750ab9852403460e508f8052111a843c56f196d)))) (q (q (ReplayFast.packedGroup 6 0xe242b182bb0862237431a91551c42111c014811a906b15cc2b68cc885770fb48a842978c6a0aec04441a18112024c94f8c3e8127068414b8445078e00ac82f80890d46024c3288b05243219ac2f382f70a65024e0d08297088a0f1c00f80290056110c05f80c101760224351829f106a0e2c0494835817e4a9a14bc089052e009c0158447017e20d41c482992382485a41ac2970112068431a883507c21a8c594838b0056111c05f80c10ac6417c23486511b3e1a343498c61160944ce83a836c9b3f0e2c21881ab06de367c1d386c3160931862f6845d20ea491a22ec6930d1a469214bc0890ac618d405d845d22aa0a5c0478c6108d10a5e04480bb0c6a11748aa86470ac60e240d09189226616fc8a8843111ba38842238029052d44ce58186350ac602ec8aa864707120fb44dfc43111ba38844df48dd91ba03d482b445d811218d405d883507de191c22e43ef8ac60fba22ec563017629f4899845d18c144ce1c585630c6a11a421881ab13510fbe04583ef08d12c762b18a7d005a0eec23481ab086126a682b906706dd269e1c585630c6a0fb44d38bed08d2111c82b808b0302413a41ac089034206c4214929f168e20d45819183050e26a48dc84a5163a111c0609132a37302244d5d28d0776111c5ac8e20935310a404481a1168e06c441a929f1606460c14392ad094e2d6446e4835906a26ac2a78b2a906b15242aa89a884730d041a6891e83434acc22283bb078e00ac22180bf0182022435186db0472157438791e1249a10c40d3838b0dfe18dc14f81a084734acc22283c7003e00a40158443017e030411c80bb01124aec31092bd0aca46e495c883506fe27d41a5834d246623a295ec0290d46061c32889d524320e9c5ac836ea5774acc22291b517c14ae695b8bf90a9a308a95bc5490aa62fda95ac67f1be14ace04483e10ac6417c31a834d0ca211a44a385e7084219ac1408534a5631714906d0210d9d0dce2538b1d241a0dca955c67f249506c62b186350d461c3c59481b0a54330942a48c2e93a3273c2a489d097db269c5f68934a34b096c2f64c61871646948dc42398d2e10a40c78381047218842d792a10886111405f8c6100524aac1c49217050e2f52955d2ab2543063c04486a30c6a158c950870f036328f40d852a1811208e42d7862107021a5c21492a317aa1844143870525420e2433582f70696292c524856d0a824644957c16b06e30e4c1b852a187021a5c95186210b9e1cec2b1818f20be4a82956c3e1251b158c31a84690862010c9468090a54318d41cc83cd249d2c7625284a7163a0dd2927c421227611a211cc18f017602249508443088a4ab411c924d817e15749264239831e02fc0148389242e0a1c630802b07021a5c2148239185e30945fd924f0ada2f5433d902a847318dc11c4c61817e063c2a3854f0ab615549268c60a55b4a84955c18f088a00ac22180c1053e0f1c00f8029017e02ec04492a7a42e1bf48b852a1a5424a9c5f052a98ae633028a8c3890c6a0eec22e8447057e02fc17b9151242d4a9e11692a586960d3447452a38a9e155461152a18112063c0d892a108524a7c46583810d2e184438287d5184a30bc8068c188363158c31a870f23c206c405f924ca54302240c7854f184a4a7e2b1863516a60fb44d386f308d2111c06080b5017e24d4048801b242d492e3ca873b062e492c2e35297879a10c2924d249186d4a463198df8a51f1b0434a499d8c4218944ce48cb8c42232a41ac6970b9e20d428492530a4204fc3548d4706820d3448f894711d249ae12c9298a4cf0d1c575524d816a07f48f0524b879a040421852498aaa276a922d24513d6154c50352458ab6155463852258ca2340a634cc690aa615544f25215a4222fe42ad89d0a423154c2aa89c898d331a42ad8a02a41f1b0c87b51d5a13a2ec60b58bb0a36b18cc4d350718c6a47aa044d0710c6a47ac0444c9399261534629517b8c6647aa838c4430182022405f8445078e0f2483883a7005644f414f91eb0df60db289ec70b0c6e199a838c69f0db61afc34a4b7d96fa15245bf4e17a0be49ca044c0891c2e23846095027a0e237ea710c0c1017e491a70bc08915f537be317860e9b7b126c631c499197d2d4e3198666968f499c4d24b4187024a4259cc559251d0c7e18f84e2966f152c2ab8c628113022431b86330c6a2cd6222802b003e0912049c093247d2cc61a08b72812748649234089a3d62d54044809320be2cc44d38445237e08343354b3188522bdc61d8c29160e30cc1128a258c5e2a92112c69b144a2b9c1bf91fe8127022457b822501122bdc0498b3095ef152c2a88ce2812710a4044809313ae023c57b8c2896631114015801f241d2cbe0808316811347ac0444b298db63882541c37f153906c605d8447109a007c06e81b11c2e024482b91d506dd02265aa808920be49cc5414b138a9615446114a8395062c363288c44950710a491f8a83159719446184a838aee26b251fc611204a1c0418984b8844b02ec11249ad8ca2309a112c2251359282624d8db0844b089454149ad888a00ac9124225844a2822305c3cf1a4d15de24d854b0d521a6c8d08b45144a1c14189860b0aed1fce12c89ac87e346842b687f10e0a1b5442c8bdb060e4272145c37f238d022604480930d3610a414583f10a961fcc5548c3706fe) (q (ReplayFast.packedGroup 6 0x190c55340bf934e417c1c5807d0d3a06c4214837f0c4a02fc8d381230ca2190c67741238a920dc205fc1b100fa269c091862506fe0e2c34e8429017e0dc432183c686e3176c3f585d90daa15b42a08df102d619ec33b861b231a0a1c1b840bf8aa6152405f8b3108b902fe1c580bf14df18e44ffc3ed09390f1e5c7834119ed048e312837f20be1a740918adb0c9e0e4c8d383c70bb6405432883a30c8633521e3c54920be469c4d641238c4a0dfc2b2838b0d421a7436d87110dfe18e42218445018200ac1e383c9053e486434a881b06da1a9c1c981230ca246342b68a6e934f01f40d887ca817f1a4c05f47cb8c8630d2342c49f2335193e35f8e168247159435087110dfe18e495c407b8d3a173c2ec8795051e0c5c159807b1b9d01f64df8429036201f409182b91866303c2a8869d0bb62c8c614448b8d7a104a091c12307760f8c2224225a2761082091c1b1134e01f482f8685088611140ce80b50052007c048812309162b944ff819d0449122e0ce8b430d3a32746718d0515aa28146368af70936042403f85cf1d1e372474a8e991d221f6c245864f0f9612e2342d05f085218e46198bdb1b761a145a2862b1bf22b825a2d1e31a3633cc4bc8cd91a764812342cdbb13fe2d14315899f02121a125a2c9ff23c62d146794bdb8c722f6c619422588521b241124b35988e18ac55249a7836201f461989a717da0674572d05f0d3a10a44df8ae5137e2ad434e8c9523fe469c59a4c959966469c8fc4bed986618e45f68bda98ff346c3158ae697db37e4623862b15c319245704bdb8d3a10a44df8df915ca2cd64df8ab50d3a176c3f591f9234230a2572cab5196247d467949a7836201f461986c9156a10a44d38567033a089255ac5510a9232524d3c1b100fa0e2c61986c90d421b6c21487110dfe187431c8299044b303c1128c288f8b1b6c87b42bb8ade42820cec19d18fe18c4572407d83622c6c03e8b3507c2158c0d88b1b00fa30cc15d84310f8a380c67a48cf83de35da3e2c101057210a470185490d3a2b9c1bf85cf0bb61e543f58bec857706c415c84291852125c34e8549137e0aea371c7ef0e7a41e203ec07d07da12861dd844480fb417c21487c5134e110c22280c108d600ac1e3829900fa33cc67a91a717b501f614f869d198a06744df807c833b18a43158ab480fb176c3f5900d00fa469c0ce84598c92334a03ec6110dc6176c3f58ae7119e3204244856d1be2150422c8fb10cee128403e807f10264632662c69d18fe2b9468d837f0c62067415d849f19b1269e3e28639134e33cc6fc8bdb8c9233b256dc4a30339269e4d3856315b610c421e810117b63884315837f198938862968ae6998b1a742ed87eb0b9e1e542148beda48637c25edc52d1a352c7639e87ee95b718e469d49a78c72269c4ff47c5a0be1a742148ce31a0a2b54683862b06fe2b6c2228c6d078e15340ce8cc5093e18442b987c495b718e46fc8cff0c9234124d3c38b1a7602fc24e42b9857218ac3138ada857718443828df08573343c3178ae4852f088432340bf8ac60fb42188639017616dc1e489a9088e03d405f8b1d030d06c604486a301760a5c2ae870f036228f48f08445005600a400f83c7077645c4218838b034e26a214bc29701262c1a14bc093052e18dc15c91eb18910a5e14b8445003e00ac8da82448573024c58d42998aa61524632429781262c1c04990711892022414b863522aa269c14c80930712158c15c82bb0862237487649a7852e47040444297852e024c04489bf134d27fe2aa854913fd26fe1bf8aa4934f10a44d38c3317b61f544df4bdb944a30ea4dfc69d0bb61fac85549a7986615246144373a02a350214bc6350112158c1f689a70712455436c8299052e26fa14cc0bb06e60a6432349a787da18d494f89a70b6e12725a1c38106fe267a51ec6371479282e1b583349357282c317899e90371b6c6c946d786fe2a7a2a2c56d210d024e04480930e1614b481a419d8a461b5a06fc2d90cd1024e04486a30db602ec049855d0e1e47840d88445005600a400f83c7077645c4218838b034e1bfc31b89a88127024c06f84450776007c22180b520be0674586445d88ba15342a48c7088bb33942a98c66833b108433585e70502443a06fc0931616022406f91c103390fbe0b583930e1247742a0419d81be0e2c044869d0c6a024c05d842919e2067424b84a50946111c06080bf07de191c4d5845d074e0dbc1b6816b050e2f6c40d8705185a20d42a2445d8c42125c1c5905f085211745f68b430336460a70bc38b1b3f4a041b649ab8112129c04989ab1c2e30fa4d5c0890126158c31a80bb0db64a544d54b438bb6459c5a1419d99e21a742b18429033a30fc31085af1b3e173c2ed87eb185a30dc95a924a9b3f30b42a48c3699e30dfc5544bed968615249124b438ca233c24d5c6511a19068636185bb0d2906761c585630c6a0fb45f6843108d206ac82b40df811218d404984290342188406f838923122d0c924869d0bb61fac6168c370ada37c42a0867702d60dc48c640dfa49210a45a09183050e037c25284a7088e02fc0ce40df885249245a09183050e037c4d54c618052007c08d40df885249245a09183050e1a7431085cf0e76037c1e6839881bf158c31a843111ba1bcc234866d0086037c04841a1811218d40d0918906e6) (ReplayFast.packedGroup 6 0x1c14561816b15a92b0e1c5874c957f103490f47738dae1dca43bc6c30dbd1dce03e8b0f0d3a2abc30887051866126c1c58bf9164a406236fc40d0bd10fbe62686df00fa2aac3b9917d085a1a741c586a90ada048c321865106fe2b0c55f887725220fac1ec8bed18fa41ac1f7836c8ee7313436f807d15562c3c1c58773085a1a741c5926502451dce34e8ac106fe1aa42b68611231a1c141c9836f06da05ac83a92210ee63222626c07d17e51b7e03e8c9d1166190c3288c9f19364a441f583d917da088436f4b0f961e3132555caab0c62188c5604aab98aa18945554db78936405a6bac1b70376037404a4d3b89364062626cd3b0aa615246264d3b989e15346474d378d4216cc6b64ce386fe1b5c4df8a97153a10b42bb4aad99c6188c3128aac95ab126c6db4aaf95aa188c3128aae95ab31b43188ad499ef1f2c6194cf38b6e16d45f64cef99e22c2a59ed05f09f9022e2b38639011646ea43fc18102fe16dc2da904f10fe2fb2044cb3d134e1c441f18088997715442a58ce488cf0d2c1a08a2a81130e2c3a685670c7201f404487b308bd02260c085670c721a8436d808908ce022c24e86930d1642d44154b3d87c62cf263fc54b21cd31f61098b48969f152464b4b4996922fb259ec9a70ace18e403e857d163e1c4259dc5b509392c7e044845e80fb0f9c03e4aed8d5e1ab45764acb822e426a14cc6ef093901f603e85650a5a0a6421e86ef1a75220e2b7856d163d01f62b2829100f921fe2c190b4852f053c27140bf885a048a03ec07d1676045c43f8b4f15de2c041c58115021e0a5c05f8acb164a220a565c5b70b6a16cc565904f03d2015c210488387161a8436d86950e9a05fc44188331612421459e48838fda220c2fa8b3d8c022c143618a23044231f41b69075053e02e459e4c7d874e02e41708b3d805a220620385e6817f2cec14b807d017e045c43f8b4f15de2c041c58115021e22046fd839310660dbc1b687ed02d6220c59e85b715962d2605c829e967b084c14f80b9018200b422183cb080e2cce3248b04852f0e2c14b8b2582d61d32440cb4f11022bbe5778b00910322045a78dfb1062405484f8b24852f2cec03e887f022e22045a7829715df14742888912852f01f405f8b3b022e21fc24b8b4f18ca20cc1c5868d021e37ec14b874d1d6205fc599813f2456288c94c8601068a2bba59dc565089e10c425384a5017e21fc03e8b2702d62cec817805700ba108259dcb4f0d1a125c2848c65106637ec14b8eb1161218045118b33844208cc323429796760a5c8428b04964f0e2c569836f144f07640db4883964e48845994297944e08cc5138883052d2cee30085f9169102fe43f80be91032cec3218b3c90ff01f42b286332522127434985b70b6a10c40878115022e00b4440865110fd31963f68b0715f2406457f4bed871600b45d2c18113512dee03c8d74867b0cf419f834914550cf648f833d11d12d1635786ad16c1150e2ed87eb2442150c5fa842d18392d0e288851d127d2b4e0db81bb01ba0812568c23916de0cfc4a64acf96ca0cfc4a14685a2660cea2ccc4a30aca457a14cc52d1a6d0a46251915e833b067431186250c3e2ada03ec3e70d0a01f414882990b32230c5698acf19e618945684acf8c3e18ac5674ad38aca187485d81150ada2b4a461cc7f0c4a187c57445998aca0e2c36d8bdb16860dc61b886230c4a2ae21b8cae70c62320214cc37115060dc414886850d3a15942cc88c3168a190c67a829918ca148c308848919761c542b786490b2a33b428486bb1bf21bbc8404b4599e633dc3288bed19dd230e03e85990aca18e44d384670116230c3888ad38d722b4a461c07d0c721594233808b0ade127456588c3206222d2569cacb093916662b2838b0db62f6c616437185221a1403e8ad30b320dfc1b889be8b332b4c34e838b20e616640918651085a190c6418bed18f516662a4869d0c221c542ed90150b9e1cf42b68565168a19245bd84890b3216542848167087a1a34209898c96f732045f68c78968b15b42b28d1b0a46336424f83a30726193c5d2907913152b4e34e856507161a8436d863325222f6c5a186ff19e24a2c0918651085a31f2148c68500fa15941c586a10db61b245698b450c3a0a425a2c07d0d0a2b4c5a28bc916f60dfc1b889bf16f715b42a4869d071646441c98341069637c409186510c8610b452d8b7b0fe631ea6f8d0ed233a464c6e7c6c304b216cc2f24b4580fa1a145a28ad396862b4c6e4cc951b77188c3128a9699c72b3c3188c64992b2a943188bfe95a72d0c948838b192a2b4c5e44cd58ade3052569ccd506fe2b4a66ac69d198b048c216865117f92d0e3198b42992b18cc8ce889f093a08cc5654bed8d7637e4377842a97b718cc6994b8382d60dba5a2c6c9017d1a163428c22966314b42094acb8aca1a4c2db85b5236610c2342c3e7186646f4565807d168a1a141bf864315ad1a16598869d0aca190c6378d09085a153429185db198e1fac3424b458c722d0e2b2846707161d340d5863921752cc630f862515ad148e251852308792b2e5658c3295ef30dc1a08b6495cb0f9c9484acb87ce4a44565407d871601f424187b30b062b860f3836e80fb0c4403e4adb8c722e0a4d3c6a10c722ca21e3c3930c9d02fe1c586a10db618e42b3829080fb02fc03e81b106e3))) (q (q (ReplayFast.packedGroup 6 0x1b5442c861b00fa1c2245ec8bd18fd1b8e34f86e3181a05ac35d8b3a92f31a7c1c5893b17ea144c4bc8b5d0d7e426c08b89ad17e525e65fa849f0ada0c7483c8b490e0605ac42c8d4122810dce1e392b701160e2c5fb8c2b1852350c5b1837309a2301c1e78399128214641e7897910190dce66a8941182a144c6798c0709320f3c7679078811700941e38373011537c62b6854906da415c1c9816b231a19dc80b4523a4424abc1d1408b998a0e2c95b8df10a4638842b686bd0cba1a643218b0701160dfc30787fb235e1652291c699198a2fdc6148aff153a0dfc2ec86d30732387c14483cd180e1bc42914df1a56e33546f88e210d32190c5838c1d0a870dfc359849f0a862ec48c64373878e2ab41b94e218c862a9270bc51918fd0dce95b8cd51be2190c32e8c1d1292022c70b85130b2a05ac3fc837322810f1e1e38aad8d7a2ab215cc2b90c3e18943108adc878f2b0c0b586db0716159c69983c719aa37c470b864318390f1e66a8c1f1856252c24f92210fde1c1439e885920f20e8c1e38b6c9c2f127c91087ef0e0a1cf442c83a30726190c3278b6b20f225226f8c6431851025e2b6809692c315b42b7896099ab15b466a4d338c6a34ca6ddc37f1541367636d8d9d135136868258dfe9a731afc2094cf78aa215246484cf387162b2a371c6e3180d2c7658e84e298ff10b41e790cf18fe1f740b586d5253a415a671c6990515331692d92608dc72d7c49e8c05093e1b8a59dc6db1352415c0138b3a96932d745fa86e38ad61b8c91049ad893615441c586db0202043425c89ad02d62d2264ac671041a108263ec3c303d12d264d49057167700ac2568da0964b1a648e34abf893230522bacc190aea2d9a4d6c7d70fd648845fa49a7836e06e40218120918f12646f548c5816a1612045c08b188d22f628c850b127d22de30f8625154d22c652588af869e250a456c4a9205d21fe1a28a8a8e3b290c1a7893a81770d1448f408b89122ffa044c2e5148901f61c9828722b5009604586c9011200942b383e30c7202ec43f4025804a0e2c04586c9011201f4587887f18fa1d3445988af117a231c0b5849b1a7619443f788c5169616cc38e88b090ff009461980250f95048e28d8942804b022c3648089004a159c1f18639017600944d3808b0d921c42012c08b0d92022403e802518520e2c5f68c0e804b01f41c5808b0d92022411d812318fa1d34011802502d62d248ad8393112615b45f6909d115a214c21687ed0a81048e3d2807d01161b24091808888ab1c04592412387162fb48e7408b811630cc0458c2908aa048c583445580fa303c59d85191291022e0458c23011630b40918aff0f4a1c2c63e8289157d022e0458c3702462c043e5870b18fa0a2435c8573116d022e09184550ace0f8c4d3808b0c7221fc04487110177117c05d8c7c90ff0e2c3a6849d030205fc2da887f19e626b444186b888ab11540448643189622a463e44558ada048c03e86b9192a2bec22a850b0c862c24385828915f9115622a83cd0ca2190c58292911611325664a8c7d239d325659d851918de31f61c5823b19e61d3482d8181245931be321894a96771524561816b15aa1fbc3ed849b1675313e254869497db15b424d85510a2e2d2c3f7885515aa42745edc16b072645025a5c7db16492cee1c58b258f3a12e24d6c227135a40ba55ac7eb0a7d26b678b802d169202e41d3915a92f31c0425f879d8202426a091c31102451dce3f787db219d15d62b5907887a70dfc93289bf153a2a5c2168289153623fc083897882471dcc044807d02460dfc93289bf153a15d454b842d2342190c32887ef154e2a8c3ed83d3252214241e690ce8aeb21d431c808b19e61e72091c77300fa2ad459289ad15b62c3c3d2869d033a1844382838b0aea048a4d6cb25156a1dcc59d869d033a0e2c66289ac96770e2c31c808b16962b0c0bf83e31676127463e8cf306da02e41d34b4b811618e404483e3093a3c5c6794b2581121c2c84586db071602245ed8567156a1dcc03e8dbb0db62f6c2a3869d0c221d34382816b0d3a26b4091c12315aa10b45f94ab58ee6022403e8b4b17da2b6c0ce869d156a18443828575164931361e185e897db464c5a5c07d07161b6c5ed8567156a1a7464a86110e9a1c140b58b25956a303c56a8c289647415c69c836e957f1ae42b788b48ee71dcc5614aaf8aae31ba3b9c16b0d3a022403e86d70ee62abc58786110e0a30cc55f86d718461a743088705093640645fc4abf991e313c80c8643093e327c5418c86955b14a42094a838e160a223b9c08907161b6c31c85671a6633da1f7c483088102261f78aff07de0224585460d8b662afa044c3ef00fa2c045838afb0a2e022222ad0cf15f21f5c2168b2281130e2c03e808907de2bec587909f0e9a05ac56a87ef0fb6433c1e69291247d0fbe04483ef185a33c422a4577881a109222ac45500fa2c3c624869d06e21844382849b180640642bac16b1585115603e8c1287df02241f78a83184611545a5807d161e1b6c6148575092e34dc4d64575955a145c614869d0c221c046d884b9079a1a7455685db0d520c4c2ba85ab093a18cc3d2445580fa301a1f7c08907de338c3b9807d161e145c24d838b0aee2c942b6874d02d62b543f787ed0fb61fec25b84550b2915de5ff8b250c1a15da592c69d0c22) (ReplayFast.packedGroup 6 0x1ec598407d8a962e2203dc4d100fa01ec8de44d180f61fc2217c6c10d2a0fc62dc90f487a718d43ef436d893e18448cc870507262e0c29f428b8b7609542f4407d80fa01ec58041a1834200b203eccf300f630cc03d8b01051601f403d86d70db60f4c457836d0ca2048c35288b31936229c60b43d3913a321c28a895486db297c183c51b11e10a2e03e86210d5201ec1c5909b10b205dc2f888951862292c59387b717b62d92078c573063d01f603d807d01e22cfa0f6d12309c503c61c58acb03d902fe34c828a80f703c405f807b00fa0c1c1b6856d0a920e2c55289bf0c5e0f4a1b6c38b0d3226fc512856d0a9246443088c1d07261c145c19220860f03c405f807b00fa0c1c31085490ada0e2c1b683d3a3222b441c98b8e860f0e2c3108699060e0db61bf89f4860f0d34183893e863f20cc41887ed202a475429f41778c4225c2078c07b01e21474450890e81e3228458380f102ee128c35180bf00f622841c5856d061e1b146ce816b063e2b0c84e431f90a61fb42a0842d0faa2be2187d267121d05de05f807b114215b4321854907162bec43c887d16120fc463f842f15f2159c0bb87fb10a616542cb909d038a035c32b912a82ef2bec24d87d90fda2b5425b40f1817e01ec450831f063a16bc2a486990716220c3548afd093e03c41c9836d06de41d40b583d3024e0cca078c49f0a920e2c0c7835509a20e8c0b5885310aa26a4414873d041203c4271830f0eb605da18fc5af017e01ec450869907162bb44418aeb0a922bf424f831f07460e4c1b7816b06460f4a145c6cd05150c7e429885510521cf418f4b1597922bfa05fc0bf179201ea505cde9106102fe4508afe80f707b403d84a3163a1524351807d15ce22841c5869917621b146ce80bf19e218443828df120ea282a05fcb4d19de02fc3ea8b14976301f4450867995a22c2a03dcb1d0a9207b42b2807d15ce228434c838b161633c42e785db0fd615b46f8828700f605ac80b84970cf64aaa03dc6990c1e214c1c5836f072646643848ac90cf201ea450ccf303da2ec44504d418c4221625e6c52117991a1609f8c2109a20e4c3424c17843e08bc0164bb187162fb461485170d52188442c8bb10be217fc60b4d2397b6308e3db909a982f0e2c5f68a492136224c3db8c2717b71b0c12c85b9080e17a25d8c38b17da1c0e3818b62974b1d340d3909a914322846074b8f8d8a367a450c1ed0c9e228428e893c9143228435488590be217fc58fc6a50dae0e2c36d888f181a291436182592136367c19c87b7073a07c409f4ad5879a18d458f845f0ad210a429e4ac38726367a4bcc3a705c2179a0f6c02500fa07b461f473f86121ad439f41ed80fa07b461b48ab8c6a11a2453c4a90b724a3a32ac3cf246e387a0f6c97900fa07b462441f1895235ba0f6c38b00fa30b44a68e170a3215b445388ab0aa22b0c0b58ad50fda1fec2cb85950c86195c32a81ed03e244aa573c62f0c422b9a5a4cb6716770d1c4a24b3180fa30fa594d20909192c9e1a38942963b01f46164ac196d62a761a3894895070d0c4a649ad81b2198c164881c92f301f460949718bfe216217dc2fb0cd5228631786211581227628d850d12c521663678833100e37123f8c07d186d1c0e1a389408dc718d4594464f927a0d1c5af45438e7a138a1e9cb1d0a7d01f603e8025185e0f4c03e8c3287a72ab41e945238686292a268c6b3093e15cc6bf870887a7188434c807d07a61344291864f07264ae42a1452380fa1a6431083d309a216bc95c85228daf0e2c0138ba48aeb1afc59845439846305c58086b30ae61b5c8c645239846305c5808b650d66127c36b90d087a70e2c56584d1071601f41e98c0889a31b6c1c585671a6601f43e543d3982e0f4c287894287a7308c63f8bf8878f2e3c19f897085673534384407d804a01f41598c3b0c862a0c61e42b3804a0f1c03e8cc5071615f41598c3b17f630942168545017e388c3289061088a0f248fe8c38856701f40128dbb1606009403e8c250566306461e8945093e1c0c385926d0ae90ace03e80250117190c61d407d804a0f1c045807d09a20acc34c8cc507160f4c4bc80bf164d0f4e1e38025011601f426882b307a60dfc5418aa687a72a0c58442b3998a0aca183c5490bb61fac307885307462ec491042b38d320e2c2a182b3154e2a94544870b017e194455184d307a50ace2b685490d320e2c0c78307017e183c30985db1142307444e87e50ff6214c38d87eb093e0e8c806852307260b5423c82870c9e0abc1598b6b0196114483c8e251a450c1e1bf8b0715fa16bc216900d0fe21c1436a88590c360c1c1d145438ada152434c8a9717ea150c57c44d180fa022c01283c7198a1a6495b8aff17ee30ac6148a9d06fe176436986511c3e309c3718c0686e71c2c941407d81160f1c1c5837300fa13444d68b279506311a4d6c6bd12f226b463f85090a32425c4a549ad950630424bcca83180101f61b9808b0ada01f46238c1d12921c2c24f870320f249b45b548bd809205b2381c6b30ada1f9438187ed10b248845ed870880fb0dcc1e3808b004a0e2c2d78979085a194445e807d135a1afc327839d213601240868117027e303419c825902d926b65b68b6916be1b8e38584d280fb15b401283c7198a19441c5831d0d6a1b8c2b28117164e05ac2a087f10e0a)) (q (ReplayFast.packedGroup 6 0x22fc0b581a90b0e120c23083cd0ffe0e6440287eb0c860f1c18f8aec8fff2ccc5844703981e009445386bb19091a1604985090d0a25c46744685804a1c0c2d18acb0b0e03043424703804a15841c581f9164606a434280c10b0e1684377884d08c91a161d3836d926a456a11ccac51592143c48541fb98263084287894c832b140c3ff84fc81272afc04981950472216401286a30e1e1a140fc86db0ac20e2c37f916d0b0e121436b813f03f610943358ca3221e0a0419c868d16e6133211cc23901261a8c01281950e1e1b8c1b6870314860c3c42c8685163e37ec4198831202a2cfc0b581a7224e125c6324b3f804a1c3c2b0838b06de0e4c5e285a0963f17c458f48598d4600942b0838b1b96128c42c4b1f8d46009438786db0ac20e2c37f868503f245b42c384850cd6030421290e90502179c5824195967e0db415c8195163e2c6c1b64b3f86da2c7c570c5fb179d08e611c836c914b00940d7c56107c2429422784a5114a1bbc234845f035e2b8258fc703160e1c0c84f4ae1a08e168a452c5610b5216840d7904708c120ae11c830e86db024c351802506da2afc2b0838b1056372c2518b3f10b31b144528d9c9057024c351802506da1c3c37186d707162afc381868503f22c7c33c8b73224e21640b58ae08d0b009438785610b510db655f870301261a8c01286db167e1b5c1b68dcb09461b1408a902d10550db63818b1f19de0ae434c838b169a0db40498b4d163e1c0c67782b9157e1a6401285610d0a113c1e683990da61764616854d18051a161c58b1f169a2cfc04986d7157e009408a8b73170605ac0bf86850d862c325c1c56107160dbc0dc839d012a25942d14b738716069c3a64b4d81262afc01285611a7e2dcc012856101262cfc55f8b4d03562e0c5c390a4969b1b5c1c5836f20ae0e7483a813f16992e1e26384689707158437785a896e700942b08093167e1b5c55f81f9027e34fc1c581a720ae41d45a6c3390d1a429259fc7030cf22c7e012870d157e426458f4b31804a1c3484c4b1f804a024c3868561157e22fc2d481a71a6a449a4dfc9bf160d2b863468684957f024c521c52b004927d605980b1074d0db667a8cdb190215341b648bf804a0e2c5918ae103f237f2452c1a717b121660128561071626a400e8d748e0733cc0494685980630b42a68684863f126c24c8cbc832b1aa442c41778a96155c5b94093812606540bb8c0f063e1c0c6628b07154a2ffc614837f079e155c50447038e06065218fc0250e1e1a9437186d7113e2ffc35483cf1852433c380883b24a6351c6208a9d14a22dac5ed8c1682ef065404988a502ee0c7c449c9f515110c7e0498195114a05dc1c58025063e31fc3818af9069a24ea381c8b300490c7e3108aff06fe22cc5fb855724c505de012870f0d4a1b8c36d838b0dae0c7c3818c7f111a1aa40bb8a430ca22ff445f8c168e0716bc4498bf70d520f3c0bb923b149217c46918c26863f1c3c35286e307160c7c3814a3f881a149421148a581262294470c8e115f5229635481770ca22c7c32747a585b60e9a18fcc7f16ba0d1c49d419581260ae418f81950d322c2460887a5188e2a9c1bf854b09361aa42d78a3e832b024c18f85fb05721a643d281950a96190c58389bf23590c7e15c8093063e0654452838b0f4a2afc6238c7f18012afe2fd8abf17fe0f3c8d5431f832a0c7c452c54b0f4b1e94614431f8d4a0e2c36d831f188e2294354817714a619444a58c43068e426c5b687b7117f1b0c12c85b918990c7e012838b0bf6190c6148dfb093620cc18f87ed1a4e15cc1e68c1d0a4a22fc3a64abf8d522afa58ecb6d068e252a55fc5fb10b122be24d8abe812722bc4b88093189121562928bd8812722bc0498971163a0e2c42a4b278c7e1bfa42ac85518592c76457897118252bb62a5853e812722bc4b88093189122fe24d854b0ac205ac29f88bf0ad210a42d181a908c1024e40b80250c6a1c3c36d8ee1012600942b0838b0a4a2f640d4874c95ab0f3420e49718a4e0092457c8af12e20e2c6098c2d180631fc6244971816e0092457c8af12e12b2e1c5817f15c12ad655a85da92e325c46244ac38a960db24b8c025102e22ce38788088d6b1acc35a8b86812718d4820809309062132457c8af0db60e2c01285611a6622cc4b8854b196219244ba8caa92e3152c4b849758d76229a457c8b312ea00944578c0e92eb00944598971115f22bc35f849b0e1a15841c591c900f615a40ed8b230b0e05ac0d484830a7e11845eb87ee92e31b6c1c580250ac234cc8e7407b8e1a01ea4b2c0b50b0d245e35f88a691671b6c1c580250ac234cc45786bb185630a43208c26915f0094453c70d1bb52286450854b0a9a3162450cc970aae319a42acc7f180514be24d849f191913466248641188901ee29785a8804b01ec01284d1185d0db62b9836c905325d428a8cc08fe3245c80c44d189a201ec0128c3a8caf144442a44d180f6009441484d100f6009432b87df97c22c0a32bccf30fe2134403d802507161f7c32b88cb0d8a1a5c5508b03184a0dfc354856d158646323f8c07b004a1fc4414c54918491fc601288cb09a21a5c03d802507161fc4679882890ab14744b2482989a201ec01288cb0d2e0e2c3ef87f1960636ec60c8c2519aa0db23efc38b18161d6e5f68c248caf45fc58144d1804a) (ReplayFast.packedGroup 6 0x142c0f640db8aca39b201dc03b01b52cce59983bb00bd43b66e5855d0a3e012c21e507fa07a126483f50e78aca10c2868c32121a1436e352909b0dd61a5286bcf9d02b63bf266bccd71312143c65750d185a2093a863c5d720493d5e03b80751ead42fe360828b1e2e00b2774cbb7072a2da2685c47d22dd29fe2b1844e94f717ec6d04a799d2e3b8c0c98ee894ef29dc85f8a7b150e17bc5404a779a1629fc53c85f514ed29fe2f885fb14fd342e2fc85ff0c02342a85fd0bf1a2617dc68650bf8be617f468c50b584f2432a857c14f02c6059c72650ab8876046a84fc4831c4d42661d8847507f5425e2959126a1130c341b3508783ca050a7d0c15b03d63b647d05085859242fc5a35077838641da83cc1c3029e41de21b812ca0e70b0c177423d807e090c11e863b093906d60da801b09a941b610b82dd04bd37c66f8906b807e2b4e059910e836f2b4c0eb81b6978b03e45e2503189020f040f4502591720fec810c00f002a1da280cc93f03de27322cac47f08e61652806c0f302811b7e36086de9f6311b42474f198aaa35da51cc55d0e1e28e278bc5b9081e17a2767c4990a1a473425c4eb18bf6189c56cc69913fa19d48e24abb822e359a480cabb120a145c4804ac5958a2b6428c890a9577147428d8aba847342bc11c4d6f8d4a35ba736c6470879398637e84cc9c471bf42d24b3da08e2cf2710c04d1699387e844853e832f03640cb4e17809e435a705c0d905d6123c32c87909bff08f46a390769be309fc6f7c21104bd202e192880a8e2f03e438b4de990c20cfc4424ddb9e2e22a245ac0d100cd225639391de8d73225445486b90d7a22d26eac34d10f537160b892209b6b0c2c1bc8366916b15bc2b688b49b3f0f9c82d4d9186460c8478c4d8b80b601646c4c68b067136166ae90211c1135fe6da86ce9aeb0f9c6fc4d69848609046a6c38d21352d1e1648d6887a7158c1e94b39967249625a0cb41168d352e3108dfe9a8f0e1c84d458181e6160269fc02b1b152106028914a905f0714420446380a241b2230c4630df211823a4c14d1cda41443a48013000620ba69ac0751b2134ce01f909497cf2f9c0124d2b8d3237ba693c5951a961c22691c6990c1d348635685150d9d33c624e82211bd933961c686fe8ebb153c24d810509721d7470343138b9e1f6c25c8db106260f348ca9024998336146fd4cbf8ada424265ec13920c5323e09c8338991309fc19c4c818822487a57bc2f50cd52b4634680fe81b7036c04a43df8b6a0f7c24e467995ee2c02187c67915a20c3a504c54b141131fe87e805e98e31a2c19b4c6583ce0e92631c6c30bd123360ea818c8243012c0904835906a23346724c4f8886017a626c6c5189d1c36564870c817702ec614ca2b17d70d1c47440bb869e02ea50ed14103b22c8a3b9c77323410abe14682ae864f0d8c50e832697cf1b6c1c5893497af1b048bc4bc9979232842a98c58979315442ab8c70971f03045c74bc583ba04fa5d8c0bd244d2e9685882db05f92e3e05a82fc943b431c50e82ab06b9020e01c80829713084c1514b87a1b605740a58e4c9707077407c813c96e7077c0c64851804e21425a6c3bb00592cfe097800b0e5d2cce223805e96630ce419a8b1f83c604fa456c6a11c0a1a844b088ac92cb02c44b24a43871e290a576c4ad01ee426a565c2e104c12b26952890f069e288a561c4df1b2114be2978c63192d290e521902e9003200419c4a01940228aa55fc339150703ec34a4a43821a426a51dc10d005913c627884e70d2928061ca8a36937f2ef41ca8b6e919b15bc65f4831919a20c24b7cb6b0ca22da24b4d23f160d258e5f7865117d507ee05f81fa92c31b148bc495b8aca191c016810f099924d62b08be6917f023c6ea48598d3a45da418cc870ae6323a39fc96112de15cc4b1470d961629541a4894c8e072dbc5418a548daf2eb41ca8b5e8d6b04ec6904685985a15b461b464f9b1209ec13b82711cc1119e35f8334887703dc34a43c78d521ad214dc8a910da17e444c40879476030c0438e0a83f315ec09d8506835f2bfc2b98afc8357119c91741a987162e9205fc6850a1a1a1428d893e80f70dfc8264023812614240128561071601ec36b80bf0e1e18d437185a90b421a0c0fc864f0352415c4d490750536008c8798338817f024c2848025035e024c0d5873f004a024c03d80bf0d8a06ac2848d2b189106ae04981ab0e1a473a0d5c09300f602fc3628025078e205a05fc2b901261a641c581ab017e26fc21d8703106102fe04981ab10b242bc8e7850d117e152c05f8afc917f143460a48a5890a109242cc093087607ea381c7030a1a146c4b4484d8a2a2572418ccb319ea2b0c66d443b81261424598807a8357142401285610716426c3a681a7035616a42d186ef0876410203dc0930a1200942b0838b00f61c3c31a85a90b4207e459181a90c9f119421dc84d0876411a03dc07b0c9e33cc415464f812601ec327873f9402303a327c64f0e1b146c6374703991214544ad4685980a145449e407b8572024c342807b0a1200940d78c490b5e33bc34c8c13161630b424d854b0b9e1cfc5b743c78a1234aa03dc0930a12229401285270d0a1a64381807b137e00943868561057247242b488bf02d630a418fc49b0a962ad203dc703004a1c342b088a700f6472435d81f90ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd474b84151d1d042e02e80c31ae60b8416d8e891d0e3a2c03b820b0baa03440858e668ae30b4c139846b090a120474c8e951d26034c902857109250ede1968e8102a60eda931c4831d31489607182810f0d424e2dc85e28edb11cc06b859321261db432c849321d3197c74d509381ae164c8494a8785021da68fa8e8a8e6b0ec41fd445b85aa0e6a138c3231d0106d674d92251d2e09c40da82670f9106d63038d551aa6116c0eb81b51d160a0416c90e8836b0b8c0da827f0c0d06d622d86071d3648940da8e9706621b342098e950cd6197c543445b8c0e116c7468e9b1d02498c74c9225090a3a5c39a83230ed11cd630380e103b6349474587350f1a2d1e5a38e94a4c7181c22d90d18e0e3a323b4c15706a51ce620c8e9081b303643328ddc84e33a541388e908c0f3a6c74385d505a61f241338739244a3a5c1418e8b0d9a181c407911121a2093492d87691d191ce68e68e9a88b73a6c39c8e9108b63a5239cc05701c2076417080c31d2a197c2428e9908d6498c745827701b249842c584930fa21ce441185d10c05498e0ec82e11aaa354c14090e8a4c3106474b525b81b23a5292cc0c1017a1c1c929c5871d3149460e7805106523d248b9919f236200441284f49801600347a4524d85c248369068e86a3db198c8f6524b83860714923ce81065a3a3291fd2750b0948ee0a6813d1d0148d62e98e9aa45f3a5c20981690d9a23e2916c4fb1d31430e2398e949acb0dac0f38d6491e3038c74588f11c4b09dc74d48f181c23a1474a80e31d1601bc20c8e9b1d2e19940a8859311ee23c459fc70f0ce21be45ec48378fa21f348ae8b3e8293015c0a447178e2e20dc1c590c2876f09ec1fd83b721950b360e28077059a05bc712925f031e14ec1cd8e8306aa0612915c077059a45ca6b8c7811ae1489e02d8d551aa6018c0178211006a00b43c08e8ea44705a4911522588323a4474a845b1d35488e9208e96a10f0cb47434d6b83ca04fa66bc5d71d35180e108827f04c11356069806688b7478c1068e8a84e309c41fa927e84e3010413883b11d26142423783f523c6174c74586cd0c060ffc26b84dd09b23a0474c81d7210e135409f845b1a720a0407d84cd0bce335a301c65f0ba603843e086451046099c88742718ba635ac32f87c10c8a208c366826704e2180c74385bf244308446b4521781b2199424950ad80ee42b2908c26d1d354836134920d0f1a2d1a906c5dd08fa46048d883fb002a38aa833c0d905a609ac685505981aa071c3dc481d88de3a52340d0591d12429c3bc8681103a196a82cc48503ce015c6b9836b01c23a140e190c31d01042e04e85d504da429c3bc86810216207630b8785a0be3a4a3b4c6610baa09b416280530412003400a800504163a2416f829f054a0a9c1b582eb1d061e348c091a91ad6019c7488e330f0a3a6423f81cd0ed11e1602e848503ce35cc74a80e108e626b40e08e84821719842ea826d058a042c23f8e9903ce20741058e8905be41643c2824e903b19842ea826d058a416412647b98cc21754136876900ee01d40068e891d061ee41b582df24691da616280530ed22074104820b054e419c744481180020034408520580f211b48c551ffa19638ca8face9b23c7478c13b8b46a3d709fc0b651e38ba6198c06c846f0f1a1e448c086591ad60ffc0cb849307560ec42b784491d260fbc74c51dd9d160b24331826701b23a6c8ea87c10e5235ac0038066a3ab1e3c17751cf84e23a6a8e6c65f1d2947260368426a38f426c8ddc04902392be649d8af9069a300a8d5d1ab23762a228e0cc2f0a2e302a8ddd1ab06f62bc2276cb67072a2ed2272c4ed09ca1a528dcca8b072a2a427d2c8ff1276243c4a188d7127a484493b4f0f9f4a396c0a98f0e9f4b05a47d24ac59826276c0848b0a9203240456251b5827646be3628500a3570dfc1bc8a90a27f159c22f5107a27e24ba77ad1071dea114c74a510788ae112c749476f81a61dbc6ee50a9875a35aa84fc6a10d4a08441214fb1a15234327d0c1c309ba04ca3e7c46f220d10d602683f287ef112c6ee86170f9e0fdc21a4ddd88963ec26e8c5d50ba63742009c74108c6004c1fc4d919b2237724d7c8df13e2041c4d74ed99db223a2566c49b159a14f276cca4b03de264271fced91f4238fa22dc45b213d46962ac855b18a54686251928ea307460c142519d87c645c2189c4990625466e24c850d097129e624d8105097106460c88a78a33314ac5ec519587ce0a425f4c55d0a562fa28c9d10f084d46261e68290a30708a4181517f84b20a128bec6f3085545e633590eb0ccd07d60c981f49b6b46041fd44778f4236d204fc477013e36528bbc6f30df6488a8b8c639093945be9068d4aa2db27dc2a88a06a2cf15542a889ee93a34a8c4e8515f8706155430751558df2199a8a8c5fb12951a0e3438683081a49424c3c5f1130d437e86f8130a297189c6d7c5ad1b5d36863108da0904315e44105133993614744ac49778a2e146c4bb46f58a2e146c4bd46ed8dda1bd4333508581b24212895c43b0059364e35183350672078c55f8d93027d0abe1bd82ae8087010c04c512792c200b2891caa318820a345db50fd8a560fca87bc1c90382073478850f5954619245534e478392070472350f381a209e4332907283db1acc0f687089cdb126435983a30ade) (q (ReplayFast.packedGroup 6 0x9c15b829e9b6b11ac1fd443981f23a0c03a860708d605ec743805302de1d648b9918101d2009c74982a506aa365474c84851d22177439a43af88d610e41d883af1d223a3c20b84151c663a6c6da82732195411e2238e929ccb004413682731d1605247194731903a3a4229dc3f50a75094639882509c3303e423f847d08f23a647488e9320ca40c229dc0f91d06072c1c9817b1d0e014c3038029004e3994744820b06c214ec14a86171d26411c940453b80ea181c8a390c3247105ee07c8e8300ea181c0bd831d065a3a340e590871d22015470c920108fa3a241fa91d3028e14ea862c607150f3a54326c47d04ce2a1c71992350c99421e0bd832d1d1a03ec6aa8d5306621a5409c80290bbe07a4242928082f703ec0138d551aa609940bd8e9120ef177c2f0869482f7009c132825f01f23a0c303817b1c663a5442591dc87eb1db474a417b88fa01541fa826700ea06d40bd8e851d163a6c0e080d523a62b0e3c78ac2a0c30dac74146078c0e0b3c1648e891d160adc83a4e319d3236547494e1981f20cb46f7ce3120ea0dd26dac1691d2d15c62ea82d304e609343bc86590ae122d630b8e88904f014402990871d0118560e780510eda053430a87390e4246a489a812d0016125239cc76d23bd18560e780510eda0004001812d22ba125623982d522e5118e13588b4886f3a4491a8e91075a11bc1fd91810fa243a43ab43f99d1e3a441d6846f00aa1db4008848307f23a14210805701c60524692843305b63a1c7448e8d0bba07146da922a87f33a44237876d002206d40728e331a4a3a1c2ee82d3086d07963b681e51d22198c3e74281a42e3a6a0f2c5930eda3a6c33281d9092906fe3b68e931dea11b4246417b8502179a075c46307f1034623980d08147004416082c9014503460e180510eda164c32f88370925028e0a48e8a80233a543b680d11d0e00442388e99014638cc3d490c4814705ec748926101a23a1c74a801108e23a640f38e8d03ca3a0419481db1d0a0784075876d0b26054483b40119d2a1db40688e87037e41846f78e85104e38cc05180111d1a078c0ef81e71d0203ac74c814f0c2a3a5c26d82d30e8118564138e3302f61ce2008ce950eda41844138e33014637bc742817b1d2203447438053037e0b440b7861500223a040f28e990b1e07dc20c8e191d2d00460688e8700a63a543b680a3037e0b448b991b102f63a4419482510022106442081dd82a23a5a051ce950eda05ec74880d11d0e01d40518e8303ba077c0f08e811d1a3a6492884db24c1209e6f78e851d2a1db40688e87229201d4000800b1d0607740ef8e811d1a05348a18826a2933a543b6906101a23a1c0df8e9b04e6462c1688e8d03c6077c93a8e811d061f1e8658721226a1f1a3b6c0d301ae1db2830c0d11d0e3a7e2ea8e9a83b31124830417b9d2a0344743846f02f63a040f181d71d1a3a1416880d703b234d67198cd70e261ea61398e9a886f09bc38941d99d2a11bc0bd8e8103ba3a0c03a81bf01a23a1c02981d71d0a035c0f18e8d05a245cc8c081e51d321ea474b84d91b1d05ee74a846f01a23a1c02981bf086e3a5c0bd8e8501ae076426f8e9903ce07847468e8301d60b44194807522e621048c0814d1c661ea620d8e9b0f523a3a0ecce9502f63a1406b846f03b23a340ef8e831d3e053c69a4e9f81a2181e1698e8683b33a540bd8e8508de035c0688e8705a2335c928417b9d2a11bc0688e870c0e07540ed81d91c663a0c74c8e8d01a6137c0bd44379d2a11bc0688e8709ba10dc742860703aa07647198e831d1a034c0bd44379d2a06fc06b859302a210dc0a880d11d0e3e8474f9148a4eb07640f18e85029a3a02862c0d11d0e06fc0f281e703b63a048628e8ca2930ca474650c5a2923a123b6ce85036a38ca068c76d01a23a040f181e525053a7e0df81e303be079c74080eb218a3a62561c2c924ed1db6058876d0f0e38ca3b6c76d03ae3a140b1927511d11db65618e9b1d3e0c740da8e851d0249d40df92251d1603541648661029e1db409982ef0f1e1d42932c1531c652b0e9328ac31d0149c62388e16a4cb3a146f7c1d91d1a076c9404ac39c66053406781bf218637bc56180010006210416482cf24fe3a2c9328e889587053493a8def019e06fc56180630016369a561cac3009e49d40df80cf1bde1dfc8988e8305aa077c746476da4e23a5c3b68e94a4e33a7c09380bd08323a4426f8e9903ce31c493886029d3f02c405e8e9ea4eb099c73380b10f0d499e3a987c307fd475613b8e8a9ccf3a6c13d8e329c33075c0b38e849587058c74281d70e0f054c74040d184ce03440ec81df03ce3a147418e99158601d40a68e191c6503461338e8d05aa03440da82811d0a3a6c745814f0cc2035419182ef0f1a457429b8e830e0e4a2a068ce3302a638cc74682d524fe3a140ea81db1d063a6423f827d24ea03447454ac383be079c7418e9900ea38641088ac29c3311fc1408e9b1d160b2433080d523aa3862561c1e71d3211fc0ef8e8300ea03ac0df80bd1c66033c9338ac31cce3a426f7c31d017a37ba946c3231d194a2e0f08e98a4ff38cc067927f1d060784941ce8d25031c1c74c527f9d1a499c8619274a4ef1984177527581de01d40df83231081499e16782d505923a247468e8b24cb212c1ce829c9ccf01d469a81ff09b6) (ReplayFast.packedGroup 6 0x942068c3f502fa018474080d105ba0b8416c8e891d1a3a2c19180f881a301d40308e810392181c068809d1d22009c543826082fb0274398410b8b3a081207cc09d1d2201847408075039203a4303919f09ba3a5c26f8e9900a248e488687e706c2063c41781f31d090346030809d02d62b442f1869301fd027604e80d104e23a32068c0611d0201440858d531aaa03440df8e8703ba3a0c0e4860700ea0fd491c910d01f2095c2f085df013a0c740748029003600840138011073e0d548c3817d052a417c2c38e3083bb03f483b412f80c20c9474040f9813a018474080f9025e38cc085809d063a01847408051004e14cc836825f1d363a2c74482e10cc2496c13c8e8d039e365c3c79072825f02740308e81025e4a320dfc0611d020c9404e412f80c23a040da8e850386042c06880210022102c4788e951d36030c3b682db05c23a2c3dc8e8682173a54236878481a33a54014810b03d212ac04e831d00c23a0430380211aaa354c0978e9909d213e40688e3302aa06fc05481c3039e07247428e8d1d06361c74586951aca16ac0ee8e8883b300d43b6876f091e076474941dd9c663a5c3b68d511d36109c85a866504f20f34394872b0f1e191432c82eb0926123c31882a90b22173c39d86cd0b8e18220dfc029021607a40978e9909d201840688e3302aa135c740860701d22dec3c240d18052042c0f4812f1d3213a474b84d700c23a0430381b503ba3a140688e9a825f1db4014810b03d212ac26b80611d02014430380e90ad20744238812f1c6606d420c81dd1d0a3a6c74b85010b461d0441b87570b1a1af444d85f5119104be014810b03d2135c0308e810c0e03a40df812f07521d020dfc0610e0d042e04e831d00c23a0401380c104ca03e61928e86813b018474080510c0e03a404e846b090a120474c8e931d2a074403c876d2452467c32c84db1d2e10547478e9b0cbe377204ec061013a4144393810b1c6606fc74581e502aa105407c8e8e83cb496c85a8e9a837f430c16b410b813a1d4c32c81b5082e10647428e951d1e3a5c2c981bf03ca3a2c23982d6800b09ac2318005049502760308e8100220b7c74683af013a02a40e881c305ae3a647428e8b036a38cc1ba8e8704d610e41278d7d021510e60308e8101d2135c27481550261093e16b8e8b0c0e00a400881e90ba2093c3bc86630cb248fa1bac09d05c20dd21d7c0611d0203a409681dd24c90b7e0308e810c0e03a401481cf1c1e04b426b81e90ba207747198155082a3a3c74a8e9b08e600d43b682d704e63a2c743866504f2385c335887304b2221a139c27310221d920eec1b50832077474242d780c23a04028860701d200a41d782d905b60b5c7438e8d1d12073c03b82df07ea45ca1d7c0611d02181c07480210022030c0a480c501ca38cc742814d038604b442083a9a0a2000444a43758042004406180611d0203a401480271aaa354c0e881c303923a647428e83036a2124719907704c207a413384d709d2055486f90ca84e3018413842dfa2ba46c409a87b10cdd0a5624284811d3214e474940f990863a6a030c06105be3a2c16d82d705b23a347448e87052a1dc407c85d1064219ba07cc2950ee2018416f8e8b05b23a1c16d8e8d05ae3a2407c8e9106421d3a07cc06105be3a2c07c82db1d1a030401481e920ca4a0214ac0f91d06018416f8e8b05b63a3416b8e8906c20b64743820b0182181c0149147052a185c82342df80c2030407d8029004e35546a982df1d0e0ebc748837520ee07a409c826286eb0ebc74882df1d0e0dd47198275009e03e4741806105c23a3416e8e8924b60ea406080b300ea181c07480290022095c70c81e922e6204c27791a9031e3a5c865816503fa3a121d7c3751c6609d402780f91d06496c1d480750c0e11f48e9878f168d0dd607c8e8300c20b7c74382e11d1a0b74744836106ea389413f8a3685bf48441d4806101f23a0c03a8607075e3a6423f8e9f24b642b474482df21de3a321d7d0c300a6496c1d480f91d0601d430391d30f1e0ebc74684391c6606d474287550cc23a6a21cc3a901f23a0c03a860700c2030401484391d221774877443989f607a42e8918a875f496c3dc8e9a8753018406080b301f23a0c3038021013a02a40e081cb1d0a3a340da8d8705c238cc7458e8704d605bc6858e9082df0044085c10b1d350186030816f211e3a4a0bdc1b51a1638ca0b7c4790042004403080c3018a14ec746817b1d0e014c07c8e8300ea181c07484391d2205bc09c906507523a641aa81cd220236520b7c4391d2211e41d780210022018406180c50a763a340bd8e8701f23a0c30380e9005207a42e8816f24a510e60bd8e870bba0ebc010801100c2030c062817b1d0e03e4741860708ea40940e08e85036a1c4c719416f80a601d40e6876502de0c743ac83a906aa36521d7c06102f63a1c7328e9a80c305ec74391cf02f63a1c1fa84391d1211ac02980f91d0601d43038d351d2212142408e991d26073429c888b0c2e48a43908061075d34d60bd8e8707ea10e4744820b08d603e474186071c5617743bc90ad0f8607346da8e990762120c749443988d605ec74380f91d06181c21c81cd03823a647428485036a34d4748443988d605ec743805301f23a0c03a860723a645cc86991810872120474885dd1b6a005471592111d16))) (q (ReplayFast.packedGroup 6 0x440718d25239e3a1a029c01100a63a1c0328e8b01c63492032c0531d0e08440da8e8500ca3a340e28e9508e63a6c33082e3014a3a54335887310e24212032ce9b0cc20b8c05281b51d0a0b8412f8e950cd6492c413847310e64212029ce9b014606d474280651d32071c0538e8d01523a2c92d866100a61d52054c0651d3206d474281c708fe028c02b801101c610cc74483f52159029e23f8e9b036a3a1400890591d160b6c0a440659d36028c0da8e8500ca02a40e281c11d1a3a0c8e6868080cb3a6c05180651d16496c33082a900a7014c02b80610f1a1e248d8888b049a3a4c10483c1007e00b2032c0a300ae0044071843302923a2416d8e8d0642429c3ba925f00c2004405380650735029605282831d1502960528e94830b07cc0c240a584ce06d474280a51d02070c0a781bf23ea3a420dfce9b24b606d474281bf03ee2b0c3b541bf836a3a142c99260814b06d474280a51d0e3a6c332826700c200440df813d24960cb474682c70eaa09c43c88e910cb211bc90b40a59d36199413381b51d0a018400882c5014a3a040df80eb1d220aa43c886590eae207c74c42a9a4b60bba075c2c508de175c90b87d1230246c439940a5858a496c1338e9b036a3a140e180a51d2211bc86340a581d6099c05281b51d0a070c74d925b08e60b1402990dc814b06d474281c3058a014c92d8e9b00f202940068e930782120420c8e9702a2485c3e888372362135c3d7824c81d706d474281c31d3600442c4858f0b263a6474b80eb00f2029474984830afe135c27490b91d2103ae0da8e850b263a5c0e182c500a63a6c332925b04ce10641778e910f161e22009c46f0386054426e80eb001e004a075c15101d50a567428011038e070474c8e8309061c5c2bf42719d0a1db40308011027e13bc27d8e971d32168c0b3847110ce219487841bf836a3a14030858f0b2606fa075c1c309ba03aa128c46f0f4d07fe745866b042212047498079090a3a64332846b04ca098413381e9114642120f4c1d103a6491a0f2cda503fe3a5c242805b009e0044745825103d213ec740815503ca46a413880c3052704bc74d42718eda0b8416e8e8d1d12073c03b849484a31db41d583b907823a3c749846d04a2099c6d48e890cc60fda128c3b91d1e00d41e08e930ede093e3328e9a83ff10542748e8f206200d47498e9b1b4a3a2c13c86650edd033e0b180cf063a013c030801121860b320f9c355108906fe74b817ba4823a62097ce8b04f204bc3938619016605a4872831d06a504be0628da51d1605a485a412984d60b1492d8061002246a48d890cb000a055418e813c81f305a486540d180c2004409f84fb250101961aa8064813b0b6412f809d1d2209841d685d11d363a543b6846f076d027616c825f065a3a0413086c30ba2016c0308d551aa60f0c74d922521864734719802d02a609ec74a802f0eda1ce4394872b0c8a1964411848f1d2e112420a8e8f0a0a3bd2032c18d1d05018604e8e91103a0fd407c809d1d220184740801b025e3a2c74a817b04ce0194742874906b238ca032c17b04ce04a40688e99004204bc74580f900ca3a1c303809d1d2217746c680e509062e3c1828d8f1d2619743e08653056e22d432d417b813a3a440328e870bba0fd407c80611d02181c0be81c302f63a12097c09d1d22019474385dd07ea03e40308e810c0e48440be81c31d0a06d471990671d2904a607c80651d0e027474880611d02181c1fa85dd24a23a3416d8e8b249a3a5207cc3f5013a3a440308e8100ca3a1c30380f903863a140da8e3304de342a07cc0611d020194743832509ae04a40328e87013a3a440308e8100a2181c2ee80f922e646048d8825081f3034474c8021002201e4749848301f104a60688e99002203042c3406581a23a6403282dd1d1201dc30382d91d16496c0308e8105c23a340e780c101d200440948e8505d206fa094c06500c23a0406080d11d320274748812909ae13746c08e96825306d4719806505b23a2c92d80611d020b8474681cf05ba3a2403b80b301a23a6430380e900221d04085c10b02a901960328e9507ea027474880611d0203a401381f31c6604a42e883ff0f7e1f0c828872b025e097c18e8153026104be0308e8104ce054c865412983e638cc04e8e91004e09846d291dc80cb3a540688e9907ea027474880611d02181c01384d709ba3a5c097812903e638cc0a68e850b3a07fc749807900ca19342e88260825f3a540978e3303e702747488e9b244a478c745412f813a3a440308e8109ba3a5c26b8e9501a23a641fa860701d2009c0f9812f03863a1412780b501a23a642ce80110409093e04e8e91004236343b441ff890640fa0f9c0d11d3200a4008807900023a4c8ef8483087e1cac2bf84490cb20a4a097c051108248a40ff831d0f86001c13285d10e8d03460978e8703e60c74068925b10963a2a068c0d11d0643440f9831d004e04bc74382e111763a2403b825f00c23a040e8809d218a3a420f9c12f1d0e43440308e8103a2027474884df01a23a0c30380e907ea467c03b8e8906d64802097c12f013a3a442ee80611d02074426f860701d20fd47a4919e837f053c3a0417d9172408420040f992ca030a068c3f500c23a040688e87064a0274748847d00c23a040e4860700ea014491487c323a6434c0688e870bba) (q (ReplayFast.packedGroup 6 0x28c747806100ee3a2410b80791d2601940578e208147019c0058001063a003474081cf00ca03140298e3301463a2c0728e85029a369c8ef40a380ce01d4741800b063a003474081cf00ca014c71980610022028c6be8e85029a04b48f88751031e051c0c240a3863a003474080531c66028c89a81530259028e0298e330e4209d40e640679d2a003474081cf00a638cc18e806722ca3a2a033c06500a638cc0068e81063a039430a8e84802b00341248332801b01940298e33002a03947428163019e3a1c16980cf1d0e028c88880a7063a019c13381751d12019400a80e302de1b1407c80e51d0a03140298e33009e092c006872f066a07048304067819e3a1c0298e3304de019a07cce9502de11bc238922d1d21019e0678e87014e0c74051911100ca00540728e851d2a03140298e33009e019c42d817523523a2407180f91d1a071424a40f982de019400a80e51d0a0dac6a381b30e1a149c76c40e3819e3a1c0519111014e0c740ba8e89053a0052067c0a7063a028c3d58065002a0394742832d24963a34067835508b5033e0298e3300ca00540728e85014e0cb474680cf053a3a22053c01100c204f2051c065002a0394742816f018a014c7198061002235546a9872101c63a1c6d286c1014e3a5c273821901f214cc91d80a281f3019400a8e9501ca3a140b780a71d2e13ac74c858f01c63a1c3b180c500a638cc0b1924b03ed029e0b7806500a638cc00a80e31d0e3694360872101ca3a1406280af00c235546a9816524de029a071c72100a638cc137806780ca00540728e85018a014c7198163219500560b780151d2213ec74c84ef1d2e014c7198e8b00ce3a1c09487d11d2a11c42c58280802b3a2c0338e87058a014c719826b02de135c0718721220a444466b824d002a0ff2071c061002204f40298e331d16019c743826b02de135c03280c5063a038c74c84eb01f1038e16280531c6609ac032847b01c6071c7428d7d09aa001400388150ef1038e03280c502a9019e745816f09ae019406280531c66013c0308011027a1b141968e8d058e09d40718e9100ce1c84913922302c63a64742847b03d235f43dd800109a9019e0718e9100a638cc745801100c204f413a832d1d1a0b1c0b784d700ca031402791051d36019c0978e9724823a6423d81e92299019e0088061027a05bc36284d700a638cc2e8825900ce05ec91740e380a638cc0b780651aaa354c27784f71d2e41dc14940a384ce432a033c47b220a0ffa032c0610022038c74881f300ca121474c81d11d0204fc0f980e31d2201942428e9903a207fc740406583e6014c719801101463a040e881c31d323a1408580e31d22014c71980651d0e07cc0518e81039e3a34008805d1ae63a2403387212222202a051c0a302df0184008813e80cf014c719806700ca3a1c135925b219503e607c8e968147028c74690c301c63a440298e3300ce0194743826b02dd07fe74a90c301c63a440328e8700ce014c71984ef09f63a5c74c858b02521f4414040a383e6038c74881cf03a6028a0f9d0c300ce019474382c500a638cc135925b009e07cc8b981ff0ba220420ffc0651d0e3a7c44d41f380a638cc03380651d0e09ac74a91a9039a3a3c0718e91082a04a20e6c03509a905f60e18e8482ab335c0be40e39d2a019c906806581c6019c74a866308e60b74744807705c23a34160805b24b6014c719821102aa47d474880651d320794206925880cb014c719804f00c2074c938872f005e1f3403241bf82da06d66a6824282ab014c719827500cd038e74a805b00ce0b8c0088e9b0186038c0ff91e31d21038e74d80e308163a42071d1e300cf3a2c0338e9a81a300d43b740a9a4763a12033c0670ba202a42ea806780ce014c71980d100b23a040a9886881a3019c02d80592532019c02d80531c663a1c02c8e8102a60c9442e406780a638cc13d80531c66004403381551d0e179c16980e301860fd416d8e8d01a23a040e78329218609ca0aac067002234942058e911d2a014c71980611aaa354c42582110d8635c47478251006a1f0c39584d480cf019c054414984320982033c0531c66004416980e30866030c74483f505b6429c74691110e42019c748847d0e25019e0298e332196019c01a80d11d1e10540aa40e385a6014c719846b07ea1c4c748848509023a5474c8e930cbe48142b881cd03a6082c7418e8d1d120dac14e40a99b4a3a1a053ce8f014b08446b840a3a45a3a02032c02d07720f040328e8e80a7029474d805700c2014c2e885d50ba63a1c7488da91d123a543b684730cbe00fc108802d07560ee41e08e8f07ee3a4a029ce9501463a5c0298e911d36478c745865f0eda06d4742841b1d1e094421b91811d321f441fc80648147029c44d80531d223a6c32f876d08fa01540da8e850f9e1f4432c918107f60ffc1d884d709b213747498e991d020a5424180a32451029e0298e911d36478c74580e30cbe1db423e81b51d0a00442f38d25014e3a3c20d8e970f9e1f448c083fb07fe0ec426c92631d25029e0298e910bce3a6c00891e31d16038c692865f0eda06d47428251086e460474c87d1090601966ee8e9280a7014c20580531d363a5432f81b51d0a121474c858f00ca340420c85a280cb014c74a81b51d0a121474c858f18624784387915480a73a6c02991d500a6) (ReplayFast.packedGroup 6 0x11c6581894506922932235c7df187d118e5f08c3e88c3127c2b984e083eb07040fa42eb8c5a0baa136c54b14f103ae13680ea8027035c009445b82a23e82229c54b159910fe35191a0855f1894157419788e6065a011c5bf0045024e2df8092829b1b040a64439807e47aa193d10b064d10de3608f168867128c876440180ae34ca1fec69b1bb10fe623989ac87ef1a5c8d643f58aae19521efc01b0f310ede3528e0483f31b140fc42c1809242520fac0c903e9098e1318261063a0b0442043b18d1a0ce21d7c40b24e50eb608a810f07e1083e2af820e875725240f789d6875310a489f43a78ade349a1cfc14b1e210e6e31c83ed07be416c34985b721ce29f48d943758d42375a1b2c6ab0be218bc4fe4361884e1ed421243538c3a199a194c69b158d0c7e50586ce85df153c0b88ab485d7155c30541478d36051a174c40d0d82128c27e42e18632047a16fc8070fb2171436e8dc085bb17143cb82b685b3134468c86511a350b5e360850285a709fc6f842d183c60cb415641c78c4228920e2c1c7038a3302167c38300fe156c80f82b4854b16ec15242cd8dfa426a165c3e320b50b162b1843c8587140c0798194856f0c2c1bc8316855315544674149866e0ce41708148852b077c1d34293869e17fc1a289248503096c19c42738206041c4e5427198c216f483d801d023509ae8d78df70272360a132c99b06f626f2128c38306fa2a52127c48324b9093634d8d2e849739d42288e728493377c7994219803a009c08e421781664a4a105c45708a63f02104c113021a0fc20ffc45708a63f6a0fbc9af03ee0414084891883ef25640818b1883e7111c23041e981ee215a0d0cd6f034107961be8b8d1c0d076607a8186839b3e4c2298eb4836742a423e877a831b009c00d8240830b0f24222417d8c6a1c3c80e417b99e208cc5364175879e43520b7cd1f046a04e40164165881a28320aac6770ab22b1a0a6c5b9081e178a0a3c559020a2b1a094d0d90252146c28e8c86827b25dc899412f84fe1f22094d0d91992436428c8c8c8217197c3318fcc81f332e42b78ce081e303c44be895f0a1625b2078c0f1113a2552078c51712a5039e0738f1102a63972073c163029e393a071c0bd04c1033e6ad920a815b016c05240a9a15e3c3a053c3cd22dd028e1c1863100fe156c8b140a18d4a339204ec3e114fd01e6345868d16b501de24f80f080cf0a34186839506f60d92032c50d00c712641e78557096d0186106867080a745b42ac8555194100d665d8b4f194100be37886ef08bd005634d831e802318f445f400d8d160cd2005cb8702ae05a471e4005923e0e544974003a0be1182000c001063a0054743884b00a600140014001801a3a040298e33000a3a140a6800100ca0314030801100163a2c16182c71d123a3474d90b5006a1c843c98e828017000400582cf1d11002e0318e8d002a3a1c005800d1d02014c71980051d0a053403280c500c2004410b80351d061dfc017827d056e37fa031c2d500010056000806100220b441658e8d1d120054741803586d6063200ac00d1d02019400580531c660014742814d018a1f1a005c0531ccd0016000806501ca0b24745400381ce0192000d0c300ca02bc0298e3300c235546a98005002a3a1c000826700060cbc13a8e8b0422029404e8e8e8007099c85b4001801a3a040298e3302a60034740800302fa000c0538721220a001400a8e870002019c005832f006a3a440328d7d016602bc0298e3300c235546a98211014a3a3c12885d123ba098201ac0651afa003474081d11d32072474180531c6635546a981e5109241da005c0651afa000c05387290f1e003474081c91d06001400080671d16014c71988bb1d1243cc74d4003800a0054743800100ce3a2c0068e8100ca03140298e33009e44c40178003006a2104747831d015100060068e8100ca031405980531c66004403b8075014200040058e891d06018c1b58721226a49ec096401580a638cc0068e8102a601e474591cf000a0034740806500a638cc051801503863a146be80a70e421cac8888659015a419c74840ad80ca003474081c31d0a35f40e88e9903923a0c8e780b5015e014c71980611aaa354c42480ad1d1e093c0ec40ad809a0ee401682092092093427c85d10f69029e03280c500a647fa00ad1cf002a0192051c00d1d02019406280531c6601dc03a80a11d123a0c86490e080f300347408065018a014c71980e51d0a070c0564067801a3a0403280e51d0a070c00ac0c500a638cc027912e800b00347408065018a014c7198e8d039e001474580e51d0a053400a8e870f5217aa00ac0051d1600544254005802a014c719800504d6028c1088e86800b019406280531c66013c0068e811d1a073c03c917323621cbc39080671d0e0ca40024067802a00347408e8d039e014c719804f00ca031403c872f0e42019c74780a7005e02a61088065016602bc0298e3300c209942e8802d169a0ee47498e910ec23a6a053c00d1d023a340e780531c66013c03280c500f23562033c0531c6600d40334079802a3a340068e8100ca02bc0298e3300c201dc03c800100163a2474982131c423a3c05180670e4244d40a985a68147019405980531c66099c135825f1d0d019e03280c500a638cc0308011039a018c6be80a8802b3a3400a8e8700ce)))) (q (q (ReplayFast.packedGroup 6 0x48dc0ba416188ca49e422f4103820631dc3188ade820718bc3168ab881bb2b9c56f86251a21000608180010de603741448c3681bb0584379810301b9058608184750542304c37e9195020611d461f82a118260584316826c82c311d408182b718960a8460986fd02c231145e6810104e217cc163427182c2040c62285ad054e40dc16e8270858f45dc52a42b782060a8423a8c1302c2311437e839100022744138869d06ee0adc61f85ef2312452a15bc6fd02060a8423a919518250a8637982a10a1234b428c810312990a86138810307220e3415386f3051212bc81b8ac509fa370a13cc1ef04f109c623a827084f314643ae42738d323682138c38d02062c2a0b0c103071a11d40b08b0a843b1e8c3f683670cfe405a0b0c00102060e4423a8161071a0a9c81b8c2d186e05c410e8ac518261a146db87ef0f2a0ada10ec10308ea0a9c81b8161185a05c40008c370722492437d8271043a3122138c2a7206e1a741bb88590c221c142a08617189109b63ea8c02843b18843118c3f180616cc4ff41618de60e341c8810313b649b44d989a5067e235a0afc5051065040e08180010722057c0b086c9071a1bf41bb821d061e1f541488bcd07d20d344e886c90d2e13445f0894102362be40b880f30c5a347c23b85da843b09c40b0834d127a05841c886c9071a0e24153851704d9040e0b0834b020608b452441038dfa05848ca827102be040c1a6893d09fa0872138c161000246f20afc38902be05860b0838d0002040c1c4827115e22c0457f851d03de381c38c88031a5109c61c6890e843b145c6e14161871a0e444d2410380020e441c6821d04e2058408189a482c3058448a85171221040e081815b071a0874487410384e20e3410e858b020508761c891e7043a09c637e8101179908761c881cf84e624f20e5c6f30df619c2081c38907220e344de8af1020624ba070c57b2369031e1d282db0cd900060e58001018e372c2198391071a1bdc37580e083970e34293830e81c3258408d400181c20e341c885270002072c4ed854f1859072e1a684d101cb153c4a040018002031c37e838d0722372c8ca82708003031c00085090afe16ac07083910a4e0f346e582a70b66039400085090d1640b46e584330946072a072c69d06ee03946258c47187a1b346d040e588c61a7408083770c4e176436985c30bf640dc4ed8c2d129a059c0f240e186ee1bac37b838d0722000428480c70a4e15fc1e68aff134a2c2c2a78697039e03942d980e1160e40ec5818a7b1611039637586f7071a0e440638527039e21ec58280e50c922c220e7cdcb0866046c4b0830e81cb372c2198391071a417434580010a12128c07240e1871a1bac37b839100021424063887b1b9610cc25186c101c2072e1f880f301cb14042bd8579091d03863608dcb086642aa063c0010a1213e40008391071a0e2437982a70ad2031c4a08c070a3603761448c2c818f031c57d893d0a4e0d3460940c78a121bcc29986f306ee031c497851b051240da063c49b0a9605c429f87ef0fea1e5438c8527018e146c487830b02120c5a063cac5129a059c70340ab8ab205c424d8e1f2111006600c89bc809f0874115802c80631b148668d1e80330e544d9400187220e341c486fd0de60a9c29280010866372c08d801918c2009c07980f5009e3c0c028857f086616842d48f630af615e410b8df310de0e946c680c501c23ab47ae8f5b1caa0b1c0e780310ae2031c7b0404f87220a9c1c685250002372c00c8591042e1bcc37e8433023603cc2d085790af621bc1c483a50396009c6308df301c2363403a857f0b1202ac02780c78faa389a055c0c50852072c03a80ab1da23a9476b8ebf1d8635ec02890e281570374055884701ca114459480c681cb3f8c1638fc6809f3f0c73c8ffd200209e402783f881bb072c072846d01b9072e0e581c91e5903767a08e7b039211e406e40e580ea037473d8e4d1cd639fc22880510cca124206ec075009e00c42b88fc7200a09e486040018a7214941c8838d0dfa1bcc08f853b0af615e406e84fb09023bcc2d4805507120e440c48ee300b20a9c10b81fd208a21bc1d28ef9018a03947218dab000211bc776803103960b1c2b882a10b1a3bda240c38907220e342c881eb0901164637e86f30b5103761c483910a7615ec29286fd0de60374858848583fa16a206ec389072214ec2bd81890af20e3408f85390a4a1bf437982a70b5207ac0fe80c501c203740728dab0b221206240858b020612122c5caff121e1d7457d44818b16120448645919dc63b747768ef91c8600040e58051058e00c42b88ef721f6163622484571c4e3bc22b8c4510ae1162e081810515e515fe2518d448ae311b4150453b8a4a13e229cc52507220e3437985339a5a1342282c7d91b8511de1c9847684db13442828c2d18262b1481b894d09fa09b2282c4d1069a250449e892f0a96126c08484b909fb1f8439182b689f31bf437985a089ef03fc1f844e981920212247c6f30df6123a273c65f0cc23dd2270c69b0d3a2bea26acd090a3232d2268c9a511ae0d344ed44b7892a189c238449594a62c241a4894a891f0bcc3344485821224f2241d1e91865120624089c1020e2352240c109020624c223fcc3d0c42311a23dc47b130218844c5447b8c4e187c4bf43ab875630ca23ac6f30511) (q (ReplayFast.packedGroup 6 0x1a440fa40cb84fe032c8a7803f042235a45658075024e001c0df40858d321a6c6544039807211b4228848d24120212176c94b1822311c6158c0113b204142168452854b18dc6ab42498d9217ec07742438a561574227423d8c8e10c20facc4d224d03c609480f08197001c13f8211007e032c0ee41bf98e2124411e41b5893e301a06ac66301aa0bb43e9412f8a9e301a07bcb67187e0d1452640a5932226cc1a289da80eb01d4169803f04fe443c05986030d86001c84f821100ae077406580f309fa00b4206809f03e101d6169803f04fe443c05986030d86031405a8535041a04bc0038211014a25d40ee80cb066e133c556842b02020c641c984190a5a42c437786f11bf211a40b682a7057e0dac2f181b90b7226c407b819700ea06fc76c8277036a3a740c98efe83bb00fc12185b30479072620381dd0059070634984f6832f377c12481971d410296052819985a600fc13f910f0166180c3618057066e06640d9c5b307e203d49104199807e09fc887910905a602cc30186c3000e427c108823d0196066420385e2814b002405282d3007e09fc88780b30c061b0c003911902da0a9c84980f6832f115c79f40f7807e09fc88780c5016a14d4106812f1e6e3d0c7938ea71e263c1479e80f70072070423982c9240d0296169803f04fe443c05986030d86031405a8535041a04bc003821100ae002488c85e300ea05b412192210b720fc415380f7021a029207bc4491bbe110479984571d410026169803f04fe443c05986030d860834003909f0422177c203823d066e00240cc80cba442426c37d8df8814b0b4c01f827f221e02cc30186c3018a02d429a820d025e001c88c85e30b7201d40f981bf0cd602942c48ed917f617f42ff8c4a80eb3a8c0398074814b19ac239848d0fa246040cb8f2121523c7a03acf0d1e463ce47808f35059201540e081b2801f18f4103400784fe00fc84f821100ae105c20d800f025e0834169910f0166180c361809f014a001c07b80f3087603d42d9906302da090c1538111099e01a4224807503f63d0203ac1bf03f63c0c79d8f2500ea07041648055019506fe2738f071e1611bc16482771c15065e33280ee800f00fc13f910f0166180c20b841b001e0b4c361809f000e03da098c127038643dc0e88f52813f1a3c2f14007824e0b4c01f827f221e02cc30186c30ba20c7429a820d025e427c1088057014a1e04074843b01ea16cc831816d048619ac153838d021a044426780690c7a0afc1528355000e11f40df865f01dd001e224809f000e13741ff87bf20a2055c098400780a2001c75b8f511eee3e5403981c904ee0fe2003c1c3029e04b43a587531bea1f0c32c83fb000e13a476881971d7d027e05a8447013d06fe0fd8ff4813f41044b281bf013e07d423a41bf837e3b6413188350b1e17fc3008cfa84c709dc7de41f58cc23eea0dfcf711f1a199423a409f9ffa3fd47b1809f200506d64ee89df1a92278a0a8c50d0a2e299207bc0f70872105c13f803f05a6443c05991190c0503de20b827f007e0b4c88780b30c06446413f8211007e06d2077cc3d189617fc52940d588e6198c249400f801e0b4a009c47d24cd003e13f8211007e003c5698260801f1b0c007841b082e09fc01f9119037e178c0b686f90c7a1a4c2dc84cd07e5003e20d8417095e0b4c06a812701de053c00790051fee137407a8f651c5a03dc13f8211007e443c29a80b31da6180c0c982d71a6e236c0868242801f03bc07a80e9095e03540e182d3063a106c20b827f025a45743b3800f1ff23d7c2c981f50a6a3b32007c0e903860c7409687530f86035c07a827f042211bc0a885d107fe0fec26e800f002608341648fca82a336a47ab826281df0354169831d095e106c20b827f0422015c710832f0db638bc7168e1d00be2dcc0a8846f15961744077432f85a60cbc27c40ef81de1efc828845b0a6e3da2077c3ff0e6a13748004013838611bc009884101de3da227cc03f04fe443a197c27f007e427c1088057016614146b840d585a609fc01f909f0422015c06a832f01e60cc41068e011ae10cbe1068f2681ab0b4c257841704fe00fc84f821100ae035427c84fb1b363d0c79e8f3108de0154565832f0a4e03d407b8f051a6e01d40e0816d054e0b248a245279b3635c227dc27f007e427c02b832d01e60cc470880a489f30b4c13f803f213e015c1c984f90e8603cc19880b51666029227cc27f05a600fc84f821100ae13e427d85058d86180a27ec0f323de04fa27dc3931b3631c421d8d7089f309fc83544af882e09fc3bb8f911f3211bc20d8f9d1b8e00fc84f821100ae0834169910f0a6a3de418e80b3018a3ae430180730d8635c407480f301ea3c4c7aa84dd03920b248cf41bf895e09fc108803f037d12be88c85b3082e1272248d09b0df61272247c6c3223216cc1e1819883b716a40ed85a08903131c821447792960d345844475a022342466e850b196911967e484df1f75118e0e18f4e8713391c72981c31c890c2e0a9814b1c810b7676d815d1c950b6e6568d04848f408c1238334858f143442642b78ae62c82155c6a30fd10a867d786171fe109c61928f308333015c01e912a808301041f940eda4ae15642ab89ea819711cc8f640818cc23f1a01bc03701960aac0768199010109b634a909b01ee35c20bac557079e) (ReplayFast.packedGroup 6 0x13660378800856f102c2f34249856e03bc26c82590d8613a419c82490669136612c8afd15de136c57f42b7856e0d3449f42b7a37a0964288834d09b62502124c1e304072bdc1d240ef81de13642fd85f1188503be26c85fb0d9203bc0b282028417124c3478693081a1a0c65e8ca307f1080e26c85f10bf6310c29384d90bf6307c26f82590d86080c10583350672078c09f80f301f6425a105c249056e13642fd8b0904520ae48078c110932082a26fd15109b1062e07a818a89b71b0c26f424995c21362101c4d90be217ec62184d9049213642fd84db0a66063c5e78b0909d2080a299c2b70a4f092426c45058d86179215bc4d9056e17ec4ec42b7856e13642fd847689b7136c663851512f5136e28e851112d5136661e84d909b618040b28a4c88c31ab43f185d308c10b3e31882ce89f7044401644db987a136c26c44f98932051a26dc60109b6293226fc573093e0cd419c8393024e07b226dc4db09be1f7c12c86c309d20cd419c90b103c607f409f83a501e6030484d85870de6388a27bc5590a9627ea26dc4db187a180452687df056f1b0c1c78d670042096415b8335067210dc58f44df987a180452684df0fbe17d46b382b717b630e226fcc3d09be13dc3008a4c89ef1f7c26c84e9845e08a41c386a50db61b0c12c833907be070c1f883c318c5137e61e8601149a274c26d86cd0fbe080e5ed82590d8608a419a8339216220b40f1820321f245fc506913b0832070c26ec0f30321136e61e84d98bea30e2257cabf1661124e12c8876892302b4210448fa2ce1564501448d838611e625483f888eb08bc239c74d1a8e11be07a811c88db0a6c0d9421d86fa0e5465f856d02e2087442944658a3e15fa231c37b1a55116e2b6905288a705c42a785db0f424742050c55f0141033e03f80ce889705c424f87f11b7d112684d822f043e1bf414d84cc887310c40dec4a7094a08d4111802c832f075c0a1410b832e054c0858e390896115c71b41bb837a06ea0dbcbc5036d10be129802c847b077c5134017802e08f20dfc017037d072600b81c88383005c0e041f5802e07d2160c017058109b600b826c809f005c02743ad802e0eb21cdc01707350ffe00b928482df005c0b741e9802e07a21fdc01712ad0fc600b83f087f3005c2174209802e0822135c01704d5068600b81a087db005c6b843db802e29b21dbc017230d036e00b80da8763005c85f417b802e05ea1b5c01716990cbe00b8a428647005c4564305802e256a043c017010d0bce00b87c485db005c90742eb802e37b2169c0171a7d0b2600b8d86858b005c17942b7802e1eda15ac017205d030e00b80c2805b005c016429b802e191a06cc6a501b109c6851809284c72f1419b40a18c7a02820e6c1cd1afd092e17591968417146c0a341dd81ea426a0eac3771b6107360808d468387005c60b41bd919a06f20d3c1d5034e07f20d9c3db0589066600b8113147504ce079813e82632a0c09f410b849638d2074ce5102c63c4a05cc153029e397a057c4990651017624c84e280b70b8c03f82b480b3156407440578e1e168200bc05900ba005c05c80af00b6015c8c1405d80ba37a443d405d8266376a02cc017017202bc02d805710da0c143274017802e226402d805d0bcd005e2e8810b0d92017402d8057026222146c58017053617c46e88285112e0b8c17b91bf0462367c82d8875111a21ec44783cd06fe155c02c87830f2a1f6c91e810710c1016643a805d00ae46fc44686310c66066200bc10b002e21b41a78860802f04c4442810b00b6015c14282f710ea04cc02d805906660e4c6c583b1002e01741db82311122225c3178d5d100a1b4c80a8839213a37ec26d84d91e79066615a807f10d62f9c44f82af111104d619183211e3504ce6ea88608263042c1a38860825b09c47d3410b91521c2c05b86b9085503a6286903c81b30e1c0be40d58aba4662065c37b06fa268a062c63907da158c85d40b387ce14b484086ef0de234f204fc68b0d1a14b45ad40759fc2185c7d6402180520084611405191060adc5954039985630d42b58c1e8027004c09940098bfa2952003c03900ea049c0038009083900e6106866b007e09fc108909f000e032c3bb82d3221e02cc30181dd08320834361809f00ea049c247816d054e174406280b5063a14d402b80510b12003c0cc85e30b720fc4104844101d2036406a80390386042c3a9814f0259042e23987c30cb2124c32f8fbf21323f1201ccf731d5e00e47b740d58592035206cc0d920f23e1c19781cd1f3209dc52d40d99eea3d647dc8ebd029e082c0c988d880a3032c106803f04fe084484f80070eee0b4c88780b30c06077420c86c3013e01d4247816d0a6a0a9c2e880b5063a47bc284805100ae178c2dc83f1036608240f9844101d2044406c84d70b0a04c408583ff089211cc09a82631ee23e2475982c91079098e26b814f0e7d04d67fd8f8f04c63b62085c4df0216401c7cb83fb08c9042e08582ec81b310e41fc87bf230241443e88e1b026a0dac0e18f551e8e3d2c06c8f4c88730ffc22484390e6e1d4c4128e1b1d5511260288fbb1d963fcc7c582c908f2070c41e44398cb2160c09881350e9637d44128ecd1d76036476443ff9f6e3e147f783fb84ee3b621fcc47d07fd0dae70d846302690cbe33086631f3106fe362850320c6))) (q (ReplayFast.packedGroup 6 0x14ac0ed918f07fd0a76035829d1872194461d44db808e00ec213429d853a03bc03582f304f2136c2b885f1181a2ff460d83cf00ca1f74369839918810a7607782790c6a1c3c3af806b05e6136c2f882c9128e0d3458286a51dc21b8c141829d22460d722b8c5610e1e14942d081db09f715e41ffc3ff0cd5137e2ab89e689b717c40358c0d13aa01ac2f880ef04f20bcc1648aa3070618bc2ac88b3128e2ff428d8105079e0932266c0070845131e550837b1769130e2a8855318a51186551837b176d0fc6818924e82130e040848328873b1474288896685fb41ec4b04279873a30bc13c83f1073a0bcc4a282fd18321184260cbe115762c0a230c56f0a3a274c85087f908c2309217ec2fd0aca2f3408b87de85fb1f545fd85210946251428e820113a60d340f78b0304522a8403f82fc84f30e746178279073a302c5f08b03070e1d6a13cc39d23820e74617839d05e61a5c4a28bb518160d342a88b0304522a841bd82791ace0404612849b158e12864658c3a84f32ed4605894513a609e461243f1873a01ac61c439d8be201ac1ce8c30860b0f5c182439d8be20bcc0358697128e14741ce8c0d07e2306c2b7834d160a08a455d8aa313aa18bc0f783831e310fc603585f1128e14741f882f2873b01ac2f88947073a0d34582838717da309a21ccaf50b8d0e762f8806b186210e41ce443f8c5e457a21cc5f105e601ac34b89470a3a10e460d856f069a2c141148abb15462754132862f055110e64a3851d07e314843ea84a317fa0d34582822915762a8c10089d500fe07bc17eceb705fa02621cec5f100d604f42f882f300d61a5c4a38bb7181a15441ce89d5069a2c141148d6715460404317837b158e126c613439d8be201ac13c8c2685e701ac1798c390bf22932132c26506fa0e0c548433b8056007c12042f38be217fc52742ed8ab6314215bcb550df214942d081db0af213ea140c1851df509269548cde837b10442f141858e7e0d3402840c381622312035c4db00d6092407780c3030a046408883f1056e0a040de840d0a42107215bc281081a148421f8c81166610720c2c0c300d6092436180ef030a0a04251852106750a062be80d502f2030426f4185818601ac3498185212e1134290857c830b01ac34990970d1e030c35183e905da15f420685211979030e077824900d6136c0618185037a1b0c08c811107e20adc361806b09b6061408c811107e2030c35180b121621b6c40d848702620a0215bc6a3221e15ec21341bd8d86046408883f10d460f5c1f084c709d2128434a82f304b61b9c37290b10ce2443c73b4185830a01ac26d80ef018628e41248571056e0e1c1ce81bd0e9a009480942b7a16210e415b9192887315c4260843906b32e940e0c1cb213506160c2806b09b61b0c1f481c106761a441ac433b8d461a5437484cc83831b0c26190da830b01ac26d86930ae2030c07784db00d60fa46a3866b21f248740f181c0818701ac35186c301de030c19d81850af7131490d8694830b01ac12480ef030a18d42b183d307c211a429a853ba0be10820c2c6c300d6136c19d80c30a4203bc35181850886017c34a84c1098610e433586c300d61a8c221805f04922ec429d433b89b601ac2dd85b909d203bc174cb592135030e03582e90186136c12486c30af604642bf84c70536109c12d84fd067515fe35190a50d2a0614627457b8d8601ac17480c30d4602740c2844300be1a5415b83598af60a6a15bc3e9007e109a061c4db00d6092436180ef0b76030c29382b706761be437883590ce115ee12d8d928ae30b3421845339cee0c9a275c9970bfe280a256c6f923c90bf61f482fd084d121e351829b1ad900f61f48427007a113a17ec03d08990b060038420830b102c68a81850bc5079e20384ad20ed023652e851114bd01ae12486c301de1b24299806b011a030490d840b056e1bb45ac866b0bc61a4c2dc80c30a6213ac5648d1f18ca426c88a80f505810236299808d0afa01aa046c40d0d86178c03582490d8603bc349868f0d0e16e45ac866b09b602340f3909b058a0634160408d80d6347c206813909d6328c1f8406b8a66092436180ef0d920234298806b08160adc06185e280d714cc364808d0a6203bc12484db090e097412d80c301de1b0c124921b16b219ac2f1840700d61a9411a802d0876426a035c2fd04821a9400e801b00d60fb4213448781de1b0c26d8249011a1794335833906b30d645d88137046a0fc21acc13f058a0632061c5df084a328c1ac866a811b03bc124840d2346030c06080b51902121c33585b907e22e3c87586670de211141f2808c818703bc2af80c309b515ae29a842081871a94361840d04b609748d1921b029a487c01686930d6a030c03584908abf10342f345418c5e13e2169c01f05a514fe29f839d0a7114fe19d8bc5228114ce077824916aa2d6431b84db0a6622f484d453b82620cda299c0ef16aa1b0c124853316b219ac31b8bb109b614e619c8537827e03cc84d4533881a1494212841d1166053402045278d2616e427484cc89f71c3c06191cb0cd513a608c84fa875b159434983ad0999137e38780b522f1098e19a82631bdd136e1248ac889b31a4c2ef850685ef06646b3424982ca0922164c2f7054909260778259056e092457b870f0d861fcc26c917f05920ffc0f3915523c1) (q (ReplayFast.packedGroup 6 0x1e041db42218e1e1d7a0fbc54b184906ae00181aa83bb084413041d587ba45c20e4c43b023906c61bc8a368307142421140c581f60cda04cc8e90bf2251a035c13d0bea0262019c29b0879000e03580330462031400185f503062c12001c06b006608c40018b09018b0d3406281830bea251a0c2c55717f9060e0198dcf00d505264c586251211031e2618c6b0aae326a062c003179d02d605a8c9f0aa6315a05ac551155d026637a8c9f0a3a2572046c5b3092501e61198221005900ce0358033011a02645f483e70a5601e4213800709fa0ce204cc55d232a01aa046c003011a02d4063408d959201ac04686e70df634dc13f81490b9a0b042038aec811b060c3008a45000601ac564823b044e100413f81830c0202342d9849d07b21b0c0628adb046e026419789e1008e11140ce818500be31fc1934185879a089c2d986c30d4234dc136849703a9060e0358003159209fc2d9849d07b22b6c1e682370ba216fc0c1869704ee0d3c1978909129e0b3c47141838d5229c45308605011a29a424d854b219e203c2b987d7220a41fc3f590990a79054682f841c829316cc282408d811a297428a88ea811b143428d808c813301ac1e686c3029202641da414980d616cc36180030d4235b40a4843b01f60cdc71f839311d623bc04690cf0ae6213c3eb41498b661b0c350840d03ea096c754411f94ae156c4ca40d38aae264a019c003006602d406940ffa1361bf400b40d3800600cc063c0c714a50036345868f0d261a840a480f3027e02f40f1800c818f17d452740b58c0217e4621403380d616cc36185e5006601ac2d98d750dce096c243823b159102364b5860111d900ce03580b50066105c88c40338d9201ac001827f0a6202342d986c30d420ed4257806b0d4202d41f585b307b2000c13f808d0d9214c41da8d6d084a1b0c18e825b005a072421d80fb018e08dc01940c78d8601ac2d986a1016a0fac1ec825b000609fc3648531011a0ed4016843b018e359c56d84db0595031e035800304fe1b2429884250d8616cc35080b507d60f6412d808d076a35b401680fb0876072418e80338066002c48e408da02218040a8808c816b01ac13f85b30d861b242988427000e1792019c57d00160a0439f8f671e8a39f4801803301a60d2c3bf4099882a445a001c06b0c662d540014095871e24d202cc5250aed000e035863303ba08840bd801b00060f9c14d8059021e439a02cc06b0006367c345863303ba0f9c118822d02f6006c110829b012a0fbc09c8bc5026e10c437886fd135201640638334812b01ac0018d9f0d16077419c805984fa19aa001c1dd246607740358633044205ec014805905ee0254035863303ba05ec01486c9000615f422282b50a6203c400d818515f23ffc80184511daa00ec05a409580b201ac0ee86c900060094319817b0272347c00d803122b20b9c858809516b22d4c37881b880b30774035822d0d9a01ac0ee82310d9203fc035863303ba05ec00186c90a62006c04c820100b2137426840599682047c3648531040227b42688af9032205ac0c183cd03622bec02c86311511016634b85cf0fb6093402c8105122506c61a68fa4830718cc24e84270d16322207fc06b03ba08c4035863303ba05ec00d80290272047c3648003056a12ac07f82e7030606c45a086c5013227b434b86cb15f2347c19c839303ee3bd41cd88530e1215a417d866b2346102469241f783ee194448d42e79a3e00c489042b580d618cc0ee86c900061a846fc86c30b660ebc12c8493018a389c0f984ae83bb01ac15a81dd1b3e2b2411d82e8853b3b547b381931f3507760358ac90c6608ec113840100520cbc0ee40b5812a02d41b041dd80d62b24319823b044e100411b829d070e07743a6429d959201ac11b823b0d92000c04c82b504020bcc2988633044e100417384c109ba0a745d2866a853b0804199829d000e02a226ecbc509b913062bd88d10bf2237a179c06b0c662b2411d822708020ad436282f285d30ba4260440185d60f6c24e439b8fb2183c25f8aaa860f04e40a440df81be0982173c13d0bf20c1c173851d11d50c1e28b8306801b16dc130800c85cf326c2fc8a5e856b01ac3198df907b22b2419786c30d9201ac00186331bf22b241ec82b5046e0314572804704fe14c407882cb840216cc36186a1076a34dc21d80fb01fa44a40c888d684ff103488c41f38dca39dc69841cb8d8609742f240c5882e001c75440038c660f8c56d82cb0d16000c0bd80c505ce44fc0e58427083a09fc647903083970f8c3198003045a0b2c06282e7227e0e6c0bd86930d4214c4200905f23461ecc0e540c58c6611a43788b5280070b2c2da83e30c66000c11b80c50a6a0b9c8df905f227d03160f98b8f0cd5000e165868b0d1e1a4c1f18adb0d4205240628401084e107429a80028803100429840c5818a0e6c1f74401859616d4345868f0d261a8409c84ef080246fa1f7c0f30092046a0d8c3ef036115ee1a7899085d30f6c07982e8853b0a74345905b079a08dc1998da922b62d64132894921362ce449e88ff0c4a040412644c18d160a72179c1390539072e362833700620ce4632827d0396367214ec33921660cda077d07b087501ae14e806b098203ba035c29d00d603bc55d85f104f3251c1a68b0481df0a7413c82f301de15741ffc70f01aa) (ReplayFast.packedGroup 6 0x1a5c1a3921514f6252204ed0a5013a130625284e88103197c040449786f22eda243c025235511466dd8b0285970b2c5da441799ce2c22173c025098d0b2e1be89d2808f0b2c00180470c02105c22882e711cd11461188003008e17ec20b8b6680ff157403f441f8cae20a21ecc56507b1105e02384170bf62cea091c5170245105e1658231008e18045f54047808e000c5b68347008e252a208c4a30a4201fc360840d0dfa0b0c84d42c788220d1c4c38980832b0b1c645851b12d5010603480590a4a1b04206819500810fbe1f785170a3a2482208c003173617c45d0406580ca469426f440b881627cc2ab89e8881715642ad8c5487a71f542b183e107a611a4818856a880313a484d426d881a0ec2023c0470596100413644098a8a0922136c23704d910060238229059506561de819487ff1094213840707e50fee872828487e32cdc628854d19210a2e67b8c2e81a7034c14542f38d560bca1f7c9230a362dfa07cc0f90ada330a1eec2eb20b50f6608b8bcc873718d41ea853b227d0bb62f88ee8856f303428d894685170bb44f74065a34a27c2023c065008e08c41654047808e0a2a140c28113a50a2e001828b0be22d22145c00305d22da2112c6350faa158c1f083f107a50266818822480cb011c00180650bf20b9c04c427f84fe26420f9c9d507062a8a032ca4f068a2da2023c04700ca2aec16541c186f62eca03fc6c1081a148425182c317990196023800300ca1a843198adb075e4a441ec844100fe355c106884b03e6070449a407f80ca2b6c1cd406584da0b2c00182b100fe09b44598af70006011c03282b7168a1c3c14583fb0ad20f74002870910a61e8c1f5c4db123d0f761a3817782ee2d7a15bc70f056d01fe03f839b961e019203fc07f04da011c36481ab0a620d341ea836d880e10721a6c21f05ed01fe00180650d92107c2a8867880cb01fc032834b8c662d520e0c38f10550196001804700fe0b2c13688b303822bdc38782b105160fec2b4806503120d1c149c92f06f623fa032ccc50d2e173c3ed919109da00141a38b6116ba01945af428b8816097a0e0c525038109b6001829318510706360840d05160bdc01484a9032906ae360840d035501fe02382cb00fe000c10f82f7080e097a0d5c28b071e05340e0407f808e00940d5838f00fe4a441ec832e80ff121c03f425f8cd6212c2f341c18332426a0c4cb5106f62a2a052c3d5080e108203fc07f068a105c5228a511496379450c407f80061a5c1a5839b08120d341b68da306f6173c33f86cd1695011e023854700fe06241ff80470a8e06240529214837b0fbc2aa855b16e906260238003023f047c1a388d70ab224f208fc9b30ab22d7a07bc26d16fe15544db407f808e151c03f8ae5014a03dc06a84970cd503de63485ff01ee15542a9899281ef31a42ff84eb0ab62962052c63507b901fe0238003014a2b6c03f40a5808e000c36480a501ee15642ff8a4481a715642ab89e480ff047c1a280d2808f0b2c03f823100061b24052804704fe0e0c43f404780fe4a441f582cb0c66089c20080030312011c1c38b2301ea351a023c047031301fc0e082ca808f000c165807f04621b2405286cd037a0ebc56d9291008e0f34572863316aa199c2c286f30312426c29882010202372414e824d106107061188003037a4a441f58633044e100457280bd1762097c6ab81c10d9203cc8f785310402193c05488e885eb0d1c4d9407f88a20b2c00182f500fe104422882cb00061a5c4eb899b1366176c3d08067056226f203fc4510596000c17a84510596000c158807e828f130454c407f828e000c34b807f068e1a5c0e385db0f42136a03fc1c70bb20a3c5a88b6b15160a344598b5d00fe374c33542f58562099216bc6c1081a0a2c4d48b8305ae45d427f42b1870e351c14a874d01ea095c44081c2828f19ac22882cb00060bd414a826500060b2c22882f5052a0b8c34b81c7028e176c2ec87a1051e0ac41a384db929223fc033892e8563071c5b38a8b16a22dac2d7828d17aa0ac4214807f07a62d721b6c36d151a1884547436d8c4a18bc5cc414780060bd414a86cd0d2e071c1b6814709870d1c49e8943129223fc6f2892e828f2d445af891f16d62a2c6d1867f028d0db634b800305ea0a540e385d9051e0b8c8dc8005068e2d441578b6a852b0e1c1b682950e9913065d68067181d12865d5806717fd071e0e384a0892f085c84144518cd6000c165849708a1121e00184871401125e5d88d47009243fc3d2915a891f426c0c691ba890f17fc276445188a2105c204445180061b2434b80f70bfe2804228830d14a2368c50c44518bfe000c5154417868a28da208c99d135510260018a290bfe2d5a1f7c9b50aa626e21eec3e107a611a489d853a823f047c5b8855b136d047e2ac85571369034e08f855901a50ede8b3848f19310e6e0018a8d0bfe285a0a8c3e102a20f4a1a6c003170217fc517434b80062e642ff8a3485e71ab43578b8485d30d1c4a341e19b3a2e0c28082d703c210442c142ab8c7a0aaa173c34714550b2e001882a856b2a8461d828d17690a061c18aa084672a9c1bd8bba8213156408441bd844e4a442d986a10d8206f411983a116661a5425583ec84671b6c948804d0b661a84360823283bf0e1c8ad874d03be25e213fc383143109b62ac929a8467))))) (q (q (q (ReplayFast.packedGroup 6 0x11e1ec81890ac220ac1c781df008e1c3c25083750a4a38ba250c48103be20ac0c4870f11822d7c01b8b690d562d9c023824b10122d721ecc481105600dc5b6864116d10626415823109021234012818907b220ac01b8a8b16ca2d7c5b48b670aa20d92246c22910550f6641583d903bd12062408a9c890f31542a98c9c81df03bc08e44838e1e0bec292885503fb076c0fe4481905600dc32882e885e72a5c1bd8baa812b1a9404a41df83be0bcc02386cf10661204415823116d6201c8348b668903077c17980470d9e20cc4158347129207841188b3a88ab4614617444d890e2d021f9c68b09b100861c7802087d70ef424041d58b6a0752042c69701090556339815483431a940d042b18aae49f2149c37f1515077e01b882a82e70eac3109185090505ae4d981ef16c905463878a3c822f045c1c1837b1385045e549837d133d00de01b86c902a208a40b581df0a1205cc1328117120206041bd85171765045e08b90bc82e7142401b837707d605cc36482b082e70fac36086a5094636745c1817283bf05ac11480370dc20ddc02381df004a05e455d845483bf08a40a8803704ca0fac1f9416b8452054401b816b089a23040ef81810a360a4a0efc3eb03bd11361148151006e0ddc13283eb089905ae1148151006e1b841bb804702d609940bc88c108ab060411884c720d23504406867708a9060654c837b175905ae1148151006e0ddc35286db07d605ac117874d030212321f5c6db09d505ae01b822902a20ddc2264151806e0ddc023822902d60542101c2030a2a0b5a0b5c16b0452009401b837707d60fce12b834705af235c1c188fe84af26cc1c18a8a84072a6c1c189cc839b30cc607831b183905ae01b8377008e08a40b5815184ca05e410181510399080e361825921360cd419c810d163d07361018231098d05e6552837b177105ae0b580bf0a12351c10f822f053613a41eb8d4482d700dc1bb83eb04521b84023816b04ae08c40bc8023168a302c60c84990399095e55d8179846208a401b804702ee0a041bb83eb040505ae01b837707d608a4023825702f2024c16b8b450d9e20cc3f6823106ee2fec605874d02d634ec61242d7846230ea0bcc03706ee0fac02382d702f22d1412583ef95320e0c4e543eb8d86096429f425799e608a401b825705af08c41404257806e08a40bb804704072d146a041e1900e41a20bcc9c907062a5a0bbcaa50706275a0a8c6c902a22aec0fd415182a20df489c851511ad05464978515175d051e5dc837d13ad012e4a18551127901063c0804b07e500de1148231008200dc3618259066a0ce40f191db09de080a098c4a7094a070a06cc4ed0c5e46e203ec131177d010601b86a500fa05440a386db01b2010466281790db602fc1f8827124a9010603e803702a201020a3c151006e01f402088b3198a05e45a28047017e1b3c41987a3028e05da0bcc047017e095a0a3c1470aae05e2020c70f081a149420e8809008106f635284a31b9610cc08883f882a301f401b807f02a105e62508a9682a32aec06ac55d0e1e14ac06a85a1231e05e203ec151037a01f4012811e80fb06f40a884c300f906f63648151037a0e1c0f082b1804a142416b80f0837b078436491c1120218bc1f7415182a22aec4e84151856206f401b80470d2e078420f81510bb20fac369906916d506f60de81e1838e011c1fb41bd89461b0401b86a50a1205440de838703c105462848151198906f628480470d2e17641f586d316d62d9c6a583cd037900de27f86c304b20cd419c81e3006e0ae4352804723b614040b2813f095e009c07d85ab09b6065435492b11879136e2a385270a121aa43678833100e136c61e450189fe1b0c12c83350672078c8ed803705721a9402385010a0a065425785ab0d2e27f42ec86ad0da61714667450582ca13fa280c4ff0d86096419a833903c6476c01b82b9008e364c2dd81650a6e04fc37e801b01e6149c00b8509079a27f482686ad199d019e4e28a111376019c4d044ff806e2c7227ecad71a0a2e4c0338bdc89df0e1c29b84eb8d86096419c86a5027207c40e144df993a15544f9424fa0be093c28344db8b5616e42dd85c309d24a5a23ac5490aaa27ea04ec9d30a9e309201bc0470d92027423a81650d86096419a833903c60c445e28537027e1bcc37e8387071e006c07990b1048e43e40fe809122fe283420c83b11f6a3da477e8ed721ae00dc7e541599ed23bf47ce81591cfd0ec628485a901e1077e1c7840d045e1d340ef818120ea0ec223ac4750c862daa23ac643153901f65be855100f9048e091893c889f0e1c23a444d8a4a0b5a0dac1b518090fae34b85db0f420d1c1f543ef8d2e183c419804709860fbc6fd4257968a27f204ecabb01390956203829504ae179a04ec09d06da2efc121868d0d26129c252811904aa00b21b6c21f02630fa41eb84e90536425a04ec6a5013a1b0c12c836d066a0ce429081e30a6e476c098813f0dfa1a4c0888431082a283204ec047013a0ae42088b4513a227f204ec50906da027212ac2550bc90db63618259066a0ce40f191db1b2616ec0b285370dfa149a04ec2b9043e142404e83cd06da1134117829a86db0db427442c38a8e10f4260844e837b103436084a30586347204ec509013a06f4208841e837b1a5c26d81bd14f62e4428e892889b7) (q (ReplayFast.packedGroup 6 0x151613291b909da3ba431785ad0bde16da256c6b117090fee0358aad045e08a403886bb099e049484d846f0e9a08a41d082310a120804080900d07060fec2dd438384ca0ae4276869900322ce430884ad0e02190c0e6406b845e08a4038847300d50bb6237874c82d70e0c4ed406b846201c411480f7074201ac1008071045208c40b582ed030e13fc2dd4541812217720b5c231045201c407b822904ca0e84118820100e2151427f84ab015203c4003816b01d22d7c4d98a8b16c21504276454580e214c420685e10a03001c2f3406b845e08a4038806b0a0217aa163c1ef186d01ae0388229046201ac07bc04700a6175a035c229074208c403882010bc20a0c00380f7058e13fc176858b02d601ac26ac5450c9213520b5c0e902d63dfa176c9bf0dae146c17642c78742080428485c305da162c2e682c708aa2d242c68d12858f0b1c32f8c4a858f17ec16342ed84ca00648dc84ed137e0bb436b862f0ab204140aa45c38a1244ec13283a104022e0c88185c281ef001c1148265074208c403883fb09fe12ac07880e901ee2db45b78eb116cd0fee00384190bcd0c0e05e830307f517861008071074213fc0ab85ba8b87170c2eecdad05e9170e27689bf167217822b5c69908aa36e2262c9371266352449844ad983e032e27c8c10814b10342104071843e08bc038807d853601f2038c22f0452087c06580a50efa01c4141909b09d20a6c1eb84ad08790bb627682ed137d108e2d685b680e3426c35284e9053606cc1eb856b224a01c421140a5819602940c3c2830cd502960c380a51a8d061e84d82290a4214b4065823109961324052913b115640341d082010afa011c2ee89bf106a170a052c5210996131429680cb0452087c2748187014a08920c3c2290d4a17c2065c229213604440c380ca8a0302f414a40cb845e087c14d82290462032c84d821f0bf204440a090a50742080427483d7087a15f43789035008e17744df88350a023e047f48513203117e6065909b0beb04440e183d7080a1072065d09b022208a40658187852a02f40c340cb8a4214b411483a104ca15f402388c3137e20d49248e0d019517c68928071084114062be8cc9106a140479745eb9a8e11bc59145e98ab641322f2c92b0c92249a2f0ceb1163905a67ee86171f51055e02389be82a7055c79681531cdd055e0ab81691c95161e2c385a48bbf0e841008455064e13b42c68f828bbb011c92285d7927224b41868047000a242c49c8983131a1a646d145d59ef6053c79445cd9e56053c7be45c98b1609242e1cf2f029e3e022ddc5bb02c6053c72545bb9e12054c72c45b78d3247122d3c983167624922d1c9410ada250a181c0bd01620c0a0c3c187164516765c1879f06dd0bd617a89da8b27252c2c8c649128d16367b686651ef9162e798814f1f05112e4c688e512da25cc49c898312a2112c48545839b7a0ca22bfc5c91aba0f3c63d45778c86032c683856f19b50f1e3248cfe850b2c94826911b1aba0f3c6554249849200e204dc09b00bd032e1e3918c8157032c472827512e624b44af80ab1271005e2988285002d026e04d828305e115ae29083d7080a108a2b1c80706b50a1620d8284899b101c3c084cd0bd1155e14285e1084515164c48caf0a32340a26ac4d5131d14fe1e78cb487e70fcc23c453d87aa108229dc53b0c5618a43138ab08a7714ec56e863118e914ee316862f156d092612480f90bde1512124c0f90bde092229cc03901ce25ac4ae8d4912f50f16315862f1a2501c62039031078a1b1c03886948a6f40c41dd841c8a4f2ba468d8bf11a122ea46f28cb4843b23ec46988fd120a0874481450784460bda221cbc116ee31cc6f28ab0864f2b741938cfa8767190c67c43279736329c6878de517c5094637486e700be2ccc221407180be0ecc193884b00e1032e0658251138d045e5d3811723e6141a279c6a5039213fc279447997ae11e4016400d8b66003228bcfff0c2e3eca192c58723c10c861dd840084eb25b42b9897284df1a341e540c9819243c2134c27504d209bc73542759cc609d47cf40e981d20c941908f2c81d3357c7d140b9817203a2285c98b0c56241a283ca1319662fbc0558cf4888711a4221401f8052007c08e45058d8614e2281cbc7051a2af2280c97d02562e5227fd09b009240e2255c40d0d82140c84d84ab237513ce2ef833889df26145cf812b19a5137e652850b199911668fc850b08b1136e6828cd91a9232c226cc5ef0b5a05d2261c70f17b2076c40c44a18aba35143878a39083a076c279448d97ea145449d4345868a2fdc2a789c8825f04bc4e541f783ee302a1d6c3ad103505560aa89fc890f2fe41e78c088247048c28e851b181106c60d88a2285270a4c5754481a26e16a21ecc4df0aa215645024375890e155c2a88c6c86d7357462041c18ab207021a3cdc318490d162ad854d139d0d068fd8b0880ff060428b807e8383152c4e741b5915e06d203fc1c1153d011e5608341123e0d04023851b16be011c28e851506822d845b2807f12dd0d061a38345068223a448780370ca2251a0c4d16900bd011e0c4891f0312011c1a78a2a8313011c0c441cfa3ce073a1b2c115021e0f6a0efc6d906d600420c4c34517d5011e2408b6b008e08c4415404789021234023882b006e2a2c5b389b304ae2da41b2854f16c5) (ReplayFast.packedGroup 6 0x344066802b016e1b1c118806b0d4a011c4df821f074204340c3830101b210843c090fd084903661e1904f18f903460358071157608bc11880d1030e0ffa068c02b00e208bc118866b0506034412f83b921f903460358421080e0d32066c02b00e215c403540c7808e02dc16c4071808e00ac05b807105b102d618582dc8117317c0578c5880e301ac038834d04520952038c06b069a101c0158975008e26fc114807104620f7c1d0808b0bce08740038152811708a40358071005625d411883df008e26fc1d086a50a02022a04bc37b1779022e2b08301043a16ec2cf853d164d020e13e85e680e306ac035402b80d600ac114802480ab0d1c605403b812e2a7a015c06b069a08a401d823100d62aec066805520e21df40928aad0a121a9c35d909b02020b9c66283a100560a8c0fe807105d2020c04583cf0729022e0578ccb0ca23332041c0730ca202bc62d407398f22acc5e18c6b1bca2de2038c0c70ca20dd202ac06b0076011c55d83a1019a00ac151807300aa061c1cd4055874207f403881c71792258c041808b0b5a01542ec86d318060f3c2e34073808e2aec014814d080e01cc2f3800701e2050429880b4819b01ac01d8047157626fc36b823120e21df455680d90a120bb484d810105ce142458780ae816b054c0b4898c81172b8c68b8d031bca2e8a041ccb30ca232ba02ac65102f100ee01d83d5007601ac11481d515760154045832680ab00ec035822903aa0ae41d080cd00aa020c02382d9155a2aec05a81d50afa03447f68fd10b8212b2068c0390c9203e2066c06b157600ec11481d50572015402389bf0dae2ab4176824d010602d43ce80ae816b09242a8807585b632b41e34055807601ac2dc83d5080e063c8fe8072807708a40158055077208c4066840500d60f0420180b515760e841518175064e0ecc6058443091201d4068842700763f3c0ff8ec080eb01d461d4175874201541dc823100560334202806b0782100c05a8abb054607f4896802902ea034484d81410202074416681bb04920f3c17985cf0c261f6c392826f0bde190c63c426f98ba0c6c27e4249990a480a0e8c1691e5a136c2f784ee81a3099c20c83030b0a09247ef8fe51ce23f4432f80d082eb0a8c55d83c1074201d404183750bb21b4c90182850afd02d60358abb07821b5c176824d04523ba455d84ed054607442f780b502e9074636b84ed03a205d2126c50f000907461ba8551090e0a820bac79d02e903362038054810708cc0bc864108c10156114806b00aa03341c18aad005200ac175912d079a2aec04183a10546074484d8141020209340fe826f059a0c9c1d9864309bd0b3618686d3161e0b342ec83fb04650c362e383990b5a136c22c8cfe859b01d40bc904c84df3fac79681691faa174c277424d8dae0bb4002850f06190746014802b00aa0bac31f82a300d603341c18aad225a0f3455d83a10106017c352850903a207f484d878102021a9c36882e70dfe151c12682e883a31e7418640cd805200ac02a82eb225a0efc0358abb008e47f490f89bf17920214114909b01e2149c08082e70aed0156041818f07060154066841280ab01ac0418229031e10840148abb04620e0c556814100a906ee05a8649018d063e2dc826f0bc50336346868b0795020e1e4808323fa2ab429b822907760f2404191fd084208c40148aad028201ac55d80558a120152041c06b008e0b64039c3bb15760f242f3921f0bc614c4003827d0aad01562be8b0f0742063c01d81bb020205d402a82491fae3f947e88ec50ba6197c22b8c7a80ab15f47ec8fe71fa63b1c7f68f3100aa11f403980cd010603e401c81d10e5a192c39741758a7613b436b8ee905da16b405781750bde08ca0bac0af02ea0bca0ddc2cd03750fee2f7846087830f041a641c797ca2e7456f8ca9038e33f21cac5d9049a36c436984b280e31b745738070861b13b436b8ee905da12642d6843909750b9e1738181830205e41fa82f283fb1a640fe42ed96c20e545d742e9906246320e0d07d0d9d01c602389bf00e104be0e0812e83fb1a6c6f08503194901c65f28b9d1a220c3403841c79bca3442038cbe51b462b7a035c07100d6351c114822f05d901ae03580b7045208c40e3826500e2021402389391216260c49688e50c5e114c4b941c7846201c403582e90e1e0e841fd83df008e26fc0e3815300de0a0c6ab8b3f0df207f20e3c04704ca071c28489db182613e461043fb80e201ac17483a10a4a13fc0238483137e1be40a982831aad0ba6035807104620fec174811f8956047c4af855911c912ae132894d03f6252c75885a685d3149427f84ab05d2263c324898885d3179458e864905d10fee03883fb04ca011c46181fb08e711cc3218cdb142613e4659447399ba32d427c8a1487bf0f7c0a043fb80e201ac29284ff09560e0e02382d8843b2634321898e80d701c4114822f08e6426c1c18005045201ac556821f00e2040426282a3000a0e84100857d0e7e08747c08fab051a0eaa1c1c22f045201c423983fb00d601c484d822907422ab41188201020240341c1856b030e16ea2b5c265237213b43178b390efa142455686d7036a0ca21c1c231155a08a41c14545840215aa1c1d00d02020e841008b390afa17241c18545183e144c16d44ad8d3216dc307824910a6463484886b30959))) (q (ReplayFast.packedGroup 6 0x99407f83cd0032025e9228063987e1a640314083803a0b62037c0850bb21b4c61f806f1f620d6c04140918de649b201bc21f00fa00da041c53f190501be30885d90e021b4c2e3867b0b5a12f4657406d914232a463b8cd1130634446868ceb085a37042d887dd0fae1b543f5861b033634ea031d04b0b8e0e642d68d1680ab015462540378402491406580371551015661f81fb188a300c26c8c12806f276c60180a5019d00761148231006e015400e8d47070e087c04180c7070e087c04b81a9004a1c3c27d8dfc80ab00741c3821f1a8e015455d80c680ab001400e83871a8e1d34080808300061b2403181a9004a06b438783b100a9018e227801d8106018c07c801c80cb42c419a401d800a0194362808300c61a9400e8d67021a070c035c63507aa101489f8c950dca385200ec0650106018c00280030d8a18d435282fb003a024435280d2803b00741f2806d00de1084178806a81230584362809108d20f54053821903d20474079824e814f1a9484d86eb05fa070a032c08300c603e4032407f823211b42744065817e020c031863516aa018c0418635000a000c364853100de1aa417d807f040201940b98f9c80ff359c08681c307aa1074818913e80cb099404883f70a8e0f641db80a71155018e0028063157601942518083198a099406a807f0a1205a408886c5048e000c09e81170a8e0a441eb81c2822f1a5c2ec86d3022d04f61008455056a3daa08bc003164a35744c2851d19fd03562ae848280bf476c02f407f9576000c10085211f3a11541d586a907ee45bc2a3918880cb020c0318abb01aa001403180650a122aec1328cc50006107c08b85ad043e08bc2db82c30536019c0b44065800a018c55d8265000633141a283f680c71a94002806300ca359c080813d0a12020c03f834d0e1e1b142028667083a1b9c3c0407f800601fa09eccc5000604f40b58181098d04f60018cc502b9019600280630d8a08bc662800301061a9413280650906034e37486fd01de426a032c06513da04f2032c16b0816034c0a8806480c7001400180bf0d5233140ba8063098d05d63548cc513fa0fc4031c6cf10661f644038d411aba334c63c8063195501fe6628b0f02ea01fc09e4175998a0b9c0b5c16b13f901ae202806a827b04f421191c082d719d435585b71871055e10c80ef003e006c2de819e81f32aec112409b84fa19a2041c037000a03e40b580830a12128c0b48319043e044436280030d4a13a40ab832101360fb20abc4a30d8a1424352843d0dd2055a0b5c22f043e020c07c8509053605a403380f9045e087c14d80830a1200140b484e9036614ec55d820300063514161841f0b6e16b408b41699cc2426a019c11102321a940168781006503e601b80f90105058e6328d1e82af0f0c20e40f9856e192407c409d89ea1682041c03701062aec04e8131870e351c10f80c6813b00140418abb00060ae4098809d0d52058a041c037000a020c6b3810102ae000c02ac0931bf620cc3ec805482c71b3c6a08833100e0daa0abc2b9000a000c0ab81f70d521b3c6a08833100e3574676854b195505760ae8d8507e105760c28c9282af000c098c131106638243678c3908c219d42db4131900e04c411984c706b61182041c03705720014001812f01061aac0f983f681071b3c04189fc82a31aac6a041318d2e183a08bc39d186103e64a5851b182103de6e184bf079e319a065c16b155102ae055821b018f26a404b81d88157415c90981d8814b253416389da812f02f414f9212810720cc3a282810ac607ca039cb831646078c1b7400f811e0f54007406f87ca4722033c3d709d101661e28ae90c4e2b7a023c097155100ae0158e4102c63b9a015c15d02b63962002c02b16b2001200cc6fb16a9001600280c70031001601586f30dfa0e3c002801900de02dc1c6838700ce011c18c8231045e0164052406f80de106c055406786da001200cc00500560e341c786f300ce0a24845903508360c6400c40678706019c015838f008e0e1c1c6852700e6011c321811680e70e1c0ab4067800a00ac1c383a1071a0e3c1bb83e107ce104429d8047137e49142a2857718950016015838707420e341c786fd0de61bec1bb8231010602dc144908b206a142429682b9063200142a2801922760a0c23485df13da09242ec8613072a0f3c03986d30e4a0d6c88e8c5d0196019a00cc2010606050c71f8592800b006436b82ed09f20012066c0cd02b6053c76d40cd9dce052c784408381060e0a055c1db0909020e0158231070e0e841c6838f0dfa0ddc02382b9137e03e406680832276001c4a6855f01ee14242394083805608bc11886fd070e0e3407c80cd008e020c1c78a3f014b26fc1d080a51706050c05881d70a8202aa08fc5251b9903de0fd8eef02960bd47968b831b5502961d080b5023d020e1c1802b071e1bf407c8387071a033437d8231008e014c2938085137e0ae41bb857701ee080420685d90da6071c1d086eb0d4a087c1178479014a020c2d5913b0b6e171c234858d18060b1c1e789f681f30c640154033823200ca068ce1300590336098843080e302f410b858680d716f4272402b8d4a01ac015856100e203340a8874d052a06a40bf80c110aa0c92066c02b0d4a01c4023870f074203340be8689024a26fc18082830ebd033684d8071045e) (q (ReplayFast.packedGroup 6 0x35041d58f9c80ff0804364838d0446353400286a50006100403f85091a820eac6e382d305560f4c388419f831e0014001871d0302063c002810b071a088c6a680490d4a100414d814700ce04f20a3c55b0c5a1aa40018dfb1a822b644198147100e48641b5419b8a4a082a0c7c19b0d921c340c7825917b6124c6c4804f8272013a0cdc1890d921c3416484770c86033a0c4c0030312033c3548d40821f2f6c361811504b20e442b2822b005a4a6408781b6831f1b24386923302e106265a1813082d7149420682230d4a08d43628d4d03d201f40df800102720bdc104800f034205ac2f64187801e0bda0c2c1fb02fd0606354871d024605fe6a0824b181d05be362838d0446353400f84ff02de42cc19c40678a42128c024840100ce09ac202905523ed05e608681de827b402c1a7813d128505d66e1919b182905ae0f481bf04d60b440c440018002088c11a8d4d03d2103400191c7003e13fc8d1816f1b9a15a41c9816a80bb052c02e41638272058c8d141738b7e189c23f417188ee192413c4155839e0e040aa4115804e094c59840db860a036a06acbbf04861a343488693094e129408a842f1b25023e04783910ace358c06a81b88243301c2a48c0881ab03d409040c98d124762021c6110e0a184c392871902e2035402183672036068c0e98397019105ae2848cc082c30f8429584a082bf0b8c167415d949a0d3c4a2415795fa0e044e6415197ea3b3c5f9414982be37ea09ec511127d04c68de8b00825309e432880ce822f243c28e8b00821715ec46b4103879e12f207cd0330b6e0f3433e8b2f048503de28d83f6813f027c05940ef881a079a06cc50f09f1021604287ac81ab0df417740d38d660e9a068c2e5059d033e58d8b068183192415b40bb8d260d9487340a7a40245ac19a409b8136146c522409b91ea23cc32088f6812f0d3c6378948812b144c15d40918292187c285405580aa2952045c6ad063d021600286a50f79020e5928c4880e3000c472406f8c66355a036c535041a0afa035c0bb0e05015662582e5155100260048c4a805f0e3411184008033089c00c4017802e287c3188a5a80431ddc2d4401987b60f7200bc62b0c52286a002c019002e0e1c00282592532426c0798bdb0385005e00c80170d82001412c8335253204ec8ed84ea802f006400b908b0d761bcc00282592532426c00ec0f31661005e0108019003a00142be88350d86096494c83351662078c87c8027003600a40798505074a447c37e80c1088e005c22480f10a2e3122010c019000a1b0c12c83352532078c598850500421bcc37e83a5018201c2011c9db06fa2ef200cc02300321af420980230a52006601186a50032001435f8d670226043410f8b31000e49b437280d90921006600280550032008c35f82310d4a49b437281568033008c35f80190d4a044408c8b3104a649b420986e5099600ba02ac023000a024484d402380aa08c41148019003a008c04580548047008c61f4069942a1554684405580321a9402a8069000a1b1410f808300d60bda034c0690032015400e80050452359c118810101ba33a403780f1008e01b4609406f8c6a359c0868095019e1a24598406d806a160a034cabb00ab006435280050106029c02a8231043e08bc0368005213608bc36280190c6a1a9407780690dca026a036c6eb012d015605380830452099400e801901a20404118808501ba22cc02980f10b9e176c3ed87eb00aa01bc2c1806c81a30064041909b0de62022053c229014e020a067c27d0441025e17e8096814f089400c40978dfa1bec0fa802d24620efc22f406f93ee27e418d8a0680db323464b8dc5194101565e58bd106362f7a017c0d1005d010e2a781e4808316dc2d68c4480331a9400c80430db6351c679834d045208c40868055000a1afc02083c312e21afc1608b3080ab00640218d47046208a41a68cf30db61a9400280550d8a01041e180250a4a107202ac01d008608a411881030032351c0808cf30db60e3c35281a90e9a00940d6806d00aa09c438783b08087001402186bf08261a9400c80050462359c55d8113021a087c02185290d7e2cc4003926d0dca010406c842080c744848ac81b88087001411480191ace04041188cc5157600740238085008601bc5e486110e02025c1a6840515aa018a04bc509182603dc61f406f808e33142b0852500de018c38783cd0b42107421380072225010e00c8abb046200744a682291ace04040218129012d010e00e801904622aec6b38561014e010c38785a1030e22941b040a78032007411482311576359c0808509012f011c66288a10b06304a031c047198a2284031406f914201ba00cc019011708a409840438202015201bce3f129900660028037003214a469c4019803a001411480370d8a08c408180190202010c076826500d209f4335806e80d3001419c831909fd010e01b84a30a4217d40b44037800a1a9404b803704621afc021926d0dca1bcc077801b238d010e0028575006f08a41328037046200740768371012e08bc080806900de0c64021801f089613fc2228187084e042c284808a80d301a408e4037803a08a41b880970086040408c8036812f001484d86f324da00661148231198a426c132801d0106029c00c80971f62031e3288c48814f426c041801d045208c4662822f043e) (ReplayFast.packedGroup 6 0x1924063926d0de215d455680570126423411e8051040a02fa013c00506f20c545d98575155a009c6a48bae819f001420b87f30ffe192424b40c7800a2c12060c01b000a113202bc00500ae35e205fc0bf02b60e7a05fcedf029e3baa021c6750b5e47cc38440398afa20d4804401b80362ab400d80b70036350c00285bf0aea34e428480a7007211ec02140398d3205cc3088701017e1f2c321860f0fca307c01c8c2b0d66127c14b91d6817f2c1c04dcc0f020e0732049cbc5000a06dc02b8581134d010e34c893d129224fc48785af0d66010a00dc0011892006c586408b965a040a00dc01b033600040498c210116304c00d8c49185a00142b984990d3240ac4598af881270004674408b803600040458c490126000458640938866372c12c805704d9022e00080051842006c34c8c49102e30b42b9849f2056058457c4015893615b4358869908b600541af8de280ef031c622401b8002006c6228001018d006e0b286c304b2006c19a8393000200d462486210d32022a00dc0010036312431086c304b21a642ed9015066a0e4c03b408b8bb6405403bcc21074630da00dcbdb0d8604542a3801b053600b402b843107c2117200dc2590d86006c598405781e649aa021c499145a02ba01ec4990d6e0ff2013cdb315f500060008003004e001402b810b007a0d3c50c827f0c5e010c522855901ed010e0008027000a015c01e834f04fe042c03b8003008611941e68a4901162942021c001004e001401e834f143218bc02b827f02161aa40018a470a2a27f42a78a48807b009c0028057021601dc2c4800100061a642df88ff10c6217c16b862f007a024c247893d070e156449783f7209a16dc25a84b10cfa010c4a0409388ca0f34072904c807b000447f862f000a042c35486c9007a07ec04d403d91fe001431782d7000616fc2ae80930a12063401e816d16621a345df90a5079a17a4246409391fe18bc354800301ca27f2045c54f04e5015e03b8027000a000400185bf1576359c19d818d020201240cc816d042a022c36283350726015c1a78a451492146c0a440578ac224f44a081490a12024c429909d0ad2015c4a586df0181024e0f089488117000400186c903f62cc46fd86c31066201c045834f148a291c52785ad05bd022e47f88e922a6251a03bc027000a000400180770216022c4198dfb01260d3c28e8a4a8127250c16b89490aaa2c92045c69901160d3c50c843f1495022e34c88ff087e250a03bc0770d8a009c0028001000616fc55d8d67020201240b683350726048c6fd8cc11066168c3ec834f00f729146e18a4880ef009c002800100061a6409e8dfb106620ec38a8077021601ec317915f116101ee54d8a9f012a23fa03bc0270006001409e8dfb10661f643548abb1ace04046a081cc804f000400185bf01ae01dc5a0807b0116009c47088930c5e0fdc28d80cf121d009e2198dcb0236009c122408b8d9213442ad855915f21f54470407b8d9201dc26880011682035c00188930c5e01ec04588e103f6055448780d915f9022e00088930c5e2d0400186990116173c3ca873b01f2045a045c001112618bc5a0800302422bf435689fc80f71b2403b84d10a9e2c5200ec01d253101de00080030d32224c317807711c2038403d851b121e0dfc2e785b7209a1e5433e84b5062d01ee0708001112618bc00183f7012646aa03bc0770002224c06b80030d92147c23283cd162a1f5457c854d00f602fc8d583ad12d101ee317807a80ef000444980030d92038403b88e103f604844878afd1a42126441987d91b82052c0d7808a80ef038400088930c5e035c364870d00061a6403b850901aa0f341f480db022a1b0c13c8daf06fe045e487851515f901de0008893000604844878afd1a4220cc2318af1071601dc58a40e181c223842a58b1481c3035c364870d01aa0f8457c854d1629035e06b8001112604c436484d10aaa000c0708117019f338c06740e18002224c31786c909a215545a0800315b1035e098800100060c7407088e102461544449862f0262035c58a40e18002224c0c480e1025e045c1bf80be825f2c540708001112618bc0988003063a035a090c62f06fe2b6206bc6a91bf60fdc2b6883b06f60dfc660902720de1c5443e88790b2a0b5406b81c5107d03860c481310d92154c3ea8af8817f000c2cc83cd04e6033a053cb1302410286522850d148d026e0008003025e026a044c9cb15322fcc04482ce813735040bb8ad8800300040c78003014e026c05f838d0446353402480050d4a1b140c391c709fe05bc94c800705e202840fa84f307e6166c65e40bf831e026c000838d0446353402486a5000605e405f82a502fa083417840bf831e001408586a9014e000c05f8d41012e1c7c6078a671bce23d204dc18f000a1c7400082231a9a01240a381e90a4a09ac070857901360b14152409b831e1aa40538001000a000c0b5817f012e026a0a3c18f000a1c7435480a700061b240c240a78002063c03fc2231a9a012403e40338d861332000c18f000a000431e871d0df21b9c1c682231a9a0124352807f1576100414d810b028e142409e86c5006500060c782231a9a000455d810d030201fa036c2f1014e01b20c0c04903bd01fe0c7800500060602000c18f0d520014001819f00fe0684000816e8343080436480f10a62)))) (q (q (ReplayFast.packedGroup 6 0x7408c816c8047002400d80370d86035435285bf0dd60c640c68b31015a090a00ac6930d4a13c404e401394d60364531400981aa00541c68223046a353401281e900961a9400d8001006e0024009810d033208241fc9219086e32040e586e9000e295413b8363057a018c1284013801200cc025800101aa009400a838d046a00dc2e88d4d0d8a135c00d831d0402047427f846f253200c40038a5504f609dc1c480230db644542798e571c9239a40a78012804710340b1400981aa009400480150c6e0e3411a86a5044600dc6a681e90d8a006c011810d03320fe490c806c804700cc06a8009002a0e3411a8d4d00960004237805318922c9401191150cd500de025800100ed00ce06a8015071a088c6a680250036019a012c02501aa00541c68223046a353402586a50036000400e8007006e14c40788a55076a00e413d82771cd60af471d8041033208240194041840213fc2378e5b015239540c988e4806f2aec01b4025804a00e6025800100720354025800115763124834880d0e2a253461b8c21012a276a012c0010036012c034401580820354025801b000216fc19d80590d8a010c55d8d67033208541088335067204ec00a81cb004a0e9200ac6c506720cd40128035008e00548588ba50e86193a021c0410002006c0258aa90c5e035434c85bf0196020c029848f070e0b845c486130e36010c10088f91db226645318a41150a04141468ee48107012c00080cb00b2006c55480d501060e1c6a380ab1035020e31786992492184c38d804314a90166000801b009603542df8059017e1b0c034ca550be63112021c277177a0abc624401594ea28845318a8114e6290431780148083012c06a801b000216fc03486c500822aec6b3811302da0cd41c98035004a03740238d230b6e214c021404180960004065804080d3012c06a800101ca0166025800101961a64554862f129a00be61b8c21014a492428991d68013035402586a5003600042df802f00122aec6b3804900b2141c034814d14ed01a635286c50a0e12a4111838f05b207c490c86e700d901662df816d0482085402c887714ed0166362833905fe015436f8e0109e213547e540098096006c0008009005e1b1402580d50036000402c8d4d071a088c033806880b3006c000804b05fe015407b4037803a001c35284e90afa20d41e882d2805f00bc025801b01c100be06a804b0002039407c86c301aa00dc1c68d4d00961a94000801d00b21b6c169802f00d302e44a64059871a001c3618d4d0d4a008c17882d3005e014c05c8b25131901069248082806f012c00d800100aa0bfc02086c3003616fc0c6804b00020804598800702da012402c832d006d0166361804b00020cdc6b588351f9901062df800100960164065804101b601a200ec6c3003903e6025800105b103de10080a51ef1039655d803981e214c401c40e18002002206dc0db0aaa192450740db8c92340a06ac04b00361c32067c55109321acc2b780da80231b6400883cd08521dca025c6bf114e012a049c0cf1a9a088c013404b8096029c06a404b81aa012c0498d4d0092088c14d8abb1c064852025c04b00360142025c6bf082603542a8801b0a5a291457d83490095035604986bf003615d406a8d4d0446049407b8aad004e03e44a180e101c903e606a86bf01260e342ba801b1a9a088c556802701c613fc19b8393024a03dc08080f9020617f46a48c1e82071afc21586e5046a353434f80e3039216ac0928aad020216fc072847b0b8a2034380831b127d03e635f80d5012635342ba801b04462ab4013812501ee30442fe80e5127903de35f801b01aa024c6a6838d044604042ba8aad004e038c07b8a4a81c71afc21586e5155a353434f80e281ef006c52284ff066e0e4c079cd49148d039635f842b0dca2ab41c68d4d0d3e02e4071c2090a0e1a5425783bd080e0b0205cc20109fe0ce400380b881c317f461a40d58aea1afc00d85bf024a014425b80d515f61a642098aad0a122bf424c86b30ade243c05780db81b6056c0a78deb0635036e24c85971ac21ff40a58542815f475c0ad80ae81ab03541a4801b0d7e049424a80d78c86252206ac01b00a21afc09285bf096e29145568a4711d2041c9438d4903620e4c13140c7928e0d2458240938aea024c00d80c6819f063405ecb312166077419b80bd027d031e35f84130d7e16fc29480bf018345f424740bf9ace044c086816d1661024e00d85bf047d015e9448a8880a3292c58083491285013e10c8027804e2b2c8e18b30804f0cdc19a80e30265006e00280010036009c6a18cef0592000400d80271a8631245868d43009d009e000802719d1013e12c8005253233bc5ed804f000a1fcc1c982592532049c61b8cef05f230840878e6d1825009e05b80050036009c1a08377188e1944621825924da4a643f986f103c6024a013c01b0182009c02880570fe60e4c1aa82a7000a099c000831d121e0d44580879b070a07bc2ba8aad15f6353c57e4057800a1ffa028c01b06ee014412c926d25321fcc37881e300ae46dc049caad026606da02bc7f30726096494c812724da1bc4267850906ee00142ba8aad012633540da81ed02ad0146028839300ae19246184057862a15d45568649181a352460d40518d7e2ab41314027800a441c20b836906ee033c1c990b1004e) (q (ReplayFast.packedGroup 6 0x124086801300320092009c013001e00140068d67021a02f435f8abb03f600146b3810d017a000c3538abb0d9e20cc3ec8101000a025c03d4013801e00346b3810d0092009400c800f000a00346b3810d017a1afc16c400d801e00140188237006e004c080823b002a00bc34b80030d52005c00c8111001a1c74085905b079a007c09e823902be01ba00fd255038200e200bc031001e004c11b8015005e005c00292550d52000c34b8101003e02840a881950112143454d80d11399007e92a80390d9e20cc3ec8174802f00dc007802f0d52000c0188237002a449400983190476089c002807d0e3a042c09e87110ab6005c30e8097003d005e0018005027a042c01386970192132400b88dd050e028c87a402f802a003c018823b0026040401b8237019600ec00c8111155207ec076852f1826300c34d84b9129a18c43ee802f051e276c02d806e807700dc16c4039a4aa0fbc55583f6803f09fc4fe40178afa0804085855b04ca062c1fb829d0c6200ea00ac0310026003c1f18639000a003424e40138072003c84d86fd006208ec11380370086011400984c300dd004e84d86fd0de61bec6a38237000a005400983e3003d004e0fd871d04ca010400986290c620d3c4844015802a005a00fc207003e16a2022c29b02d1010e01c800f006200dc2848042802f2aa402a8c0318261a6c16789da8027099400b80410025010e84d86fb046e351c1328005002a2d540ce82d90083000c08583f70ab61c7201cc00f21361bcc37d80310476089c6a38037046e0014020853101e200e43458043093a0f8c175804501be01843278b8f06c1011689286a701e214c417f8045008e0ccc13490b1221d011e17f8007008e002c040894a808b03c42988201008a137400189da808f0994003800b01222ce44fe894c808b0bfc078853104022f141988b39008a09a429a81910216276a022c26514aa294c50c862b07ed00e611d8d47000a00e42e58427221e001c032404384023b6452a80031f3900e600280bd21361bac3528038808308ec11383e701fd00de018800f006e001435f809f009d00e625790b3006500de35f800f006b45f484d4031801e00960028001004a00a60ae8c3e804b001435f8092804700c4175400f8046003c6a1870c801f003c012863b00461c3435f80291bf2104c20a91a68053008c24a8649005100b635086930d1e16d43628307005900c609c803500620982012c023000211c2011c00f045a008c007822d000230fc5568024806b1b146474025804a48cc0074025801e08b401280b7000211aa019c0c50d290096007822d000211ac01b800f000215d469c8c2f187a0a2c2848033004a07ac2448bfb011e1b62012c0010d9230bc60c8035187a00940694037801e08b400087df185e306422a8475006600d628485131a72260a019c00118321acc617856f187a0acc012c3930c921fcc61c400f804a00043ef800f0696009400087df0d9200cc3864025804a003c48b870c8053031c5274025804a00a43198b55001d00a60128dcf001e245c16c4025801e000405b8c3e802b2b6c107863907c60264103400f802a003c3864015802a009401a863302f604a401486a10d860ebc56d82590b6649ac2208abf026e017a01ac015004a00ce6e78170804b0054011c0010fbd0056011800f002a023403b4023801e2c2c011800f002a33bc3198c2115521acc012929100ed0096610869d07c60f9c57c80f1182600d4318831280430f9c0104023802a003c62586491b9e3112010c0bb14dd007e0228b108037126c5049029079a0ea200ac00f000230fa007c6bf0d3e000400d8471155a10ac37786e5002a16cc0078df8802b000400d8471155a1afc22684130a1202cc6a18495002a18ac010805080372ab46a1801f0aea1afc20985090036113401180750043029c0104023916e2cd2010c7ff0d3a00844a58c11015e307a010c69d0c221c042c886430135007e6a1800108a20ae400f8aad000230643f9840925421acc1c9918d0d3a2c0a00fc0011a8630f43248c3880371afc21586ef1bf21b942d9869f04b23aa455f83b900f1005602b8a18801f214405684ae80131a6c34e8b168003002406a86a5003616fc01b86c3001e00046b38209002a141c25481f1081e48640fc801f04ba17b200fc6e50ac2208404340159ace0824089816d0dbd00060078037001203540008d4d071a08d411181e900fe13fc08f4001801e00dc00480d50096006c00085bf003e123c1bb86fb0de61bac37e82e1002a01140268038802b1b0c3529221010a005494c401f8d8615746e581bd094610cc28f86e500420cec0b68b3d066a1204299400f806e1b0c00480d50096006c00085bf003e2aec6b3810d022602fc1118101005a14bc624800f18262284012401f806e1b0c00480d5009600040118d4d071a007412e8007006613fc19b8c49003e1b6c195915918ca0d5c1e8814f04e9007e000804b18260354361838d1a9a007c11a801d000e04042df84f3008210d4601818307e901061c686a502fa205a019c0d5004608d401b8d4d003a096c03e80088047012c00080d5006e1b0c00486a5003616fc0658023091e1bec3758c491826063459880ad02da011410380328073304c624846900670ac460140258116300a009c8f900262662011c03701aa006c2df80232136) (ReplayFast.packedGroup 5 0x4545862f0a261a6457582931a5635dc30987e5029e056c391924309c5007e012800b227a007c00584cf002e144c34c801d00022db431380290a5a2d7a00fc00116da19245b44015803a005c0008015003e0754010832f16be2bac28c802716c215bc3599161005e1f640a78d98803f008c00a8001003e1a6c34e8b5f15762baa011c00116b9007e005801d002e000400f814f02ce00b4011800115d6002c2b786b3005e027c5af402f918e4582016c001002e007c0b38015003a08dc55d8a8b16be18c40138b610053033c0574027955a002a00fc01f004b002c0008023955a2d8200fc00b003a005c00085130ade1acc2cb87fb0ffa1f6439e809f16be01746e040158016027c00f801d002e00045ae8b5f13661a6c08281ef002a08dc575822d067900564d98257002a2a2a00fd19d000216cc4b7401d8a9200045b1401980022d9a00bc001123d003e05b800b801e002a00ac6310349003e002800e80131a640044013826a04b2003c007001f0004035400783d6083401f8007221e02c40078aad016e119c061800d0b9a004c20c814f0baa3c747978f150b1e03aa007c03f221e02c40f5800f002700040a7816702b63cb41568eee801f001c2c584670a5200360a1814101621fda005c001061d000e515812b148d0006001800b0c1a0002005c00f0006000400582370d8a001400686db0d1e091c0248227002a004c011905a802b443c00391090669004e1ae86db22ae448a006c00f0002000c00580050092089c016832280170014352909b044e08ec375802d03e90006001800f000a000455680288007000c90d800d0d86002c2d9800f0d4a000c9488227046e001469b83ed07d600cc6a383588017003c006800306e6001400080288007002c0078005002608dc17f800d0d86007400380150dca0bc41b1842b0005005636185b30d4a096c69b843b09820fac07784208007000c02a400b801e426c37e86eb0de61bec00982271a8e00342d986c30d4a12bc12e800b1bf20bac019915918ca1692005c00f0d4a426c375800d002616cc36184af000e1bcc21590db0476089c14d86fb1ace08dc188853101e2080456d8df9224a0bac07d80fd001605640c880708027003c009800d0d86001405f800101c600a2009c001001e0014014800d0d860054080801d04ba005c6058019071a245c8e384ff000e1154100841301ea0cdc2848393002644542be853909ce3e643318f78802708041658c65196e004c20480e708f5006600280c10051005e006800f003a096c000800500521a9427482d30dca134a00ac001001e0014014800d0d8600d2009c4f706510036007800d1ace))) (q (q (ReplayFast.packedGroup 4 0xe1c836801300e614a40168015001e15f401b40138016351c024839322b6084c8a080f500260bac1ed82992069004e005839322b600143be906d2282122c0a2803b0026008c00280390c8628d201dc00b072645042458145099e456c002877d20da003c01d80e9004600e452685ef000a306c618851311d100de6c88023008900ae0d38036801b011c00681970055011e05a87c90199011600285730ada2992021cd47070e1672020c4cf001500fe385800a807700ec5198ba10bfa2e5a01dc03b0bee17cc5cd403b94a617bc5184039800a294a01bc387143900d6010894a806710ac005401f927e008c00f80208063008c525402f80462802016c02d00422502016c00500462922012c025004224f2012c005148a008e0008025002a0d0c06b80228053133c2d991a72116105414c4025801600541a19269128e19444a44021801600943be852d002e005419f800b004a049435e8afd0b12008438584e115f6029c1a98028804b005419f8bd28047252c1a18b6c8043142400a833f0016122c00b851315fa0d0c00fc005148d0076296800a8033122400bc00f00022b3c00b800f1601005e0078943000a00540078522802b003c0008b65002e000400e801500321a6400f80251516144c359856f0c5e00a45af8021157626cc12b82a88043) (ReplayFast.packedGroup 3 0xdfc47f80110059006e00d802c8027003c006801d014e009c00b80030a1200040098021004a007c4a2893b079e2e2c81e400d80820034014c001004700842c88034803300844a24013804200d400c893a801745ec005400d8efa002a003c6bb00150016014800a800749a400540018002002c55680070016000c1d08d470202003c0118013000a14b401880f30049001e00183a11a8e27d40118005008623a401587870151000e001802300260014474900d0019000e011800511d2008c00280030026001401780070f923c22017c013001e008c0a985bb1c52360479780450059004e0008005005e002c1c9800522b6)) (q (ReplayFast.packedGroup 2 0x14000800b0045000e01380010042003c0038003002a0004487800d0a120c240148009128e16b401f80a7003e009401e83cf0cce18d449d400980020062003c01d0019000e000802100260004006801d0012003c0538027002e001c01986ef00061424487801f004a252c4a2856f0932189c08488d70036) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42290 : (runProg 6 (evenMask 217) (s42290,get4 s42290 0) p42290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h55 h63 h64 h69 h76 h82 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7838 u116 116),(R u1 Z4 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z5033 u109 109),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1791,(R (R Z5605 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2684,(R Z6528 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z268,(R Z4298 u117 117),Z268,Z268⟩,⟨Z1002,Z5185,Z1002,Z1002⟩,⟨(R u71 Z2016 71),(R Z5748 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6884,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z440,(R Z4774 u76 76),Z440,Z440⟩,⟨Z1231,(R (R Z5345 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2238,Z5844,Z2238,Z2238⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7183 u104 104),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z631,(R Z4891 u76 76),Z631,Z631⟩,⟨(R u62 Z1519 62),Z5467,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6152 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3522,Z7458,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z894 82),Z5071,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5623 u32 32) u96 96),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u62 Z2777 62),Z6660,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5241 u32 32) u96 96),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u57 Z2102 57),Z5772,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6911,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4803 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1346 28),Z5383,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2270 100),Z5886,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩,⟨⟨Z675,Z4934,Z675,Z675⟩,⟨(R (R Z1601 u96 96) u127 127),Z5500,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2501 u104 104),Z6248,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3589,(R Z7586 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z913 82),Z5113,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2826 55),Z6739,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4633 u109 109) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5273 u117 117),Z1129,Z1129⟩,⟨Z2163,Z5796,Z2163,Z2163⟩,⟨(R u121 Z3058 121),(R Z7004 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1398 28),Z5403,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2319 u61 61),Z5988,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,(R Z7283 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4969,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5536,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2563,(R Z6332 u104 104),Z2563,Z2563⟩,⟨Z3649,(R Z7718 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z3998 u32 32) u76 76) u96 96),Z158,Z158⟩,⟨Z966,Z5154,Z966,Z966⟩,⟨(R Z1972 u104 104),(R Z5725 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u55 Z2885 55),Z6807,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4747 u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5303 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R Z5818 u109 109),Z2210,Z2210⟩,⟨(R u62 Z3193 62),Z7059,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4868 u76 76) u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1461,(R (R Z5434 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7384,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R Z5004 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),(R Z5573 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,Z6457,Z2659,Z2659⟩,⟨Z3715,(R Z7785 u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R Z7849 u116 116),(R u1 Z10 1)⟩,⟨Z811,Z5042,Z811,Z811⟩,⟨(R u100 Z1796 100),(R (R Z5610 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2692 u36 36),(R Z6584 u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z289,(R (R Z4370 u32 32) u96 96),Z289,Z289⟩,⟨Z1025,(R (R Z5195 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2044,(R Z5757 u117 117),Z2044,Z2044⟩,⟨(R u121 Z2954 121),Z6889,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,(R Z4781 u76 76),Z459,Z459⟩,⟨(R u57 Z1239 57),(R (R Z5349 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z5850,Z2242,Z2242⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7193,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z4896 u76 76),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u126 Z1535 126),(R Z5481 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3545,Z7468,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z901 82),Z5088,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1871,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1871,Z1871⟩,⟨(R u62 Z2786 62),(R Z6676 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4462 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1078,(R (R Z5245 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6923,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z500,(R (R Z4809 u76 76) u117 117),Z500,Z500⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨(R u100 Z2276 100),Z5910,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩,⟨⟨Z680,(R Z4944 u109 109),Z680,Z680⟩,⟨(R Z1605 u127 127),Z5506,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2506 u104 104),Z6268,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3599,Z7656,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3877,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,(R (R (R Z5119 u32 32) u96 96) u109 109),Z917,Z917⟩,⟨Z1924,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1924,Z1924⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6753,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4667,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5283,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2175,Z5800,Z2175,Z2175⟩,⟨Z3071,Z7016,Z3071,Z3071⟩⟩,⟨⟨Z548,(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),Z548,Z548⟩,⟨(R u28 Z1408 28),Z5409,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2351 62),(R Z6012 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z7298,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4980 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5547 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u18 18),Z6404,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3670,(R Z7724 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4030 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z975 28),Z5162,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1976 u104 104),Z5732,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2926 u116 116) u119 119),Z6832,(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨Z387,(R (R (R Z4755 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨(R Z1203 u32 32),Z5310,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,(R Z5825 u109 109),Z2220,Z2220⟩,⟨(R u126 Z3198 126),Z7078,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4872 u76 76) u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1472 u61 61),(R (R Z5438 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3472,(R Z7393 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z754,(R Z5008 u117 117),Z754,Z754⟩,⟨(R u100 Z1753 100),Z5578,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2663 u116 116),Z6472,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3722,Z7791,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5051 u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1808,(R (R Z5614 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2729,(R Z6596 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4434 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1046,(R (R Z5222 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2054,(R Z5762 u109 109),Z2054,Z2054⟩,⟨(R u121 Z2959 121),Z6894,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,(R Z4789 u76 76),Z476,Z476⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨Z2248,(R Z5858 u117 117),Z2248,Z2248⟩,⟨(R (R Z3315 u96 96) u127 127),Z7199,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z653,(R (R Z4908 u32 32) u96 96),Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5490 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2465,Z6208,Z2465,Z2465⟩,⟨Z3551,(R Z7472 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z905 82),Z5096,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1888,(R (R Z5633 u32 32) u96 96),Z1888,Z1888⟩,⟨(R u62 Z2792 62),(R Z6704 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4554,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1100,Z5262,Z1100,Z1100⟩,⟨Z2138,(R Z5783 u117 117),Z2138,Z2138⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6937,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z517,(R Z4816 u76 76),Z517,Z517⟩,⟨Z1387,(R (R Z5393 u109 109) u117 117),Z1387,Z1387⟩,⟨(R Z2291 u76 76),Z5942,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3375,(R Z7263 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4948 u117 117),Z692,Z692⟩,⟨(R u1 Z1672 1),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6288 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R Z7679 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R (R Z5123 u32 32) u96 96) u117 117),Z943,Z943⟩,⟨Z1928,Z5711,Z1928,Z1928⟩,⟨(R u63 (R u55 Z2836 55) 63),(R Z6762 u116 116),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4733 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5289 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z5805,Z2186,Z2186⟩,⟨Z3103,(R Z7027 u104 104),Z3103,Z3103⟩⟩,⟨⟨Z553,(R Z4857 u76 76),Z553,Z553⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5418 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u62 Z2360 62),Z6029,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,Z7303,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4984 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),Z5557,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2613,Z6422,Z2613,Z2613⟩,⟨Z3691,Z7773,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4177,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z979 28),(R Z5169 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6853,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4761 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1209,(R (R Z5327 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2225,(R Z5830 u109 109),Z2225,Z2225⟩,⟨(R u126 Z3202 126),Z7148,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,(R (R Z4880 u76 76) u109 109),Z609,Z609⟩,⟨Z1497,Z5454,Z1497,Z1497⟩,⟨(R u63 Z2411 63),Z6108,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3500,Z7437,Z3500,Z3500⟩⟩,⟨⟨Z776,Z5016,Z776,Z776⟩,⟨Z1757,Z5584,Z1757,Z1757⟩,⟨Z2668,(R Z6488 u116 116),Z2668,Z2668⟩,⟨Z3738,(R Z7806 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z5060 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1853 100),(R (R Z5619 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2738,(R Z6636 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4450 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,(R (R Z5237 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z486,(R Z4794 u76 76),Z486,Z486⟩,⟨(R u82 Z1331 82),Z5377,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2255,Z5866,Z2255,Z2255⟩,⟨Z3322,Z7224,Z3322,Z3322⟩⟩,⟨⟨Z657,Z4919,Z657,Z657⟩,⟨(R u63 Z1569 63),(R Z5495 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2478 u64 64),Z6224,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3570,(R (R Z7481 u104 104) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z909 82),(R Z5107 u109 109),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1897,(R (R Z5638 u32 32) u96 96),Z1897,Z1897⟩,⟨(R u126 Z2815 126),(R Z6726 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4595,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨Z2159,(R Z5791 u109 109),Z2159,Z2159⟩,⟨(R u57 Z3034 57),(R Z6944 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R Z4824 u76 76),Z535,Z535⟩,⟨(R (R Z1391 u89 89) u92 92),Z5398,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨Z3382,(R Z7273 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z702,Z4959,Z702,Z702⟩,⟨(R u65 Z1689 65),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6313,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7707 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z5141,Z952,Z952⟩,⟨Z1948,Z5715,Z1948,Z1948⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6784,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4740 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z5811 u117 117),Z2194,Z2194⟩,⟨(R (R Z3123 u92 92) u116 116),Z7038,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z557,(R Z4863 u76 76),Z557,Z557⟩,⟨Z1450,Z5426,Z1450,Z1450⟩,⟨(R u62 Z2367 62),Z6040,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z7348 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4988 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1741 100),(R Z5563 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u55 Z2630 55),Z6436,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3708,(R Z7780 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4261 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z989,Z5180,Z989,Z989⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5743 u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z2941 57),Z6870,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4766 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R (R Z5341 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2232,(R Z5839 u117 117),Z2232,Z2232⟩,⟨(R u126 Z3207 126),(R Z7163 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R (R Z4885 u76 76) u117 117),Z621,Z621⟩,⟨(R u62 Z1507 62),Z5459,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2432,Z6128,Z2432,Z2432⟩,⟨Z3506,(R Z7442 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z788,Z5027,Z788,Z788⟩,⟨(R Z1787 u36 36),(R (R Z5601 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2675,Z6512,Z2675,Z2675⟩,⟨Z3758,(R Z7828 u116 116),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7843 u104 104),(R u1 Z5 1)⟩,⟨(R Z808 u96 96),Z5036,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1792 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2687 u36 36),Z6572,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z269,Z4302,Z269,Z269⟩,⟨(R u82 Z1008 82),(R Z5187 u117 117),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2018 71),Z5750,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z452,(R (R Z4776 u76 76) u109 109),Z452,Z452⟩,⟨(R Z1232 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2239,Z5845,Z2239,Z2239⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7184,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z637,(R Z4892 u76 76),Z637,Z637⟩,⟨(R u62 Z1520 62),(R Z5469 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6160,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3530,(R Z7459 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z895 82),(R (R Z5075 u32 32) u96 96),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2780 62),Z6661,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4457 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5242 u32 32) u96 96),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2112 121),Z5774,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z491,(R Z4806 u76 76),Z491,Z491⟩,⟨(R u28 Z1347 28),Z5384,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2271,Z5890,Z2271,Z2271⟩,⟨Z3352,(R Z7243 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z677,Z4935,Z677,Z677⟩,⟨(R (R Z1602 u96 96) u127 127),Z5501,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2502 u104 104),Z6252,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3591,Z7601,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z914 82),(R (R Z5116 u32 32) u96 96),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z5644 u32 32) u96 96),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6744,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4642 u109 109),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1132 7),Z5274,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z5797,Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z7005,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4831 u32 32) u76 76) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1402 28),(R Z5404 u117 117),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2320 u61 61),Z5996,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,(R (R Z7285 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R Z4975 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6336,Z2581,Z2581⟩,⟨Z3651,Z7719,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z3999 u32 32) u76 76) u96 96),Z162,Z162⟩,⟨Z967,Z5155,Z967,Z967⟩,⟨(R Z1973 u104 104),(R Z5726 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u55 Z2888 55),Z6814,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4748 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨Z2212,(R (R Z5819 u109 109) u117 117),Z2212,Z2212⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7064,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4869 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1464,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7388 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z5005,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),Z5574,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6460,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z3716,(R Z7787 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1797 100),(R (R Z5611 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u55 Z2720 55),Z6588,(R u55 Z2720 55),(R u55 Z2720 55)⟩⟩,⟨⟨Z291,(R Z4405 u117 117),Z291,Z291⟩,⟨Z1027,(R (R Z5209 u32 32) u96 96),Z1027,Z1027⟩,⟨Z2046,Z5758,Z2046,Z2046⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,(R Z4782 u76 76),Z461,Z461⟩,⟨(R u57 Z1242 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z5854,Z2243,Z2243⟩,⟨(R u126 Z3301 126),Z7195,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z4898 u76 76) u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u126 Z1536 126),(R Z5483 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z6188,Z2459,Z2459⟩,⟨Z3546,(R Z7469 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z902 82),(R (R Z5089 u32 32) u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1876,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1876,Z1876⟩,⟨(R u62 Z2787 62),(R Z6680 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4463 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z5779 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,(R Z4810 u76 76),Z503,Z503⟩,⟨Z1359,(R Z5390 u109 109),Z1359,Z1359⟩,⟨(R u100 Z2279 100),Z5918,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3359,(R Z7260 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z683,Z4945,Z683,Z683⟩,⟨Z1659,(R (R Z5510 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,⟨Z3606,Z7657,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R (R Z5120 u32 32) u96 96),Z938,Z938⟩,⟨Z1925,(R (R Z5650 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u55 Z2832 55),Z6755,(R u55 Z2832 55),(R u55 Z2832 55)⟩⟩,⟨⟨(R u7 Z337 7),Z4699,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5286 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨(R u28 Z3080 28),(R Z7017 u104 104),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z549 28),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1409 28),(R Z5412 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2354 62),Z6016,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z7299,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4981 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5549,Z1706,Z1706⟩,⟨(R u82 Z2596 82),Z6408,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3677,(R Z7728 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4070 u32 32) u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z976,Z5163,Z976,Z976⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R (R (R Z2927 u104 104) u116 116) u119 119),Z6835,(R (R (R Z2927 u104 104) u116 116) u119 119),(R (R (R Z2927 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4758 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,(R (R Z5314 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2222,(R Z5826 u109 109),Z2222,Z2222⟩,⟨(R u126 Z3199 126),Z7079,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,(R Z4873 u76 76),Z599,Z599⟩,⟨Z1487,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1487,Z1487⟩,⟨Z2402,(R Z6084 u104 104),Z2402,Z2402⟩,⟨Z3473,(R Z7432 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z758,Z5010,Z758,Z758⟩,⟨(R u100 Z1754 100),Z5579,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6476 u104 104),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,⟨Z3733,(R Z7792 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5052 u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1817,(R (R Z5615 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u55 Z2731 55),Z6604,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1047,(R Z5231 u117 117),Z1047,Z1047⟩,⟨(R Z2055 u36 36),(R Z5763 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,(R Z4790 u76 76),Z483,Z483⟩,⟨(R u28 Z1291 28),Z5368,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2249,Z5860,Z2249,Z2249⟩,⟨Z3318,(R Z7200 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z654,Z4910,Z654,Z654⟩,⟨Z1553,Z5491,Z1553,Z1553⟩,⟨Z2472,Z6212,Z2472,Z2472⟩,⟨Z3560,(R Z7474 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z906 82),Z5097,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1893,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z6713,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u18 18),Z5263,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2145,(R Z5784 u117 117),Z2145,Z2145⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6939,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z518,(R Z4817 u76 76),Z518,Z518⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5394 u109 109),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2297,Z5956,Z2297,Z2297⟩,⟨Z3376,Z7266,Z3376,Z3376⟩⟩,⟨⟨Z699,(R (R Z4953 u32 32) u96 96),Z699,Z699⟩,⟨(R u1 Z1674 1),(R (R Z5514 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6300,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7682,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R (R Z5124 u32 32) u96 96),Z945,Z945⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R u55 Z2837 55),Z6764,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4734 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5292,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2187,(R Z5807 u117 117),Z2187,Z2187⟩,⟨(R Z3118 u116 116),(R (R Z7029 u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4859 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5420,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2362 62),Z6030,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z7304,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4985 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),(R Z5559 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u55 Z2619 55),Z6424,(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3694,(R Z7774 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4179,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,(R Z5170 u109 109),Z980,Z980⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5739 u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u57 Z2933 57),Z6857,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4763 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5330,Z1212,Z1212⟩,⟨Z2226,(R (R Z5832 u109 109) u117 117),Z2226,Z2226⟩,⟨(R u126 Z3203 126),Z7154,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,(R (R Z4881 u76 76) u109 109),Z615,Z615⟩,⟨(R Z1498 u89 89),(R Z5456 u109 109),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u63 Z2413 63),Z6112,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3501,Z7438,Z3501,Z3501⟩⟩,⟨⟨(R Z779 u32 32),(R Z5017 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1763,(R (R Z5598 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2670,Z6500,Z2670,Z2670⟩,⟨Z3739,(R Z7818 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5062,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1859 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2744 u61 61),Z6644,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4451 u32 32) u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1060,(R (R Z5238 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4795 u76 76) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1337 u89 89) u92 92),(R Z5378 u117 117),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2258,(R Z5869 u117 117),Z2258,Z2258⟩,⟨Z3326,(R Z7225 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z658,(R (R Z4924 u32 32) u96 96),Z658,Z658⟩,⟨(R Z1574 u32 32),Z5496,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2486,(R Z6228 u116 116),Z2486,Z2486⟩,⟨Z3582,Z7483,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z910 82),Z5110,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1898,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1898,Z1898⟩,⟨(R u126 Z2816 126),Z6727,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4603,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u82 Z1108 82),Z5270,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2160,(R (R Z5792 u109 109) u117 117),Z2160,Z2160⟩,⟨(R u121 Z3046 121),Z6985,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,(R (R (R Z4827 u32 32) u76 76) u96 96),Z538,Z538⟩,⟨(R Z1393 u89 89),(R Z5399 u117 117),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2313,Z5972,Z2313,Z2313⟩,⟨Z3384,Z7274,Z3384,Z3384⟩⟩,⟨⟨Z703,Z4963,Z703,Z703⟩,⟨(R u65 Z1692 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6316,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7713 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3979 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z5145,Z958,Z958⟩,⟨Z1955,(R Z5721 u117 117),Z1955,Z1955⟩,⟨(R u55 Z2848 55),Z6789,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4742 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5299 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R Z5812 u117 117),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7044,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4864 u76 76) u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1455,(R Z5427 u117 117),Z1455,Z1455⟩,⟨(R u62 Z2368 62),Z6041,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z7349,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4989 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R Z5568 u117 117),Z1743,Z1743⟩,⟨(R u55 Z2631 55),Z6440,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3710,(R Z7782 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4262 u32 32) u96 96),Z247,Z247⟩,⟨(R u28 Z990 28),Z5181,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1995 7),Z5744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6874 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4769 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,(R (R Z5342 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2233,Z5840,Z2233,Z2233⟩,⟨(R u126 Z3208 126),Z7167,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z623,(R Z4886 u76 76),Z623,Z623⟩,⟨(R u62 Z1509 62),Z5461,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,Z6136,Z2434,Z2434⟩,⟨Z3517,Z7454,Z3517,Z3517⟩⟩,⟨⟨Z799,(R Z5030 u109 109),Z799,Z799⟩,⟨(R Z1788 u36 36),(R (R Z5602 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2677,(R Z6516 u104 104),Z2677,Z2677⟩,⟨Z3759,(R Z7830 u116 116),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R (R Z7844 u104 104) u116 116),(R u1 Z6 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z5038 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1793 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2689 u36 36),Z6576,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z270,(R (R Z4318 u32 32) u96 96),Z270,Z270⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5188 u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),(R Z5753 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6886,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z453,(R Z4777 u76 76),Z453,Z453⟩,⟨(R Z1233 u96 96),(R (R Z5347 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2240,(R Z5847 u117 117),Z2240,Z2240⟩,⟨(R u63 Z3230 63),(R Z7186 u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4894 u76 76) u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1521 u32 32),Z5476,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2452 u127 127),Z6172,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z897 82),(R Z5080 u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R Z5626 u32 32) u96 96) u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u62 Z2781 62),Z6664,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4458 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5243 u32 32) u96 96) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5775 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6913,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4807 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1349 28),(R Z5386 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2273 100),Z5902,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3353,Z7244,Z3353,Z3353⟩⟩,⟨⟨Z678,(R (R Z4939 u32 32) u96 96),Z678,Z678⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5503 u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2504 u104 104),Z6260,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3875,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z915 82),(R (R Z5117 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5645 u32 32) u96 96),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u55 Z2828 55),Z6748,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z5798 u117 117),Z2166,Z2166⟩,⟨(R u121 Z3060 121),Z7006,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R (R (R Z4832 u32 32) u76 76) u96 96),Z545,Z545⟩,⟨(R u28 Z1403 28),Z5405,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2321 u61 61),Z6004,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,Z7287,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),Z4976,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5538 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u18 18),Z6340,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3663,(R Z7721 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4021 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,Z5158,Z969,Z969⟩,⟨(R Z1974 u104 104),(R (R Z5728 u109 109) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2897,(R Z6816 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),(R Z4749 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R Z5307 u117 117),Z1195,Z1195⟩,⟨Z2217,(R Z5821 u109 109),Z2217,Z2217⟩,⟨(R u126 Z3195 126),Z7070,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z564,(R Z4870 u76 76),Z564,Z564⟩,⟨(R Z1469 u61 61),(R (R Z5436 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),Z6068,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,(R (R Z7390 u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z5006,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1751 100),Z5575,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2661 u116 116) u119 119),Z6464,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3718,(R Z7788 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),Z5044,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1799 100),(R (R Z5612 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u55 Z2722 55),Z6589,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨Z292,(R (R Z4426 u32 32) u96 96),Z292,Z292⟩,⟨Z1032,Z5216,Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z5759,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2956 121),Z6892,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,(R Z4785 u76 76),Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5365 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨(R u126 Z3302 126),(R Z7197 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z4899 u76 76) u117 117),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u126 Z1544 126),(R (R Z5484 u109 109) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2461,Z6192,Z2461,Z2461⟩,⟨Z3547,Z7470,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z903 82),Z5091,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1879,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R (R Z6684 u104 104) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4514,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1080,(R Z5260 u109 109),Z1080,Z1080⟩,⟨(R Z2131 u109 109),Z5780,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R Z4811 u76 76),Z514,Z514⟩,⟨Z1384,(R Z5391 u109 109),Z1384,Z1384⟩,⟨(R u100 Z2282 100),Z5926,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨Z685,Z4946,Z685,Z685⟩,⟨(R u1 Z1663 1),(R (R Z5511 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6276 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z7658 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3879,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z940,(R (R Z5121 u32 32) u96 96),Z940,Z940⟩,⟨Z1926,(R Z5709 u109 109),Z1926,Z1926⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6760,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4709 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5287 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z5803 u117 117),Z2183,Z2183⟩,⟨(R u28 Z3091 28),(R Z7020 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z551,(R (R (R Z4836 u32 32) u76 76) u96 96),Z551,Z551⟩,⟨(R u28 Z1410 28),(R Z5413 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2356 62),Z6020,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z7301,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4982 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5551 u109 109),Z1712,Z1712⟩,⟨(R u82 Z2605 82),Z6416,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3689,(R Z7730 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4138 u32 32) u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z977,(R Z5167 u109 109),Z977,Z977⟩,⟨(R u7 Z1981 7),(R Z5734 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2928 u104 104) u119 119),(R Z6837 u116 116),(R (R Z2928 u104 104) u119 119),(R (R Z2928 u104 104) u119 119)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4759 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),Z5318,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2223,(R (R Z5828 u109 109) u117 117),Z2223,Z2223⟩,⟨(R u126 Z3200 126),Z7124,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z602,(R Z4874 u76 76),Z602,Z602⟩,⟨(R Z1495 u89 89),(R (R Z5440 u32 32) u96 96),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u63 Z2404 63),Z6092,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3475,Z7435,Z3475,Z3475⟩⟩,⟨⟨Z765,Z5014,Z765,Z765⟩,⟨Z1755,(R Z5581 u117 117),Z1755,Z1755⟩,⟨(R Z2665 u119 119),Z6480,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3735,(R Z7794 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5054,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1846 100),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u55 Z2732 55),(R Z6612 u104 104),(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4442 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1049,Z5233,Z1049,Z1049⟩,⟨(R Z2056 u36 36),(R (R Z5764 u109 109) u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 (R Z2964 u89 89) 121),(R Z6896 u104 104),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨Z484,(R Z4792 u76 76),Z484,Z484⟩,⟨(R u28 Z1300 28),Z5371,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2252,(R Z5863 u117 117),Z2252,Z2252⟩,⟨Z3319,Z7218,Z3319,Z3319⟩⟩,⟨⟨Z655,Z4911,Z655,Z655⟩,⟨(R u63 Z1566 63),Z5492,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2475 u64 64),(R Z6216 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3566,(R Z7479 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z907 82),(R Z5098 u117 117),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1894,(R (R Z5635 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z6723,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u18 18),(R Z5264 u117 117),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6941 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z519,(R (R Z4818 u76 76) u109 109),Z519,Z519⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5395 u109 109),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2304,Z5960,Z2304,Z2304⟩,⟨Z3378,(R Z7267 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z700,Z4955,Z700,Z700⟩,⟨(R u1 Z1677 1),(R (R Z5515 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),Z6304,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7683 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,(R (R Z5125 u32 32) u96 96),Z947,Z947⟩,⟨Z1936,(R Z5713 u117 117),Z1936,Z1936⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6775,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4737 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5294 u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2188,Z5808,Z2188,Z2188⟩,⟨(R (R Z3119 u92 92) u116 116),Z7031,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z555,(R Z4861 u76 76),Z555,Z555⟩,⟨Z1447,(R Z5423 u109 109),Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z6032,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R Z7305 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4986 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1739 100),(R Z5561 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u55 Z2620 55),Z6428,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3696,Z7778,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),Z5176,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z5740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z6858 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4764 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1215,Z5334,Z1215,Z1215⟩,⟨Z2228,(R (R Z5833 u109 109) u117 117),Z2228,Z2228⟩,⟨(R u126 Z3204 126),(R Z7158 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z618,(R Z4883 u76 76),Z618,Z618⟩,⟨(R Z1499 u89 89),Z5457,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u63 Z2415 63),Z6120,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3503,(R Z7439 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z780,Z5018,Z780,Z780⟩,⟨Z1765,(R (R Z5599 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2671,Z6504,Z2671,Z2671⟩,⟨Z3741,(R Z7823 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z891 82),(R Z5069 u117 117),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2772,(R Z6648 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2093 57),(R Z5770 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6906,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4796 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,Z5379,Z1341,Z1341⟩,⟨Z2261,Z5874,Z2261,Z2261⟩,⟨Z3328,Z7239,Z3328,Z3328⟩⟩,⟨⟨Z660,Z4931,Z660,Z660⟩,⟨Z1591,Z5497,Z1591,Z1591⟩,⟨Z2487,Z6236,Z2487,Z2487⟩,⟨Z3583,(R Z7484 u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z911 82),(R Z5111 u117 117),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5640 u32 32) u96 96),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6731,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4622 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u82 Z1114 82),Z5271,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2161,(R Z5793 u109 109),Z2161,Z2161⟩,⟨(R u121 Z3047 121),(R Z6987 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4828 u32 32) u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1396 28),Z5400,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2316 u61 61),Z5980,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,(R Z7276 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z704,(R (R Z4966 u32 32) u96 96),Z704,Z704⟩,⟨(R u65 Z1694 65),(R (R Z5519 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6324,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,Z7715,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z5148,Z961,Z961⟩,⟨Z1957,Z5722,Z1957,Z1957⟩,⟨Z2878,Z6790,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4745 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5300,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z5814,Z2198,Z2198⟩,⟨(R u62 Z3191 62),Z7049,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4865 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1458,(R (R Z5432 u32 32) u96 96),Z1458,Z1458⟩,⟨(R u126 Z2386 126),Z6044,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z7366,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z5002,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5569,Z1744,Z1744⟩,⟨(R u55 Z2632 55),(R Z6444 u116 116),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3712,Z7783,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z263,(R (R Z4263 u32 32) u96 96),Z263,Z263⟩,⟨(R u82 Z997 82),(R Z5183 u117 117),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5745,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4770 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2236,Z5841,Z2236,Z2236⟩,⟨(R u126 Z3209 126),(R Z7168 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,(R Z4887 u76 76),Z625,Z625⟩,⟨(R u62 Z1510 62),(R Z5465 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6144,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3519,(R Z7456 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5031 u109 109),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1789 u36 36),(R (R Z5603 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2679,Z6520,Z2679,Z2679⟩,⟨Z3760,(R Z7833 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R (R Z7846 u104 104) u116 116),(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5040,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1794 100),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2691 u36 36),Z6580,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z287,Z4359,Z287,Z287⟩,⟨Z1023,Z5190,Z1023,Z1023⟩,⟨(R (R Z2024 u104 104) u119 119),Z5754,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,(R (R Z4780 u76 76) u117 117),Z456,Z456⟩,⟨(R Z1234 u96 96),(R (R (R Z5348 u32 32) u96 96) u117 117),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2241,(R Z5848 u117 117),Z2241,Z2241⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7191,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z4895 u76 76),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u126 Z1533 126),Z5479,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6176,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3534,(R Z7463 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z899 82),Z5085,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R Z5627 u32 32) u96 96) u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u62 Z2783 62),(R Z6668 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4461 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5244 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z5776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z6915 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z493,(R Z4808 u76 76),Z493,Z493⟩,⟨Z1352,Z5387,Z1352,Z1352⟩,⟨Z2274,Z5906,Z2274,Z2274⟩,⟨Z3355,(R Z7246 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z679,Z4942,Z679,Z679⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5504 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2505 u104 104),Z6264,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3596,(R Z7603 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z916 82),(R (R Z5118 u32 32) u96 96),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z5647 u32 32) u96 96) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u55 Z2829 55),Z6749,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4658 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5277 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z5799,Z2171,Z2171⟩,⟨(R Z3069 u127 127),(R Z7007 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z547,(R (R (R Z4833 u32 32) u76 76) u96 96),Z547,Z547⟩,⟨(R u28 Z1404 28),Z5406,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨Z3415,Z7296,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),Z4977,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5545,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u18 18),(R Z6344 u116 116),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3665,(R Z7723 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4023 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z970,(R Z5161 u117 117),Z970,Z970⟩,⟨Z1975,(R Z5730 u109 109),Z1975,Z1975⟩,⟨(R (R (R Z2925 u104 104) u116 116) u119 119),Z6830,(R (R (R Z2925 u104 104) u116 116) u119 119),(R (R (R Z2925 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4753 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1198,(R Z5308 u117 117),Z1198,Z1198⟩,⟨Z2219,(R (R Z5824 u109 109) u117 117),Z2219,Z2219⟩,⟨(R u126 Z3197 126),Z7073,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4871 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1470 u61 61),(R (R Z5437 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),Z6076,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,Z7392,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z5007,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),(R Z5577 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6468,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,⟨Z3719,(R (R Z7789 u104 104) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),Z5049,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1805,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1805,Z1805⟩,⟨(R u55 Z2723 55),Z6592,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨Z293,(R (R Z4430 u32 32) u96 96),Z293,Z293⟩,⟨Z1044,(R Z5218 u117 117),Z1044,Z1044⟩,⟨(R Z2053 u36 36),(R Z5761 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2958 121),Z6893,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,(R (R (R Z4786 u32 32) u76 76) u96 96),Z473,Z473⟩,⟨Z1256,Z5366,Z1256,Z1256⟩,⟨Z2246,(R Z5857 u117 117),Z2246,Z2246⟩,⟨(R u126 Z3304 126),Z7198,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z652,(R Z4901 u76 76),Z652,Z652⟩,⟨(R u126 Z1545 126),(R Z5485 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2463,Z6200,Z2463,Z2463⟩,⟨Z3550,Z7471,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u82 Z904 82),Z5092,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1885,(R (R Z5632 u32 32) u96 96),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R Z6696 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4526,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u18 18),Z5261,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z6935,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R (R (R Z4813 u32 32) u76 76) u96 96),Z515,Z515⟩,⟨Z1385,(R Z5392 u109 109),Z1385,Z1385⟩,⟨(R u100 Z2285 100),Z5930,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩,⟨⟨Z689,Z4947,Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R Z5512 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6284,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z7665 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R (R Z5122 u32 32) u96 96),Z942,Z942⟩,⟨Z1927,Z5710,Z1927,Z1927⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6761,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4713 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5288 u109 109) u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2185,Z5804,Z2185,Z2185⟩,⟨(R Z3092 u64 64),(R Z7022 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4856 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1414 28),Z5415,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2358 62),(R Z6024 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,(R Z7302 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5555 u117 117),Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z6420,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3690,(R Z7771 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4171,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z978 28),(R (R Z5168 u109 109) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1984 7),Z5735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u119 119),Z6852,(R (R (R Z2929 u104 104) u116 116) u119 119),(R (R (R Z2929 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4760 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),Z5324,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,(R Z5829 u109 109),Z2224,Z2224⟩,⟨(R u126 Z3201 126),Z7141,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z606,(R (R Z4876 u76 76) u109 109),Z606,Z606⟩,⟨(R Z1496 u89 89),(R (R Z5441 u32 32) u96 96),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u63 Z2407 63),Z6104,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3498,Z7436,Z3498,Z3498⟩⟩,⟨⟨Z771,Z5015,Z771,Z771⟩,⟨Z1756,(R Z5582 u117 117),Z1756,Z1756⟩,⟨Z2667,Z6484,Z2667,Z2667⟩,⟨Z3737,(R Z7801 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5058,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1848 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u55 Z2735 55),Z6632,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4446 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1051,(R (R Z5236 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2083,(R Z5766 u109 109),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z485,(R Z4793 u76 76),Z485,Z485⟩,⟨(R Z1313 u18 18),Z5376,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2254,(R Z5864 u117 117),Z2254,Z2254⟩,⟨Z3320,Z7223,Z3320,Z3320⟩⟩,⟨⟨Z656,Z4914,Z656,Z656⟩,⟨(R u63 Z1568 63),Z5494,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2477 u64 64),Z6220,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3568,(R Z7480 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z908 82),(R (R Z5102 u32 32) u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1895,(R (R Z5636 u32 32) u96 96),Z1895,Z1895⟩,⟨(R u126 Z2813 126),Z6725,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u82 Z1103 82),Z5265,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2157,(R Z5790 u109 109),Z2157,Z2157⟩,⟨(R u57 Z3032 57),Z6942,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,(R Z4819 u76 76),Z531,Z531⟩,⟨(R (R Z1390 u89 89) u92 92),Z5397,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2306,Z5964,Z2306,Z2306⟩,⟨Z3380,(R Z7270 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z701,Z4956,Z701,Z701⟩,⟨(R u1 Z1678 1),(R (R Z5516 u32 32) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2542 121),Z6308,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z5138,Z950,Z950⟩,⟨Z1937,Z5714,Z1937,Z1937⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6782,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5295,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7032 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4862 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1449,Z5425,Z1449,Z1449⟩,⟨(R u62 Z2365 62),Z6036,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,(R Z7341 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1740 100),(R (R Z5562 u109 109) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2623,(R Z6432 u104 104),Z2623,Z2623⟩,⟨Z3707,Z7779,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4214,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z988 28),Z5178,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6869 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4765 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1221,(R Z5336 u117 117),Z1221,Z1221⟩,⟨Z2230,(R Z5835 u109 109),Z2230,Z2230⟩,⟨(R u126 Z3206 126),Z7159,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,(R Z4884 u76 76),Z620,Z620⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u63 Z2417 63),Z6124,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3505,Z7440,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u32 32),Z5019,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1779,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1779,Z1779⟩,⟨Z2673,Z6508,Z2673,Z2673⟩,⟨Z3756,(R (R Z7825 u104 104) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z892 82),Z5070,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5622 u32 32) u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u62 Z2774 62),(R Z6656 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4454 u32 32) u96 96) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5240 u32 32) u96 96),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2095 57),Z5771,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6909,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4800 u32 32) u76 76) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1344 28),(R Z5382 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2269,Z5878,Z2269,Z2269⟩,⟨Z3337,Z7240,Z3337,Z3337⟩⟩,⟨⟨Z663,(R Z4933 u117 117),Z663,Z663⟩,⟨(R Z1600 u96 96),(R Z5499 u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2499,Z6244,Z2499,Z2499⟩,⟨Z3585,Z7584,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3868,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z912 82),Z5112,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5641 u32 32) u96 96),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R Z2821 u117 117),Z6733,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4630 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,Z5272,Z1126,Z1126⟩,⟨Z2162,(R Z5794 u109 109),Z2162,Z2162⟩,⟨(R u121 Z3048 121),Z6988,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4829 u32 32) u76 76) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1397 28),Z5401,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2318 u61 61),Z5984,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,(R Z7278 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z705,Z4968,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5534 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6328,Z2560,Z2560⟩,⟨Z3647,(R Z7716 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3997 u32 32) u76 76) u96 96),Z141,Z141⟩,⟨Z964,Z5150,Z964,Z964⟩,⟨(R Z1971 u104 104),Z5723,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u55 Z2884 55),(R Z6791 u116 116),(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4746 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z5817 u109 109),Z2207,Z2207⟩,⟨(R u62 Z3192 62),Z7050,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z561,(R Z4866 u76 76),Z561,Z561⟩,⟨Z1459,(R (R Z5433 u32 32) u96 96),Z1459,Z1459⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R Z7381 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z5003,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5570,Z1746,Z1746⟩,⟨Z2655,Z6452,Z2655,Z2655⟩,⟨Z3713,Z7784,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z267,Z4294,Z267,Z267⟩,⟨(R u82 Z999 82),Z5184,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5747 u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u57 Z2947 57),(R Z6879 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4771 u32 32) u76 76) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1230 u96 96),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2237,(R Z5843 u117 117),Z2237,Z2237⟩,⟨(R u126 Z3210 126),Z7177,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z628,(R (R Z4890 u76 76) u117 117),Z628,Z628⟩,⟨(R u62 Z1518 62),Z5466,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2449 u109 109),Z6148,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3521,Z7457,Z3521,Z3521⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5032 u109 109) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1790 u36 36),(R (R (R Z5604 u32 32) u96 96) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2681,Z6524,Z2681,Z2681⟩,⟨Z3762,Z7837,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42290 ok42290)
