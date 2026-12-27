import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s38810 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260715) (lf 999900283352629284) (lf 155655)) (node (lf 15235113123) (lf 109956800512024) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 8412724209487914467392) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008067021611234) (lf 6125057699778824273932) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 112711552835717) (lf 3539285) (lf 7969849220534656024624) (lf 112711552835717)) (node (lf 97318390292621) (lf 9371810766343270563868) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 139651667968076) (lf 7449747535) (lf 7449747535)) (node (lf 16040681643) (lf 828747003763834900) (lf 16040681643) (lf 16040681643))) (node (node (lf 46731190542357) (lf 3539325) (lf 8560226107782356140102) (lf 46731190542357)) (node (lf 169328146415636) (lf 1026926274868150312) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232641372183) (lf 139653278580836) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 5903651740395191353366) (lf 17114800375) (lf 17114800375))) (node (node (lf 846764701413179532) (lf 1008918473160097803) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 140200686117039) (lf 8412697176895033917484) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451415) (lf 134705745166440) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 999900282681540634) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3506485) (lf 7969930278730879074340) (lf 1335443)) (node (lf 1026915284114751620) (lf 139646433132568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 981894675970031688) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643239) (lf 828755799320117260) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187979) (lf 3293535) (lf 1044939579503476798) (lf 1187979)) (node (lf 3288719403) (lf 9150503880653881835548) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1144037459110920276) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 8191075026037589147668) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 85767544340491) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287270054) (lf 688168) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769429) (lf 720657312494387220) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 7305703369191469744150) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579287) (lf 14630469643) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 900822185693216826) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144037465621381278) (lf 1103509466953613406) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244303) (lf 8560036935707285307424) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 1044936279760633894) (lf 11074183301)) (node (lf 57727649128485) (lf 17046683672) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 9371954905720602493000) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 936849886958714892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436088337) (lf 3408231) (lf 1071967774337515594) (lf 5436088337)) (node (lf 16040452267) (lf 119857237147676) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 1117015860944044118) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144045712428351662) (lf 828759098391920660) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 120407194837147) (lf 139646432772107) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 1117018059967332392) (lf 105016045559963) (lf 105016045559963)) (node (lf 136354476007624) (lf 1103509462121775126) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007277) (lf 936831191234412566) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293649) (lf 774704900767711256) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 1026922976333430842) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424537) (lf 1044936279357980704) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1269899) (lf 3244363) (lf 999900283755282474) (lf 1269899)) (node (lf 12550758563) (lf 8043555121041219354652) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 1026932871938097228) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757367775272) (lf 7969903243938975268876) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812127763) (lf 3252619) (lf 7969885257028256448574) (lf 1812127763)) (node (lf 105564995961004) (lf 94563771711528) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972369477) (lf 9371972930014716657754) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 8560145015501272629268) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521685) (lf 12482723847) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 900814489111822380) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1103503965503078436) (lf 6510321755) (lf 6510321755)) (node (lf 140203773386943) (lf 6125057707475405668378) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880453062800) (lf 94563637493784) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042021381) (lf 9371972912422530613306) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 7674539165976971395084) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 7674701308757696561188) (lf 548875)) (node (lf 6778298403) (lf 13422362648) (lf 6778298403) (lf 6778298403)) (node (lf 126457663258823) (lf 126456722931776) (lf 126457663258823) (lf 126457663258823)) (node (lf 1099008067021611172) (lf 7010501415318493364236) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 1044931877553078320) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 136347495612500) (lf 6375989319) (lf 6375989319)) (node (lf 130857723052202) (lf 7674539170375017906196) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 8560289168072744091736) (lf 83418980732527781374738436)) (node (lf 12416606359) (lf 1026930672914726952) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 134704670924888) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 6125057705276382412822) (lf 2089207) (lf 2089207))) (node (node (lf 4228128799) (lf 125351037141003) (lf 4228128799) (lf 4228128799)) (node (lf 17114325179) (lf 125355869110316) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424395685918) (lf 1103509464806129726) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3440955) (lf 8560289139485441769508) (lf 1089541)) (node (lf 56627600613411) (lf 139646433148952) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399367) (lf 13422461000) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 7969759128750899150860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302667) (lf 3408225) (lf 118759604551748) (lf 1302667)) (node (lf 3154468903) (lf 1008892084881096732) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1144039658134208596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438291503) (lf 828752501322055700) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233367) (lf 1026906483658555399) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989973884518550) (lf 125351037157416) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865689) (lf 1103486372243030036) (lf 66526426865689) (lf 66526426865689)) (node (lf 9187586568371679461560) (lf 101165136642070) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 8412616119798322495546) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018337) (lf 5903624713299868942348) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 792721499911225376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490069637) (lf 3227973) (lf 7674701309857208188966) (lf 13490069637)) (node (lf 1333122667527872550) (lf 900805692213231644) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 14698520779) (lf 126457259802696) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 7969849200743446724620) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3309929) (lf 999917876880851032) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 9150593952646429409308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 1117018059967332438) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974899) (lf 855785094202769428) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 94563771711499) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 16643981352) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961242) (lf 134702523744288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 8560226081394077073430) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910173) (lf 1026906483658555416) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 1144016568389894202) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 6272568601973985820684) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195163) (lf 972865486348386336) (lf 3195163) (lf 3195163)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 855785096081817648) (lf 42334217805837)) (node (lf 26941055131661) (lf 7527109337371195686940) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 8560226075896518934540) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 3449251) (lf 8560262132181328658494) (lf 14161191059)) (node (lf 105564995944592) (lf 11543085096) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133264076821) (lf 9372063002007264231514) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 1044916484390289428) (lf 1859763) (lf 1859763))) (node (node (lf 10478164982626875768844) (lf 105558753935371) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823216705567) (lf 918828887621337132) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 134702523793446) (lf 6510321749) (lf 6510321749)) (node (lf 1153061708313116862) (lf 8560027925209495666714) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6644080675) (lf 11543085080) (lf 6644080675) (lf 6644080675)) (node (lf 97926681115943860034904068) (lf 109964048269376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859779) (lf 8781343810401557757964) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 792723698934480932) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 891802890871013412) (lf 77978150488493595035746308)) (node (lf 6778331173) (lf 1026932871938015256) (lf 6778331173) (lf 6778331173)) (node (lf 48933166964805) (lf 918844280918343752) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 8560027917512914272268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 3277145) (lf 8560226095687728234544) (lf 253969)) (node (lf 130303739076749) (lf 9150485866255372320796) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 1035947767908483156) (lf 14027448519) (lf 14027448519)) (node (lf 7315693645) (lf 6272613642368306118676) (lf 7315693645) (lf 7315693645))) (node (node (lf 85771907383428) (lf 85763786211339) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416508055) (lf 1026932871938015272) (lf 12416508055) (lf 12416508055)) (node (lf 48934106603545) (lf 792710508485935116) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307161192) (lf 7010501420816051503126) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596059) (lf 123151745466379) (lf 6375596059) (lf 6375596059)) (node (lf 17114325151) (lf 136350985551916) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 1103509465343000646) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 8560262112390119358490) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 7674638259462424887334) (lf 2483200005)) (node (lf 10847144907794660253702) (lf 15033171992) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638077641) (lf 1026930672914841672) (lf 15638077641) (lf 15638077641)) (node (lf 135805726941383) (lf 828759097855049740) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 3539297) (lf 936857586492899398) (lf 1695903)) (node (lf 7449468967) (lf 1144000075715477532) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632368042000) (lf 17046683732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13503584176538181550126) (lf 7674584206371291693076) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1261056276323049492) (lf 105557411561483) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 34638576115739) (lf 1008926169741606952) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1103500665894404116) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007675) (lf 1044936278686892054) (lf 1007675) (lf 1007675))) (node (node (lf 18143888220177) (lf 15301640199) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197630113) (lf 918836584202731578) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 6493920523659648335884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326229) (lf 8560081971703559094304) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1638532) (lf 3211591) (lf 1044926379994939430) (lf 1638532)) (node (lf 10994466657705893576714) (lf 1026906483658653724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 112155958083660) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273269289) (lf 909804095509397516) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1712273) (lf 3260783) (lf 1071978769453793374) (lf 1712273)) (node (lf 35737416572945) (lf 9150611967044938924060) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 16643981398) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 972878684514615316) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 11543085067) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 8043618180232095678508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 1103509462792863776) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902398014) (lf 6272613645666841002010) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123705863938193) (lf 109955994943512) (lf 123705863938193) (lf 123705863938193)) (node (lf 1017928978064261315) (lf 8412697184591615311930) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1859683) (lf 6051225687487578062860) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 8560262115688654241824) (lf 3326235) (lf 3326235)))) (node (node (node (lf 81000834017453136398098442) (lf 3260753) (lf 936849889374634032) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 8412553052910864777244) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362968260748) (lf 123158993305676) (lf 114362968260748) (lf 114362968260748)) (node (lf 136355080093896) (lf 5903633724897170210836) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013756563) (lf 3187075) (lf 1044943972181000260) (lf 12013756563)) (node (lf 417811) (lf 102260219002920) (lf 417811) (lf 417811)) (node (lf 12544200349672429731860) (lf 9371972933313251541088) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007269) (lf 7674755343157132083220) (lf 2007269) (lf 2007269))) (node (node (lf 86322065875085) (lf 12885426187) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719070832476190) (lf 94563772039212) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241820701) (lf 1103500667773452336) (lf 6241820701) (lf 6241820701)) (node (lf 17249067201) (lf 6494019610548032061466) (lf 17249067201) (lf 17249067201))) (node (node (lf 11208532131) (lf 12482723864) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 105558888316992) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 6493974566855176880140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 8191147092427720228900) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 7674737337554715590692) (lf 1597573)) (node (lf 125905692565667) (lf 123151745450008) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 8486421118188385828936) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 7305658327697637818380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 3490139) (lf 891817192172601406) (lf 385031)) (node (lf 8707709976289488486540) (lf 8265060165114212745244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1026943867054456916) (lf 14966972619) (lf 14966972619)) (node (lf 1941733) (lf 720657308803399700) (lf 1941733) (lf 1941733))) (node (node (lf 84023517438318590189256710) (lf 837755296490422283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819161239) (lf 5772050472) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882121) (lf 1103509461450686476) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 6494019608349008805910) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829787) (lf 139646433148939) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 864793388674187322) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479630) (lf 1103509466014089296) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244301) (lf 7969732118148251156512) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3375425) (lf 909828290939273254) (lf 1220741)) (node (lf 126455515504802) (lf 1117018059967332376) (lf 126455515504802) (lf 126455515504802)) (node (lf 50033081294923) (lf 119860189937736) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266394310) (lf 8560081960708442816524) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3424613) (lf 1071965575314260038) (lf 2214731789)) (node (lf 12819243183) (lf 1116978477548617756) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 1117012562409111638) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 7010510426915794632724) (lf 17114718415) (lf 17114718415))) (node (node (lf 85232590831888008332066826) (lf 123151745089547) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957909018) (lf 15033172008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354476007624) (lf 1103469879702585366) (lf 136354476007624) (lf 136354476007624)) (node (lf 208915397443676) (lf 7674701301061115166742) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 53328528777233) (lf 15435874315) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595480224) (lf 112162668904506) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 909828290536620064) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3342663) (lf 7969786166841337839658) (lf 221195)) (node (lf 102815948431523) (lf 7084324429206577840156) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 13690896460) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 7674737324360576057356) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1204243) (lf 3482023) (lf 972881979022803006) (lf 1204243)) (node (lf 11215908654132681310224) (lf 139648446742556) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107586579) (lf 8486511200076538052698) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 855765297624760340) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 102260219002891) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 122060489244874) (lf 134701180813348) (lf 122060489244874) (lf 122060489244874)) (node (lf 141304358756543) (lf 7305631313796454940698) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008894837821505680) (lf 327704) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734412161093) (lf 8486511182484352008250) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 7010456379322219577356) (lf 6913024035) (lf 6913024035)) (node (lf 3490077) (lf 747687702660694052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112710479126669) (lf 3391829) (lf 1071957878195994672) (lf 112710479126669)) (node (lf 11068532859376786292772) (lf 864776895999770652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 16040960171) (lf 7674521155976508391444) (lf 16040960171) (lf 16040960171))) (node (node (lf 46730922074131) (lf 3416479) (lf 1044953867785797700) (lf 46730922074131)) (node (lf 12550824099) (lf 1116994970222805032) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 9372063005305799114848) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 8560226080294565445652) (lf 8121147479) (lf 8121147479))) (node (node (lf 720662262378037388) (lf 109956800512011) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117051) (lf 1116987273641623596) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 134704134553680) (lf 53332690034767) (lf 53332690034767)) (node (lf 1157564758855778496) (lf 8781415875692177211418) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 11476983971) (lf 1026926274868150296) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1008911876090413120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134550210374361710628) (lf 7305631306099873546252) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424553) (lf 101166076166180) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 548871) (lf 3309867) (lf 1044936279626416164) (lf 548871)) (node (lf 8338730055520019054755) (lf 109956934729752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263121064130) (lf 123158187999296) (lf 113263121064130) (lf 113263121064130)) (node (lf 9003074085041039229092) (lf 6272631652368769122316) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552966797) (lf 3359063) (lf 8560145030894435418160) (lf 112711552966797)) (node (lf 103915460059301) (lf 7527172387765978988572) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 123151745466452) (lf 5302214727) (lf 5302214727)) (node (lf 15235375275) (lf 7010456383720266088468) (lf 15235375275) (lf 15235375275))) (node (node (lf 5704458261) (lf 3359103) (lf 8191327255104513048646) (lf 5704458261)) (node (lf 20669825044) (lf 12885426216) (lf 20669825044) (lf 20669825044)) (node (lf 65426780905495) (lf 136354877866086) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 13690830855) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 119858310889516) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364418591) (lf 134706147819630) (lf 69825364418591) (lf 69825364418591)) (node (lf 3252619) (lf 7453340374375221149722) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3522869) (lf 8560226089090658467876) (lf 1597587)) (node (lf 125355399856260) (lf 123151745466392) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098593321028) (lf 1008916274136907848) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 135805726957799) (lf 7010528436916257636364) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302673) (lf 3318163) (lf 108863999754308) (lf 1302673)) (node (lf 3288719399) (lf 9371864809538799108124) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1035953265466703956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 8560009907512451268628) (lf 15906480301) (lf 15906480301))) (node (node (lf 10604437650) (lf 981870486713761803) (lf 10604437650) (lf 10604437650)) (node (lf 1107989974287270038) (lf 136347495596072) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287332377) (lf 1103472078591655956) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302812360920) (lf 7674638250666331865110) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12819095707) (lf 14630871130) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 900822185827434554) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144036915530023070) (lf 1103512766159634536) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260687) (lf 828755800662294560) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3547567) (lf 1071957877524906022) (lf 188423)) (node (lf 1333091880732508196) (lf 1144050653250650136) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893214411) (lf 8486529204579442917448) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 855760899578249228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3457383) (lf 972891881070067792) (lf 5436219409)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 1144037459110920278) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007735) (lf 7010555462912068419604) (lf 1007735) (lf 1007735))) (node (node (lf 102814874558611) (lf 837764092583575563) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 1144039658134208552) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1103509462390210586) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 1044917583901917206) (lf 2007229) (lf 2007229))) (node (node (lf 87045020344130017658339344) (lf 85767544340504) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 1035930175722389562) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 8559955859918876213260) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490073) (lf 855771894694527008) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1400971) (lf 3342667) (lf 855777392252665898) (lf 1400971)) (node (lf 6862972516324592599178) (lf 8264916049926136627228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 13690912844) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 8191264172823892541452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3375481) (lf 8560181067388035842110) (lf 10134659219)) (node (lf 97318457409680) (lf 981879282806915112) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995624981) (lf 126458467762266) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023635) (lf 909808493555908628) (lf 2023635) (lf 2023635))) (node (node (lf 10478164982626875818004) (lf 12482723851) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823350956091) (lf 900814489246040108) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 1103509463061299236) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708850118878) (lf 6493992588950267789338) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1335331) (lf 94563771711512) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 126456320278586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 7969687071156861091852) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 8560054952304818077732) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 7969849213937586257956) (lf 286739)) (node (lf 3020234789) (lf 1117002666804314136) (lf 3020234789) (lf 3020234789)) (node (lf 126457663250626) (lf 136352327729216) (lf 126457663250626) (lf 126457663250626)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 3178841) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 8412616103305648078876) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 139646433149012) (lf 7449731143) (lf 7449731143)) (node (lf 129757540335786) (lf 7969687075554907602964) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 85771907383428) (lf 3506559) (lf 8781695132953935151192) (lf 85771907383428)) (node (lf 12819308711) (lf 13422362664) (lf 12819308711) (lf 12819308711)) (node (lf 53332287348821) (lf 1103463281961631756) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 6272631657866327261206) (lf 2023655) (lf 2023655))) (node (node (lf 6375612447) (lf 688139) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866543) (lf 9150611975841031946284) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 134704670638148) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326211) (lf 7969903251635556663322) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 828755801064947750) (lf 1409392645)) (node (lf 56628003282983) (lf 1026940568519524376) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270279) (lf 1117002666804412488) (lf 14564270279) (lf 14564270279)) (node (lf 131407143526599) (lf 8191120057635816423436) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3440993) (lf 122058139484228) (lf 1433739)) (node (lf 4228243499) (lf 1026906483659014172) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 15435874388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1648378493358686254) (lf 7010501419716539875348) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 48930482233365) (lf 1026906483658555403) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711688377) (lf 704552) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 134700107071508) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854496202495295672) (lf 891813891356016662) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14966841503) (lf 15033171979) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 8486403096093294919738) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 6051198665889813790732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 7305703374689027883040) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1179780) (lf 3260741) (lf 7969849215037097885734) (lf 1179780)) (node (lf 1333122667527872548) (lf 918820090991149084) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 13893198019) (lf 136352864600136) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 8191210129628363997196) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940557) (lf 3342697) (lf 1044953873154637912) (lf 14026940557)) (node (lf 1450033) (lf 9371954881531346681884) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1144039658134208598) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007715) (lf 101165002424340) (lf 1007715) (lf 1007715))) (node (node (lf 120409073901723) (lf 981879282806915083) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 17046683688) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 1103496268653133856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69826438225983) (lf 8560262110191096102934) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123705863954589) (lf 10469212184) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 1026922976333447226) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564909216) (lf 6493929530858903093260) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244315) (lf 7969885240535582031904) (lf 3244315) (lf 3244315)))) (node (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 101166881472560) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 837755298235498524) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 9150566957436944203852) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020816129425608) (lf 8560262104693537964044) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403111059) (lf 3473785) (lf 8560289153779092930622) (lf 10403111059)) (node (lf 1466419) (lf 1116987273641295912) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8486529217773582450784) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397525) (lf 105558888153099) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 112161729380396) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321741) (lf 101166210834470) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 6272640667264605274138) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2886000675) (lf 1116987273641295896) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 918839882737614912) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 6051252709085342334988) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 936838887815807012) (lf 1138821)) (node (lf 6778363941) (lf 13690830872) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 8043699260418551283784) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808365639) (lf 6272640659568023879692) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385041) (lf 3359067) (lf 8781623053369664536624) (lf 385041)) (node (lf 6936768500368374268044) (lf 918820091528314908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 14630469716) (lf 14966989007) (lf 14966989007)) (node (lf 7315693613) (lf 6493974571253223391252) (lf 7315693613) (lf 7315693613))) (node (node (lf 10470203524) (lf 105557411430411) (lf 10470203524) (lf 10470203524)) (node (lf 16577405095) (lf 13690830888) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348809) (lf 134702523580428) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161176) (lf 8560027923010472411158) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 125351037157383) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751483038) (lf 139649520484396) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862815) (lf 1103509465611436106) (lf 140202833862815) (lf 140202833862815)) (node (lf 3383707) (lf 6125057710773940551712) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 855785095410728998) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1117015860944044056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143177) (lf 13422477384) (lf 15638143177) (lf 15638143177)) (node (lf 135805726941351) (lf 7010555458514021908492) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 3342691) (lf 972886383511928902) (lf 1695919)) (node (lf 7449600047) (lf 981870486714236956) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 1144050653250650196) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 7969732111551181389844) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 109955994943499) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1026940568519524392) (lf 34638576050203) (lf 34638576050203)) (node (lf 103971162662587912732344344) (lf 1103503964429336596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007725) (lf 1071957876451164182) (lf 1007725) (lf 1007725))) (node (node (lf 35736342732825) (lf 15301640203) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 8043699252721969889338) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600517664) (lf 828743704692031500) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 855785095008075808) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1638544) (lf 3227975) (lf 8560226090190170095654) (lf 1638544)) (node (lf 10994520702000933650442) (lf 1035913683047612444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 981896874993287244) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 936825693676273676) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3285391) (lf 1071984267011932264) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 9371972895929856196636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933395) (lf 17046683734) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 999900282278887444) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 1144008871808172043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 102266124582956) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 792723702625468452) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 828750302701420570) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123708011454621) (lf 112155286634520) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412128323) (lf 119859250413626) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 8560289137286418513952) (lf 3375389) (lf 3375389)))) (node (node (node (lf 86321394720901) (lf 3293521) (lf 972878686393663536) (lf 86321394720901)) (node (lf 59926672416781) (lf 102265050841116) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027697804) (lf 9150593979034708475980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136355080077512) (lf 6051207677487115059220) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14161240211) (lf 3219847) (lf 1044946171204288580) (lf 14161240211)) (node (lf 1532083) (lf 1008908577555300392) (lf 1532083) (lf 1532083)) (node (lf 12544182333624451366932) (lf 126458870415456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 7969903248337021779988) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 1144019866924613643) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 981879282807242796) (lf 12953575611) (lf 12953575611)) (node (lf 6241755165) (lf 1103509463866605616) (lf 6241755165) (lf 6241755165)) (node (lf 17249018081) (lf 7010528444612839030810) (lf 17249018081) (lf 17249018081))) (node (node (lf 11476967587) (lf 918839882200645656) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 981890277923520576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162274341) (lf 828750301761896460) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326247) (lf 8560081973902582349860) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 7969885242734605287460) (lf 1204363)) (node (lf 125905692565637) (lf 125351037141016) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 112163608428616) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798918) (lf 7453232280287582666764) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647199) (lf 3162463) (lf 936853188446388286) (lf 647199)) (node (lf 8707709974640019669132) (lf 8412634117704157593628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 1035951066443415636) (lf 16040714443) (lf 16040714443)) (node (lf 1941709) (lf 7305631310497920057364) (lf 1941709) (lf 1941709))) (node (node (lf 10256777027746147745798) (lf 864776894657298443) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454247) (lf 119852807913512) (lf 16577454247) (lf 16577454247)) (node (lf 48934106505241) (lf 1103464382010146836) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956185305) (lf 828759098526138390) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805829783) (lf 1008926169741606923) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 8265006138411358617658) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 1103503968992739416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326221) (lf 8560027928508030550048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3408193) (lf 936849888703545382) (lf 1351813)) (node (lf 26940786663461) (lf 1144039658134208536) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 8412724213885960978504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 855785093665898508) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3457381) (lf 936859785516154954) (lf 3288473613)) (node (lf 16040468655) (lf 8265123215508996046876) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 1144034160575987798) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718383) (lf 7674593213570546450452) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590957989897410068490) (lf 327687) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751532957843482) (lf 1117015860944044072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15034163400) (lf 1103472078725873686) (lf 15034163400) (lf 15034163400)) (node (lf 2105589) (lf 7969849206241004863510) (lf 2105589) (lf 2105589))) (node (node (lf 53330676293661) (lf 16643981323) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 9371864826031473524794) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490649) (lf 7453151215494289850380) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 936849888300892192) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3408201) (lf 8560081977201117233194) (lf 352267)) (node (lf 11611234467) (lf 7379472334386467536924) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710789) (lf 1117004865827668044) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757368004680) (lf 8560181039900245147660) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1543675923) (lf 3359091) (lf 1044939574134472766) (lf 1543675923)) (node (lf 106114751783085) (lf 864785690750451752) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 123159932829786) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7305766418486741418004) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 102260353220619) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 8412580083304722071596) (lf 12953559197) (lf 12953559197)) (node (lf 122060489244826) (lf 1103490771363348516) (lf 122060489244826) (lf 122060489244826)) (node (lf 140204310388959) (lf 7453205266386399789082) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1008911880453079196) (lf 136347495235608) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55530505183301) (lf 123157785346106) (lf 55530505183301) (lf 55530505183301)) (node (lf 13060754226330580041762) (lf 693631312992616460) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112711552868493) (lf 3424597) (lf 855780690787549232) (lf 112711552868493)) (node (lf 11068532857727317475340) (lf 864776896133988380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (node (lf 15906463915) (lf 5903651739295679725588) (lf 15906463915) (lf 15906463915))) (node (node (lf 1946329107) (lf 3441021) (lf 1044957166320730180) (lf 1946329107)) (node (lf 12550824083) (lf 918839882200645672) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 126459138850916) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 8781587009179482718228) (lf 8523800679) (lf 8523800679))) (node (node (lf 846764701413228692) (lf 13422911560) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953575599) (lf 1144008871808499756) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701915) (lf 134704671424600) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 12885426200) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 12885606464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134568224772871192612) (lf 7453205258689818394636) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457321) (lf 891813892295540772) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155659) (lf 3326251) (lf 855774093717782564) (lf 155659)) (node (lf 1351717) (lf 1008916274136809496) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278210) (lf 9371954901322555981888) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1099005867797004452) (lf 6493992581253686394892) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 891809487940780080) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 900805693018800156) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 125351037157460) (lf 6375989323) (lf 6375989323)) (node (lf 130857723248842) (lf 693635711039127572) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1946329093) (lf 3383707) (lf 8560262136579375169606) (lf 1946329093)) (node (lf 12819308723) (lf 918844280247222312) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038939215151174) (lf 139653412798566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040055) (lf 7010483406417541988374) (lf 2040055) (lf 2040055))) (node (node (lf 2214846491) (lf 13690830859) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 8412724198492798189612) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 134702925643838) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260675) (lf 8560145018799807512602) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3359035) (lf 8560262117887677497380) (lf 1597603)) (node (lf 125355869642884) (lf 125351037157400) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013063) (lf 1026930672914825288) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777095) (lf 7305676342096147333132) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 3342687) (lf 111063023042628) (lf 1433745)) (node (lf 4228259887) (lf 85767679016988) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 15301640276) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6272631656766815633428) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 1008892084880637959) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986675349635222) (lf 139646433132584) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865737) (lf 792714906532446228) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360888) (lf 7969786155846221561878) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579355) (lf 1144034160575987723) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 8043681238323460374586) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 5534689831825006821388) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 828759099197227040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3178821) (lf 855775193229410342) (lf 319495)) (node (lf 10920940892388331929636) (lf 774704900767809564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410282221763) (lf 125357748158536) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 7305766414088694906892) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 3178857) (lf 999913478834339920) (lf 1187981)) (node (lf 16040452263) (lf 8412724189696705167388) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 1035953265466703958) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974947) (lf 7674638249566820237332) (lf 974947) (lf 974947))) (node (node (lf 120407060603027) (lf 918828887084204043) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 15435874344) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941693) (lf 7674737329858134196246) (lf 1941693) (lf 1941693))) (node (node (lf 87046200935750735069642768) (lf 85767678558232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 12482936890) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 8781316788803793485836) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522841) (lf 7969849211738563002400) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1663115) (lf 3391821) (lf 1044928579018194986) (lf 1663115)) (node (lf 1417261) (lf 8412490002516081475612) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 8265123241897275113548) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608659657) (lf 8560199054298754662412) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403094675) (lf 3408249) (lf 7969930293024530235454) (lf 10403094675)) (node (lf 864788446912544912) (lf 1008900880973791272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 136354072559706) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 936830091722784788) (lf 2023603) (lf 2023603))) (node (node (lf 10478164982626875817996) (lf 12483387450) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823350956079) (lf 109962706092076) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869901) (lf 1044925281758674980) (lf 6241869901) (lf 6241869901)) (node (lf 1153061708850118846) (lf 738675005847797786) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2617548835) (lf 1008900880973791256) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 8191048000041778364428) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 828759099465662500) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3506477) (lf 8191210142822503530532) (lf 548883)) (node (lf 55528357437477) (lf 112155823800344) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 139650862661696) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 7453223273088327909388) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 3211609) (lf 7969885249331675054128) (lf 139275)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1008926169741606996) (lf 7449862223) (lf 7449862223)) (node (lf 130857051963562) (lf 6051252713483388846100) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10470203538) (lf 3539327) (lf 10470203538) (lf 10470203538)) (node (lf 12819308695) (lf 112155823800360) (lf 12819308695) (lf 12819308695)) (node (lf 48934106603593) (lf 666609718919331852) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 139646433132555) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866527) (lf 9371972904725949218860) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 134705744511044) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 8191264180520473935898) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 828759099599880230) (lf 2483134469)) (node (lf 10846892702916925472774) (lf 14630469656) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 1144024264971288648) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526567) (lf 8560054939110678544396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3490145) (lf 130854232637508) (lf 1695883)) (node (lf 7449468971) (lf 10469670940) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1144040757645852756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1648386740299874350) (lf 738671707312914452) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10330573015638421454868) (lf 10469212171) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16644571321) (lf 136347495612456) (lf 16644571321) (lf 16644571321)) (node (lf 53332287234073) (lf 1103492969312894996) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040507) (lf 936849887629803542) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 1117015860944044039) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 109963645616186) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555735073) (lf 6124985642184786214924) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227925) (lf 7674638256163890004000) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13422952580) (lf 3342661) (lf 8560145025396877279270) (lf 13422952580)) (node (lf 1400875) (lf 85767544438812) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 139651399532616) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755017) (lf 8560145011103226118156) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1319057) (lf 3309933) (lf 1071975470918910040) (lf 1319057)) (node (lf 35737416622121) (lf 8486529180390187106332) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 15435874390) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 891813891221798932) (lf 1007699) (lf 1007699))) (node (node (lf 120409073868947) (lf 1008900880973791243) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1144050653250650152) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584816600607743361050) (lf 1103500666699710496) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 6051252716781923729434) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454623) (lf 1144000075715018776) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 12482953274) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 7010438364923710062604) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277083) (lf 7969930276531855818784) (lf 3277083) (lf 3277083)))) (node (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 891813893100847152) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 837755298369716252) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 9371927886321861476428) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093924) (lf 8781695091172493295628) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013723795) (lf 3506553) (lf 936857579513495620) (lf 12013723795)) (node (lf 483379) (lf 1144008871808172072) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 125359358771296) (lf 51132995510293) (lf 51132995510293)) (node (lf 1108019663920054450) (lf 7969885233938512265236) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88521223397517) (lf 981890277923356683) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719620923932718) (lf 9150503889449974857772) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 6510321693) (lf 1103509463195516966) (lf 6510321693) (lf 6510321693)) (node (lf 17249067257) (lf 828753601236353050) (lf 17249067257) (lf 17249067257))) (node (node (lf 3422871587) (lf 1144008871808172056) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 8412634137495366893632) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 6125039685380314759180) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 7674638258362913259556) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 972867685371641892) (lf 1204357)) (node (lf 6778298373) (lf 1144026463994478616) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852103) (lf 8265060189303468556360) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 828753600296828940) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 3391835) (lf 8560289146082511536176) (lf 647185)) (node (lf 8707709976289488486564) (lf 918820091662532636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 1117012562409111636) (lf 16040730831) (lf 16040730831)) (node (lf 7315497005) (lf 828750302298767380) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 196619) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 1117004865827602472) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769431) (lf 1103486371706159116) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307046488) (lf 828753600967917590) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6375596055) (lf 125351037157387) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 1103500669920936016) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178765) (lf 6493992592248802672672) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3309887) (lf 101166210383910) (lf 4630814725)) (node (lf 11745419427) (lf 1144037459110920216) (lf 11745419427) (lf 11745419427)) (node (lf 1044953874766045382) (lf 1117002666804428872) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407143297191) (lf 7453277316283856453644) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 927837191354318986) (lf 3375461) (lf 999907981276201030) (lf 927837191354318986)) (node (lf 11879702699) (lf 1026906483659030556) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1026940568519524438) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 8560027921910960783380) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738724379) (lf 5637472267) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 14630469672) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048106303450790821912) (lf 1103509461987557396) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007709) (lf 855766397136388118) (lf 1007709) (lf 1007709))) (node (node (lf 53328528777241) (lf 15301959780) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 8265060181606887161914) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600452128) (lf 7010429357724455305228) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211543) (lf 101165807730720) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3260743) (lf 8560289140584953397286) (lf 1138699)) (node (lf 102816082665643) (lf 10469310492) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1008918473160163404) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738601) (lf 1044912086343778316) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027071633) (lf 3309935) (lf 891817184522174526) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 126454307012636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1144050653250650198) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 1044936278552674324) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 864793387331960843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 9150422824656682041388) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 134702523777060) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887647) (lf 7010483408616565243930) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454609) (lf 5637472280) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505150531) (lf 9150566947541339553850) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778806307) (lf 6272586616372495335436) (lf 6778806307) (lf 6778806307)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95117487743109) (lf 3342673) (lf 999900284157935664) (lf 95117487743109)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049612) (lf 9371954907919625748556) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040960227) (lf 7010438369321756573716) (lf 16040960227) (lf 16040960227))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 972891874627551300) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1026922976333217832) (lf 1466531) (lf 1466531)) (node (lf 12544200348022960848916) (lf 136354475212896) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523817079) (lf 7969930269934786052116) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223348365) (lf 918844280247222279) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 1026915279752036396) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 16443179076) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 7305676349792728727578) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013838499) (lf 105558753935384) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1008911876090396736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422340206660) (lf 7010483400919983849484) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375401) (lf 8781442902787499622436) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 8560181053094384680996) (lf 1335435)) (node (lf 94569074278532) (lf 688152) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 9150503904843137646664) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 8560036924712169029644) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 3211615) (lf 972881985465417790) (lf 647215)) (node (lf 8707709976289488437388) (lf 8486421093999130017820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 15033172052) (lf 14966972615) (lf 14966972615)) (node (lf 1941677) (lf 7674566191972782178324) (lf 1941677) (lf 1941677))) (node (node (lf 10256777031044749778950) (lf 918820090991050763) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577454231) (lf 123151745450024) (lf 16577454231) (lf 16577454231)) (node (lf 66526426882073) (lf 1103466581033435156) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 7010555464011580047382) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819112095) (lf 1026940568519524363) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 105565599039546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621479582) (lf 1103509466550960216) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162383) (lf 6494001599448057430048) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 972878685722574886) (lf 10000375941)) (node (lf 57727112241189) (lf 15435874328) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175202411205714526218) (lf 123158724870216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8781695141208057757862) (lf 101164465553420) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 3506533) (lf 972888582535184458) (lf 5435957261)) (node (lf 11745452199) (lf 8412697168098940895260) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1026943867054456918) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 6494019607249497178132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87421711769747) (lf 327691) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104749883086422042) (lf 1144037459110920232) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644833497) (lf 134702523662358) (lf 16644833497) (lf 16644833497)) (node (lf 2105581) (lf 8560145016600784257046) (lf 2105581) (lf 2105581))) (node (node (lf 35736342700049) (lf 16644137080) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602263833815416992) (lf 102260353433658) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025179297) (lf 7674512144379207122956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 972878685319921696) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614411) (lf 3162443) (lf 909828291207708714) (lf 614411)) (node (lf 12550774955) (lf 7527046286976412385308) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 1144026463994544204) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 8781541968785162420236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812111379) (lf 3391859) (lf 1071961172301348926) (lf 1812111379)) (node (lf 106114751766673) (lf 918828887084204072) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7674701299961603538964) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 981886979388424203) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 122060489179290) (lf 1103496268921569316) (lf 122060489179290) (lf 122060489179290)) (node (lf 140204310388927) (lf 7674566195271317061658) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8265006124671624773776) (lf 864785690750451736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042054213) (lf 9150593969139103825978) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 7674593222366639472676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 95118293049477) (lf 3473749) (lf 7305766433879904206896) (lf 95118293049477)) (node (lf 11068532859376786243596) (lf 8412580074508629049372) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 16040878283) (lf 6051225691885624573972) (lf 16040878283) (lf 16040878283))) (node (node (lf 5704425491) (lf 3473789) (lf 1071984262045827140) (lf 5704425491)) (node (lf 20669939748) (lf 105558753935400) (lf 20669939748) (lf 20669939748)) (node (lf 52232775720983) (lf 9371981942711529554020) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 8191327227616722354196) (lf 8523800663) (lf 8523800663))) (node (node (lf 846764701413228684) (lf 112155823800331) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 1026915279752052780) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034719) (lf 118759604838488) (lf 53332690034719) (lf 53332690034719)) (node (lf 3187075) (lf 909828290133966874) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 1144019866924613656) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 8265123235300205346880) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134568226422339960868) (lf 7674566187574735667212) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3162411) (lf 936849888569327652) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286731) (lf 3391789) (lf 7305766427282834440228) (lf 286731)) (node (lf 2751766563) (lf 1026930672914726936) (lf 2751766563) (lf 2751766563)) (node (lf 126457260597442) (lf 125357211287616) (lf 126457260597442) (lf 126457260597442)) (node (lf 1099008066820260004) (lf 828752500785184780) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 936845484885573680) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 8043681221830785957916) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 704596) (lf 7449731147) (lf 7449731147)) (node (lf 130857723248810) (lf 7305604288900155785236) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5704491029) (lf 3408255) (lf 8560262142076933308496) (lf 5704491029)) (node (lf 12416606375) (lf 109956800512040) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038939215151126) (lf 139654620758136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7674566193072293806102) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 119852807913483) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 123156845821996) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 1103500668712976446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293443) (lf 1044919782925172762) (lf 3293443) (lf 3293443)))) (node (node (node (lf 873787397950750852) (lf 3391803) (lf 8781623046772594769956) (lf 873787397950750852)) (node (lf 1368103) (lf 704536) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1035937872303784008) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777063) (lf 7453250294686092181516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 3375457) (lf 114361557975108) (lf 1695889)) (node (lf 7449485359) (lf 981870486714220572) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1117018059967332436) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 6493992585651732906004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 48929945346069) (lf 1008892084880637963) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974287171734) (lf 123151745466408) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48933972287513) (lf 134702523645972) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445854497302812229816) (lf 855785094336987158) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 8265042167208377647162) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 5682263784414951669772) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 7010555469509138186272) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3195205) (lf 7305766428382346068006) (lf 581639)) (node (lf 1333122667058085924) (lf 864776894657396764) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 13758980291) (lf 9150611991234194735176) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 7453340366678639755276) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3228009) (lf 1044949475108126800) (lf 10805715085)) (node (lf 16040583343) (lf 123155772080156) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 15301640278) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 7969786154746709934100) (lf 974931) (lf 974931))) (node (node (lf 120409073885339) (lf 94563637493771) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1117019159478976552) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 792721503602212896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753864851644) (lf 8560181045397803286550) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 87046201075363972919787536) (lf 1008892084880637976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 1116994970223018042) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564909264) (lf 6051207673089068548108) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162395) (lf 8560145022098342395936) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3457357) (lf 8560262121186212380714) (lf 1155085)) (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 8412697194487219961932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915977) (lf 8781559983183671934988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013707411) (lf 3424633) (lf 8560226103384309628990) (lf 12013707411)) (node (lf 105564995960976) (lf 1026915279751708712) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133264076869) (lf 139652607492186) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 972858889278619668) (lf 1859795) (lf 1859795))) (node (node (lf 10478164980977407000588) (lf 1144016568389681163) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 9150485875051465343020) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241869853) (lf 1103512761596231716) (lf 6241869853) (lf 6241869853)) (node (lf 1153061708849987774) (lf 7453223280784909303834) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2885984291) (lf 1026915279751708696) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 8559982881516640485388) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 7010555471708161441828) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8560145024297365651492) (lf 548899)) (node (lf 2751766533) (lf 1008918473160097816) (lf 2751766533) (lf 2751766533)) (node (lf 44535120453701) (lf 918844280784126024) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 7969732107153134878732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139271) (lf 3227993) (lf 8560181059691454447664) (lf 139271)) (node (lf 103915460010125) (lf 109961632350236) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 1026940568519524436) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 6125039689778361270292) (lf 1941613) (lf 1941613))) (node (node (lf 10000416900) (lf 85771235328007) (lf 10000416900) (lf 10000416900)) (node (lf 16577454265) (lf 1008918473160097832) (lf 16577454265) (lf 16577454265)) (node (lf 66526426882133) (lf 1103472078054785036) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264484952) (lf 828752501456273430) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 4228112411) (lf 119852807929867) (lf 4228112411) (lf 4228112411)) (node (lf 17114325167) (lf 126455380754476) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195679) (lf 1103500669249847366) (lf 123710025195679) (lf 123710025195679)) (node (lf 3449251) (lf 8560199061995336056858) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3162431) (lf 7010555472807673069606) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1026943867054456856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1008916274136924232) (lf 14564335817) (lf 14564335817)) (node (lf 127008828350631) (lf 8781415867995595816972) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 3514795) (lf 909835988728627270) (lf 1433759)) (node (lf 4228243495) (lf 1116978477548601372) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 16643981396) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13503584176538181550126) (lf 7305649324896429572116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1261056275853262868) (lf 1144000075715018763) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1531963) (lf 139646433148968) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1103496267847827476) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007707) (lf 999900282413105174) (lf 1007707) (lf 1007707))) (node (node (lf 35736342749209) (lf 1144037459110920203) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695649) (lf 9150485882748046737466) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332287299617) (lf 6272559594774731063308) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 7969786161343779700768) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13422952580) (lf 3162439) (lf 891803990382641190) (lf 13422952580)) (node (lf 90067113590792198824411146) (lf 1008892084880736284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 9372062992111659581512) (lf 14698504387) (lf 14698504387)) (node (lf 66527500754985) (lf 891789696731480076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1450129) (lf 3162479) (lf 1044957171689521246) (lf 1450129)) (node (lf 35737416605737) (lf 125354795368476) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1144040757645852758) (lf 5839167571) (lf 5839167571)) (node (lf 1007667) (lf 936849887495585812) (lf 1007667) (lf 1007667))) (node (node (lf 6862900449933387776138) (lf 11543085063) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 837764094328520748) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825607806998102042) (lf 1103503965234642976) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 6125039693076896153626) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 106113677893777) (lf 94560953106456) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 1144016568389910586) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214162190496) (lf 7453160222693544607756) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293467) (lf 8560226086891635212320) (lf 3293467) (lf 3293467)))) (node (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 909828291610361904) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8043618171436002656284) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332400842) (lf 8412724216084984234060) (lf 129756332400842) (lf 129756332400842)) (node (lf 128108541542600) (lf 5682272796012252938260) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 3539321) (lf 972886377069330500) (lf 14161207443)) (node (lf 417827) (lf 918836583665713192) (lf 417827) (lf 417827)) (node (lf 12544200349672429731908) (lf 9150612004428334268512) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2040053) (lf 8560181044298291658772) (lf 2040053) (lf 2040053))) (node (node (lf 103914654638235) (lf 1008911876090232843) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732696719620923834398) (lf 9371864818334892130348) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241820749) (lf 134702523875376) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 7453232287984164061210) (lf 17249067233) (lf 17249067233))) (node (node (lf 6644097059) (lf 918836583665713176) (lf 6644097059) (lf 6644097059)) (node (lf 56630687883331) (lf 112163071557696) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930430971973) (lf 6272613637970259607564) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1044925280483311652) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 5772050456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 8412634141893413404744) (lf 57729796874311) (lf 57729796874311)) (node (lf 65428391780423) (lf 7010510422517748121612) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385035) (lf 3440987) (lf 104465953226814) (lf 385035)) (node (lf 8707655931444491223180) (lf 8043699236229295472668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 1144034160575987796) (lf 13893198023) (lf 13893198023)) (node (lf 1639370194458083372) (lf 7010483405318030360596) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 10256524826167014998022) (lf 774704900767711243) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259559) (lf 1144026463994478632) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348761) (lf 1103500665357533196) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456441) (lf 7010510428015306260502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858207) (lf 704523) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 7527136375461634375738) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 1103503968455868496) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 828752502127362080) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3350935) (lf 891813892429758502) (lf 1155205)) (node (lf 15503515811) (lf 15301640216) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 8412697192288196706376) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 7969786150348663422988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3391845) (lf 1044943977549987910) (lf 1187857)) (node (lf 11879702695) (lf 10469687324) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 14630469718) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 828753600833699860) (lf 16040911023) (lf 16040911023))) (node (node (lf 85231410240267290920763402) (lf 5771689995) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909034) (lf 1026943867054456872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 1103512760522489876) (lf 136904298930377) (lf 136904298930377)) (node (lf 893021) (lf 7305766419586253045782) (lf 893021) (lf 893021))) (node (node (lf 35736342732817) (lf 1144039658134208519) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545760) (lf 8412634134196832010298) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12986944727638820388896) (lf 666609715228344332) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227927) (lf 891813892027105312) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3293511) (lf 828759099868315690) (lf 106507)) (node (lf 11745468587) (lf 1116978477548240924) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162635) (lf 1026932871938080844) (lf 59928820162635) (lf 59928820162635)) (node (lf 57731139051561) (lf 7453376395475658784780) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14027202705) (lf 3342703) (lf 936853181466968126) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 136349911810076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 8412724223781565628506) (lf 6107586627) (lf 6107586627)) (node (lf 13651140118577370775602) (lf 1071957876316946452) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1286173) (lf 918836583665713163) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 7527136367765052981292) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1103486373316771876) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358887615) (lf 720660607338283034) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 864779649745649808) (lf 125351036780568) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021443) (lf 8412724206189379584058) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024067) (lf 828747003226963980) (lf 6913024067) (lf 6913024067)) (node (lf 3440925) (lf 7010510435711887654948) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293082253) (lf 3375445) (lf 1044936280431722544) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 7527136358968959959068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129756332400780) (lf 125358016593996) (lf 129756332400780) (lf 129756332400780)) (node (lf 16040960203) (lf 7305586274501646270484) (lf 16040960203) (lf 16040960203))) (node (node (lf 1220629) (lf 3391869) (lf 1044949469739221060) (lf 1220629)) (node (lf 1466515) (lf 12482723880) (lf 1466515) (lf 1466515)) (node (lf 12544200349672429617172) (lf 139653010145376) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147495) (lf 8191291198819703324692) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914654638221) (lf 109956800512007) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405471) (lf 11543412780) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 134703463465030) (lf 53332690034775) (lf 53332690034775)) (node (lf 17248821441) (lf 7453250302382673575962) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235063971) (lf 105558888153112) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 12885590080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568226422340206628) (lf 720652910756888588) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408169) (lf 855785095276511268) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597579) (lf 3473717) (lf 8560199067492894195748) (lf 1597579)) (node (lf 125355869642914) (lf 136347495596056) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745221) (lf 109956934828104) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777123) (lf 8781397853597086302220) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 999903583229689918) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1117015860944044116) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 7969714097152671875092) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777031044682629126) (lf 85767544340487) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096216887446) (lf 125351037141032) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287332425) (lf 1103469879568367636) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 792716002353086486) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 1103512765085892696) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 999900283486847014) (lf 11074117765)) (node (lf 57727649128487) (lf 16643981336) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500754599946) (lf 9150593976835685220424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076843046387410583718) (lf 909828289194442764) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3539301) (lf 999910180299456586) (lf 3288604689)) (node (lf 12819226795) (lf 8486484144393913319452) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 15033172054) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452463) (lf 7674611227969055965204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 1138728) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 15301640232) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644776136) (lf 1103500666028621846) (lf 16644776136) (lf 16644776136)) (node (lf 2105533) (lf 891795194289618966) (lf 2105533) (lf 2105533))) (node (node (lf 53330676293657) (lf 17046683659) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 981886979388637242) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 7969660049559096819724) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408153) (lf 999900283084193824) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155211) (lf 3195211) (lf 936849888971980842) (lf 1155211)) (node (lf 12550791339) (lf 774704903452196892) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 1008918473160179788) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751456828358694338600) (lf 7674755338759085572108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3424627) (lf 7674737351848366751806) (lf 3422724115)) (node (lf 864788446912544912) (lf 94563637493800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119860928987282) (lf 125358956118106) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007219) (lf 7969849205141493235732) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 1026922976333217803) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044787617948) (lf 7527172396562072010796) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 120410617757850) (lf 1103500666968145956) (lf 120410617757850) (lf 120410617757850)) (node (lf 140204310257855) (lf 7969714100451206758426) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1008911880453079184) (lf 900814488306286616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 7453178237092054122508) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 112710479093893) (lf 3490133) (lf 7674701315354766327856) (lf 112710479093893)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 136353133035596) (lf 6376005711) (lf 6376005711)) (node (lf 16040878251) (lf 6125012668180596998164) (lf 16040878251) (lf 16040878251))) (node (node (lf 1946361877) (lf 3506557) (lf 7969930297422576746566) (lf 1946361877)) (node (lf 20669939732) (lf 1008911876090232872) (lf 20669939732) (lf 20669939732)) (node (lf 48934106488855) (lf 136354743648356) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8560262109091584475156) (lf 7986798679) (lf 7986798679))) (node (node (lf 846763051944411276) (lf 981896874993221643) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 11543429164) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701911) (lf 134705074077790) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 936849887898239002) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 918844280247222296) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 119859653066816) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474425509) (lf 7969714092754625363980) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 972878685588357156) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p38810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124c2d152b1814e0b9a3d3c7a7013d4abe05180af05c545262d591489067027c3d188d310660daa956c79d013d4aae1998370844b089411748dd91f2237436b52a986c20ca2953c33306d54a961cb82d8a54716ac25752a191a620ca94fc0af05cd4a7615c8320a403004404f92010efd200e4518802a537048c0d38320a53316ac23f9148a52f21ac25752958352048a946c18f00b24a32949c0e3251d21264708848a52307cc14c528f8336048a42cc83710b14a361b58137106a228c3e75221a442027a945c03f050a4a260f9821c8f3f1e7c04f528787560cb28a4c09f095e45243ce5285a4be0e7a941c0c905bd4a06386832c849f0ccc127527f8ac213542bb8548a4fb15dc678527b834649e615c8392a4db02bc936527780b6093a93ac0e5030146de167839e8ff346dc3fc527386c60e62938c907104f23e4413526f8f6e1f82400c8d3100149b605182e6a4d700e444d526980724622933c7210659499606982e6a4c721d441b879aa4c30adc17347a180be032414487a0a4bf239c41e478d8f1a21d292ec28905c5496e38892598e72239447c88f6a4af207c3fdc8d90ff549560519210a4a71344294856323b91e463c8887ea4a31bd4388524f920e225647c889491cf23a447347a58f4a027a926c889115e242a43cc8f910f1470e17682fe904b470c412524b83a60ee23a8c6fd0afe1d42924c2ed05f9491e323912c9207241448191d4a48b038491b5243892a02d2920c4a10b3d487e062921ea46b0bb491a523f84a21ffe04f92010ffd1ff647887fca30f00ec8c3523d83d61864119523b91c21fb291cc043022d48de021809f2412047a91ac2fd23660ce2919c905104948c617e8811a3a61c423cbc8110f2d48be3ff881190220b52916c8f30f2d48ae8f782d4a2631b5c39c913111b51e4e3c98750a45317dc8fbc6d723ee22d23d0c03f01091e0e04f87a10f061fb411852278fd6489647987fea42f011490b5223830a056c04f806d24431e744788794a43f017c01b8084a43b21643c6c09f0f1a1e9a90dc7a1013d486604f83f50f42214e47088528fe31fc44518856a42f07ac1175215878a14041fd52138076456a408c8f31021484601c804aa41f0194906c48f0169482e904809e902b205404f47b791c21eda904c7b711c21e8240ac7a322f2045a16bc09f0f4a0b5c3c4c7891029481e01f821c8f6723c43d9520591a61f32901c18d022d1f2647987c8909f23c4427520191e61e7a8ffc3a5072547f63ee81c482a701840a951fb818a012a3dcc7b911a61fba8fcc7df0f5723cc3d551f7920a236a8fac7890fe147ce01b804a844b1fc404f87890f49087e10f8017044905560308154a3e307ac116415581d605528f7c09f101e23c43ce51ed858647ae0f88238a3d31bd43a791e7a2361c3a8f2c019004a08723c9c9030f2623d647a8738a3c7033c17151e180c2055288ec6f52239477e0588392a36746cc41241fb83f607f4376519986b646628eec4f110fe1c4c3c8c79111d9476e2b681b50b65476603c8476a3af04d40b151d58dea46e28d2d1a51049474e472881b91f2206a3c7c8e70f1e20f41cc51d185960e623bec77d10d612aa8e7c6ff07da14128e6c1ab0726472e05985a0a3931c14377877506561c9a8e3c8ad0f2220fc1cd51c583ee009a8e1c7931071470601f8220a37f06fc1cd51bd8b6246ee43c88f9115146e63968750903b20741cd91b78f1e20f28dac9032367241440c51b185fe45ce39c91731039237e46f86d6a35f1f5c43dc8e910f5224e44989050fa546b638087648f871e443e151ab913222bc41551a990ee469e4828892a34b241447151a38e8a0ee28d0c50510ee220e4828882a33f1f5c8cec8e91039466e03c81d102f946660e7807902f9465e15f826289b3134426c83e300222114478877aa32b1a6c8c9c44908dd46462d884cb91ce23a445544c18982029c265518f8eda1c928c6c50d2317133c27741f583ea07cc1a7428383e60a0c1315189819e012a8c3c43300a145161e391448e571dcc39551858216008411147e985aa1fa4478880ea3070d541a7482f91e220ba8c0c77122ff0d643a3517d814e02c40ec404d819a01328bdc85522f3234c3dc5177815a009a8bac5fd11731ce445c917391d223ea0fbc1f503ee1bb28b8c497080545be3808598a2db2e441aa8be4a2d70354217804ca2d303340cd81d6a2cf128405a516581d2137a8b1c19f0b3545863ba872aa2bf1c0c39445b58af616d28aec0cd0336076244dc0cd00950786478889a83b7078405181daa2b710c402751598a6e1caa8abc6ef0e55455637787010e4d454e2e09151892613228a7c0cf009d453606983ab05cd452e254884f229323c4435514785761b028a2c065092e11422dfc5bf0e8d450e0cf81d703b216763bb87468b3316740588598a277124489d5141892210a4202513f892244f62148402a27710a426451398e720e6447b88f9107544de35186dd226b0d743a3513386b61d1a898c90511e944be0fc8262a25b1c442fb88e5116f23e445b512b8e5e159434a912984f2449e39c880b11b223f2892c6dd22471a8c3a351218ac2152288fc4b7097e02d288ec7110e9e446e4719119920a240a88bc6f90a3a1c4a88ac0f302a1444e8879111993a143c65f510f8a2a1484643510d8ac21cbc2bb84d50a8d) (ReplayFast.packedGroup 6 0x14a9aec4fd023d4bce2f592f2a6b7150c2cd535989261682315c62b0c621bb20bac175007a044a94fd29f03ad4d5e184831526ab0f2c1e486ec8fff016c15583330ffd0ec6305840687530ec41d48746a6a712442025351892610bc2644297851a0a5a9a7c7a1051205ec1ad82e8a69b226c0cd934b802a048a9a4c4d10a8d4d1e215804ea68b035c173534388fe22ba9a0c1a701694cfe2e081de8217008408543a7874e1d1a99ec69b0d154cee35c8762a673005402553378bbe1802996c39306ae4cb299ac5610f150b7e15d82dea66702bc0eb5331874a0ae493247c786660aac3e387fd265e002c129532f8666063c09b532d85e60d3a1bbc37701694cae15c81ab259d4ca60d59318a64f1b04992c5e30d154c8e2d784a8a6430f041f952f9834e4be298fc1c500da1f7e91687dea63b08bc00783f4a61f1284987531b893a102a98cc2c722cd4c5e24e8408a62b177c34553138f5a1e62988c49d08054c3e3b092fea61b0bb419b530b88c601b28adc0d122b54c2672b86111cc94c1e2488402a60b16bc0e244c3818e075a148c49109850a3e148828f0e8d49be2d484fd038a49bc08c53038546183c3f4822e8cbf08bc3f587f3108e216445283e707ee143c32f53018a02047a8fec8af23f94bfe16386c0a58313ac08452ad83ea0872952c60b08154a8e01d804aa48b1844236c3c107e90a5e236808885270a5c3a282928eaf0b1c3ab8392a47b21ac25452358ec21682917c69b0e8d488e45c85faa42b1a7414c5121854244828f9c73910820e6a8f4c191115d461624084aaa2ab1db48aa51598542099c890c1e7245e094288ec8db115a16c2482c0e324aa048a480c42d25b123fe07181228f2f1e5c03543278e4219c218fc31f0dca0c9a3f8c7f107e9089602282248f0701143c147938e5a1e4a26cc0b92445135e26b84d88fdb01143f6424f80b6093a47ec47f254523ee15292a491f3017496048f7855e4912479c047247923c6242921491d31cb488e48e18082461208bc187022d237e06791f291b31cc491a48d78e5a47a246ac6ef22b1153e397854e8a971cbc2a545478e5e151a09bc059026d08b6022822c80df015c037425180b6094209cc059027104ee02c813a87ef011c1fb43f5808e0fd2035c05700d510f602e843c87e7011c1f943fb808e0fea1fcc04707f108ce0228232845f01141174231808a08c208fc043023d046602181188237010c08d411d8086047221dc05d087501b602b806c80e3015c038425380b6094a21fc05d087d1d36396874c866f1cc419b454d8e5e15322a4c72f0a91233e3979120867b1cc419e433b8e620cea19cc73106711d3e396874e8ea71cb43a948cd91d2237a443c8e9110d1f0647487c0918f23e4466486591f22192403c8f9100d1f5647c87d48f0323843c048c391c2231a447c8e1111d1f9e47087e68f5b23843d648af91e24ab23bdc8f10ef5217647888ce908723c442e484190862102416c8431059208e42188228fb7210c3ed47c590861f12456c8af115922664578898911322bc444487f915e21fa434c8af10d11f6645787d891772364461486791b2219a41bc8d911751b5e48286d68bb720dc2ed48cb906e235a452c8371195228e41b88a490eb20dc43a484d906e213234bc8a30d2d234e45188d49193228c464489f91a6227a448c8d311211f8e46987e28eff23cc3bf484791e6211a39cc9010e71236e47f8738919b23dc39c48b391fa1ce23c5c8fb0e711b5e46d86d68d2f233434b45db9166176a008c78b00211e1e3c380108f0b1e1400847818f0200423bfc77f00211dee3bd8010a5fb0ccc0c782ab06d54afe02292bea40703840219202a5eb061497a527f8e5e49fa3a8c72d0ea1465e0319196a31f1bbc8c7472b8dde1caa8afc6ef22bd0a0e0318282a2c31bbc8b0513b81a244ea8a9c0d522a5114603284508117017c045408980be0222301c6f10c05098e0318262a25f018c89747238dde1c8a043c05f010d021602f80848c031bc430046098de21822302c6f10c09181e37886068e4b1bbc39247298dde1ca2393c6ef0e4d4456030911482a301840a8414f80c2053a8b8c3c722e1453e01d914ea427034490952fb8ede1d1a97cc2c724854bde34f8746a5eb016406e8159026d4bce2f48026a5e31de43a342c98d760b22977c81f1017236440552ed854a02fc1cb82d2a2471ddc1ac9122a287067c8a1835903ad17162e281da8f9b01643e652eb833e16f40ec52e98b7a076a3e6c13b0f9a094a953c19f0b4120068be85a08f9b20043e64835914620d28f8c2af008a063c95383bb23e11fb6157818f066647c41b883bb8fda238441843b387761cfc1d94863906e218a3e3c8f10f8d4b9e02b80bb04de00b4035411781b6049408b52e585364b8e06482e6a5c3084489652df833602d296ec0a3014e168a3ffc7ff04a54b6e01d9188a5b300ec02747a3881a12ba04fc7a3013d4b5e01b889aa3f700dc8fd52d58076226a969c42d009d4b4606b849101694b3e06b92cd892602d2965c01700954b2615d82e68f5f234c3d752c7872e070a3cec05b246d1df604f877d0f394b1622984c4a58749bc0e352c1878a10fa95fc2a923e14af606b92ba90bf23cc42f52bb80c60ad405a5209813e482408c52b981924ade15b80b4a48b063c02c9244a56b029c05982e2a567)) (q (ReplayFast.packedGroup 6 0xbfaa87c37906a60ee2a86d4732385542e3508608a8d31d0ca3455098866014aa83c6810d0618e2a82c2a30449540e179950186aa0d2aa7fc1a1024553f61e0841107e553ee0f294f9856208baa7bc03729bd21864248860a9eb127c20254f38162029c0ef54f18d6a178c31c54ef8e121d922a9c55323c153b61ab8746a9d7151409d54e9831a038408f54e7808606543d254e5879e1bb2a71c555228953861548232a9bf031402754dd91961aaa9d6d3ad0e2953660ea84bd0b9953561ae817d030203948f046f38ede1bdc37c86f3199a535465b858d29b1536e25e807b08ed535637b86f9199a1b2436386c329aa0d841c48bcd29b615d43b085e329ba537c347873911ea20b48d383370a8e093421b868ca9bf178c36486c726ea1a1c21b824d0a8e46ac19b54dd8ac6321aa6dc76f0de653663598762a9af01e425e8476a9ab1be437986f7199a1dbc3598764a9a7048c194540186a65002a68d4cf1392040c55554cf81fe041c50d54cd91ca22dc2fa416591260592a65c3530e8d53263838762a2ff1ddc8bf54c780720142a62c7050cde1c8a9f4c3dd27d213cc36886d50bf6523417f53e990fa220441b882327d1530e3698300a9831b1c3649476a8db1c241bf946ca4971d1439e924aa97f0674a1054bd8dea1c3a9f7c56927dd52ee3a2817d02f600f404442838bbe4c541418684a973112423a54b78bba5292a5ac5df04ae1a1aa59c5610af6151aa58c35d0d46020c14c54af8d260834167827ca64b01940319324a95b1dd439254ab8f16467417e54a980ca017c23854a78ae20404a3c54a58cca1802a51c26f1c4148061e29200a847508c2d954a18972173aa4fc06500be1a6c23a549d90fe13baa4dc21324915266352874e9d033a54740815b1b65525e472881b2385525617f9493904623bc389549180be018c14c82930d425162a47c5f7291b20dc40f548186b6017c0309480a9173a340ad8daaa91345cc924548791ca521640d9248a9070194030858d0ab952060e9817ca8f7017c00d801300c251eaa3fc52328fb1344278547b821e05fa737ce6f1b4a056c7385479899e1444278547789e251d617f947390462202a38c05f00c205f2a37c013003a0872a36c7710ecd187e30f86eca8d70d6402f801300c600748c09469a6ee0a6aa33c8b3106e17d2a2cc013003a088a741c731118d37d674194591d2e05746fa4e839d063d52a32c2ed2361518e2bd8548a8c31e442784de182be05646f0545f919a2422a2ec0ab01420b8a9e2d3c50f15516e9f284ee9d073a0c0af8dd8a8b305640ad8db4a8af05746ff5455857a07e411c5453856e47aaa28cb1f161a0f6c58342759036231c13a8302a89f07fc10086eca89b1684a25c0a3098d1dee02281e50ef5512630c83f8a88f169c2c4544581920a0404454438df61d3aa20c0d3287f067405a543d81a650ee0cf80b4a873127c2045437856a0b8aa1ac491098950ce15a827f286307cc131542f8ca63122a16c64d0c8e3112481c90311c550ae22c84551b6d493e9278548a8531a3434d8450a84f151421d54258082043aa11c8ad11b54b0601992c0a843018c15f80b4a83f4514a0ec69b0d0d506e06d80e11b4d506607891e0a82f20ec1cd520980864822a0ac76f0ec5504e2f294118e161bb2a07c2a103ce099c128540d891618341fa540b8166029c11c8017009d482e0c3920b023950261a29196a80f0d841268348a80b0a34174c0c901110b8617480a505c1500e8ce883ca8030dcc9ffc2f306914ff60418180a7f70ef499585cea7f3174c2fb53f7899e142c27853f589f613c29f7c4cf27dd48a62e99228a7e715fc3a885b327e322b448553ef8a161d44278887b12114fb63ba874682271bd4929410d82260054086428385820a0a9f5c4a10d814fa618086d30bf54f9e0658088a7cb21fc46d53e38af615842d953e190f222dc2fa86d109dd4f7e2b783df08cd4f761b1833aa7b7020c0a3817ea7b31ddc2e353d78dce18029eac829233a470a9e9c25d2305477628791dca7a3177c34253cf83a60eda9e6c4490ab14f2e45485b0a793051c2ad454b8af6152a9e3c897278b21ec27853c38dea1c4a9e0c2bf07254efe423886ca77b1bc497b53bb837e16da9dcd3b905fd4e5e2b69396a7731b2438953b7894a16c29dac52109e203dc0c08477035a12942db53b38dc615629d8c3550e8d4e3e2b1938ea75f1be438993ada4be0e6a0e5c1d1039602d20b3c10702cd4eae2879398a7530d841cd53a7a4661f4a9d2c25d0d0d4e8e39c86c30e254e8647a82ed24660cf29cfd2590e1d4e7612e8348a7370bb419e5399a4b21c4a3afc75f06954e5e02c8057272b06ec0b25393a4fe225c9c8c8e70e254e3e268854ca71b011442b885323ea486c003822ea717017424388aea713017c06380b4a70f005410e5385a3320d6c05a805f02f94e0e0208222a70348b4428537f833e035496648f180861404478917b023d4df6015804301724de408b937b8f661e529bcc15f00d54dde3788222a6eb178c3424833854a0e5c41953739cce186472b5371806e021a9b7c1a101d6053a9b6c6a308e94dae2a99114a6d3029c2f192fea6cf183435547df85720b8a395c06b0fbe07120eed1610e5607729b2c0bd005e118c03753158d324c529b1c14f02a603cc2ac5361807610cc027535f885e) (q (ReplayFast.packedGroup 6 0x59262858cc8ac8f1b5417e564581ee04cc0bf5643827e05f29dac8e511da21e445693b4ac83041c8e951b3a3664c32b1fc73128c946961b19251234a4c32b1ec87f1179474e8e191d324a158ee38386429a6f34dc48456398a1e149461956378a4258d62928c3ca36b46d43a75633834203ac0a85631840a181ab17c7132bcf239440d88792bcd58b636a84f0aa6754cc38a476986f21da2afdc72d2bf558ae4728714aaa7231c3c588e5233a554c3885629837605a2b13d5f109e1589608383029147198c45153e5a7ca13d2b11d19d060558860838103139957a629195e8ac3f1904472561da8060e7a970c65525c1477626791dcac37467444b56198032088ab0bc6d90e8d58560cc83b8ac270b7414e47698ee21da29f6c6ef27d9584605781deac1f132c38a560da73646cc924560b92061c4ab04c3631799581e2bf85b2ac0b0f748c656038c8618ec3338402ac0321fc47694bcaaf7142c08381bb2af64fda8eec1070df24772affc21b0c0d34de47392509a672b5c0838cae9a5334cc694874b1a6d57f60cc80b4abf7231c4729250a417010c90549c78206041c4e355f986c62362afbc2b505cd57d6472870e93f306d44fc55f389ee57c6a398302abdf06ec0b147698d021da2af6c7010ecd57ae0dd8c0a986b147c290850b186957a628f850b1405578e0f982229a9f578c2d385af1a9d579e27895e58daa0bfa9d0c7312741496692c8714abc735342d58d9aabc314549cc472b81721caa937c18b24dd1ffe0c787fea69f03249a7558989125622a66c647299901ae05f806aa63f02e498f54698e8251a2aefc0cd00a5577606182d8a89b124ca26544788fe511a478c19511e14aae15592aaa6cf122c9b35303847e4c0a98cc05f2631564e34e9592aad700b4ab5547f8ac651fa141c745050553ae0c894eaa6bb06549ae544989165122a17c647285d4c2e05e930aa8830ae4a20537980564de22a5c5610a954f6e1ab93da849f0aac12748fd818223f247dc0bf11f5576e24188f891e70ab447945b58ac216d2ad0c47b2b41565e0d29596ab8b0694aba556f805655baaddc2bb229952d634e94b4ab2303aca7f53f78ad24fda14bc0cb052d045e0218116a5a7033c96948d58ee62352aabc7712b754f4634c93d08aa706942a9536b8c4256428e0c76d2aad46b60d2936aa25f1db48d64869857a44ba406c6991366571402b805d0d1e016c34e8951042609ec406886908ce0f7c4c541f583ea4702aecc6d10a99575e0a3855cabab051cae9c55b0dd60d3aae8c05900b64e6aae7c4a12b9b0b0405a55cb8dca0d22ae4c21304f51e463c89116ab8f074c2e655c58d362612ae1c2f3064157060819478ab7f1bf43a655bd86f21d92addc37f29dd56e6325820d0d264fe2adbc64b041a1a4cadac24727f222dc3fb55b38042005411155b188a24c52ad7c5df0c0950a6a148686ab5b1bac19255ab87820fdaa70c1eb29c1515e3b787669ebf158c2b8856f152d378e6f194571ebd56a651b8a1307be2872ad3c70b0bba18e2ad2c0cf05cd2c161ef83dd160950b6623942d1885154e0798552a633031498c54df806e10c4a6f55a3885e53da9b8c0c526e1475e2b391d6a3cf1bd48f3874cab430f0c22a843aa9eb1894a7a559f81e6155c8f0559d85c20ad414d559b819a5422accc035083a17c41f25597893215542cf55958d3617a42238684948b2914105821114c92916522821314a1564e12e8294ab231b8436d86e703f6563e15b8238ab1b106c231802f017a11f41e0958d29fa2144429884710de0f8c29184a8ab1b106c231802f017a144428b83e3277e12a2ac5c5110a2e147464f558980b2011c27d8191243a53f2ac3c0cf2a1156160298051014e560e00c8402ab031a442fa54cd8dee174ca668710a9f3174c323871111ca22dc46e87330be91f9e30c94f880d7057c03542178f321f9c10b557f82da021aabec56309a213baabdc879115216da98fc02b263d54160f29504aaf31e3c38a55778b724d6aabac55502a155ce37785389bc7057c0ac8de2aae30654280811880d709bc035417782ee1d1aab7c15f017201b2ab6c7ad0f954c7e0af931e9eb300ac05c8f58aad709bc03748a38bba18023c6c58511461ef21d3c3ad074d12b63c684acaad30794116556786ae0542ab2c8230605558e37c8712aac3079411d822caabf1c448e982feaabb07ac112555ba91a17f290bc2a9242d55664819250aa0b08eca8255578e021c8aaaac14705e60d2aa3ec56328f9524ea4991c2aaa71b2417f5551a3ea08caaa7c1ef03da1b5aaa6c85510a645e490d80050231552e2ee8602aa9319cc33885dd0c0d551e8fa822c89b3016426c554590be1faaaa1c5d30be9190640d83028c7b1904370863ca627061c6d24f5982be4c4a6fcd5431eb205746fc554382be05646ee55418dea1d32a9fc4490d0954f6351808308ed54ee1b191d4aa731b8c3758328aa6f0d5c1c95535878a10eaa99c8e52a63206c17e552f84224922a4bd4970e2954b610986930bf94c4e0369313021154ae40e91c2aa5321e445495278ad216ca8c7c701231d544e1ab9512aa4b133c8e755238ac21e4aa56c705065652b2a90c6a10e8d547ea4682fcaa3b08cc3dc811eaa37077c1ad81d8aa3342d430c90d0aa2f0e64a8ac84112194ff61ae93fcaa27051c0bd55119036) (ReplayFast.packedGroup 6 0x51fa3e2c7c511615ede0668180af6b0b0489757b3a8060bfabd8c76d225e1284af657af8932166ab26c4b32c99523e17e8645291d5eb60df89e6af57051cbaf5799ac7a17f2b0dd61b05fd51d60819474985f05ec0be803d021d2816bcc8c2f0a222812bd4c6692381446e389911b0e9d5e9e2968c2aa7271be49c957a58942166abd1c7070ec95e8641d91b6ad5b06fcb568738af3f10dc9c7579d886e11ba3d5c7ab10a15e6e8d38548af3314342938a22aeaf005cbab51bda37a55f2bcbc4a717d15e562858c32af27129c6145791820651d4a3f568785d65a1abc7c30b06915e3634f8600af175d842af57898ac2324abc3c021004a137ab51c1032d455cf6012973caf0b029c2d05783918e241c3a65781918e241c3a9577f81ee05ea8c6c3d923195df62b78c70aef715ac62c572982665ca2bbcc10328fd5b2629496c8aeef1774302577588c216c29d5c6f927555dce2ba8766ad9706fc1cf4c55ad9631528c8d1910e2532360bd817f018e022262acc550ad615846294c5598aa159464654118de21774a084c23981e15ac61153a3a746208c17e86cf0d924e62a31c4d128c530fe61f8a0a99431a7cb7d4c3f8a46149c61f4c2d994214ac6165771994214bc510576d8ad2158c66e4bfd859e0e62519c5690ac62ff2505ca331416147c50f576980c25d72babc021021d5cf601084df2e7958d6baa8348986b58d461a9757143e562c6445635aeda58d4bb4576f8ac23252bb6cc83193e1464611576b81aa4762bb4cc3f0a1a3302bb3c57f0af632dabb2c123063d5d8e24c849b2d355d8624c85a0aebf0d5cba5834b033a05eabaec34b069a018cbaa575b80c2018c1a657598942458ababc52f0a2a14ac501575585f20bec01357539f320e5c7f75751828e0d5cb93574fa56a0ee2ba6c379076d5d2e0bd817f018e077a9d1c8ef27455d261608764ae8f1cf43b2574586925d0e33f86ecae8304248fc81c4ae7f1dc41bc8766ae7b1bc417c85e10dd94f2e2bb93cb22195cee3318728ae73073c1dc5517aa2e1d3aa69c37305e6534ab9bc20b05f956fe2c095beae6b1604aa05733893e100ab98c69f296d5cbe378972d8d3e53b28f3c57f0a2a479ab95c1330a99588eb118808ae5306b40bd572785e60e241a5572585e60e241a457238e5e5b4ab90c8c72e3f20ec1cf571d83765c240b455298a1654a2b8dc69f0c0d5c662bf91daad7b09bc181569b8eda5a6a3b4c3530ed21dc4b5e57178df24e621a8c31906a15c569289713a25a23943699530ae231b24a8f570f91321a4446d570dac3e1c52b85c1b502c55c263eb87db233a1ce436782feae0f52349fc55ef8ada57bab82c4d50a8d59862bd9660ae07084c1088ae498d731ac2b2856118e531ae66e856b18d55c068ce94c2adff084c1088aeaadfb16042bd8cc0adf701fc23b4cbb8dea1be465d4ccf8dee1be466750ed8842107c20c90ecadf31ba41a456f784162cdab7ad48f06055bce179838506912b26b798aa10ad62b22b79c5730ada31cab77d6ef0ad615b454d56f18ae6293ab77cc6f0ae62b1264bcc970aca3172b76c6ef05e65bae38286ec96e313545b856e9add215842b38aa8add332342b68aa68f1f1e3c38856e784223552b72d19129795b8e1798350ad3b0b2cb4e56e189aa3222b6fc8372b715b7634988c6a93b527445e4adb8426084456d56d58ae25b52633c5630ade319ab6dc8d310ad5b6608184f0ad9b208cb6656d78d22516e1ef945aadab158c2b48aba98db158c2b78c6cada71344a2d56d187be4f82b67c58119795b3636482fcad97158c2b7856918c9330e2878cc2ad93040c9ca56c787be4f92b62c01900955b0e36c86db0c715b062808dc0ad7f082c58f56bd86f2572ab5dd47509ed5ae64648856ad6f54146d656b584222bb2b59c57f0e994ea60d693a8a48f174c37b9246ad630d848e856afa91a0c0ab56c841236d5aae3e08130ad53155c37656a5ad4a236ab4cc357028e5a62b53d403060558b6b168300ad4b21fcae056a3a8ea5702b50c13302c55a7e44087c502615a760d6839ead371c043b156818dee5a02045c03f011557561ab95d4a9cb0f34a725565aaca1ce2b4cc55b2d2f1b743a3569586a60bcc1b9834aad271484b48c10727295a3eb479691152615ac55456918ada15cc62a568f8ade15a42b88a98ad1b00fc0434a7997d615cc53c5689917a22fc411887f2d120c02b45c521272958be24785c6a72b5304b17439d8fb621040dd835523060d240998361272a0e7403382cb05315a2636a84f4ad0f081417e568589ba05342ad568384224fe2b40c6470e2159fe410882310fe1ce436684f4acfb0e243848766abcb579427a55298afe54a49fb5649ac9233bab3dc2f32825508e2bf9422acf34394870840f21b1572eae58766acef06640ce834caceb0bcc1c38348ace7460cb38c34903460542b37c8b90bed59b624784c8acd71c0c3215669837606cc5175667ac3e1c4ab32c653151d27e64fc8a7c9877599461d8531145d5996295852f140d598e36391b8899716cc265870eacc315fc65a53918dea4e42b2fc35927d959763b695ecabc31be4af0565b857e59660d18392acaf1bfc89853cb912a4f2ab2ac1332735594e0118019021d594629093b50e29593e01091e0ac9b12ec05a564b8dde1dcc3a35285a50a1c4a929c10324a5)))) (q (q (ReplayFast.packedGroup 6 0x5532018c03108320f042f884eb07cd1f9e30c87f10fcd5af60c39840ac3b00ec8e2427384e65af213ad61d238509ce399827304ea5c7ab5ec8c70f1620ec8ce96bd073d4fc62d893f12371621e16e82db016962162b2878aaf671dbcbd95475ab820bb4a3a55ed8e021d8c16395ecb10703fc8e146bf8e0e1afc3b25881820e470a8c6c56f231961fe2c985cca3af475c8cfd19f2385525607f9494a35f159c268810109e246bc8eb587d876a50f615d943cb0f70e0c1c080b4a4971dbc1c087650576492abd9c58d0b995d361a9974ca97b5eccc1c4903920652f2b09c0772c2561e603080650abd61de1768363103961d637186e501e95da61ab806100c602a4055932d2ed161ce0628088b0e3158c463586f8dd21b8419146338c661bb2611c35b03a6060260acc230ad215bc60a586d8e1618faaf0c56b2bc161ae9e0819d034605f22f0c5e10432180ac34c0e902fd619e0529610b0cb06648f05863830205f40729424b0c3009c0a1975ca23b15fc88e51b586c646d4924585f862a1bb2c2ac2ed30a961760d28178841f083c9245837841660da9e5c5612795616e0ce982503bd61660308063069d528e39f818098e70d8c5fe4c5b98e6327c2b58c5a98e715a42b78c72a0af415ca518fdeac9f593c13158578b3e565c82cc1ab06953f862b48b249c6f3f8482c8e3704d63fba7f0cfe104ce09bc7144fe19c1e09a47f0585586c60ce2c29caef0ade2bc2c28c5690b6d606e0a2981ab09f16842ae584d856a0aec343584ba0d238ec1378ff6b09348b4985c02f2615611e3748600b08b068c8f0538780424e1ac21c119000a22bac20c0db023160fe1e68450a5374a6c192471b8bbe1c6a66ed6fd197215fc66e481d903a0bf2c1ec2c3047160ee24e8404b0730d8c1cd583797fa500c9245835a13a43243a590cc828305042ad575f82865d7ac19c70b22161bb2c18c20b2c1960be1678276b05b082c122582b84164922c14c325304f03bc3765825814a028c1c9510b85ea609238dc71b0d0d442688590e90e964422c12c2f7004d5e9e1628238a2371bd488d4c3fa0ce43a41998f90941730fc50597a7193d49c60a2855e86770d8c8dc9271067531060d38392985b15d469b451f8a3e31046165823810611ca627c6eb0641147e6278cb30a3e33e2620c5250a4231027ded09d20e60e5c7de433786c60cdac10c1031d3d60762bb8a28b03306a418f4bbd977a16045df58158e0a603ac09c0e701d21bb2c08c1032a51603e17b8320b01b06741c952f1a4920d8c8d94f81a90e494238dc69d0bbe180434e9811302a1a741ae86f10e36228c978471b8bbe1a74345849b0d82086c10c98150bbe1a74345849b00ca1a9405280af05760b14163871b089e009c0a284dd0b42156a38dc69d2962131c2ef868b301211442cf802323c2177c34e868b296245141ae864530121bc4c0786690e8e1c6c38e980d30265d9c84f90b5218a40fc7c0906120ea011c23e80c30fff07ac3ff5813987a300c6388c9d17b60f641b19096b01b33dc6268cb11902129cc06580f840a604c6838cf519ca2f94681857b24921becc0758158bbe1a74300869d0bbe1a2c24d98113012086c10c82050d4a1914c0c869d06ba592c0329821303a33946838be519a2492437e9814b0430194c09981d889e0d740e58027303a0514c0fc07702f953560e580b500ee5352c0ec0b50282163c013981b89ba156ac0cc69d3022086cc0bc0a5009560562c0980e999f1c449288cceb0275fe438888e5103649245e98bcd17ce160469b581186ba0a6c14a80772591603e40c8823223223bc3a687111a0d60261ae85df0d3a097434398073012051cae9834d058e1d840d5932cb01b0f6428f90f4b0131bc42ef869d04ba1a1c345849b301a11441e69808b01b601c2ef869d04ba1a2c032868706ba020caff94b1088e0a6c15d821905ce034c013814302f934de69b9540b0171ff43ee580984ba0d74179972528264bfc1a4580784ba50021bbc37506ed601634e917e992f0d7403b82dd053131b66368c96b0070aec3b256f584265bd2c00c50f196d5ffe21b8472affb32bc51f851119a15fee2928531142d278ebfd89e3190d5fee2878529144d278e28e8a1c93bf5fec4f1850d13bd5fee293851116c5556eaad82fcaff31bd4bfbc6f919a55c561099714afeb051c2af57f382460cb418f57eb8b8e173c2c881ca96db5fac5b657f18c92340abf7c6530caa2c2abf6cc930aca3162befc3df2fbd5fae1068b14afd3208cb23579baf3623d2bf3c20d16415f9638187730a6e5f8e3338722afc31dcc29b94a0871b0d5c1c6813f06955f7e1ee8c1cafbb0f7c1ee8c1296e313445b856e189a25b82ba4c38b2e920d22bedc4bd096a02d2b88d7110bed4aa608a92a8afb3051c1a5524da49a141abebc6d50a915f56060877cac171bd4b0557d38ad22c6a9c8c751272224229c9c51527255f4638594d2af9f051cb4a5723a4c612a2b15c5210ad24e8c46397230be258aabbfc1332efd5f361268278af975e6c40c57c9ae7202d2be3c3df07ba306aa47d48f2381493e37e84d50b02493c8dc57c599b6158c64e57c38eda57b4bd8859aaf8301fc0c056b584265ad2bdfc57719a55ef610982cf04f15eee2b481032ac9588e109962304f55ee62b48b76af1315a4bc4547f8ad2158464751a9a352) (q (ReplayFast.packedGroup 6 0xa6c0648086a6d751549b58686b2c70d8cc499838b2c3118c08b595f8502487acaed2db0779656e1638686b2b3126c97f594d8dde651c6575531aa621b4c2fc594b8aaa458ab81c6912e215bde95b863a8237036c08d41ed83ca07b417e56e7994e08445914d49893212843424d45ae065bdc5c24d398da60bf2687c6f10dde19ca505c84f11152716ca585090e861cec3778a27024e04ac50585290a5e27146a48d391aa20cb418683b925b6033c6a280531ab210c42e749c5944e652c50585290a5e03dc6878d59138a033402991fb0dde074ccac832d1b02344c218842d1abb35e4ac68d769ab31bc464c82111639343e06680531a1e3562505c12b01ee1bc4377994d2dce040c5058b23194e0844cad8d5d1ab34b546ac595b8e8664f68fd81809abb1bbc3788ca716460844687d1fb25aa343c6b18431085a3574ac68d5aadcf03dc37886ef327a656419684eb1a922c8c65392d52dcd6536081994cb2b31bbcc9e9957865a35d2c9ed1fb18455f26c4397c8a3ef1a4cc9e4ab983a6172a552d1f70be927164e28ab90a5203fc5525955854608ba6cbd22d2add352e2848d4f1b2e352aca9c84f1089365e2d485af1b2d65462e99466b29f041c5484ab98dde32240838ab89473084c51c594d8dde287c07f8aaeb2972cac3778cd10de2195466359498a522892ca3c103147d27164e28107142d62b601998acb0f31b7405698790b3547be06191eeb28b09741308220b0fb08447c057b1a8da50f4aab56e986f25ec4b2e912f06a61dc4b745745868e46b4ba256e9b0fa5ba2ca1c6b30d0d6506c098026b27f0c8419281a73052048ac9ec2132e214f869f095f4b2771acc31c549ba33a526ac9cc2112e2164de3599556b26b03340ec543d894250f2c99c6b32d3564c622495d6a0b3069482c592f8e0e1acc31d592d8e8a05f2b8ac6f50d265c52c95d69b265644bac94c57b2a81493626786fd0ea215fc285924cae83036c0c39740b24b0f0c21e886107c961ce01b9872a12b19b4c899094a343462c26791a0ad535aa41a74f538d3a09741a683490dd203c4ae2868a9be764947a98df28fd309bc05d87e8b24f1a7c304592582be37cac91c15f02b2374ac90d0990c2240ca627c6e3189d647e27f96bca5930eac9645077b23e400c83b823b2081647ec8f8241047a40b2c8fcfe5047e3f52c8ec77130f61d9ac8dc5c701aa172ab04c571118d3d5e5fd960919a537de7ab815d02b237da7abcddb02be3d5a743ce871b7139fe73f8dacb2334c1cc8bc019009d3a2e6df8e8b02b63a7a742ce8502b63a62743ce9b02b63a1a73fce7f02b63a3a3f3cdb71b5a36e424581e5078210443f34df39be605646eb4f5382ba3d4ac89d91532262d22575cb4104262baac8ad915167e191c5a259158c9e195467d591399fe192c68142178cae33fa016c02d04de085cab5591184720c4c0fd590f81c204e2c86c35b02f9642ea278262b213068c1a29362b20f07e43138238b20b150c0a85903a89e465ac80c70d0ce53c0e0c48f02b1ff0f1424183f4b1fb028c05884c4b1f706940a758f980b601646ea51ef854e47bcaee52c3830e4b0ac7bc18731ea4b0e9619238b1eb04946d958f388c655bcacc98f1909a1e6a9afc0d126bd63be01d8223043a1a8430058ed86ba1a74b25559d8e461cf439f959d05cd63ae066819b03bd63a63b985cea60b030498246038bba198c3015261819e4982c73d74b033605eac72c039021d301606681de9503125c1e3840a914b183ca7d87f3114a197253dd38d07ea27f6004800f044927de2bf89f7037e06ec4e249f793ee06d453d49cd939a30144fe81b5150127364e68acb036628d24e6c1bf03762732c71c2bb2562451a991c41526456386b6d86aab1bf123424085b0b1531a64c5458dd891a1ac2c6dc4490abd5c4e0819510ac5f162cb178558ae235c4c3629710ae275c4c3885395820e15c49ca58d988f612aac6bc73d11454e4628a9390ac03133c287960109e1517ea2f91b8b1ab5a7c27b58d389321142c68c58502721f2444e58cf8d364fb2c66c8232491632e2b388c6b1931dcc29b8722b113143cc4493c2a16f186430790b6b18f1a6ca76520d8332018406a920c8f0b0f0c01a8784a3ff06748ff58c582e20542c61c4552b3163060ca84fd308162fe24494fcb17b11f427f94fcb1770344966c1ab259962e606685ceb16f018c15e80b4b16b120c1e283f2b16703740c28138b163098c1008684b15f03acae25301832a4c02c56c3c108224dee27583e2822f55bc9bd8116b157032c2478469010e006422858a98bbe1a1ac49d8931075629e8e19473a8e64fdabb9c3612ee5629642483e4b147178c9d258a18ad25a2ac4fd51530711d7e37286e3028e4f241ab875eb13b15ac463589b81860e7ac4cc147312f0d5c1a55895886e1a12c49c82731211da637187690ab162461768338a92b14bca4a588f899e1412c46c8b92b01622e39882ed0dad5186a30870eb113239443c918aa73b0d549ce574da74a0974b7c53a58d3a4e92b8fc6352f4d01ae015806aabbb0a9caee52ab831e4aaab5ec1252d795ba63b8974cadab020c9b655c78eee571aaffd6d52dd157b635195fea63306ac98c559386aa564aab5c0bb2ad552e634d94b8a6f302e49bc554d8eda57b22f0c6a10bc1205602188149067062441947f18086) (ReplayFast.packedGroup 6 0x1d243a58dc10b4216942e085b91b5236fc1cb8129038d673e15e8daf00b60adc6d882c51b8a010c14f80c30902673ad09c1930086547490d92372476002c119551d800a001ca8e5a11853e0adc6d681eb29d308cc3dc94e8b41b061cd065a0f84ce0b52c13c0ed304d68366d2818906330c646da5a0b9b762a046dc59cbb39668260678db1085a68246e1823f33b636b2d04c0cd1b5210ac6df812913b1610e437886b0f6e610ad03c42d0c52502c2025a05819e02d2d01c189054a22bad00c05b0556486a95ec2a3055236c495e8daeb3ff4d5489f59fd878e44facfdc3111b5950361fa940d0c1618446e28dad25965e9acfac0c3081e21bcb735149b3ca67d48a48db0b3eb67d46e0942b1b6e033c060847b2b0e012c6df8015264621bc42998bd252a3692cfad42b018211ec2d584a910de214cc5a84fb2b0e36fa8a4c47b0182011c02e990733ea37040c59148b3eb67d4cfcc187030a67de6d295911b4d67d6c83804700ba11ec060879f10be22bc43599f5018266cc6df59f588f6017421991871b565adc6dc99f50b4a014c6db80a3014e4d6cad056b7a62e182c31496b6b20f0a7c15082a3054e36bc6d699071b894a1e11d81e5054611f402380c30942126c6e08dbb00ba4a1c6d4818b0b5622bccfac86b33ca11f4aa3d42b09514a1e23e99e52a8e0f1494383f50c22370acf9c4811b8967c60f88dab33da4b2acf7cdaf1b5636c4149826733dd67b60fe81f91b5e081405380cf1b620a4c13399ed085a370c302997b33df090457359ed804a100ac5dc48931763702aa3d54710ad67aecf48dc5058a189c11c8017113567a6cf599e91b6167ae6db848b1192566c6df94fd10ae47d496d8dab33d60adc9df59eb9b5a0ac430c81e5046567a6066804b019a36dc464848b007636accf48dad2b36014c6df840d086253f46de885110a6030c912886f095612bc6ad85a71b82067c24c98b7281e36bacf4c23b336e186442b91f529f55b066de843100a54efe93283ab1b654a1ec5a88c991924d346d248c989fe14046df8dc1086616f429d465b8782679423e99790cb64a1c2f88db101865ae43088dad058a23241f996c1093636ecb7393bf31855b0606692df016a36940cf96c0919317c41e08851108e630c4648dbab3c709049438db09193215c46499e50cb64a1c24d8db10cba18346e286111b5a0b14429997908fa011c06199e3019a02d40c1819d24360a946da56b9ad720fd2943cdb32b76196e6db83c133ca37149b3860d281a36c442b92db119265ec32d870d250e36cacf3c0c3095d67962078db6b3c701746dd805b1b5e4d9c3408dc4b3c33694cefc3111b6567763068db732f6104ca0696b9ad721972cedc30b1b6567661e18db6b3af01143d3822510c6003c21f555d80b65572ceac23f0476370c6d599bf242636f2cdfc6190916030c9b38dc3230e4b546df8da933661054cdf886eb3a702fc0c599d0b177120c23e8dbb1b7a0194c5d54ddb3a636bca6e9216b3a712740d58d0b057e50841a280cd0aa636a40c38da526de0c74cd5990ab3a3183c11f82a333a2001c11794dda9ba1fcace8c2a3008a673e3d288d30d5567368898b48b3973694ce4c30d1b65671e8b88dbab38b154426f59c3a3c267061ab8180b37f214ccdf83f4a6cf183420b82a708fa66fc1fa885711a64d9acdfc3c11b6d66f611e99bba5b636aacdcc6af288e227c46859b78c320f0424583fa8c474f54c48433f867e0d748cb461f8c46187acd5c35d00ee06027d1c5ab1f452dbe349869116dd3a06294852f193137ce6f98e80a3070d548c14dc79b8e09ac1338dca9b8f371c1348f0c9443588451049e193c203fc0818a5e93c3278408389c0a40750ac7724d5b9ab63bc422e8dbc9ab7118c22a8dba8843030409485af084212bc43787b7240534ee6af8d3b1ab666ac69159b58782503208ec18709fe0472cd9c47d0b5e105425759b180321012cd7c0db102966b6377853cb35713fc4e259578dde655acd4c6ef065a344acd3c4552dce669643698d990be10f2b73c45531b1356637886ef2dce35642878cef04222ceab73c6f10dde142c28a96e6b3472c7c5a0850f1651668624f840aa4c7498c255599fa4121fc49e3c00d07e5460e8c181a306912bfe1949847043d293e26893c70a8d291e52781bf036a291a527caff0366293accec59f309e02d20a7c0f1029d666e11c8328b33317c4612599795b62c0213dc69504f5296e5b0857114b566563488b5e960f56e458350ff883a43facc9c0cf00a53a2e267850f09e1378e6f18e8ab3230cb4191598f8c76644ac27c0ad01520194030984eb31b137cb76598b84d609a4753598986a66162cc3c69d264944d635191348dcb1b943748638b30b4c9c34454bd85da52f2a45c2e729213d360d980ff1d2539f6a458e7c9bd737ac7a6815d1d1948062419200b30713542a4598185e66162cbfc35d28e165f6031806105e6460a6f6c15d1bd93a1e92b92489bf337e4743597b9b5617c46db59798142004c025597780c601841c496e2b2eb214c1fa5973815a02a42d0597180c60184cb7c353069964ee38385e33275587e32a82112c3e4942cb6c35505020ae41a781a3016965ae39b99398caa64e2be4c35d2f910bee2ef802304ba0bec9d293152306126c0a68450b2d3018c0329314b2cf09741aa959332cb))) (q (ReplayFast.packedGroup 6 0x60c0518a531b6a068c6d380590fce450490d885307f2482e2068052a2831f9c1fb8dbd083236a45298db5035637042d5847d018208946d682b105520a8c6e28daf1b62664c20683f91b6e214c43784a90d02356a3f3c11d1b7e08946d680a30fcd294e1fb8dbd083236a423e80c1023a36fc1128dad01460abcd0987e78c2254246e14419844a106208ec225023a10646d4411d87ee36f406087e702390fde1128dad2416370c1fb8db1337a0a446d4959d1b7e294c3de91411b4a04746dc84292a0d0476094811ca2830fdc6d892c92416370c1128dad0146069c96d8db51b56012c15781e500324504117559d87ee36c42179992a5931fcc529c8592a0e482c6e182251b5a103421784291b7e36e46db86112b5613ec27f92c91b810fde9058dc3052236a41128dad030608fc15180bf2b3a103421784291b7e36e46db8611078229ec52984890fe6370442c81a907ee13fc6d251418c1618448a08db8ab3b08946d6920b1b8608fca83c0a325b2482c6e1997b31fa649c59f54fd886202c405180af05c64d14264912331f94b260d48da4a41710c48bdc0a300a5294e04e82251b5a184411849d7817e20be1488da8844b677c6d280a3052236a4112950713ad08961128dc514a6028c6e1882f1b721834ace917a905f08946d28043015e67c411c84210e1618bc6d88db31b8a0a9c1488da9017e294c0c180b11a160c2c1838db526aa1bb41cb88fb101e20bc9c5836f1b761d2c6e092c90aa267fc33d8477228945ee4eb82911b5208946e28da522f610846d880bf2416454a4ebc2251b8a369405180af2b7636e4a7e860b0472005c01289d7009d56ee05799f10c5208e2112ca53014602bc8bd8239044a5c7c30586271b7256766e18da50522012c0298da9007610340948db732f636fc9af83c11b7a11f4b5c559b8162028cac4c42b2597560c027517b81464b2a529d9e114a6182c1488da9014645ec31386291b8a36e4a7e95078252014c2198dbea9fb028c6db82911b525b0424583c10182103c90583f51b6a21540d181ab22f2506c9808dc0a2f708dc08a8dc3084236c412092a31b55294e05180af259608e24ebc2911b5210ccd0384311b7e36dc6dc8dbd023a45ecc5e4225815e08e431380a31b86012c01d977732f6275a0d8cdbf052236a40948da51b6667ec6df82911b5204a46d281a11b4e01640bc80a3009600ec6d58183055e0794a7e8dc332f608f4a83822503622944bbb8a52aa0f028c6df804b052236a40948da50342369c15794fd1b860064058860b0c22102c6dc54fd9b6e014c21684311b7236f40609588a85310948b8540d8a020fe29dfd2ab1b5d482e0c182b30916482c2808dc1034a369ca0d80591029482e3f8920b00b64d760048daf07f6182ca2a52df84fe0b8a964c55128514afe31a99a0a2a7676c6da48c983f2677c21048a185420ab46d88dc501ae125495b4421819e0adc11c842100951f9ecd988750f7910863858da5052236a4d068dc3005200eccbd97771b660c2c6da87e71b6e370c6de841d052236a40608043019e0adc0298421085636e423e83c1281a2144429884734020f946d795071ab510866de8da91b8665e46df84350b5e04a431a8401145e371405a85c9090206942108da68fcf36dc30582911b52033c6e1935f1b7e107c0948053085236e427f811d22f656aa356c0d325bd197e23d865b878610f22c4c2911b5203041f5840d086636fc6db87e733660c4e1e080c108fa011c437887510a60fd430594551b5e016c1569a0d0f4d0a4618982911b7210644648dc30cb636fc6db83c11b664b5444d997b002e0c446d284ff0b125e9ccee8dc48b135ddc59443139b6616246d282911b721064ced8db51192370ccbc80cd25aa226c6d5997b002e0904cf18db11b7a0adc964935f26fe08e41898dc51b7e37043b595a709fe1d2c6654291883223246e180cd052236cc96a80531b5610ac1208db107560c4cace832c85230a442c4d9df08310a4620c80cd052237040cf9979093a4adc6d898b70cbd0a466d285890522182c20c99db1b6a37143a58193019a196c6df84fd0d5a2284a238dbd165f10a4c8b91408d5b234c20c85891b8a1234ced8db50e960acc3564589883267c4b8f42919b8a123420c99db1b6a1d2c15985751b4a064c32d8dbf09fa2cbc1488491337236f2148c48d0832676c6da874b056623246e19979019a4adcc5b86af11a2227ca2385891b7a1694214829125b265ecc9399ee965f1064ced80af33e208e431b876b165d229695f87f310b213fcad544199b5a23246e180cd083237148a98db125b6014c6d5840d047a22928a9c8c91b8608fc066805325aa10346d588a5b2f6229220ccdad1192370c8a98db1047e10646dc935d0cbf36bc96a8dab0526099c57444199192370c11f865b1b7e36dc1e084190c220a8c066804b25aa00a46d5997b03ca197a32dc8c91b8603349af805325aa36f42158dab0cb636e28a9c2bb277d2326d0b8db933d23714add959b1b7e2324244847d1b8236f42189152919336dccf58dad33d23714c8388c929fa5ccc42b465b8cb636dad0bc42d2bbd4d7624f80cd00c652fc1608db5016a4b7c157819f033236946e0941b26ba1eecb99d1f5342e0794116823b2b7736ccadd8db0a6bb4d746df842b009a0064b995a17a5aa36aad0ac0b3015e) (q (ReplayFast.packedGroup 6 0x1e9c6dc8dc11b76218c30fc54511f103b60dc858701d6369c0c799df1b5a016407780ed013a006c08e8d0b0ffe182c315861f1b72370c1fb88a11b5e227c3408dc11b7612242a299d6914302740f58333242e1fac912825287ef047411f83f6913f19fc34086ed0abe45f23ffc1b90b0e03ac6d399df1b5a03bc0768023113e1ffc4688dba8fff008c0dc88a1334236e42c380eb1b4e016404e818f33be36b402280ed01de227c3d38863078a011408e8d0b087e150c8be86ed0cfe1ffa8bec75b0b4522860dc858701d6369c02c809d031e677c6d68045004603b4077889f0f4e218c6e0917d1b76151421f83c5114145f66d388d1808a1a043ffc7ff1b5d227e44f8dc109122286cd08db8913f342ccd08db9113e120c6dd489f8d8219f43ad86ec8b0f006c08e80b7248a02d424a8dbc837303ac6d3818f33be36b404e80d9003604746e288a1016e491405a8dbd0922124c6dc8dc10c321d2c0dc88d131b906e69228dbd092637042478dbb0a8a0254902889f0272161c0ab85a5037245f46d448a19b8a22840758da700b202740c799df1b5a01148ff87a710c61e944698023257a3704a0686190c1e36e46e18a812b1236ec6de85452d6d50363a5809d31b94af68ff8023263636e46d999df1b5a186402280eb1b4e016404e818f0f4a47d407780ed002a342c18a94e104661e0c3768daf03ca67546d58db10bbe6514a1951ff8916121cd0548a18e1603bc0768d0b0bc61bb231bc62f0c6e1bb218ec0d11b7902768ff8dc5257a36e418e809d01b2006c08e8d0b05ee53ac30586270d661ad43198dc301de13746d285a31b824c0447887bd1b762164340940d1b5e105c4508dbca9d70c7414f92bf804208e28ffc2b323fe36d295ec31d22a60c7401182b3257e37128ffd9db06391f4611c86338c5a18ca18ecdad054636c408e801b053e68146d692bd1b7a0aa46d782a31b620abc6da82b11b8a024c14f80d9023a342c2508dc12cf61f448ff839305ee36a41ca83a30cfe16acc14831d31ee36923e8c2b11b8a126c6dd84a11b824af46de82a91b5e0abc6da80d9065e0d146d3854529d61f4443196b7ab4236dab3dc2b10d72371295ec2b11b8a047424a92bc914322841548dac8ebb1d74ba155bb832a0644cfb55ab89ba60caacec1231b49566e24084a51b76356c46183c333494a660c59298ab13109c98354e98562140430c94e8aa0f0aec05a82e7094251b2a73c4810566486aa24c11d02450c4e6dc840d289218646d6831311f951266dc83c108fa10341fa885310de23f2a0dcdb71b720f0423e804700ca1034922811d0932506c6e282911b52033cd0292b725760ae46d68daf1b6a18640c499753401506e24c811d277f0aecd024631a48a18c4cd98db88cbb0bdc077985e8c63103431888fd1b8118c621683c7081a16bc9228d0b33ce12c424084531b8a19f48a2865d0aa236accd0863103ee63ba461d245094a36ec6ad847b095119762168dc3048265e4102840d1b6e65ec32e8db533964ca232ec5af248a129447d8813102e230c43a865d0962182c5408d5aa623127c08e82bb32f26812964c2a3017e079411787eb23ea211c9648dc108fe539c965c05d338d4b2624f931722e2100c3128dbb1b6e0efcc618dc2864f182c3088dc308660c9a961c43101ae014a921c2bb248545ee1568250a2b71fc41f9497581a2014a40ad311003220546e1915b00324b4c6d89907052236a405f83c71b7601746db83c90046342c6de84711ab611ec8bd8dbf0b5e106c254897510da21ac42f88af340656840c28db50a86369c98b967b308945ee1488da9017e67e4b5b91871b55205698883c71b6e20542388d5b1b7a107460d4815a6220344c8b4419823a0a7c15383f7b40a36c20d8c23d047e36ac8a78db0830747d4a70411d8306103408e8db90162028c965418387ee36f40c1847b1b7604746dc81b11b7e0896215917083630fdc6de818308fe37040d58db5035236940cf8da9034a506c92285af02525124961418387ee36f4922818322f610646d481b11b6a069c0d181ab1b4a506c6e08225102a36fc27e811925921ef240ac11d2b3636e2112d3bf07ee36f4922811d1b7208946d68183014604a46df842b25b2664c6d595051b6106c61fb8dbd248a45ec9df84191b5204746dc82251b5a01140c180b101460abc04f87e3102a36940d48dc10b5651240e395890361512605180af072a0e5c1738db0836306a40d88dc0902b08946d6804507ee36f492293bf03060abc90d923b023a36e4119800b2b362054a23c1291b7d4efe1fb8dbd248a04746dc82251b5a02c402e8059012e36ec6d383c70342068c0d28da51b6a3704d0984fd080610ac6df52c990ea23f2922c0c1105d45ee305811d1b720fdc6de82911b5245ec2158db71b7e16bc08e8db915020fdc6de8dbb1ab60f0ccd284a8a2f704746dc80b10811450634093be823b04748bd47e7881e4c8208ec3f71b7a11f408e8da50342369c02c8183044a36b4022819b1b5203040d38db5055e027c44f921b10a606a46e080b1015e10345298dbf09f6511c1fc94490e92182c3608dc4823b0fdc6de847d044a36b40228183023a36fc20c8da901821f9c2808dc1035606946da8da7055e016490d885322f6294e20684331b8649146db47e787ee36f420c8da9018211f41128dad008a) (ReplayFast.packedGroup 6 0x16c02e89b91b5e36ec24c8555016a4b74341963a83730b5c6e08421057a36bc02d809d056e36c44eb80ed1b4a010c1618db503261e9c43185030f4a20d4059811d037236a41cb81930b461d241b7450381ea369c1278db90a861554aed8dba8373108415e8daf00b6027415b8db113ae03b46d28043058636d40c987a710c602cc16b8dc101ea369c1278db9037213fc6df85bd0b0e458c6dd85432bb506e621082b71b62275c0768da5058636d40c982bd1b5e016c04e81b88843140c31084211b89188607a8da701e603c40108d0b0fa1108607a8da701e6093c6dc80ed0046005400d80211a1608e4c1986211b8610849b38db08b0f1264ca5450385ae370400d811d1b7a124c44f431b8036047405b9245016a124c6de42d785ae36b428182c301da36940ca824f1b72140407a8da701e603c404e80d91a16161c91b805b00ba36bc6dd868306361bb22c3c0210b0d140e16b8dad0042140c4eb8db1056e161e450860b0471140e6da8503049e36e406c80ed1b4a065428080f51b4e03c404e9237045a371419187090e962662281c24f1b7203640768da526021ef442c87b705ae36b40ca850100860274281923734024d72281c0f51b4e03cc68589d71b620adcc88860b11410b5e16b8db1049e36e42818dc50c32161c0768da5032a140404e80d91142547491b4587849e36e40768da501b20ad46d787b92601140e16b8db101da36940ca824f1b72140404e80d90576161c116923685af03b46d28195049e36e42808043013a036400a89d7052236a416b8dc5045a0fee90487a7025221646df831d94a6014216bc9d701da36940ca824f1b72140404e861933aa04ea116c05b00ba36bc3408dba8373036491b413ba71a27f41fd40f5837236d407a8db10276093c6dc98bb00b20b5c6d680ed1b4a063407a8db113ae08b430595051b56093c6dc809d01b248dc3c184ff047e36fc8c38dc2837303d40dc8db081eb03d46e2801b023a0aec2c39a0501ea37140768da5031a01641278db90086027423c849b094212543d38dbb1b8236f442c83c50a0267941f9422d9b6204ec1278db9037236d4c5d8db1037236d44eb80f51b8a03b46d2818d00b2093c6dc809d01b248dc280930f1b8106e609d89d701ea371416b8dad01da36940c68059049e36e4021809d00360474116879f0f4a23dc401885f106a140427f8daf1b8236fc0dc80b50d0236ec1e2843f0a864b742cd87490b7a0dbc1cb8da8845b093c6dc801b023a0c7209dc9d701ea371416b8dad01da36940c6824f1b72027406c811d01660b1c1608db51b5e0ccc1168803027612242a18dc10d76168a07ac0f51b62275c28140f581ea02cc1278db905ae36b430c80ed1b4a063406c811d056a0ae46d78db503d6684419994e909fe23cc2818dc11b7e1fac92287c91b7a55dc09d4503849e36e424580ed1b4a063404e805900861e9c42c87a523ea0b5c6d686190f0608cccea800f03ca36c41fa8dab081a453a07ac24f1b72122c16b8dad0c3203b40998da5031a0164021809d01b2006c08e8d0d05ee03d426688a10f4a1e9c91b878323ea2164280850333aa08cc6e08db1001e0794aa792cf07ea1fd46de8417049522861278db901da369406c801b023a02dc92280b51b7a124c2478dc111e236ea16bc02105ae22844eb958f1b61228645088c3057a0b0c15b8daf1b6a200c6d848c385ae4afa450c24f1b72006c08e8479091611f46e28dbd058a227e06880b485af676c16b46e58ec24b7216bc6e51b860b5c92289d71b7a4b0c6d842d78dca370c313824f1b72371424580ed1b4a063402c809d01b248dc27f8dbf05ae561c6d847cfa83636ea16bc0ed1b4a182c6da86e51b86189c6e28043049e36e4245818d013a01643d28835115e1f743e788d30042200c6d7889f065e098c13286b1049e36e424580ed1b4a063402c8043013a0d8c16b489f849e36e40768da500b2063406c809d246e13fc6df85011b82010c3d288350f3e1f24419836b026e36a41ca815725d1200e1278db901da369402c818d01b2027491b84ff1b7e14046e080430f4a20d43cf87c9265e0ccc97e815710660e549748da88f9f063415e82b7339e36bc6d88dbd342a4aaa372cdb50266093c6dc80ed0036047432286e5058a1f3c18ec47908fa0c7405a47cf81da093c09986450dca0b142c3862d0c1636940c680591b72010c04e80d90046005400d811d1a161e943d3809f106a21648bc93011b82128405a831d082e0fd41e28dbb22821d24ad585a28dcb61d437286390dce03d2318da0901a220546de847f1b81093e0768da500860274011824f08f2127424b84911b8236ec6de819500ba49143d388750c62101c20696e71b6d18c612780a7002a1004027424f8046100c3e787bd10ea10341488429085636a46de8db71b7e16bc46186311b62093c98899f28f9f03b46d287cf0fff061c41747cf81da369406c9239052210aca238da8849f03b46d28043013a008c3e782b705720ad46d68db51b5e064c02d824f2436491489e8dbc8f731ee4a7047cf80360474d02424fa4764a94a70422d8f9e20d440187cb247607ac127822d059e4bf2076c0ed0c570054c0b40ed81da187ece48db4837311e424f84a1093636e46e0861f1b7503b6cef8dad008a03ac6d38059013a063c0dc858701da11e424f84a10936))))) (q (q (q (ReplayFast.packedGroup 6 0x68343d389d71b620adca2982390626178417143cb830603d43529979012218f41e5803b03e2009c2f2870b0c710f2e35280f5030618f46dc848b1b8636dc20983c107ea214c02382911b5236acbbb8313119236c44eb8241127a683418ec2a724350c4e07a8dc3036236f4cbd8dab030636e42458db708260f041fa8851244a03446d799ef03ce0adc171826522f506c60c18db901ea370c9b38db13326060c6dc80f51b864d9c6d88417248a0a446d48db706de0c4c4298dc110de506cb738dba830703d46e1831d0922125c6de8dbb030636c40d88401229e36dc238942b2eee65ec20e8c1683630c7407a8dc3092236f40c18db107960a446d4849d1b8216ac67985c9085606c4a058dac87972d1424b8dbb092236f407a8dc30802453ccbd847128565ddc5884183863a125c6dd805d052236a424e8dc1031612446de85ab248a11e41538183127650ac25641838596029c05980f51b8608fc1208dad1b56060c20092d8863b03d46e1997901220c7420c8db1047e09046d68dab007607c401383cb31dd106618e80f51b8665e420c82911b52047406792bb340a4adc6d782b91b5a016c0f58db5008a06c40c484291b7a08cc922923b29cd0c76cbc811d063a36b42c48db1019e4ada2c4c31d1b5a0a446d485891b82676c6da8189072e187c6de84811b7a24f449d91ee8b1365e420c82911b52454c246874b11f61abc42e880e863b65e420c82911b520c746e0818b0c4236d43158db113ae162447d462b863a37043108db50e9665e420c811d019e4aec6d792170fe6232cc6e4621891a03d46e19979052236a408e99d31b620ae4d02431db2f210641488da9063a026c0c481851b6a53746d3431d81ea370c18e8db113ae67442408dbd0c3f10a440a4589808a65e40488813101e48ec9c5822f29f636ec0f18dab078e00ec013431db2f2106408e80cf257668146d782b91b6a485c3f792a10fd6217c048811d0c3e0c743f6858906e10c761ca92170fd648940f583630639187e048811d23e20dac2c4cda7065e47842a185551b76121ccec843e87f70a446d488fb0c3d093e151847d082e1844cf3886f10a648ec98e40f5849e371407a8db9085a0c9ea7a82bd8032014207ac24f1b8a18846d899070a0636f492282911b5203d46d28187008611f418d8dbf08660fecc7a91871b6e36ac20785892436214c15e836f064e36b22c4c05b126636bc11d8dad0c4e51521fdc5031b7a0a446d491491b7603d46d28091023a0fec2808dc10b1201646d395c50aaa670a2c4c2911b5203d46d285031b7a49143108db1320e0c6c6df843308fa061c021921b10a616244e882bd230e36b411d8daa8b13140ccf28dbc87f70a446d480f51b4a140c6de92450c4236c4c83847d030e0feccf2999e87f718846d8990701ea36942818dbd08fa0a446d48187248a0024cf2915a863711f40c38129082a13fc1fd8009333d093e3108db1320e140c6de9245052236a407a8da5030e010c24085891b72093c6df8129336613fcc21424f9b72140c6de831b1b5a675412743fb825210541fd4589885a4b2c21685890a0636f4922848101ea369402186211b62641c1488da9030e10b42d584ad338e140ca158dbc8c5310b4314940b08111886cbc862b0c423712315c5031b7a0a446d4811d262211b46dc91491b751886cc98db70a0636f41488da9085a36e418991490f9e37022c4c8151b81140e218897488db126c9df4421852236a404885ab252a37021fdc18709fe456a1b7c47d081e11b218dc43308fa561c0298051057a36c4052801710ae0a9c11c88d305af182c355424f9b724d9c6e1824f1b5a66fc30c8dab29f648ec40995dd072a499c6d9424fa6ce370c219824f1026214c15ec47d00a601440528db7002e103c1e082390c160fd2127c2911b5223ec8a9422d852236a423e84a11b8267942d599e6837336e40538dad037236ac9438dc526ce370c2c4805283730a8c023924508f2029ccdf8dc5093612846dd8dc100ba0f14cf295bb14f6486c30888531b860fcc27d93611b7d060e6d889d7047207c40fc8dab1b5e09048ac413b88f6669a08fc5df0c0d03d6048944881db1a7414e409d81ae490a048cd0b0046093c6dc80f51b4e03c4079809108f2122c244848308fa37146e08dbb1b7a1554228867d0dda1d6cacb84b912e902464178091023e371411682d71b820c6c15e81b91b5a093c6dc80ed1b4a010c04e80d9002a061c1fd411f802a047c8c48db0823f093c6dc81b91b5a186416b8dc101220c6c15e80ed1b4a0274cea87ff0275024615e81b91b5a093c6dc80ed1b4a0274048836f1b8a1864d098db505720afc6d88daf33aa485c3f98859336e36da048c2bd037236b41278db901da369406c809113ae36c415d82b5023e37146d787bb0c32060a1b7c2bd01da369404e80d9058e0b046da8daf03261e7215ec1b91b5a0b5c6e0824f1b7203b46d2811d09fe36fc15e924513ae0c6c6de8db1016616e415d82b50b3637146d7861929c2551428142bd81da36943ff82bc863b49dc13282e0857b093c6dc80ed1b4a13fc6df8043013a0af46e2822d2436214c0dc8dad049e36e400a831c857b18ac0dc8dad049e36e40768da50086027430c82bd24361e0c91d99d5046636c40f299ba857b093c6dc81b91b5a186435282d71b8203d46d3801b023a) (q (ReplayFast.packedGroup 6 0xfc0bf4bf180ba4802597c78b0d9617d2543c35504ba0becc04967294f71a74b2f4a5381ca0542329c0e503320542326ccdd19f119263248651167d0c6618c8a530ca6193467d4a53afe233fa2c7c58f028127f634d953e91870844461830293af14849cf49d18bd618aa49dd9b509164872499c3450aa523ee0108015044123e601d805091ef1a7412e8355053523ce45b881b298617da478c21105da48c2468d69528020dcc07594550651232e1ef958091931b2c89648c586ba05ea461d48d0bf104b638a812d0f8623b2439c87319752296b719567069122862b88a8690e71bcc66d485d820603fc5564835820603fc553480fab16203c294852f190520be032849928750fe61fc8e391c22099c71648178086011c73b480fab16203c6604815897211da407d58b0a463222401cc690d22337a3ffccdb2ece339a3fac19932691fce0d297ae8fe306948f047ef85e650623f6c6e30dd60c8a3e8d7a70d0d1f3e3bb835b279d1eee38287b9ab220c8a3cec6a309891e2613b92ef05f91e0e35086068cc30d5c330475b8d324cda357c50f0d57133c1ef856f09dd19869e497f520b25d8231ec1ab0b4118c634e825d0d1518ae224933c8c43021406591948c3f5db4bb78c9e8bcb032c04245e180fe11d22c4c6a3304512b637486e1064111b6ac896e288430b1ca1f441981ca631218ec0bf06390fee1ad83b887f30fe482d826b1fe50fe613782691fc50fde0609342863350b4a178c4a85b31b0424d868a8523017c1ab829085ab03241409436856b140477b429180fe6182118c443045b1a6c9ba41b98b7a161a0d8c5150a422fc20c1c40d22e104762dc915081eb07ec11c40918462182c1488091083236c2048c2910462182c0d88db90306371407a8dc332f2024408e81b91b7a125405a8db7058a0b042098dad1b5e4d7c11f8dbf114a56720dcc2910462182c0d88db90306371407a8dc332f2047423e841703720b1405a849b045a36ec43783c532e90a46118860b036236e40c18dc501ea370ccbc80911a16033c0688db11b7a11f420b82b51b5a0a441208dab1b6600ec0f88307004e18cc1df83cd1b6e0fd46dd885333e90a4615a8dad01ea370c0678db101a236f40d88db9082e11f41488da905aa369421099e710e61e2447d831885ab03d46e180cf1b6203446de81b11b72105c23e82310c160b54cf3886f10a60dbc6db42d58462060c6e280d11b7a033c6d880b7014e182c0d88db901ea370c1488da9023a34342d285ab1b820b5415292351b690b560c3841708fa011c16a884f115e00241fa42d5830e105c23e880f10d6231416c82d5095619840df86952bc21fc41fc42b5836236e407a8dc301a236f420b847d019e36c405b80a7014a08c43059979052236a41fb82a307f6093a118c1b11b7203d46e19979052236a415a8dad0c2208c405280a7016e033c06883f71b6236f412782a308fa105c1fdc421262629ea118c1b11b7203d46e182b51b5a18440c18dc532f20a446d4811d03720fec6d841b99b5a06c40c18dc501ea370ccbc811d047e08c405a8495037236f2118c0f51b8608fc0d88db90c22060c6e282911b520b041638daf1b6a08c490b4419836236e40c18dc501ea370ccbc82911b5204741fdc09d057611b46de80b51b76491423e841709420f146e083f50b56214c4379546856b060c6e282911b520b14a2a97a723d668346d780171b56012c02d81b11b72011c07a8dc3016e033c0688db11b7a0a841338241045f11f491541b181ea370c0c18dc5262236c40d883fb1b5609041488da9056a21cc3c488fb1b6a08bc24f99cb08110fee11780f51b86060c6e293111b6206c4052849f052236a48f58dad047e0ad4439878911f60fec6da8da53412102215ac22f01ea370c0c18dc5262236c40d880d11b7a275c20c99a0845f03d46e181831b8a4c446d881b101a236f44eb99790122182c31a8dad054608fc15a8813102e48ec43a822f03c607946d5803b004e10661e38db71b760f2e20e96e6856b0ad46d781831b8a4c446d880f51b8618d46d6823f0546182c0d880d11b7a275c1488da911f60fec16a8db51b4a0994ce58313259236aa189c03b25110ad60c18dc5262236c407a8dc30c6a36b411f82a30c1606c44eb82911b52485c91d881311f60fec6da8da5030e18c4aae41b1830637149888db1093e03d46e19979052236a408e80b5053e0b1416082c71b5a36bc6da823f03d606c4305822f046348ec40988fa83630a446d481831b8a0b1c6da8189058236bc02d93111b6203d46e182c51b5a08fc022829f13ae06c46de88fb101e22bc23d8dbb078e66820c1c0f51b8665e404881830c16183c3068dad1b7206c46de924509020ad46d5803b03e247ac01380a5077e0f1c1188db71b761034cd342b581ea370c0c1860d1b72183c6d6860b056a0294cf68238856b03d46e181830c1618346dc81b11b7a1204922860f1b5a51546d782ad32f20a446d4811d046210342158db71b7e16bc257959b10e6125c3c492b71b620904d074231809e502ccd841b181a22cba0c1c1b11b7a060c6dc848b01ea370c6db841307820fd442b91f5062636b415880d101ea370c11894e1047e08f46d78db11b560ad496f4313879626e40c18db9091603d46e181b11b7a36dc20983c107ea21640688047052236a4a2a8daf055a) (ReplayFast.packedGroup 6 0x58ac5f4567b8a3a525ab39cbdf180e54ec680562b989631348d28bacac47444c67a8cd10a1632bab09cced198e15fc6804f558d224e82782cbe9151e06ec61e4f0383d60aa41284f018d3a17ac12d8686831f063c0c6818703263d520c7cf01030a063c7824f019e063c02b07c35504ba4852b01c571020e5592ad3c6652b4d0f2e06183caabf31f9caf5d38126c9573e03195cea3d301648f444ab881a12aaaf0c42d0811553e2e982112a9d5776b678cf0a90f521c38755dba52a0ca2ae6c039328157261099488a1a715cc2b78a84a16f434c85b9040ab77217408389caab5b662c0484cb39966148c67c55ab8b161572acec765287a1d9aacdd4110471565e1709070ab1f016c150921aab17035c2644e2580b6015c7125257a4ae092aac4c25d315155fe349869116d555ee108952f0c965c1aabbc35d15ad559e384858d28ad5576224822caab70e3c35f554f8c9617e2a74c13329d1552e37d857b2371551e40d94eaaa8b1c8c2849148aa7f079c6e351af836a148c8d75537834a054a8d5d1ab0a9554460819148a50b0e7c942883b0d925442a9ac6b326e90ce61b18338aa431b4c30d551d8dee193c388550d8cca552aa82c36324bd53ae454883b037e53ac8df54fb9ffe41cc11d903ca9f3090493954f586ba2a3aa75d7730b6553a6c49839aa9cf29fc07f89faa9bb126c22854d980be0a4aa66c2c70725497e1cd925f24a1530e11c9455056e0a4a510d621144203fc558549997721a445ef544ba8960c0aa32c8732abd467e09a8107233d518e35b9374a8a304d4be591c2867304d42b38338a89729d40838bc8a7730e6c41d883d1036239c9dc5149aa1a51f2798c571020e5c248a44f0f9e623c3c2f88f28a8934464a2154478dd2407aa1fc571020e5192a1dccb10ad233daa1bc1b3297950be9af847698eb31d455192bd18b9467e8cf9148a85b2f140838a729f673b247d981251e4d50ae34186eca84f0abc155902aa83728c44fd81bb1395503667a95eb15ad502e10295f8a81358bc8a953fb82b260e29f8cacf194a5a4467f53e18df230ca9e7ccdd19d145062f19140a3df1a448f7517981aa45e2468c2f711a1093e11f824e8637030418d53c38dfa5aca527c563149d3d4e1aa8f52a77f0d6cb9c538d8caa61f299fc19f267d4da61ad9612a6cf1a7c23b41678ae2059a9b0c4832a69197e22a865ea6bb035c8934ab98eee2ae23f3c47d0fcd4d0e2d2887285bf035c16f52b980be4ae2999c5e3325d4cbe0549878a65b049cc60532789f662fa961c1593165007e00f92c29b531dbc6d4465382d6194a98ec05731f105560d08154a6271264c2b531186ae6182980c2f730514bf6397962aa5df1c0cb0152e98ae255ea96fc6f729f120ce05f8832a5971a4cae452c98d26588a961c0132ed12816af48a04a57f158ca3152bd8ae25a4a95bc77729b11e363c69840a5571a14345849f2b994a96063957e8fe715543f951c580824712950c1a3284149be094926e8f2f02ec3cb5287882666d293bc6e32b59499e34f84b908dd4916218953c8beb174c323850f0be9490e2b583df0a424f8291fc52f2c1e476a91cc5b10a8e1294bce52378afe4fc291ac6a329d948762f6866c876b1dc41da52178c8e1a4c9cf45f58bea462a8a8d1510926028c2d04801833e2002900c2f32f551f3e3bb835b27f61f3a8ffc567026a5e6a8fcc5dd2e3547c6c31829ca3df15bcb6851d58d464ec28bec6f12a4145e624a84208beb58f42fa47918ae204043c88e8aa2b3621c1dc5153b23613142e35149820e15c40b144ed89da5332222c44508e9449e24a84c88fd308ec3f4427d80d215cc893827ca2831acc9ba868d0d3a21a2645cc8b0a5228a260fc68b0d0a280e16086c08a33280c28c97fa9407280c28e8529183d280e500850f1405371e02d923e9b4f369c6e38dc8a27b034c0ef512d907649ca101c2610405416eb5793f8a03f0c8c19282c301e93f8e815833320653c662e988ca876b0ed43b34f0b86f20ed4b9f411f8d32047a73bc2111b8538e623e84aa9c2300bc1f198f100d9370e4598739106e208c6e14dc58d26084c45b881b1b8734e42fb4dc18ba21b14a4c86869b7f18ac37398da9b7b521c9e14dbb921a46e249dc047127536de28a95629b6b142c3554db186c61d426d7ceb51f363844789901f2046116408b410f9b6e1d046d782c703561d846d88db506b6060407284a125ba1554993810f284a005cb0994089b735f1c61483db18b136de6d782c703561d846d88db506b612841b985530c7a1ddc987870b26d21bb418280cf077936d616381ab0ec236c42508393028e168a6d9c47708a136c60be990d2a6d36be3b081ab058e1284994942100c264349964dad82564b026d5c2ed2ab518862ef862b0d3e047ca5c803f050a18826d4c7070b221af43b14d0b8c8e1bdc91843b58ee20edc1da943d0ec90ce68ea8907104e2254beb83388cb7121c32d4b05960a342c5884da780ce371c785826f1e3109a6033826920ad36969aa84029a1b02949994d0ba8a22c141ec8b08960b2c14a28488f88fa136213fc7772995026e13f8312812b14cc445888f109e1f841f9809b012a0712505c4890b5213ec1f98a0b0a65330624784508b0b12142d48584997704ac98291f92581327e2429426991302c4a25403d82fa00f40bd4c838082))) (q (ReplayFast.packedGroup 6 0x30e42b18c4516ca1a4c10991c71b8517d634d9534887330e43b686ef226a2fa45478a090366467a1e7cc2918962eb461c8a090a52544219fc50f18650cd6351808305350cc637b82ed246217cc96f4317983630a461c8c4507be5f7c18b8331067e1c0437799330bc6154c0d294190dd90c5e18b86dd0dc61b9c37583310eda0cd41e799330d6654d48a0989326aa127497743cf983630a462283310d6230e2198c3310ce664ec999914522810cc660d83192fbe0cc46108c2b184e1bdc2b288ca866b1b8cc1f976926750cc62b783192fbe31141ef91c732a2312218bc331228a0cd4bb18451079e0c5c21c8c1a862f1bbc38086ed0d6659ac18b912e887330a461c97df188a0f7c19fcc4931761424abe887d106e550c3258b0a866b306c1989145066a19ccc9d43359872159418c97df238e23d42b297df189631246228db90bea30ca198c331066a306c19f876d087230e4bef833f0aca31143588b61184e471c4598837160d1ac62b297df07be471cc5d85092da5185e35c969a88731bbc34e868b0e8e17441ae8c1b1872434cbef8c29238e13445d68c4918660bb4b2b43358662306c19f833518710cfe2f186b30d190cd62b297df238e0c643358c4511ea15943a491c709a20f7c8328ba51f0e43cc21c833f06660cd486d87610d1a43f42e885e9055a2a94c1d90f10c2e1ac4c7f433f87be2ebc5d585f517450cc6126833f06621bbc3b68701225e5974a2786bb0cf215d4131874706ba306c61c90d32fbe2a3c5d091c709a247fc5d64331867e2e9c8e388b90662304c60e8c0f16be305c60c86f70ac6485c2878c1086630cfc61c8331174f1c1c35997472a690cc62b297df238e0c643358c45066223d66158c270dee496a198c4d107be436c1988f868d635b6c3584331a38e2eb46258c4906621bdc2e98aa49173306c45c8c390d3a54d412688f49173306c61c869d2a6a53d4bef866b063231142b2869d2a6a471c45c8c2b184e1bdc465d1c724b522e62b2869d07be36345d287470eaa1a142e888b911950cfe126833f183630e4bef85731f9e2eb247ad7df0ae623d45d0cfcf174123d6bef8573238e134408396c70632311c62186f711e90cfe15f833f0e821a74384990a974b43ec87985451f0d23d66188c470a1e518219fc2bf067e098cc5881ff0ec21acc3ae86ef17490cfe12d88f50dde1db419f48f591ea1b6c34287610d662e9618c866b1b26350c6d08d8d0a8a30dcbee8c2091eb096c1b0824d067e1dbc62a8c1b238e5f7c47a9233261a2ea45d08ba5174e4bf45d757df8d22311219fc747067e2a3ab7cc25d2df218c2bcac683069d4a0ec269282a38f1cb48e38c4ca61f4c3c1a298daa61f1a6c224862b0d12178c987573fa79a64c437398f6a81312842d051c7a38e1424b9f9409187a5e5461451c79852471cbef58f7889218acc84855cafbf1cd436786cd151e041ca3b569998565f7c62354098ede1634c6e86e3279a5022aead5d72d3219ecaea58f5a5e61bb28e3d73f2ea2471ac78c58d0ede59f2c6ec58d290645e4a0a58c58d025052c61d94f185550562c69414b183232cb1e86aaae7f1cbc61c47698ed25cfac5fc6b3299161a62c6876f0b95551e08185232a8e0bfa8e3c73117590f368e385b684b309640419869079a4db2c34c3572622009c1a29868b0cb61940c058bb8cde47020b5c19902d6075ac59c70b0815626634e960f04ba18c434486e923060272afbc0d32bed609ec138122b127178c34e868d10d259aac46c3c107c5621626793c4a19b42cc81e86192199524e0819492b0fb1a74343587986b261d634e8746b0c31bc4350917eb0bf57ec51d58578a6e4722aa5c3612a9555561ab9554b0870d84c4c582988fa0fcac11c54308a1607e3979884b02f174c46157fb86ba020c351829cafe30d74350964aaf471dbcbd152438d22490abf7c6910ba662329d7c50f275d58ee2f186b32c755f5e4fe86e727995f2e0e7981eaf8f1bacad3979d84c20d3ab3fc2f327a50d1e376834732153c2e1a983792eb63c2aafec6850d160b04c8555f39fca1c847f753e5acfe0bfc36786d527c9441e39b95f29cfb06043a284769ba3374473e4dfd9bfa05740ad8e9c9bfb02440ac8dfca20b1cfc0bd4fcf826a4e826f5c0612bf937466f5815f02b23742703cfcf1cd24df477c46599b02085e10b97ef188a196459f42179896085c5a4426784ce381a87fc41321fd43e687c9105081e441abb7c62d11f15db6231802f081e0f041b7995307c957aeaf5836ea2b748b49b24009b33e00248ad4ddf80ae01746ef57698aa21264c1f5761914a4782ba1c135249d5ce62878cb0ae672e4c1678c0cae0f0b3c5c856f180b6015c02e8e26a4330f0490c55f989fe57e290cc04709164862b73c4eb14154eae9d5859a87cf13ac01983e6a533030494c56e38ede1afab68c6ed2b4f137426d80268c5f00ec11185dd31dd18b601d804b014a47ac0f8862f0c4e18b4c77462fab4e18a431755a78076012c05291eb03e2569c111462f8076012c05291eb03e218bcc7756cf8d462052419c05d10654eae2d1876f0ec92a565498aa1152a3d7c9d54b278a1e148459344af890212bab60c03b04455ae6334875aad6f173c0cf85c6a8c7177ca318c1ea2f31dbca2b85cb22f2171ab59c63109364e92b49c03f04455a462b596f0ac57) (q (ReplayFast.packedGroup 6 0x58e386816332252a263b78c1482c765e40b18dbd151236a40e58cc70df21c2c386821722a628dc66f9253194936f666386f91b7a28dc8528ca49b7b2cfc3868d010df21c2c51b851d222e238c88c88831b7a337c26a85812c1659cc283836105e60454cc84dbd980e28dc88b88ef108214746808dbd06ae55540a383612c1615d4b428ca5185e06b49d74dbd980e34045ef94f91b79454e2c697b328ae0e4488f51418b1643f6226855882c7058c67650fb85e60d5cb93838911c356441944237846e61b20b1c163198e1be44708bdf146e350c65250a59a86494c5ef97cf19bd2386179835711c25c9cc4b8d0106c24e42470c133028e4e4c66f47d78ad615a462b416399da2b3c2b690a511c24a04b4a8133146e14bc07f81b502c65aac3eb48e1b22a1c2c85282f311c20dcc3dc969491c32b3c59f8c07037628dc0ed852f01fe3a5494288e104823e5a879d6a12a0142966768acf17be0bb466386f92149434e1be80b4a14b525451b506586aa5d327e7d2e116153c1609297409dcf113c3424db586ba364e041817c9a8714a4a494c478af6548a621c77703a60fea61bc24d1b8130c62b795fa8f9f074ca4087cf15712a0e5418c448d6f1ad435b80b4984f1ad4a78849726e92d7e5af937498430a640fb9692983b1a4cb56416582ca153260cc58d28d9305e176955e982b45e43b14161a92e05849d6476b8e0e1acc3b54c13814e02c40eb4c11827e621a3efc7df076d303e6078c1108b2115471e4c11a14a118c71f4c0f9c8242ec22e90a6975f61148f0859328ad2eae384924a975361940bf4ba58ece5d643b24ba386fe0fea5d0c35705e60e241c697d92f852d9e1028b6381ee2342548c2f307125c9cac8999095130e3cb7149ff8e0245e4b4d45f5889217d2468d3fd2d3a5fea19ac35d06690f3e972829486635644c73416982d20f3c1bc833132e20cacb744331866230a23b4c7690e125a54a3688d10b2605423b4c58d0ed10f3e6148be906621db4377816913fe2a445448c45151e30f45b18a8323aa0f3a5b1c107238e236c43f93f718652a464ff83310eda1bbc0b48c45151e15c40838a9123aa2d94619821314122a96af895c0952327fc0b48331188a36e46198a8f020e1db4b3e8a09021a06cc2888ee70b7a3a6252dc1b3073d27fe198876d0dde05a48e389ff318e305462283cf1746306a4ffc16906ae0cc4b25875f87125c9433c912e8d5f0f7c4ff466b8f725c9a198c3310cd6312c54792bd187919ae6198169066231141ab875f0cd61abc541475f8ad230f2335c331186a312c37c866a8d5f0974b9243cf8d22306a198c169188a1d7c19883cf06aa2a0c52d86af1865296e2b88a5b152259948fb4a838d262d92357c355238e1abc5488b670426580a1e7c69b0ede1d1c36e8a83079e30cc62591dd151d2a0e2c693cc8d5f1be4287866ba38e4e62198c75f0d5e31143b781690cd62a942848c3306620d545d043318ede19ac2c698bf0ebe1abc198466b8ebe1abc6228169238e30cc2678b6306aa2a0c33588db2d3221fcc6184f48cd7133c28786af0cd6306a3afc76f02d20d5c3af98c70dbe1b64c2c838d2e925f6c29f876f2fd51d7e0b48357174a16343af81472bae6314ae94ba5986605a41ab8b6396c631140b483310d66628c5d0850f18952e8654184cf238e19acb8b8c1c8cd7471ca2d4331988a471c18c866b1b72363497d868f0d3a236c8ba887f04260cc25b1c5630ade304a5b0d8cd117d2d7e8b8864295071a4ccca46af8ae215bc5414383a7665052198cb6716be1abc5b1416982d230a218bc1b301fe54aa0b4c31706622e840b48383175a30f42b48b608707520c1c1416997422eb418b8ba517562a246228c3d1e0a2ea45f48a8f0d46041c61993f725d2220425287db02d211240338472951315c42b48a8897572e945d08bad06621db43779135188a30f45d4cb650d2615a48e395c8974f11242ae4ba586621c0418b858d28ae0d845d0876d0dde2eb45f48a0918662e94547913516ca60dc5854ba58ae251d25d0cbad174230a25d1cc3d0f1621ec6da8c329743306c2b78b61986651d450443318662312a47ac6a323010cfe04193fd2a7a5b54906817e8663311418b8c2906621dc419f85750b1a16542cb8c3d2c6e30cc2b486f906fe085c4bd91c7273e132c34981ad16ca0d648ac433fa8da0cc661488f5188a0c5c19885750b1a30cc26786f9042e30f42b49637238e1c3c9cf84cb0d1e1a4c7828b6506ba020c9da4331a7c2085c6148317175a311447a833f187a15a4b1b91c7273e1a3c22493cd2a6a13341988c48960f0e6412682cb29610cfe19f876f17d225ec384941528ae0d8416383912fb65ecc0d693ad317e0c62552c58d154923d647a8c28954b63748a986e32c5d23d662291c71836312cbef856f0f1621ec3578c3291971a8cb2f43838e021634aa6965d256e0e0cc8e97db2ec656acae393628d8f15bc1ef92430d8a1b1ca4e9580914347bcafa487daa5e5234adc443986ba020cb6a817f086e5caa1e7c56311410c5e6148439079e0c5c43e8c4491730d6cc67487d98722eb443e8b650ac62824176810304260c04410887f2b8230ca43ec76d0dde0d64351913525f62a3c61e91af14111ac634d9942887330a41e787010eda10e43228bad187255140818a0888730f3c18b8bad0872) (ReplayFast.packedGroup 6 0x1abc50357838d262e1ab3cc4bf0b9d19d62f5867485cb6134172566d8d26299a8bbd66d08e94356b3c917721ae105486a51778822106c86f4675a5e619d40319742a0c7418c802826b1c854406657856319c943fe87f97c321aa107486f50ffa1c65f2c87350f9afbe33fa87bce4d21ce118c86d50f5814a029c3604675a5e619fc33a80ab22ed43be3969782a1db43bc876910121ee105487850efa1de43e2561cac30d221a4c5b450efa1fe43d420b90eea203106c2089100afd70f1c1fe8c1eafbf1a4463f4c57b2ca0a52561cb750d2a315a557cac3192a159c55757dd8d364cf4ba38684afb312e434d84769e4f04a479357cb881e436abe1c4170826435abdfc7730e4d5ef65098691146d31962b68c64a4fb31c42908c5899c349f467057b784c65d628bbc5e92e8645dc3605799888e4cf2bc5c4990d115e16c39817c99675e2c2ad4a439966290abbec73117c15deeabf8b890d2a31da9e7d77b13d133763498cfe8c9b337432693cf0aee3352bbdc693146d5dc684890530476408a7a1cf43081e3d1a901c69b2eb13b8e22393149ab7356c9018ee2aecf564418f575baeb628c2baed17128724f42badc4a7142542e6bad860f0c2242e2badd0370c1a410abacc2d90d0d5d368b8862527a15d262258684ae8f0b041315745ae86451c16c85e922ed5d0e343868900ca4bcaba0c0a5015e0762b9cc4930b951ffe6688ce50b02341a263c4c70ffd2b0e2b8856315851ffe65f8cf70b021ffa263d7672f7e1ffa06ac0d5098d5cae1ee97992c095c5e3fb824a8f8b1f1409856f99926159c55656e98e126372b71c2e92fd92aee2b585650ae62aeab6dca5f0ae62da2261d6b709855b4e0e5803c9b7b1c24a0a4c8f9b7a323c2b38aaaad8f2b3c09a8cde9533159c2b28a98a7f761549fd91c2ad571a44afd569d897254f2597c71111ca239c45b8b2e8da31b4427a4439a8fa03dc21c56998ad6496aa3fcca90a1e332a54ac7371529326664c947f0ac6335ab49ccd70ace2b12b48c56f19014e569ca8a9eaa931a7caa49926ad1b0d740419650ad0b23ac3fd82cf0416092a5acc1b516b159ce0d989c8acd70b3c5bf5669a7fa599ebfd95f7066959962a090caacc3014ca7b94c72f6d4ba600b805090bb56ec42e8a1c980334349c44a9781823c124fcd2e9152d272653f81bf158d05264e4966913f2300200dc01b02911b1e29086c68ebf1d143af565f86b25f2a257c0c3095d232636188c8a6470304991565786aa5be299fc0d5267d4ea63b793a89bbf01646ef52398ac248e2b28c5692ca158de1a297448fd30a8c3f447bb86561eeaa2fc72d28bd0e762b6839c97e3011c5f848f18caa23c24ebc56913ad58d602f996cac5f0644c6853378d3e4cda464c733119109a616582688b0b062c2c243f783160fdab05c69d32cd4c8e23e93228f0b01743c254898e62522238dc69d0e3557d634997bcabbb5d6cb1a49c994fa27240df8ac4abaf072c0bd4a0d87ba0f6c50655d3995215a467855c98ac215b455e55ab8a12173cb114c99a8fe3262ac0d2d532b955f695d83489d1728747458a26aac715a459b545b8e7a1cfc14a42e98ac6516a144c28905d15516652865516412a567af8a950ae6159c62952e98ac22a6254ac7351ebe4ba454a5543820e3a2a528ca510ae62c42a89c573159d5146a288aad0ada3272a28c5690ae22b1a9b1d51318b215cc556533bacc24cea999c1a9034e1d9a661d7710a42330a82cc14b266615743759058a667052c2af4f4fae722f3a0a4c35500460054b1a975d04aa052405a4e7fb0ba166a6f6ce7f324637b47a74c6798ce315c2b28c8e976f2f042b78bb698df51449b147d78fae4ccc6375363a6c62aaa9ccce812731317663d856f19512ac662e8ab10ade2a8a62ec5710ae6317253cca790ae215bc53b4a4bad222c3c2b68a4aa8a315c42b78a9aa89f51442b8944ea75f4ebc14a552ba5ba1732a91c10d0121544e2b8856f153d45f61ae917ca637668498d8762a8075154a015511a85a0c0aa7ccb210c9e32aaa7ac7092bb651b2a66d88703aa0d641dc549d81de0c8aa4ac03f00820602a49c20b16ed52363bb9132a8c35184bbd8c9ca8c315a4bbe545b8ade31a2a28cb0d0ae62932a27c56f1495500e11c82b705294ed659c856916412c9e05280b3098d058e0b186450eb52c665938b188fa351543e84bf98e622f220d8c1b117f2143c5fa53b3834653329d7d68d05314eb647c8608a7531c241c885930ecd445e88b994919094e7e07b9178992315842b48c90a2f345e4aaa5399945e148450d53918d226272110c025003208829b1c57318ad2ccec158b32a6831fb407a533babba335a999c56f19314bf6c588688a5df1b9c2ac52e98aca2a9a972c0a32f094b863868540a5bf1004251463787fe137c31b4b199632145458e5285871e02d2925c385070e02d2921c321064a0e149a04a6d94da16045375217852a5a4c14c51ff8ade5b22645d739191547762b896c882c7058c32a8b2b13b214748ee8b208673160419c51ef8de65fe28eec4cf02061be4ab188e510f213cc2f89666a35f606c6175179a752544a8bad46d0942555a8acc4d50f2109f634a827c8f23159ca28416382c6331c5678a370f2232928a9c5672e85445e28e850f143542962b891dc9b7b15c42b18abc9b53492460ad40324e5)))) (q (q (ReplayFast.packedGroup 6 0x2c3e2f49798961b0284a6641658ace059249dc413127504ee1e1813a95eb0dfca7a4aef8e1243ea12cc06304b12a6e987973e94a302cca314a4b8dfa48da3ebc0c92c691da63eb955714960aec8ba81630ed20d6c528869d15365ec40e4938900c60a6a54dd55705761dc41bf917528da65fcbe481a511be49a40bc4a518fae292caab82bb23c5292e3eb81630ed20dfc3b893bf2aae0fec0e49979327526d658c92588ed3047c3b489b50d7e2a6c525980714a2496c37c8b2a95371f5c54d8768936b1f5caab8769023e26d4c03993929321acc10882ed1a16645254dc3590d3a662c031801318ad26d63eb8769023e26d4b77980715362bbc361939924b12bbe92d873117bd2a6ebf6946d0aea2b3c91f97bc936b26d4cc54a518e622bda4f7c5250e1d275e12e8f532b951da608f87692ef664e4479d1f715d11da63eb811f0ed223cc59f811f2ef65bbc5ef948904162e22479d46d2aae1c24386835328025a54b1b9399021a534429e8d308ed3047cbbd876911e62bd4528873124b61be459448f38ed2047c3eb870d0ee20dfc384956711e662c43368bdf17125b1c1058f688ed31f5c1bc876911e71accbd1450f94e22f045e5850f0e1d1f5e0b188f30fae274cc9c8b4a93a71a4464048f38fae047c68047d793a623cc37a872d023e1f5ccb389ef161a275c58749ef823e659c37a872d2d321cb492888e533665aaccb58b1c8faf23cc08f87d719da31dc37a8ca50a4257ecb098cc723221184c4449d398de2a6c34e959311ee4da402f807d176e0ddcb5986e925e6050c9e948f3823e3044633996718de1bd454d8b6f161a23cc5778d4313a523ce92888e5271a084447989ee96df601436e869d26d2494447388e50e5a66cc5b782db228266dabefcc772bf615bc6524c6798de2a6c08f869d300a4da436e8b6f05b64504633996ea28352048a097de982331bc6088a9ab36f64e4c0f8b1a98235204c0286df0db63042587cbb5271a2c3acd9c56f3365659e34899670d7d66d631896b308a15896b47869124fa2a7c3878c5898df047c637962510ba587acd9c691118d31be08f8c6f32df1bd4396925b2f7a5b246525967a71a2ee2b12c6bf2c492c365d8938d16195896c9c944f2bf5304634e93692b2623dcb599635176f0974b2b996f20ca126c6084b6f8d3a0d648fd829c95db1a7412e93a523061adcbac4add8ce6360254dc11f15362b745b7816323ee64e45764b1f8d2264e256ec16324a223943968a9b023e5c5458f8ae715b92c7ebbd993896231a44561961f020e297254dc11f1a02047c5c4816324a2239440d811f16222a6cbbd95fb18ce5f3cc158bb695374944472881b0dea1cb4637925b15861a5454d820b2c4923ce08188f295bb2b7456f856f118d2c465888b1f0ade659acd8c361312d669ea6889e12dba2392cd2c2c707715c961ab9724b2db082c7f2557986c20b2cabc48e185e623841a55403b2da500ab9cd7390b9d62563529894b3430cb4865599f8d2a31a2ccacbb927f62a7ac0cc5a10c7a6062cc8c4cf3115477e05991dea88f1b9ca235691ad2232c2c07d80f252a0c7a11ac2352eb1662e3bb837f2aae45d49d494cd32750ed61bf8709076965ee59c856b1625579e34a95fa8e1f041ca6095e70e1d460635086f1230165d622489fd183e65c624a846eb2db515411a83ceaf1f01dc03e86b71dcd55fea2a978e95cf55fc57359678dea1cb4928925b11ca2b9cb6e869115b95c6628b971895cf2b9c34a8b108f1b06543c658e7b1ce2d4aca7c709329d5ee6bdc8b8695cb2b942b48adeae0f5c1c5a459658e622f12caed1fb0a0611c2a45c0a10156522aca8c6b3315150be3a291fb285d0e3e2dc97db071e515aca7c39102420ca2ca5d1fb25b60a62913cb2726893c0e9138f02b29314f421a594598fe01a45c84b5f8bc62d7ab83d70718150b261c5825f0591650e22180b4b2832a04cd08688b2771aec35c80b4851300fc144592f81f21e02c8dcc590d2a2ddac73c69517711afec738b3e87031dc41c086beb22b31f43488cfab21b0934c85c43726295d36332974cb2130834b375907a23e173ab24d649194d1d5622498db0aba1b9c3aa89fcb1ff1a4462c58f98dce1a12bf7c3df2fdd63de3488bb8b1cf1a4458958d195d21a5458958cfa56a6812141c44905056336c4e8b90ad2727a434a8a12ab935724b495783af0633b2c62d4e508e9013e050804e9f7b18f47de58c38d161a1435d94309d0b1c2419192950ecd37de6fb8e85012162fe653852319dd62ee34386890bd21142c58c153034606943b3589d8d2a31fac49d3d302e223dabf6cced0d2231c2badd75b14113a96ad68ea4aecf5d9c1a54b6f96de5fb2773d74300c64bcc773802694c706fc5314cc58df21bdc66256f98942307a5b9d6f90ae2158c5604a6194c215c42b38b72b0cb151cb8284d1190961765ef869316a55f161268dbe99b32ee42b78bc494c3297c2b18a6097af15a45eb4b9b97b615a45e24b99973615a45cc4c9b8d364bea648cc9119b2158c64d5789af125f12531c1b314c561665ae8693180d60ee3488738affb06fc1e657ed98f61a545c64ce98e5a1cbc67457d78aea1a94beb56d78ade5b5abefc58f01695f2e2f1941d10d218eabe1c4430945278e4f197fc9f8f3b8479e81251f8d33760408026940333745c846af9402) (q (ReplayFast.packedGroup 6 0x1c143b98724a813045419153fb8d3252329f8c205023d4f3634f85df023e1124c6153c98aa2166a9d0c5df2eb14da68ed8ad6876b0d6c1da53418d4a4c3e2ef89fca557125c9554b4d8bbe2d343829191023d4bbe0f887d0969b1c1437780210fa24c023dcc2f30f720d2a59dcad3020e32a2596d84d2e89276e4ed8b3b169a295cb8c8b2ca5b304cc1aa9726921b24343a8528599ea49662b48cae972f1a4c5cb4b3184265eea58ed259163a158c59852598ac25f4a91ec2112e5548de5fd93ef181947be9fb91bb2e3147b6601856917ed2b962f68d450ad25f9c1088ae4a3c7084c1088ae8a3234a6c8f691eb064602bc0915177a2ee13028a0c69315d13af638286ef26820c7a742c0912b5a09bc75e49cf842608444e748ff80420bd4742433191fe0cc23ddc2f306e61eecb4a51218e7a1d141de511da2ea166ca3650fb8b2e51b258fc07f2971111e34d8b1f088e0f427f0c56f2fdd3da622396d497f31cb45fc4f5f8e5a44727a9c2f32739179601f85e498af1c2462b4abb85e60e249ce49f9957627e25cac72d1aca084c5ca4c658d364f342248bf4972f1cb41098b9693f327e454c8c64976b110c97e4b3d9fc22cf2335c2f306ae0e243354a3394662ed270ec6a3051603ea6a1d4f725b2325e0688476871f4ea4384838e98eb44ec2384c6f81025b3a62bc3892b85314e03194d8936b0d5c34d96fb136a314634d8c37888e11ba616c81b104e2a6a60bc6b70461304634d84730d0a4cf403c95ce97eb5be43424bf3888e009a5f5c0830d360cd4bfd8257268a11da558c75515612ed65f9856117e92ac61ab8ae70dce2ac23aac69b06ae1d54b4b8ae68eab051c3aa44bb897647625cbc78b2e0259ba5b4c69b088665c258fc3ff2fd51af62ca86bd29912c4654e91c495fb5654a0e8261004d2bee35b8ade95cf1124bfa4adf8d365074342825f32852ac622489fd32624164a044aa781c630ba54ec0252c310dde64b83769537470cbbf989094f308141b08dc10bed29de0a393c9007a5f1a4dac9b5262129a610f876892071a4cc8448d791ae5f5c4814a259c3a186472d4a0d840a29da4dac2612bb9247e421923c916b0204a5c488db2526254a594735889218c4b2b86e71535143e4fe93cd0d4a30b20b0d3f9289222d207dc11f01f631dc08f80fb0a1e5bbc0b18161159e533c5db450f823e03eca89811f01f6058c0b08735111a1be492d872f0e622edc07f985f19be058c07d811f31e2143a446c163176e03fc512473582c657ec55a8ad30df2496c3978731157a63c4538420385f2080a0b0c0fb0ed2047c39a8161180e0bcc0b180fb023e5decac9939d273255e20b0c11f01f6058c567888d0df21c44472881b02c22f7a446c0fb023e331a39ac11f111a1cd4bbd488d823e03ec5ef816301f6047c56791ef05da557c07f97bc8faf2394477881b104e21049fd478f8e1a445c9f846c58e5a5df2276c2f314ed138e3b793a90e1264ec3b194ef0b224a121eac3df09e90586c4197bc81f70584b4780fb02c6047c1ea8c7509c60bcc1c4939d1419138e0b0968f01f6058c362816102c658921eac1612d1e03ec0b18769023e1bd492895fb11de1a4c420878f24a223bc42088e5104e206c1ea888d27f62ec495e8bb482c303ec0b18769123e29e48fb8c110d3a1cd42718ab109da159c2b88c531762559cb7483610a120582276c73702c629a45498f5f1b7a5ba43598509153a13b4a4b473585e61f5a271d25111de210447288271036138c2b893fb1761138e92888e322321bd439a8a6915260bb48e98c3709c61b5a48fc0fb02c6047c48f89b505e61f5c506d77b141a47dc5db810716d11f5e47b960b27a64e74ac987d7002a068c0a896b30b16113497746c58d8a2a9c5db810717621cc492d86f918a12a9e5348a930e622edc2759258936b058c54f8c59177232043798107182d247e07d81630ed2047c37a95fb24a21a4c4778841123e1e3e179878f136a29dc5888ae694ef4e74b5895928be7041c18185f32bc926d65f581072c3e2bea3c7c76914ee29749ce959306c20b2c3c7491f82c64944477884111ca209c40d95fb0d2603ec3b483d5332a22365f59641172d0f5692888ef1082239440d8a7714d249ccc1c91a5271a492405f9120842b0334c9d40fb81f608541ea85730aca15bcb4798f1154d0f560b1869123ee64e407d821507120bcc36283df273a2b7a10acc5732d6513a104c0ff2cf503ee3489939289e247c3489939163e058c36283df07b60f540b18bb72e22082410a826515e21cc492d873924b220b4ae88a4d01fe03ec44681631369223628486f90b4a5ba42998873111a04d4912877f27420264128491f82c61a4457e971104122c7c1328c570ae615bc48f4c678bc660ca61bd1a506c630da48fcab114d6247c49086f5234a0d8ca82878f05420944aac88e9017e4894246818b0f3d315e34899390d22058c36283df2bf62c9258fc6913272058c8fb869118221b141ef8ade95fb2c7c3b48a790d22058c36283df15f92cbe34883df0d89284612683368d8b2cbc36286c328cd28368fb8a5c940f284450d83d9140d1abe50686ae98235b6c2b7857114b92edeaa986c30d9e557a552c10315492dbe3b7987e840717ac10149f9957627e219fc35d067d294634c8a5096530bdcca746b18bc61ac254cc5611531) (ReplayFast.packedGroup 6 0x1034219842b0096428484c80a508fa0f0471c886f10a621241fa95990c1664848f58ff6829f053c19883b3886a427409589051d910cc60a7862f01a2426c8fd8331019e612c71d8ff7212e4d94231879910920ecca6384330856428484c83c12b310ece0a7862f23f6033c0d683b301463ecc091801501d601440bc8537139118be0a791fb1c760cc47fb8053009600e484b8ec9025642749af95090856426c8509099078263ca198c14f23f64b6c01d976f11f2012c20680d1066219148c788d525ca426c8348e3b2066427c02b8b08886b3c9c84e43318076012c06888f9029e47ec1988435085a427471d909b212e563484c44358e0a1ca2198d1872141053e0a783310f2d0ffe874812b02523b844828f3c866300ec02580d10146028447c97e50cce5dbc381862f0e4610d439f877507fe272419893028c5f23e4333976f0e0610ac31f85e70c5d1e5e8fd8a49151a4d7c5808a473326531c028801500521e5c8048e091fce40147888057083a0c4494a8fd7201a2c2602282a325311e5e2f8907b1db2390c5a2826f0482057c188879705464112523cb010656053c5248a8d26be65e430586ef23f65f942158a470072594cc7280e918cd291e52390091c1240148038eab08c60dbc9c0956e948f06b42f88b45062256448228179047a291a580c32b029e29243228a8d2eee4d7c30591fb035a2c24bf2842b02922c04612823d166e49a40bc959124c23c5a612d0091c124014bb69006966f0904612907a96032c040df8b36984b090483f8e33278e41f2584c14f14921914546977726be664c028801500a6028ca6386450246561478890ff1612309412081031d852d1679a81251db12a365248645029e1c0c391873f23f606b43b98775151a2722524c14f0c1647ec52486670e42531c0298e75019e0c445548b0502563e9c724871920152c160488ec30e323aaa554d04b02563ae2524c14f0c1647ec726900f1492420c1378719209a2bfc55490e30856561257fd0e902520c4479e4aa9a3f639349af90e72bd6436a524d1fb1c9a053c0d69269019e3f1c7708053009604ac0af97e5002a43a49af929521ce43acac885ab02f2040c554471983ca1fa411d995484c7183c11f8b44829f37d49af8721029e47ec0d687193326531c029805111f239f405280a3014e02dc00b8015003208e420290ff2cc21d141ae8357275a098c0b490f502463f1c7888f1703ca08f45828a488e3337d438c8721029e47ec0d6853702fa1d141ae835b2c6e012c05080a515fe594cc72890522160084ccd4affa3f606b40bc959129ea5dbc57f54f58c1253d2b1bc35b06ba1d148fd81ad007600e430481792b2253d69e68f10a607442c19450dda616118c3cd906390ea38e278bceb9024a3c5a6fac14f23f606b46fa921120c537d6382814f23f606b405380d11bea437439194a3086a531a86ec1ad029e028405391fb01a237d405180a523921c7486e8669260605f60be8180a60706b41ae9907043e4c0c9e6cd45037e2b6e56d999704162d6a981d009200e3824802958d201543768fd81ad298e418ea7a8e749beb1c146fa95e10e4537d68fd873f151b528c0bec17d15170394c724a49a0f6411486e90632605053e0d693cd0ee6053c01d88f9009614dcb3c414fa79a47ec0d696370e421c649af8537298e014c0288407014a028c00b801521fe08e40918fc706521ba4179814f0c0a37d45458a490c962a32b1bd3cd0ee658dc3828722ac6f4f343b981ad0a06173ab1ad00b02563aaa9e6c32b13913c4675581251e21438652281b51a89435642490d921aa4384c4683c1325d3cee874812b1dc139d673a812502523b7a73ace7502563cea4e4c9c9036a59cc601533b8e7e1cf4170926d25760a6a7d3c6670e42014c84080cd02563e9a5bad6bf16e9416602f806508e53386670933b19951d563aa84492daa4f326e0c69b32e930469e986e90c6128463698a111b812b9e1ab869b08922b9cc9890590dba1b9c2df8c1094a34c545289430a297118c8a5836e8fa3239447188952232223211ad455046a1f42b08c10d1d294f1e1b78851245a4d94106976c9c73103c71c53558686506298dc7b3109e140424493c72ae1338699d8ce09e3f3eb478f89dc9e4706740cf965c9e4353cc87a96110d813c7e16789e89be32ddc1678bf69b9737c47908f231b96563478f4df1825237c27d6c2cf13f53eae9aa931a9f53145c5954df19f5a37c47d4958d1f55589612b829a85170a2c17056199656582eb358bfaabcb46dc5b24b5f8d662d7a958c0b32561572e0298503019a63a2a4cc181293205faad6d13d015e4992abcd4e508a11926abc86490cae33eaabcc6491689557e029955381a262e2aa1c2b9225d101e2048407014e645aa89c7052f7d53d6ac88178a9df1cfca51817f03323012a6cc73f0f710d46179959106a12e1624a86c094732d6cbd68b8493d728e44f554cfa06e122481f54cd82c623a2a64cecf1d96103c76641eb808a07aaa59c6630e4947c659f82cf17111f3e28487cf2c45167e167827c855312642cf41eb83d60aa46e34f5d853657dc14e4e8986ba47c26f0cdf71bf2103c6fe8f5d1bfa3784744549db07a5e9c89753e3a8aa60f41a451bba3764f8aa4cc199227946ee8dd947ca8c71bbca315467a93a1bb2a31c76d2269513e2b89542a893))) (q (ReplayFast.packedGroup 6 0xd848df95150ea12bfe35086ef0ee629249d88bac95a30e6ca8a944295432a845d6876d2cfa2c2c2ba8aff17d22b44c788c33141230e461484d50a22158cb6c8aa510ee082c8d38b6525b2152257fc70106563c2a568ca09187a1db43808c29155315a4081852329d61e5e40d88790f2d2a86380876d12f60bb45248c3d154228241da8be9185215a4aa34aa194122a3c5248c3d18520404546d8a718650ed619583b494af627c6d84a49986630a4504810305da0bfc410887f103248cc5248c4d0a2251d4a5391490ade2a3c61c8c1b14ae22e45f44a5785da615419b81332f8929260b48b0b14121dcc08191c3104221fc5248509229230cc61c94a71832559c5478be906c245f4c1b8b6494932824081870531ba30e48a485111865290e0b48c4d188a1bd40b1871111ca290c62485d31492295c60d4a4382d2058c62686f50e222394622863316ca25ec2f18a8d1836020c52182051f0219045d680f71ea65accb07944127f92a360b48c4d02c61bd438888e5188a471ccd98c2894af1a447e74a49988a05a4626863316ca058c52182051f02342c3208bad05d603dc9ce8385067d290e0418169189a1bd462288f7175a23c458549d790f2206cb0485f38ae217ca4e7c3530ef523561028768911f03fc0da91d68fd760244eb479785fe1b54b6c4795840a52123bdc2f32afe23823baca9d336918ce0b197148c5f03fcb538a5a8bff501c8944435a3e2301a1ffc9cf146d0ece5c182cf16690cc6af28b0a862b198c3ad404f8026013a184c21b0432009a169c705065903e66618a4280d70b14c8883070c6500d68fd8331006a03e43ba830905a610cca848051014600541d9812500d6048c6e6406b81f247ec19880350eea0c24169843300a20054a8480a3024601aa0a7c2a32ac101ae198803501f21dd418491fb05a6542405180a70866014400a8019076604941ff80290a06053c5a28f111e6e3ce4035846306290ffe21986290246101478b8f110c161c621d9c0f923f60cc401a877506120b4c21980510052006400a9509014e028c28182cb029e02447558ed91dba09bc2319365062a3b6c31484050c162c140918f16862b103c1d942d39cea58d41888aa9054608ecab487eb247648b440982d31c9204ac04843098eea03e4198803b230e012c73a80a3062a0c2436e86e7304d0c263ba80f9230e00ec02583311cea0c5418480a3024600849bb86ed0bfe56ca169c0bf04de4b9c0d982d287671e64424885307820dbc1f2860b243903e601a80bf066247ec07c862f21b639343bd94c72422034487390f707fe0ecc80784352ad610ac3cd906321c50ffe8fd862f0ef6484406890f721ce531c72690db006a5dbc826804505461e54871842b07fd1e56017847d09b22a2c7c2477b8c5e436c8fd8e4d005e03e401a8331035a3cec7e3935f0622439c87b904d008a0a8c1d988f908565644871888f1f0918be07c8035017e0cc48fd8241047e1dd43bd976f208a2aa475c8e1702be23e4215904726be4374317477b9fae0c4478847758662053c19691fb035a04341ad817c8c5f4024bb7904881f3053c07c877526be18bc8734775806a0b2c198814f035a1dec068804b242200ec3ba8f3b2c6a058c2f88b410c120cb439e91a28ef703e43bd90e50252241479c40f9829e18bc1ff91fb094a053c01a862f21ee0b2c0d680f9162647eca178a47077118be0b18b48876708ec1d9443595fe41320f2c163047e2d2201ac0350662053c21a9269019e4b6c73a805300960c4455496350eea07943bd84310c5e3cea3bdd0e502563b720f2c775066239d41888aa92c6a07940228029029e47ec3bd8f3b085a1e540488edb2b1a3b7a3cac4a50256392402b846321aa1e64ab7477b8c8a18ba3bad0d902563b62317c163047a17c43ad8b40886b00d421a9081025624147614035a3f64d7c317840d086610ac01a92db2ede41fc719907b210641f481780c108fa18448a5836f036a612442840358c5e10ac219833126be47ec01a900f201238247f39007200a49a42318f111d5655bc18887991fae214c308836e8c5f664ca63805300a23b0c0518015024a048c78e403586624d7c0a78433085600d487390d721be41fc0b185f124d23b740928f390622412411e861116825ddc5a34035885610cc206833126be47ec060803502c618bc07cc331029e0cb201ac1ad21b6438c8418e4d21ee00d41e0926900ae3b847e3815f2ade0c447088795209a03e43bd462f88664d7c0a791fb035a18bcc93942f0eea291c1dc926911aa1e5a523c73d08ed23569af814f23f606b473e88d50be22d04568820b036a2e2cb678cee8eeb06b484192691dc239f4699462f818210ac219840d26be47ec31790db21c6420c72690f7078249a4770810301fe3842317c433029e47ec0d687750e7a1d141dc9269030218bc69980908c5f053c46a862f08c6542cca28aa091ab0cc40a78ed9168a057c1888a57047a41123bac4330662053c8fd86090ee91e5e198814f23f6390c04885f1024a2d046e6823d0622385a3bac7750c5e38cc68a83a68eeb41ec6c283a68c5f17c42318c78886b42040948f1c876708fc8074331a3f606b471d80b907664d7c84d909708c60cc47d98ec92ade1e6c43a843500a60144051934a886b10ac71c909886634d7c84d91fb1c76425c23194c70072) (q (ReplayFast.packedGroup 6 0x5a541b983530dda05c410f87690d3648bc3dc83af045a487c23a422d845a1a6c079813f0bc21adc01380792ca606020b8c70b06e60d4c9e8875b0c4e23820a5c7bb326e052c67481d90bc61c2c17998072d2a0d4c148873d0e761ddc376863701ee194c419817108ea63346359863023e290a419c0f324aa054231bd69505e61c2c14881d90e7a4dd43dd99370296601c1b986372c660ca4313875b150518deb4a82f303b21cf49ba998906a604fc35b81cf32790a460a585e30e16500417998072d2a0dcc1a987bb14ee0a44322875b042e20cc37694cb01e619e4be886370c7120ce3dd980703b20a44322875b075a087c1a983732d2a29dc179998928021d049ba86b71516348c69993bf039e0b540c0429186a60dccb4a980714ee07640a585e30e160bcc3dd82912c66294c88a83290dda1d0469993750c4e34d2148c373300e052cc9b940104be0a4440bcc4303a60b8c06b952a85230d4c1b99695300e29dc0ec85e305e66624148869b045a2bec9df8079013a11ca148d9370f760d4cc03814b28020a4433c87470de2205a148d9370f7607640a5980727a2205a0ecc14b326e1c2ca00825f05e66624c03969506e60d4c3dd867b0d020a4417188330e8e29dc1dc86f1016a194c417821f182e309c3b4864503b2310c40b4a838eee57fc6748d331402290e1d6956490675a5417985e30e161cec37680f329ca052c26f481799d2633462a8b491cee33fa1d6d6ff14850a46a0099370cf6052c2f1870b04c20bccc03969506e60d4c05180a7075a1cec37694e5307e445414881cf22ca06021d6d4010d025a541b983530f761d1c40b92dd0759205e0538353277e073c16a80d70302594c6d943ad8de2087c05380a302a2294c0118451256e57fc0ec8163075a359c6b08d571a461d2c51043ad83b21bc452280f90e5a4944cd38d2881f35ad407c870f19510766378821f1a6607620a5d9370bc61c2ca0082f3300e5a541b987bb2f9e05340a584490d0257142ab94110dda087c07d8d33021a07666918d292d6a290a0a5c70b2d2a05340a58a8329a60bcccc494012f9e46b436e85e304be601c1b983530f760cbc08698270f72076439e8777075a0ebc9ba853d2c4618d442e8efd1de63a7c76f8ec7102e3bb4244883283b31d1c33c8a8d019a62dc0ec8053223e4b7a546d8cf07712a0eb4a814b0e160bcc2f197cf2802097ccc4980706e60d4c3dd855928221bb43a0873b043e4dd435b810d019a0ee416a92cf08e603ec6998d231a5a34bc0488a4308b22db253bd2af2c29290e5a0820b171526d69d3816692f70d6c378877125ed23a60d5942086631c0cb9d4315862a312c0b18315189623a45d68331040a492441188ef27c21c42198c331189a047c0b448e9936a2a3c1ab8331189a05a437888e90d324bea474c331189a26d4547831518965d4461c83572e4e04cc61e939318650cc64da8a8f062a312c521833117d20c54625925111ca206c47389b5151e1bc408f820524922eb44748c1b12f65234347981f2f9e30e24bdc8e918360c54625925111ca206c08f820524922eb44da8a8f187a15acc0495e716c923a61988be9062a312c92888e51036047c1029249175a1bc434f827f187a1a7c472881b24922eb44da8a8f062a312c2ef8ab11872591c3e84331862a312c92888e32232239444a8a8306620d844da8a8f06c62eb417998970266555461c8315189630cc26a97350a9f1a943a593d1086e153a198ca83136a2a3c1ca831518961d244bd88e92ab2497c3528575035a62a4126962b06ae29dc1984a83862a312c4da8a43151d292639c96cd24b526d618a8c4b02c60c546258c290ae226d2504d1b3238526d628c870e8ea3058c7c082052e350f362ef95ed0de20d5439a825d274a18c477195dd2eaa65649e99183222a319a198cc390b0230ca18aca09154231343a88c3d066230a418a8a8f02024fbc619431598521d4461e8a0914922fa40df85230ad226d41988315238e47cc1e68a83094a54f2524c8b913691d46524875117d129265248a8f06620c546228a0901fe06cc585839b04225a9a524c6ef0ee626d4c638a49175926d66198315188a306c8e38c29099e5b5c2888a088ea329243dd8bac86630d843a88bad1ea60bcc55087bb17d228245468c33062a31145858211189a25ec5b2821f05c20b3c1988a8f06ae555409f8349187209342c0912b1fe2306c95989b4951b0bcca819897151e0cc607f81b306611d4618a8c45154231345248363187a2fa4a5691c90c8a14241768a091852040c2b48b972d762d944658db8862b0c5450443518e0652ca18acaa1189a2a345d68aff187a1eec5f4831506c246fc41c91190ea230ca18aca8d175a0c5438294d90e0a0bcc19195c3296651541a84aff8dde2a345d6877318522bfc18a8c33238e1c1417994b32d4a1a3c5a64aff8ade15c460d972d151d2a365248c3d1852040c5464315862a2bfa580c1bf30210cc65858b650662082cb534aff95420cac5f48a091616313457f8b65059e082c6d48bad16020d5c3178a8e96032bfc5808c3d0d32592a580c32b17d22a846268b0b16ca0b3c1058da9175a0bcc6248a090e0a16940df8331107620e440d9119060603dc07f8a8f06ae5eacabf8c392a96238257fca0906562fa43828aa1189a30cc57f8c3d037e295c5d683550ef6) (ReplayFast.packedGroup 6 0x6c60d88163250a518432286ef0eda4704a17922e836306c413c461f8e12576cb2e42798c3e1bc4a309451250a1db4c638b9b276a177ca30864f04b21cdc105982b103e202cbc4862b049a09e416791ec8c3f096439b86b11196187c5838afd04262d849fc48cb951a1bbca2894610eda631c46582588d63518412c94511612084c3588c911a061bbc3b68a332492207c405922f2972019c0b997c5259528cea28946119222ac457946b1a8c251443588b9b15620e24359912f0c3d1ac612c82132492207c40594610c9e17d43588a33163a0934afa4b09a8c232642fa8b44836306c49da4ae58c9e47b20d8d4610c9e0964a28820b15ca28cc5588b992492208c47781b10e292b9610582cf2d0a1c443648a43a4ae5cda327c64f28c11af612c826515ca35142b48b748c9f193c58481630d7a5144bc4825904ca2ac45858a43167a47dc7c0956316e92c2e3278b0902c61af4a28978915622d0492888e510362c2a1d7c3af02f5193e32797890d7a0964132945115622d1e2248a508c9f47e432746bd8c9e5144bc4877107021af43b8835b21f60dfcaab946d28f602d48cc8079277e155404e8470968b33ac2b48ca28c9f193c9da4b41b2d6574a585c2590e6e64e4c158b0a8c9f193c584996b1519193ea28978915622e6ca28897b28762c2412c8b4119e6193c92888e5103660aa5a0d4512f1225eca1d9341161215a4a7c91e7190d2bf6a288c5b15622bf2584d45106b62c249f6928496131a6ca304af3978615a45ec4a4395e615a457848cb84261cdc9fc88bf104649245cd425991962d0430f825928a25184bdc8a43161232625a0d45128c25ee404194b896172f5c5e048cbaf725184465825984b25182582c17f049a5952330c1472cfd096612c8b0524b21982582cb052f712c2639b8b0a960b2c2439b99392769198612c8cf504b25ee43308b0523d92cde36d89fc8cc32c24a2882f3166e1de489b86612f112cdea2887372ea22c2ec9c8b1c960b5ee45848737160a64e45794b0584b25ee45849451160a1cdcc9c99cd13b70bb438a94972a66276c4774b09a8a229dc5464b07994e15a46774b0582c64a1257fd1c3103248cc176835d066a5fec12682cb067a09d409981ad1b252bf65e3856917b92beead39271004d2bae0b19558959306b4616425984b25ee2550c72121192a3e0a284dd31b50966bc486ef28a20d74a308a7728c6613c547814727b6364c38282f32cce0d3c54e95b3190609648e24a8fa8a25184a31945106ba47b45cd8a8f0ad220cc67b4a8f86ba20cc6584a8d994a15a46764a4d843e0b847f949d5949a03fc4ea49c99392506a286c50d2a492a0ea1095cf275529de1ae8a7725aa599c521c35d148629de9fe8d9301ca047ccb48f690611290e35086f10752073c0e494b104ae5b54907953c879b60241e649ffb10220648d39233271e64349cd49ebb09a4eba4edc20510822d8a4e7c9cf01ee470c40c881b246620ec583930c939f020c1ae93fd02fe06b4a74483386c6020c419883b1036209c8e19645312120cec1c9273035a0b2c6c997fb0266502a418d64d2a790c061809689104217ec368c87f0da1205e37893fa90030934c85854c8dc7040c88393e88d8343d40294659a3ca047a31bc53713fd1786339865887431554c69422f854609bc02b8047045d0db61b683a11e863d221d0c413082e3d021b6cf471e8a107479f436b9d0a3a92085c0170215043e98c810e8523150c2cc41d98a8a58ba0cbc777074217320b8c09d094217320a5c1cf016903e607c86990bbe181ca008261300e178207cc17102c60d4c0a5980706e61eec336821f0ed21a6c07c8d63200648bc13f87710ef6058c37186e118ca1664263902881f305c4c03821f0ed21a6c3dd814b0cda058c1a9940104c20bcc9f1825f33125a541b98197245e09fc3b881d9063e0ca4a9c83af0dc231942cc8291002a050c5228d450ada19b402590f5221e14f407c429198ca16646a2866d0522054452280a3016215b436091fb00a6291c217910f01f3442407c4291852201fc0be4291804e2bf45c28c5083b35644b4a419782e21da40b1835328020984179814b27c6097ccc498072d2a0dcc39d86d91b1235b453b8329055e065c418923b029e633c6b9419782c60dcc6c486db0dba1a6ca00825f2d2a0cbc1ca836b06da065c0c487490a1e36846a8963317ea073c41741718296601c3dd81710de2644c33681d5843e0eb46b1417186a6500413082f302964f8cc0383730f7605c44e786e10e1207543a3827f074e0ebc0ec97cf0b3219341488607043b525410e4291b22619b410f909520aa40a411d8aea83b318dcc89866d043e0a44cba85990c9a3f4c0ec90288c6f181c2f0c03b04390a4656498cd322619b410f8cff172a231c4548e7713b507561b9814b06a6500413082f327c605c44e787090dc65a5412f9989300e1eec39e86990cf629dc2f081d505221564400974f0b41075653b86370ab2162c05a81d5340a0ee231bc21f0cda644c52983ad10ba3ad22f0c3730f765f3c40b8291843e19b4c898cff0b3219348f1902883b343844f5417186e60d4c1799766829750041799989300e5a541b9835303b2052c0b887410e761bc49ba8a77043e1adc3b48291019a0ee2148c2d5045b035c2394171b00e1c2c2f1814b03b2500413082f33312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e7c0c58095053e00dcc39802704ca095c0f18f0120560944c0588ca812b16a422c8eb7005a0efc1e39035206e13ac20884fb0129019e6b4800300123854015903f08d2123c81e84591d6e00b4c55914508a205b481a9037077e3e7c2758411141500ae23480650aaa06941d098ab004600642f4817323c2022434e93a50b7e64ec9204009a07a116475b8067005600247cf80b902be211c81f80bd1eda40d4275831d1e2a3c142d287f2863b155450c98ae817b00247cf8847207e116475b815f14a640f43d981a9017a1eb421240bd8fc20c72004c009078e44fc0049035092e019c81e84591d6e40ec529846302ae05747b68a8d1e2a45c405e903f29c61554bec9162817b02f423f84fd146500262589037207a116475b802d081a00242189035208213ac1a0903f09f64c9c42a889102c614d21a0d33f22c2058c50f4009a06e40f422c8eb7005a40ec52980bd02ae05747b68a8d1e2a00242c3903f0b4e2bca004c4ff08fa00b40018d690b4a2bcc81f8555105e170cae29537053e008c00498d3032648bc1a0903295e711f498d9296951b62bc8b493d922b9211e22c8eb7207a00b405c818b02be16a452981c50fc240d44299327108d060e20a8183206d129e253831494a740ec81a84591d6e00ac1e08647206d0f0623e8463081e0f02519c05708b23adc016800301b606549049841053e1ed46f5922d2ade3e7a50cd9c102a926b622c8eb72d7a1ed4916956f08ba40d2245c48f000610bc262442588b23adc0ac80dd005a40f49609034863b000c907848f08b23adc3e592f5063a40b495d82b91fc50c7622c8eb701ba06143e581390a86000c90788cb208600b405f880b038a40cc15f89ad207a0c7481b83c7084a507c2f19352863b061402c804709160c724d6c5a5091e16a42cd903e919700b415d82c7205a202c81947b388b23c5475b80dd005a40d496087a90f66647c423d9fd206d202e05f92c68feb40d43d5d3270f564b023ccc5011015191e08c819b800610ac029415baa8a32ba08cd035207a116475b84eb005a2872006c84f0f660fcc00681188063191c51f402d805a40ec9af802d2076056c7cf819b0b8240fc81e9035096210c42149041206e4c9c428884724d64b5475b80311fa9066e0ad8f9f033649ac75b419b81ee056c7cf903d024e3c548ae80030336546c8fd959102fd00b68fd802d20691df6a2c8b10878302f4931806c805b000c9058e1508c600bc3be8013002a00ec01c8fd51d6e26b482085f109620f0481690772ad600b43cc800f31490f06231802f02b63e7c46583c10fea40dc424842b07d213ac81e47f588c602f40ad8f9f0f3221bc98584a902ae05742d287f51ed90f06231802f02b63e7c1f583c12eda0f9485c8845287a213c81f87e70a024a3c78a49ad8006014c219842d207a563481b491f8f7e04c2465c48108fe410ca1e903e82b7000c0ad8f15024a484475b477d8006012a0add5910006116475b812b02b640f2372c00302b74ce481a8f6d1d6e056494a903f09621034217842b2076533c06085ab02b617268fd8e148963000c0294459800648420adc4632e464c2a001c459207a000c51980d1207602dc05180c5019a38547cf85af206a118c258815702be056c75b8f6d1432294c81c854308f6247cad044b1818a3854068903b206a118c22c903d019a3e7c2d78a33016e4c2c3cd88750961116600180d1207602dc22c9037008e11f40628e15019a3e7c81a8463005e1df481988cb0866410471c886f10da214c42f922d06de172485c85430dc91df60668f9f019e40b402b8a3301a240ec05b82a503121df2465ca330629172605b80a32ade01b49b08a8c88b328cc21583148007034481d903f000616ac2e44003a07e000c81b80c51c2a172402b804701a240ec51992991196034481d847f1466033c81682a5054240cc81589ad10de21b4429885f0d0240e41e28459316a327c21d85011eda150c78a834502a9232e82188cb019e40b2465c057008e034481d847f146602dc15384af10d622bc8f48195119528463409042800740fc0018af32072033c81682a7054228448214af381a240ec23f8af310da217c068903b0cbe40d2579ca3301a240ec05b84a908b2385406499e72059000e00180c51c2926b651980d133ce40ea001c0030b9303347cf400380ae034481d903f08fe06b4579884307ee000c2e4903908b210f22e4c0d122e22a04215842d0b9241048af816313592bce51980d1207602dc43584a908c640d2519c0d1207628cc572d03d083640d2546ceb7143240e2519c0d1207628cc820841d206928ce546840d064e410c068903b09022a3420680b7014e028c8b890352072100c02e84550046006402680cf018a048c7cf902d1c2a3c5451982a70086061c9104a8d81a240ec81b840f206928ceab591871fa928660ab815b1eda0394aba4a118d0240aa465cf6d1017564478a46bd943206ec4e146b19a6a1d1a327c2052b5d0966377876d318d06c60d882592f1109e68f2938709bd09669da943b0d6209e432286bd28c21a6c32782590e6e47b45468c7306c6083441d8839116e209c88c8a110bed1af6a3084490c9e096498793150d4a09348f682cf18e60d8c41d9517104e1b2419b46b1a8c251445588b9a84f35144a308ab117364ed45728259059e1d6c35e8da92875) (q (ReplayFast.packedGroup 6 0x2f620694f68017003c81e80852066116475b84eb0016030405c80bf20763854816803729be0a5c8208095108a213c94390370852453c7ea86093331025600490390786116475b84eb00660f9c1f185f108a60a247ea400b801240e402e818905660f0c22c8eb709d600cc016921b0f3e4e2c3d68849244a1f741f1845308ba385401b937130e6055c132880b258240b4005944522f640aa042c4591d6e003c81e903509d640fc0049039005a000c042904326324ca470a806108ba3d6406e8f6c810b116475b9035006640fc0d58003010a124ca10902b001e06b40049039055a0254995806100be3db40bc8df31c2a243c22e84d8812b002481c902b206a000c81680950862484c7ea940f100a218c962865a812b40ac156903d206a410420f8095206e10a418a4095a50e1834c704085801e40ec0608ae5001240e409d9034801f40fc00780850037019c00d4085a07e003c001811c80cf116475b815f14a500c605c801ba9ee3852007c00f08b23adc81a8033081a002481c8647206e0f14241802d0b4a16e429b903b01821154254886f0866214c424904106de00c41f2400f885e191c2199035001240e481d84550182103481b9041001e3db40d28e3910de21b4429885f06de568485c85432f49003e00490392076115406084591d6e00cc241802d1ad605645298e150036003c7ea85f13249006e0ac818501ba11540608033078a011c02e886f10da21c442988490f021f243f198b506de0f9417785d50272135437f85ef038a16b4898400f801240e422a800307964614816904305764972004c01b1c2a003c7cf84591d6e057c529935f0011006e00d9037044a002200dc00f1f3e006c7b6818500b2025405e806708d240ec229903500ca000c042829f016a06ac81982b31422509a042c40f08fa011cbea401b812a019c23580091ad2006c0b987470b761fca00dc0bd0006019404a81a5016a1554ae29537002a021400d838b0b4502560338469207640d4207847d001e3e7c060845308b23adc016903f012a062c2d581c5095205644378f6d10a61e643f340bd80ce11a481d9035081e11f40078f9f0182114c22c8eb7005a1264220903f012a062c2d581c50952055c0ac886b1eda4c6cb198f1480cf019c0048d6926e261cc1ae80bd0b7661d205ed87326e2019c00784590fe62312033c00f1f3e02f481d80c1005a40fc0c585ab012a019c0e24095801202543ee8141005a40d43f08853207e003c7cf800908b21f9c3cc931b02a71b9478a4141a06a10342079171206d02f62458008801f172400484591d6e003c7b6815d011f4d7c529400f80ae40d400484591d6e00b40078f1501b606e481f8195011e483414f80bd206e533cab885010f7a482442c80bb264240b42099587208102f6a148008811f00240078f15037240fc22c8eb701b640d4016903b011e02561129036811f103c23e802baae214043de88592641003e075928e8013191c0048e15006e00ac81f903d08b23adc001903709f6003c043845308d240ec81a87e732a662b2007c02b207e40f481b84591d6e003c7b680dd005a055c3fa402b8056002470a903508d240ec229903d08b23adc0479037315a2124437932325ae3e7a047c02b00123854047808308b23adc81e903509d600cc234903b083611ac229800f1eda037401680951faa02f49608a850f6210b442690410be20fa205ec4591d6e000c6b4815922863e7a04ac02b00123854047808308b23adc81e800f1eda000c6b4828f120202540ac8f9f033e170c0ee9622812b002470a802b011e020c04a408f88b23adc81e80091c2a00ac81a84eb006611a481d841b08a6003c7b680dd005a000c01b808502ae4b043d8884d07d217b410f845900123854015903500063adc0078f6d01ba114c234903b006e02140ab802d207a4b04019841b09d61ec442698ad206e0fa47ea85f1208210b4258402b80123854c3980091c2a00dc81a84591d6e003c7b680dd0012385481e802d0006021c0ab92c10f521a741ae81572ed212647b6806508b2000c6b488c530ea20bc0cf85c304ae40ac3e3903326521d6465998ba801f002470a80650006023c81f84990aaa069405a800f02ae57140a98021002a03c40438085273a11ac12a835526520ae4a5a9216801f00ac81d903d00123854047903f0932155481a841b08b23adc2758033034a000c03280b5005a02f478a80db25821ea43d887fd109e2134c5e9037228a114c1f1800f028254dc0b68f9f0b5e2a5a0a0c29f065e097c129902a817b023c81f81a50aaa1264032800301d605549259764811f00ac81d80091c2a40f401685a7011e02f40b68f9f031603040e287e510ea060c47e40bd811e025681e84591d6e40d42758aac811f002470a802b207600dc81e85a708fe019422c8eb70006055c9b88453206a00cc275841b011e12a443788530f6e2124993932d07c640dc78a83bf092e4dbcc59910b2485023e015903b207a002470a8157086e4dc481a841b08b23adc0198453243e169c23f8133005a023c04680c101863e7c8168a8d05021e8478a902b1faa13f40f3878d09ae0592015c0091c2a11a4015806782ae4dc2015c0670aae35a400180091c2a00ac234809502824dc204ac00300123854234920f26e2019c6b4800300123854015903f08d240f4032816d3036) (ReplayFast.packedGroup 6 0xe0a1c0d5f109e50dd66de93a9290608521b7c16d18010d4e384835515210d0607c832d18ad0c76b76838905e654e4077861e85bf1dc4a8742b98cca1d6a14fd84d25c50a6635088a2852f041c9f2428f8df6545a12ac57304a71a543c54225a3ca4a24ad841e7826a27fa0f0d0b9216d0776b5a8b4304162e320ecc5710e1d071e3a186ec838b588c76841c384aa20c20e0c6b7314506e637e857f099e142c3969423310a3d7c46d90ef0f260624060888909020acccd78506834f34cca91419ba9ee05f20c1c5572229059637f83f1311d05760e0989b30a1054ea6b84e2817b0e0405e414182c61c4209dc5df0c62086410d82fb089e009a08ec7550c41046e1a9825506ea0d3208cc36311ad042626887d081bb04cc1b0950281b70e2417988a4817b177434c99512862181a00dd2b50035026e268843881330d740418b0506690256aa88856812701f414c408f86c22382042c3632999019e9fc88bf10460bf43678dc28063087c0188b89065a019a018c085006223cc047996b16ee5b244f4408f806247dc042c1630061019e170843532da2cfa018c2e12e0e087c1d6832d1fc900b6367948e80571634a0a82c728ad006e3b882e330f6600a007c37f077100363b88ba280171dc4ade40098e8a1cf43ef91208007029415d96f6800304640cd80011f3e4d3481b80011f3e000c78a80090a0213fc81f903d25d6055c8fd808f1c2900260058009207240dc1e28483001a63643da400d9e2a116475b802d0235002e78a8009207240dc229800b207640d422e8e1508b23adc06d80092072120c0008f9f005a00dc9b892a522d6055c7b6903d031a104427f92c1001a1ea2005c0092072115481a40018002002c00d40018002002c81d85ab0182002481c848508b23adc206800f206e40d401983c308aa12a4437842b10924dec81e400f881a40d40049039078a0004005903b0b5603042428455095221bc01588533051002e007842f005a116475b8009207200040c59035001616940188e152b46003a018c45d263d002e007800b001240e422c8eb7000212140c5805d000613042648453092240dc02380310f3e48b4ab795a31c29003e81e9035001240e422c8eb7000202147b6809300ce025400785432c660554619841f20820d5c0d694df0301024e0049039206a000422c8eb709d60f0c016840d0852282c81b400fa06a000481e84591d6e13ac2d4802d0126222c04c840d001e14ca04cd03d0126222c22c8eb7001240e40009035010a3db424284eb0b520f0c016800300ce02542c28533113a104442f9037087612449624095834215d40048d6909f640dc248930708120f24a0985590fdd024e0049039206a000424283c30006213c42181e1264e10ec2c2903708a6003ca1a408581ba05642a28dad2ada4b0a005c0010006002c007802b323240da015c00108b213ec3cc850102a640f2007c429085e40dc27d903c8017002481c90350786000422c8eb7005a002c2068429085e40dcb73903c8017002c78a84591d6e003c06c80dd29fe3db2007c00b1e2a003c816914f1faa026404990350002062c004903908b23adc0168003005640aca1382ad03ce40cc821878525f24d743f1806100be1694c9181c48057002c78a800f205a0a7c81a8001001240e422c8eb7005a018c0159043056640cc0d392d1206e02143d5903d2b463854ac3845d208255bc9c09286810b116475b815702be657c70a402b801240e4000848508b23adc04e935d034216947b6815903b1003e00182a505420a9c819902b2086018c97c400b801240e481a8001135a3854a7b84591d6e036c0049039090a00b42068429005640da000d03f001e002481c8001090640dc23d903b090e410c005903d08b23adc214903509d64c5c193915f2082058c615406788b23adc81e84eb001240e40168f1501b653dc08e8e14801740f42069035083e019a000d0350016410c007903d00021034208841f206e019e19390408003002c82180852066003c81e903f001240e422c8eb7000635a404a800100ce0a94a13902d2b9e026c0d28fd51eda03740ac80bd29fa410481a85f1078636b41f3884d0f6102f622c8eb7207e002c8218003010a40cc04a800100ce509cae781a51eda056406e8189001e40f481d8cbb20690006007903d001240e422c8eb70086000478a80bd207640d42758455021102f60239037207a116475b8429206a13ac4bb4095a07e003c81e81ad08b23adc01680c1017202fc81d8e15205a017c01b809d29be0a5c0d29041269e3f5430490350be213ac50d4067a07e002c82184a1010a40cc0c4800f207a002481c805d08b23adc016800324361e7c4578849245a1f740338e1500be00dc04a815702b2021c7b68453034a02d415d902d072e071c2d285af207644ec81b98ad206902560c48009207201743cf922d115e1f740338e1524362124016880b260a40b481d94df2082025481a40678312116475b802d02be019c9bc880b03860994816839505bd002e81a800f207a002481c84591d6e00b4275800b008600040238f15206e047470a80bd0212115481d842912ed042600490390786116475b8033005a0f8c422884b10861ebc21d81090a86055c0ac96331ed9047622e8f588017002481c805d010a40cc0c482b308b23adc00580bd1c2a02e422e8d970f3d))) (q (ReplayFast.packedGroup 6 0x56723d7c20b16f91eb68e189f08f57470c5ed47a9a3f65f623d0cfed206208f4bb847998576550a3cac2cf170d1e4e7918c048f0b372c7d78f25024a3b1a3c0c7810f091e363c687931f3a09047d04793847a08ec7d8478d9f2a3e4c11f8f9a8f0b27044ee81bb13c91e065318b5914b11af635e89f48ebf0f7437147598e72488c3aac8231a711c4e3678fe08e1f49245ed46e58bbe61f49d090f513d51b4616781bf04961fe48db436f86de05b460946bf8e065f8a35ac5370ee619a439182d322ad19d61ae98748cd71b240a046658ae2041c32dc2110606230c3688820879b2aec1e646478ac215ecbc045ef84220a0a2f4c6910ad639da2f3c8b7042254c22eac10313a91726a68840d07b60f7435785bf81fe2a4a297c5372f51125e33497e125aa649a141c115025a0a0a08ac115025b16fc096876d0dde14bc57b83570ebe1d1a096c5bf0a5e2bdc089812d32f60ed407b8b4905e6058cba88497176d16fe0968b4b0b7e1afc59f872d022665ec58983b501ee46c446d86d510fe0f5459045bf96961cb4089812d32f60ed407b85bf31a21e2c8ce93f1060516fe297980915ed14be08983b501ee14ba096c12d076a03dc57b81130a5f2ce459098a7165504b61da80f702262ce409698c70dde2c840d8968b169104b608980f9025a2d2412c8b4b16062ce459089d916022caa096cb03076a03dc0898b390e1a1de44ec832d0a5e06fc9dc836105e6058c3849409025916ee39e8f5d2945045608a8b0289e706fc52b44a991ca1e5408f411594aa04544ec44978d7e2a1cc6843b5876a12165a48113164206c425443b5876a044c0d8848516410ed608983b516962c8459c8b0309e629540dd8107092d13ce58183b516962c840898b3913b2040c29181bf237652f459a920115ed0ed6590811316721c043b683b516062aa44ec43b5964213cc52a893f076916b64428887112a22ac91c43798ee20de221dd96908750dbe0cc836e8b1b0624405409386ba024a2c3c69d2c490f562b783d489171b8424542718eee09c22c2c02b175d14d62b19348846f179c11b4533831a643a294cae71561141e0d1935484631ad411844d98d3a5e3a245c6db288d0c1e183957e890f3a04c5f42738bc619d2138c0a31619046608384d1026a1e44bb98622822727640898a5504e62c0c08ac0ff04e1044e1398b03090e122c5a58b2102262d24a898b2b0a121bf4267811910ee446444184d9166a16048dc850706c20d8c08a87ed30de5bb457b44d9823221dc88c81131692122c5a58b2b0dfa1dcc26c8af72aaa0d848dc85752ba9136608c888110462c844ec8103238504660898b49090e122c5a58b2113b2544c29b83151656463426c8b128227122c5a589d91642040c0898b3502c614a48ff811916250f0601783c089630d74b30448b9642121c258848b16921bcc0158b3524a62762258c02b166a1dbc18a84b116921bcc59085630a4a1c4c4728b2b103621e4b02918d167e2c4caa4972f040a492457b44b180562cd424387011642158c4ec8b2b28ea19ac57b448b8a6e4552243cb21090e122c5a489d909622d2c26cc1030ee61bbc1398b03318e2bdc17691c3297a0d8c40c8821035a188c919887f2fc204cc19b8315049a149c6df947d166912c608187730dde00ac5958b350a224524c638af6823309cc581811915ce2bda243cb21090e2764589856f31a20f2c595448b84e64a02243d8ed065a09ce1398b2085072764243848a84e70a0c139877709b22d242588b3f0de21a6440b94cb14aa50fc57b44d989b22c4c45c8a5509e715c424244d98ade121226bc3d9062912163dd8af7090a2762258c283127e058c26b998b09622d2c6188b1289af058c47944b182c61ddc49f835930f2662c89286db1696143cafd856316690a0e39b8283167e450453d8b49164212a6b6489d885071a3c3bb86f130c2532c3a398d10bbe12a459a82832e3512a634787770de2532c57b948d14aa079c59042738e5a1cbc5a58c19166909c6590827314aa06cc1388af7297a467c5a5802b166909c652a84a9107615c41388aa5165512a652a8879294e2caa138ca5503660e7c1cd8361165615c4a5396a30796220417582710fb643cc5744497aa522caa139ca55167215b41ca81db0366122c38284a915ee0bcc24b83031042206c3ec883b2bde58a48df813306c254045748273021a348224bc2f30ada125c1cf883b0faa206caf7962905fe04cc367827327a62ba224bc2050596125cac98ae8895329542b681b3091652f48e18b4b10361db47d494ea892f15b413782712e39122e2458b20892703fc2b6970a891729548ee8b48890f29543dd8b2115ee15c4242d47516551206102948682770bcc09d8a8688f74fc4924446b82c6494222ec1b113de32721bcc35906f21faa22cd24b1ea5026e43c8895013502f63598707001602f2220c69b2326032ca5c443b8276047a21cd7331695109678f89d887e3492cabe43e9a56249b406b934525765bca1f3d4f7192e014a1f1c20b14850f2eb5186cf2d490f2676787211de90f1e10882cf1b8a5c5a1e1cc9d03622a921c1cd0706c6302a1bac4171d350ad677582b51cf100ae2c6802b2cba55341ba98690a6e520cbd98383113e068c5d398fc80570dd4bd9986929064ea4384802b223e14fa1dfca251cd90e0e2c6848f092a) (q (ReplayFast.packedGroup 6 0x4ecc723845f038205546e782591cc60994213850109fa395c7308e51012e001c14c8ce0812f015c02e805b1406389a003c05700ba016c7138007012e182c31a86251c3639942f882331c1a48eca1988131c6a08fc9768dfb007603349a3445f8382035c0b581d104b2185c02b805d0166377c0aa8dcf1cc65964723845f093e12fc72b445f80ba015c73182a91ccd074606b81c10dde074405980b12ec6126c1c9847308be5064acf86832dd5074612c80d7038205ac37781d1263a11cc24e870128c659742839578893b0d7498e849d00ae016c9d98e230b3652c493684b68b37016c02b931d02aa372471591451c4a12fe2808426896f478401180e524ca4ff4228449d85764852239c16b263a096406b835d2d3611cc93d921488e7015c0b5805b1c5e0964b4d8e2b01ae07041548e2283a31c1412c80d703821a04b4d86ef03a24f0422f94192b3e50aa22fc2592d36035c0e0816b00b2015c6f28de9055237620e8c25901ae1a04b4d816b06ba016402b81d130d6117c6f28de902fe37643a580f7096d117e1ae95951e0205ac02a8199027a0604013804117d5074612c969b01ae07040b586ef228a1144abc802308e60554c22849d03a2117c4b7449d80ae392c7228dcd0a0226444cc857b131d11ce12c969b01ae07040b5805900ae37946f482a91bb20c146eb42a98e96109c4d78577134909660e0816b00b2015c02d8259034a06ac6ef8dd50d0244bc2cc42598382035c0b597af22de1bbc6ef91e12832154c01086ed0b36015c02e80b3094212742f185c11371035e0e0816b097e0964239860f0552035a307c05900ae016c09f860e81af05ac02c805700b6035c307c25d1ba9035e25f86ef318e05ac0ab808d000a015c02d80d7068a52c47158e21227a0c3438f8def1b9249bc71440d7897e035c12f94b10576419206bc16b097e54f402a883101ae583a239c69b00aa626423944bf8c1e12fc0e0816b0dde1dd412e931d0a0e19ec38295788cf705ac1ae867a8eeb05ac0e0860f11ee6024832867d0ee919eea7981808c1f05ac02b805d00b6097471345c1a6e608e470d44bf838205ac47b888130124e0a0e0c661038112de462896683830d7437781b103821db446541c182d60d7402c805700b625c40e08dd530d637644df836312c5117e4d7836317b5109e4b5899906c6256a1d0c05900b625f47aa895886df103c18a41f58b0226420e0c1c11355074602c805d00b625c44df8963134246ac9ee41cb84e618c20e0c05900b6051c4b889bf12c64f741b1899702eb20b4486416f80ee01f40418661027e050c12e9593038222041398b2c82d701dc03e804a806f63b4414805900ae016c0fa8537102a05bc406817531d207440b5853731d207443b985c70e8a072c646803702fd072e02b836f0122072cb6283a08397017402b8e611cbe3944274845f12f905d60b7880d03ea20540e581ad130a15bc02a85c10c6e1d1402c88f312d22634cb1895882d705ac0ba8dd50cf6377a0e5c4bf29762a2c3a29873030105be40a81f52fca14dc3b9964b11ae12dc0b785cb0396069421887232382168c3708555183d072e1ab97e530e626e402c805700b637546ef88690d02374c6f486190c1e37742138de682df12dc02a964b0ee61bbc02c805700b617040bb816f039618dc6f28dd51bbe0afc3408dd91bd21d2c4df48d7ac960d5c4dc87730dde016402b805b31d2171cb5b81d102ee05bc6ea8ddf2b9e21a46f48dd30c322a046ee48158d361dcc0fa853729421bbc0bb881483eb243cb25880d0ee61bbc48088d711fa016402b856f0aca251c4c48979130e084c1ed81471eca07d46ed48d78ee64ef446b4901921e592c4068773122a240c2b78900921f0d5c4818915020623144b14901820623144a18957277a2402481c05900b6251c4ac960d041624d2480c05700b6040c96488c512bd23f6c63898491e7592c40687730d3625f42b295d5130d235e4c5856f1309232e406874691274e3c449816686ef1a7412e8376918b4f54ae8482993761eec4b195d105da20a48ce8a7b12a25cdc49e43bf9372015c02d83bf1196384c70c86810c1a387a1dfc9b9118a015c02d8e2d0d020efa465c0570c1e184472e86811c49231602e80572612386a45dc6272f4d22e61058938915f25b44b9802b12dd22ae2f688a38e1a00c244fc69d006122760598bb490c71a6c237847700fe218a448c16323ed0dee1bd90d291175dbc000488980c6019405580ad3309035e06b84c10d4645da443cc2105292216948829c9103009434e85eb04b62162438cfb51f8217c47cb486380ca2fca42cc68729ba1a2a42acf811765213e8369099072e3eda426c7392362208c176830315f2082c5aa484b8dee1c4447288eb103622eca9082fc908f302c67a962915ad17562e9864b120508361ff94d113c208342ea48459a4e1d1a421c19f22cd205e29481472f09202e51e864b146d201621695848ffb35141ff81b514891fe61b58e37024e369a24bc4970d3e0f9a3fac19f32691fbe288851719391fb637787011f551fae08691fb24d605f23f3c20b04222e223f2c52706291f8610887df8c96416a3eec64b2b691f467468eb3025239ca180c56f04221a441ef83008f5f08443d747c7a3f64a8c14e47bd898e3b4a3dbd5b328491ed610896ae8f67084451b47b1a882) (ReplayFast.packedGroup 6 0x252c41387d500ae57440b389430a52245a09dc8ef108205cc0e8813b02da047c4d9416d80ba016444a938f104e206c40387d5018a015c10281ab129657440b3830312864e7c48b413b80ba016444a81d1271e114c413813b000a047c07d899d0cc205b209dc1d100ba016444a938f08a6209c3ea80572ba2059c09d899d02da1984495413b80aa04ec4b141d188a6209c40380551312047c10281ab128e574409d89588357015c02d827a82e721940b9869108a6239c0028163035626340e891f703620e8455d8946835700140b1886502e61a444778841104e031402c805700b64f744ac81ab2bf615cc490866122f2251c07b92c883571a4447381aa83a3263401581abb03e261a06bc0af2fe5031606b897101f2031206bc00502c6035c4b899370e221bdc4dc40c583a206ac378800501ae11ac0b189710e1a016402d894112ce1c54b0680c52a3a08141ac86a113721674a86851e83a3001406b846b12e203e40e880d712e20014c9b96811371074602c805b1282259c0e0c2112c1906ae00280d702c606ac37c899483571c4400240d781ae25c20b9c05d00ae1a449ef4007904e1f5402c80572ba2001a0b6d5d112bd031e44a882700b201740b695d1018d05b641395d112b1035e07c80d682ab082c24240d792c6239441395d0818f4e3c4ae409784ba0f34372400782ce2462002c82912e2001c0028950800f001c046c20b0505001e0038037859e0a0a003c03700ae016c13b8809233a0c0c07f8914800b00dc4c5800500b2017402b8892800b268400389bf011a00ac0028abb17b500164dd876d0e02001404686ef105215b440693b112b625549cb87d513e2145ca7540059052001448d8007125e00ac49389bb0eda1c044908aa91221023601b809700b2015c063802b011a3272063c00700b2015c046898c812f001c04b93970fa648ccae840978a8600144148059115e246cae8882b0fb2124c48940079052001c4b8408d936a5742003c0070e5a016402d80370ada4e5c3e987db24664f7404689853076258c21d89b2811b016402d8007006e4e5c3e9923327ba1cd44b14037800a24b2003c69d13761bbc002882900b2015c003891b12de1dcc9d889552ba220ac3ec816712d1001e34e872d1376001400383550e6a10ecb258981134e1a44493857300ba015c459886708ce0f7c64e400792c60d8c002892d062e2452002c9bb105200dc0aa80970dde1c141798005011a001ca7280d6800f001404b816d068a04fc4b8800700ba015c8fd8e47018e30146fd40c780ba015c063416d82da47ec6ef416d811a1bbc04b82f30e0a53940aa800501af1a0ccc6408d811a025c179975e811b001c04b800502aa02344b8805d00ae47ec6ef83450ca6391c6fd80c7872e0b8471a408d812e0014179870502aa1bbca7286832dda604c26f4005812e0bcc3828155000e0d5c3778157011a001402b805b069e5c94b3a8349018e0c2c18680d70832194cb788dc91bde4c4c715926f1c521c7c39098c72af24514a7883be81af001c06b821f2d7223e206bc09706ae0bcc1a4800702aa031c185834f02861c1437780550406035c979802729ca06c4406868a81af025c1ab82f30692001c0aa80c7061a59d438286ef00ae016c8fd8dc91c063014b7880570122016cbe08def2af2049424d98a907fd031e1798357069e5c9438286ef00ba015c02d905d1c425394989816d20c205cc7ef80c700fe330408f80d7134e084c4a640c780b63f7c02e905d00ae388406380d7117225320b9c05b00ba417402b8e21007e031c06b89af03ea266a0b5c1031939055604b80072aaa0e1c1ab8c05102d031602c805b018a254a06bcfa320bd0316c188940812f025c02c805b018a26fc4b8896306761bf44cb40c788d24f9a062c097135626fc2bf8996812f025cbb18155018e5974b4d954d0d020e4402a80b5018a4c72063c155012e001c02c805b02d64c7406b81731ea2031cc33882e82e7016c02c8f7300b2016c1708f71072e25c206bc097000e05540b5876100b601647bc817301ae1a1a0b9c05900b6178c2f589b915023dd430c983d1ed505aebb187010dde1a0489781ab2792640a0aac0970e02001c37781550d025a6c89789333205055604b81550fe61c04377805700b65974b4d81a32b3e3884182867d0dd905563b686ef02e61d1c33b87f32d35025e3b680070dde025c0aa816b000e016402e805b1eee0afc0e080d725f9070602e805900b63ddc003816b232e07cc7b3820103fe21a47b7876d012e1bbc3b086790d663e340bb92831eb63dec11d8f7d03823e2c2d48938838326e43b687010dde016402e8fab0e423e243088f8e82d7001c04b876d0dde016402e805b225e05ac7bb8f8310d25d1c33c867f1ede07cc0bb92831ece3d6c7bd823b072e24c20b5c007012e1db4377815582e61d1c06bc1b11019025e38086ef00ba015c02d8e271bbe025cb2e912f0aa619e433f95fc812f1db4380805700ba016c7138ddf0dde465cc8181ff1266398cc998e3f1f560c3472b82e11b9e140471a960b126d001e377805d00ae016c0b581c101ae09640e88e271bbe001cb2e969b308a141c079875c800f117c0b581d11bbe015c02e805b1c4e035c0038e47304a4a82003c05d03a2015c0b580071cce070406b82590552398a003c16b00ae01740e880d71bbe)))) (q (q (ReplayFast.packedGroup 6 0x11ce1298c8088d74924181810313e111a652486c30d9e48c208ed11304ca1a5423481630e2a239440d82fd05d6099401886f10e12047c08e8467a70e119a234d91b24fa4e52233c5df0dda196426f445f8a563272002c005335d06e600281b8887700148fe4427800a486220cc00512750fde00283f6802300140084415800a1dfa208c0050f4d027e002809e87ab00143cf43bf800a486a1ddc0050f490ede00287868767001491543a189421d8431e439d8e16177417986f1327d0e36bb7811f0ce50e1e081864086fb16445414371966e48ba180c3df04221a4418086d30daa17ecb1e83d486a7159c91991a7026a20049cd417582ea4c3219fc3510e7a180a19dc6931b85068e0d181a52cb90ba639095ca85cb0274c9542c99542423a122c32b06fe0912157ca2d166a0abc1648b83041632dc5528c92859328b467382af196e0b2455d8bd2859351d464942af99260abc66f89a319ce0ba45b981b10d3e054a157c20919260f7451685270bde1b8a13bc5270ebd09a61d98bfe8413339c1048ce5062a324c134852f19be5f946718b35042228b4081827705530c0c39b881f106e059a13bc2690a5e337c59a8211145a2a9465b426984d2336c6498bff0eda1c045548a2c805b1ccc016423399722f5464a9475147d0826119831501f209dca3681630aea082466d82a9158248fc51642a992f6337c5168b3532d65b24649420982c609dc5e99343145a32dc28e8209166a521c560820b2d3a2e0a13bcbd304ee1da41728cda84ef2f4c9a18163196e28b43b4851d090108ce11982a917a60b249a1876f04ee0abc08f82052492208c477814084ef4d0c63488030d2a047c5c1820522fa058c13b42c997a6336c1648803023e0b961029249104623bc6db8cb6859331a466d856b2912081408f82af99be64e408a42a984660aa45e98bff04f60bb40b18c93055e2b04c0089da855f4af40839464855308cc5e983152e62338c0b186f709521c42119cabb046609ee0b18298846709ec34f831513465cc467181630dee1c44472881b046612ec2ef811f25de031c172820505920bf405a82eb071908ce5608163023e08141198c9284f709ec451811f040a0e241798b8318d22ffc34a82a926864ea40a088e5100e4e1c1d997cd11490aa666d856b196e14549d14299970647dc66f427b8e1a0d4a13bc71111ca206c9248a6f04662efa135c0a5014e535204cc099104a2342134c37f295a0cac33382458eda1c043b388ff293a603a119c107257a0c0c439881083db091492481ed055e0dc41dd823284b30d5cb25420382061e5a100c6d52ca107fe6a396ac83eb415c134826b1fc9074620a8314838b104418a41c182c634ca05cc75b23f602e496d83592b021cf40adc8852d8102e634e91fb03a20b74025803903820b6c0fa8283295a02e49af81c503fe0804081815a84033f0409590ca83ff52b47548d271da208448bf8486838b52b451f876909720cfc42e81c4817347ec0e882dd009600e400b81c103ea0a0c20694ad04ca02e40ff8a3f08ee1da205cced51d2a3aa476580911d9e644c11e85f126ca02e4231860b00025db43cd8ecd10ea5c7c8c28ed683ff47ec1ac81d105ba012c00982db03fe11c452383b706fa110cd0241ffa95a1da40818cae83a30d640e841f5a3f60d64cc988f903a3448414e41c1a5b6542a0d5d473060505ce2fa811d0cd905b6657994702e605b45f24173995e334455c850903a60d6c0b98ce5220251f443d889728da5a543ff8133330505ce0a391ae82db470c410887f1572571c6688a3f195e14fca3c84b90ade31fa0b3c64b2d0504ee0159622818b03dc04c405ba73a09741b0839d1b75016604d953d11524eda02bc72d0b3d001eba0937e800b001400388e502820164062813b0d92015c02d93f10f110316062803700b104ee02c8005000e23940a086f902c647dc4ca4059800a001c47281410df204ec4a48005000e23940a086f900b2016c0b38abb12b624dc0e0899482cf001400388e502cd04ee002800711ca050437c846b13321a64002800711ca050437b89b90bc65294002800711ca05049f08005000e23940a086f3000a001c47281630e2a14ac0a086f91321001e09d8007000a05b455d816788d6059c0a0416d800e209c00281410df257444ad413b827605b44a88213136504ee403811f040a04ea0b6c0071036001433582fc82cf1be44cc413b818a015c02d8951305e0a0a063c69b08862da4342405d82c65c0a02ac43b150d001e4138055027605b4003897d2ba2256439a805d079a262202ec005000e04ec0b1816d11de21044c388951036001402c805d0356081417e97110daa1cdc2a64007827605b44778841112a206c3ea805900ba015c02d938f02e608140e88007018e059c181825d06aa248c07b96f3010652c49fe914d1c41001e39a84492daa001a0e8c05d00b222549c788270faa015c4bf95d102ce255c330891c82e7017402c8895271e209c002817301f625fc33095d112ad05ce0b981ab818a13b40634173818a0e542248735000e020cbfd835d0b12161c9a2416d82e6047c10281ab02da081440380c5000a1c3402b805b04ee0b3c24241ab900e031402b805b128e09dc167893482e7201c0628057136605cc4a394af126905ce4d9880700ae016c965816d928a017402c8895271e) (q (ReplayFast.packedGroup 6 0x65a4144859b0436086492482fd0daa0bac27796d108c20f6422d820927962f32144c20527450a060a082dd11c9091613d80db0362047c14082452d925ef2122c73104890a0608f8bdb1772058c3638bde84f7036c64e99650282239440d8bc52492081408f8c5927223292133c52508bd09160a088e50362231a0a9d82b0505036e06d815306ba51ec55d93a9005609ac271415381b61dbc0a088e5112a054cb3e83572e4e15d4099824504ce1524cc184d1190d099e0a980db0ede00ac0a088e510f2058c3a482090532324c65b918d2e5e31a2122c0db02a60d5c0b1876f00565b8c12293bd04f647dc2b18ca482a705040b1802b000e054c122828104ce2ffa140c14102c6158c5fb8267ad0a0a0a122cb770ac62e0a0a9c1c702a608b60a088e51036058c08f820504cd054e0e3869f01b608b44b28152845b071c2548140838f001c451413b94c247dc64740db82822394015828101b62ab409d8c9281b70a0412281c70ede001c11680db277a0d7cb3e857502aa0504471888311ca058c01587492c720764144872f30e10a261048ab30a1a2afa140c7370ede001c11680db048a4ef41af967d0aea05540a088e3110600ac1408c931956321c0e384d5062a14648e74281ad92272c0a088e510f2041c745427196ee2dfc8528a66848b0504472822d048a1ccc39b878f2cda1a4c4eb8b76848b08b40a0802b11ca2dcc463872f04f5088629a9705190d071e003822d0ede036c9de835f00561c2408f97d92e7a481a06dc0fb045a1dbc0158709048a4ea41c4876504e20bcc38488fb0442036c0a884df0cfe071cb934271845a03ec384824505e600ac3788466848b00ac3868a950489099e2cd8468848b08b412288e50281091607d820510360bf42cd86cf118d08b60a088e5157608b407d8205093908b634e949f29b6138a10ac53f334102f605e82de83eb0914a3681f5295a189caab41f586560dfc18f98152529073e397979a833f415c0fa82671c6102f6aab946d033e65e410a4007800e460400380bd0282555c47286bb023e206c102938723d6162457a413b8e5e632a04dc1b119ae026c64e41178ece12843b2401bab661da2003c00706b604ec3b8870922ea0dfca369557022e52040e98c4301f24ea415e9887003629a208bc00706b651ec08b800728da08b40e49557039e573ca1e94b125461da2116c117000e555ca36837f22ea1c241ad813b0ee251c41fd82bd2f9206946da87692b665094144846a822f050447688ad11ca206ca368575000e555c1bf91750e120d6c09d877114d203e40b4947b022e0fec15e801b86b64abc00d938500f249d43f84117836206b488985b2800f64dc386866d000e09c43d4814111ca206c47380f902761d242068209022e05a428e985d279e223c5229248822f51b409d911d03521c243b8837f174a114c2ba98b102c61c341ca83590772043429e9623045a3d2c77f8fd10502045c73542718282555c35d88e522ea03e409d8749000e1034104872f01f61014138821e880b03ec102881b13f20dc446383a1a49263da1b8c0fb040a0b7640d82aba4922f7a0b4cd450e1d001e0039556801f2b3c0ec8ca4800f577c0b480070d720aac07d800f28b2621a007c00706b21dc400742ab8d72001c34e816905561dc41ac9059310e003a0b4c2ab326e64040b4870d28722dbc1b842ab8ee2001c1ac82ab057b0aeccd242ab892a001c138800706b2562ca4883a0800f6404386816328da0aac16e82bd000e4b8461a821f1fa21ff481243a1a8da0dfc3b8800707710af615e8169320264dc8ba82ab0e1a10141b8c54121d90b76155813b01524472155d9792752555c15580cf2a0d0aae3b8955f14d20dfc3b8946d0b7a50bc1dc427186b20dfc9d48271016a524470e946a82e7621c16e8172845b058c8748f4b1f2230fc83380e117b627c4155923f251905ce2c9991c827700ac386837102c604ec47a96230a7a05cc6ce413b86fe0dc41ac822d28da165c2ca813b00561dc407d9459310e1fd41dc4371827629a4a3685972aae0dc4220993a86e301840318dbe845b0d6ca3685970b2a0dc411687710d3a51acb0b993b30f61d92116d46d045a04ec5344371a8da08b409d83710d3a29a21b8d46d0ee2073c09d822d06e20fec3b0802b22661b6c34287f32cbe29a21b8c2dd14d108b61ad85970b2a00ac3b8837108921a6c91786bb07424cbc05a93bf00f208b22cdd24931cd16363838b5e82771bc43b8813b0d3244ca2c4c2eb05f904ee42e81630e1a04ec08f82052e19161e0d895648adb1bfccc84567a492512a297cf0329c114a633498c88a4f3a1c123451f82c611a228ec72f2669141e93281808777030c23f83ba897f084c19d4493a3621b549e2446b8ece2e9473f439d83120a942c687e3013d0e461c88b290c3d0e3647c811e82ab0ae40aa80f90bba1c3434c8601065a1c341c6839c82ab12fc34f85dd0282239440d81552c6249220aac4bf092629dc5a9846b0e1a0552235cbc50282239440d846a897f0504472881b097e047c10284eda4922ee225fc14111ca206c08f820524920ae443c8bc5179a463418a44938282239440d811f040a124a25bc14111ca127640d8493a4925442243c8f90c0d12060a088e502c6231cafd872f19cd050624081630e2a050437991128903058c92897f70281) (ReplayFast.packedGroup 6 0x34c435881350caa6732124c1e50dde14f4124424f938e3272124c1e5013e1a940018249049e099c6b88d4d1b363654061847f1a9e32740818107124a2b2c1ce911a84cf13ac6a58c9c849f043404f86f10dde34c458c81352c3e330a124cd8b1a96444208ec1e5062a099c12795731b16099c3788d951a9e107464e83dd0239079639d85cd26be172a00dc1e504920c9c00d842b1b02000c6b786f10db61b643779913050618fc120976f1aa9006e1938d81000635bc3778d7b339a006c11f888b1aa90c9e37784332c4635ea124c1e5049236041278359064e35da1accd79062a103c6ba424f81a2449a124c1e50dde0c546ba841f0a7235ea0f2c2491af2079418a824f083a35d2127c1e50de21bbc56e41e5849235e4352873b0dde07946c0842d086635dc6bd85c71aea15d41278a3f2b1a47ec689424f9af6027c69b8c8a83cb000c6b782491af2169437886ef03ca10ac6bb8d75049e0004bb78d550be2058c67f41e5800635bc12499790e761bbc2e785c7019a210c16281e50001092637886db0db21bbc1ac8431085236041fd8359086236046ba842f1af6000c6b7976f1aaa090412443598de21bbc2f0434788360c5216dca41020632c2124c5f10de21bbccd1423389d6139cb1f41d581f200c20d3c6f10db61b6437786393225068637789e2827b2c8c1ef8b148007664c001801300c6007402f946928b904d69cc96488243361c1858d7a80371bc437799cd1ab208449cc8cc880071d0c39d87410036000c08680b90756217442240b981a64a7a001c01b00061d0c377874125b6561c216843124d647ec0bf84772b2234ec05c812107561f3c6bd41218dde0cb4cab99a91aba35ea05cc6f10e861bbc3a08a3f07fe1da4afb829a80371d0c00d809da3f605f200dc003021a217439d86ef019e542428195ab1a61000e00180b90036000c377832d0746058c0a088eb0ff6048409180152311006e00187430e761d04936809d0172058c00d810d10ba1ac2090c2cb0db21b7c090401b828223ac3fd816324da0e8c16586d90dbe1d0c00d8c2f03420486194822704920a0a00dc1631aa249b4378801b2b6604f40908db51ac635041bf83fe8173058c6c0409d816202bc36c86df0171000e36c86df013a02bc058926d000602e61d583a50d5a0c8a001c09d24da033c00180b924da1d0c1d181350fd61bbc6578a3f02061d0c68f8d1b025234c446f804b26be05f429e81a718de34ac6978463068d04d63778caf147e040c36c87430dba0c440d081a902422384617855b17ca04340ea8aaf1a3a04d4119409d8dde033c378873b06b20eb416d80b505ce0d7c8ba840132260ed404e8da10716173432644018e761bbc20096c3092a05c4ca4435f8dde28fc36c86df0e861cec3a083ab074a32bc081884525260c8a1acc6ef147e033c37887430e761d0420282db05ce0d641d58d55195e56cc1af4359819e101416d80b50dde28fc39d84410a125ce440742db8dde0adc16d832d06b1110606780b525461bc439d86ef1ac6357cc89853d080205c4b614405819e000a1fdc63f322507563778ad680071bc436d86d90dde4abc95a82e303aa000cc8943478dde31fa04ec0b1014e02cc36d8741013a0d1a1dac6db0e8235221c5c6dd21f90dfe3a1873b0e82049493486b086bf5094081884486b31b6436f929c83ab1bc437781d4825b4e340964347a41e1a1216fc3ad1a450b7605895d6857b095cc26921485331a8c0418444852f04048f740598af60162144c6931661026607b8098812f22241aa809680b70bcc02d4281842218ba13dc73702ce0844a8f407780ee01f47a982f324964f4cb59814325e509e6a8281ad06c62a6a138c571052d09161ae8832843704347fc85c91d51027e04f821a823b117456240db8282239440d924930b9027e04f814111ca206c06d85df0de206c4384811f040a492428f830305fa0bac376811d285a2aecc8d862104f1047608f82050282239440d809f06064924a16814111ca206c08f8205000e027c181810701b606c4386851f15760474533422ba32e21a4a9c421b8282239440d80db000e027c10c889104e2045455d82112a5e50b4320421982c607b69cc800e838f018c032933c82bb0be4bce407f80fe1a6c09f8143028e01841ab96fb292a11d4bb5920d3276097c1c58adf0dd25d8209bcbdb2fda3a0a04fc0070e1a027c55d80312e4a097cba88abb06ae5c9c38486f10bbe0d1c13c811e813f08640e38a770436001c2ef869b01b60504477884111da22b447587fb11ca225440d816302ae06c43a48607040a630c387924905fa0c0c21b84490a4225845ce8b530daa0bc407b8bd302ba14d42a6857d0af204dc1da9205059e60b45fe81ed0456027a10dc14111ca206c5bb81531789071e10c8007038e2fdc100814111de2104472881b178a49245b391c284032ddc4488ca4838f086434d814111ca209c40d80db0362001c10082050436071cbc18bdb018a1eaa0e3c00701b606c410c869b04020814c5080f7038e0d7404194992ff5086e34d870d028223947418bdb118e1b3401881632d1908060a088e51036058c38784690282239440d924902c6617417e835d0106080210cc245043208140a088e5103613b210cc27b0282239440d80db048a0814387852110f2058c0d887090e921b1c14086f10bbe))) (q (ReplayFast.packedGroup 6 0x49245e9401b970604b401885df0d3209a4672814111ca201c00d811f040a479442c811d2f99006e6728141025a09b401888e51036013410e8ce7003607d408a426d825a2ffa10ecce5009a04b40188269028223bc420927307320d841cf81ad17a60d5c179834904c2087408f426784ce04b4108811484cf099c09685ed006233940a088e51036190492480f7025a01341ae948b0d3a338c5e985e300ee583c15e850684cf013409685ed00620d7467286f7248e045440188f1010654f45e983e92c1d04b61338ce5000e339c02680f9025a2f4a133c26701f22f4a133cce502c6337c672800719ce4fc47c042558d221cb49118755307509262858a4a844b177c34c931510b2112c00c8225023d085e1ab82f324960d24c4b825f027e02d20d3c0030e16319cc0980f302fd06561ab81c92c85026604c8afe826b0f7418a404d945a2b0402691dd1925013609a8bff19ca013418a8195034e1c14c64866919bd069e56081a7032a04d408982690501082633481cd8e0a63220d3cce5158204d40ca804d062a1ad466f81950ee6069c00185ed01fe0134104813517fe200c0d991d5297a2f4a0d3c04d04121cb46498cb716e65a92026c04d19ca14c456080ff026a050447687c3034e04c2026c04d032a1dcc206955e809b04d40268ac1034f06cc5ff404d826a043441a804d0e421034aef89752b0a3a8c1ba8e9c809b103474a8c130b8a0134ac194c8832b05645608a2d01fe04d40ed8bff19b606ec2638599021a3a820acc749055d04d60ac8cdb032a04d4672800719ce1cb40a088e702c6069c07d82051f0203e45d98a6f04aa2d420d3c195026a33940a088e51036001c673821701f2069c0a088e5103618cc0e6421780061a7c5c1848504fe07d6c158bd2839b2ccc5e841c181f21c2c3bb81630d364c94be586a51a6e15d495b86b7039a14fc2e541a1800647520cac0f9026a33940038ce702c606840ca80fb040a5c0c42a41a1834204d4672800719ce058c5e88abd23a603fc51541958006448c0ca41a1b0c2065666d81598b4a04d46728007098e04d46728163000e339c69b8aeb056603e40ca82650b4a050447688ad11ca209c37a8bd31582267c65b95ff05da474c7c083690a2a5b9426598df02b20304a9f833c832b169409a8ce50282239440d800701f206840ca80fb13f208142cd8480834304d4672800719ce06840d3cb8116a24e3457141a18b4a04d4672814111da22b44728827000e339c0b186332b922f4455e8cb509020bb48e98f810a2a581c0ac826d0679065607c85df026a33940038ce70ea22f4a0c9c203115104d609a810d065607d42cc8a2d106a1ef209ad857062a52b41958a2d021a20d4402850329910486108875e823b667c5c1407f8bd6008413082f902ba18acb38407191ca23bc40d8841060605648db401b87120bccb92811f312e01fc944400383421bc437780030ce6000c038801b0de21b6c36c86ef086610b43368643062235ea001c003024204746b88d9d026a048408e8d9d00361bc436d86d90dde5dbccc7411d8de21b6c3a18741032663bc08e821e832710bc0c9801b0856069a0c9d1fb1ac636346cc80031ae61d0c3a08477053a3464231826f16d50486377853f0de21bbc0ca40718de21bbc03881210326065610b8d9c8327343c090c40d003601c46cf80031ae20a9c69f86f10db61b643778195085a10c46c78d8b1b2a030c336860b0c86109c0c98120832b01c43778d9d0de2644c00d80031ae2367436d86d90c765dbc09acd5f013b0904141407180e2006c37886ef013a04d4b61819503821034cd685a50b7a644c00d80031b4635046b98d991b2235440218187054e12bc061847d03cb21d420841c180365b0c37886ef062a0c646cc8d91081e36320cac0d10b724d4209ac4331a1d0276377842b0a7d01c6038935f013a01c40688d3f1b3604d42149918826b367400d8d9f1b1e5b0c0f2409d8a0601c637886ef00e2027409a81c100361bc4377842b1b225b0cc89409d80e2006c001873b0db21d8c36e8d9f1ae234fc2e38d9b1b2a363c153848d008606541dd88d3098e156416b8a8080e3006c1f580712d8602746cf8d3f1b3636740f2c5010c1a333204ec6ef0a7a0fac00d80712d86000c39d87410de21d0c37785cd019a079496a926b322602743e386b1041a358a0f2c01b0006360c69e8d7f1af236046ba8d6f054e0654061841883831bbc29f40718de21bbc0388135886619ca038c645008e006c001873b0db21d8c37886ef1b3e35c46848d3f0b8e366c6ca82a7091a06c40ca850101860f546638cd12ff2321c65f922d114212fc0ec8d4f00e24b5c68b401b8de21d0c3a0801b0076087c9bb811d83e6652a04ec6ef23f6308c196401b813a006cca6409d8e861fac3a080030e8647ec14e801b0de21bbc16f401b8036027406680030de21d0c3778741034204740b187c723f60cb45348477086210bc6ce411dabbe027604f86a5023a15d409a81631a6e02745104135826a1d0c3a088f903360f9c07d413582c604d404e810d1a6204742ba809f0d4a1d0c39d87410d6234dc21885cf198504d62198135013a043209ac73b0e821d0c0b186b0823b047404ec743013904760f2811d021a0924218842f085204d40e08da11b3a364427d89c483831bbc0e041358de21d0c39d86ef0e82) (q (ReplayFast.packedGroup 6 0xcb40ef422f85e21b5a10dc0f902e602d40e1831502822394413881b02c61a8c2f6870d0ce6086c06297fb06ea2f6c295966483bf17bc80141c3828223940b9821b045e0bcc0e180f70c820814c4941c385e60d74a3d8083028223bc42088e5112a1a8c9fe817f27b604cc09f801b0386034c193826f07e2077c9c784b52ffd070e09f81c3296108be0b9821b02822394413881b018a0d74a3d808311de210435189f1045e190407b810327fa05fc0cc826f2962095c418426f835a0b2c193839f17ed08be0a088e502e6086c413881b018a08bc37a89f106ba51ec1028211066a2bc4929801b163e0a6412d8a8f004d08be0a088e5104e206c0b9821b018a27c404f835d28f621e45e48f4f020651f400d8b1f053211240cd8afa843721740a088e50bde1902106c4b9186d067e45a83ea8337096c4e8419786b6106a0c6c62b111a006a0b9c89111560504472881b23c603e49248b5282e3156400d413b82c604ec24041518f920f5209ed48106f50486102876919fe084409e4099a912081404c411385e619849e98077003604ccb0791d1107620e444a91192cc6233a049c14304ba072c31886890126178cc7140cd820e188a065c3552de60f3a05bc083032a0d540e18348816b1a8c1b4404f8a6e14240158773009e32042b780b51482334c14182db099e51d41c08be731aa082c3dd8b93181a45f40d98ad8816b00ac2848537062a32042b780b50d2202dc0908112816f0a0c5148657247902d60158d00809f0c541ec8c80805705c42c88593019614dc027802b0f326812015c0cb0a6e53dc0b981710b7a164c0a88315016a00ac05b8721230e20140668053298e067c05294c9031a047c106821a831b53dc0cd817906ae593a066c0cb016e1c84065853729ee05c42de8151062a02d402894c7299200540c689e0816f032c29b94f702e605c42de859102a20c5428480b50056463c47c8197019a0144a638015003202dc22881791bc227846ad8a5c832f032c29b9584819b065c066841d081e396c80e826f0591033623580cd082e39541379016832f065c1178413210e404c1378e52845f4244811826f1cd1065e72c908b04de40620c6c0b702f105ce065942f084d05c60a880cb0a6e1dccaef85cc82a34d7c06540ed820e2dda066d01104de393a065c0cb019a65e427140cb8502470205bc02b0e02068c2c299c102a102d605a80b723824b5490998e8816f02d429b88f8816b02dc06780b70f3202d48e482e6816b02dc05a87010ee602b40588591022e0b9406585cd032e0d7460940b58a6e013c3cc8701016a05cc93640cbaa9a5a6c38094570ee60c6429b80cb016a10843ce8b6e81975a6c38094570ee602c49988170816f1c040658293016e03b430b8c5301961c0414980b701da2a24a2b863708d252fc5b7838f098903b6015859306f902de3b995530a6e0c5405b80a70146032c132802b298e25d402895852bbe66ac00b80150032048c0a8847708a203b4a9a811f29861924337836d1c0e36bc0c6840f0b923bba0c6cf8708d643c472a9051031a08ec11740ed81961d1407644778d460f9a235d089082e4212234c0b528425ed2065c0cb0a6e53da065c7730896032a233c41510a1032e62987732392119c06584e288cf130c2e740c5a492470c10280c488c3555400d445f86aa10ba22ed7e51999116e015801a8007000cc6244598006221a225c0030ce901ae001806a888b000ca3340f5800603d2220c0030ef910ee0018c66885f000cc3a4429800663d2213c0031935107e00194e48837000c917441980061972208c00329191016001993e8803000cc1343fb800657f21f5c0032da10fa600195cc87bf000cc6343dd8006407a1ddc00324690ed60019356875b000c6d2427f800609fa1d5c00325f50ea600196a8874f000cc8143a5800644d20bbc00302ed0e8e001961c873b000c980438b800653b21bfc00327610dd600183a686d3000c8bf435f8006532a0fdc00303f50d660019412864f000c1d441f7800607da18cc0030e8d0be600186ec85bf158446797290b650b5e9b48cf4855f1a74cbe8f5304ba1164994978a80ab0bcc02a42adae9a5d72144c2cf16d509de0c5843a82b3000cc02404d8e0a1c9200dc01b009a0564134c35b2cc105d624395df02e9006e134801b0a6e47240acc15917fd09a65168cb702b22ffc00d87bb0362324ca3a8bd2842714dca8941f586ae1a7412e8f5300ee29e414d415982b228b410981f5055e1cb414486930b4a1cb40d896ad1635084e0ac81f504ca0abc3968a2d072a006c2f686930426336c649810304ee55941818315103e14dc41b87053192087c13482e10c8a3fbc273952c8503140cc74426d8206161a133c07711ed07d665b8a2d03ea0abc5808c9283eb07d466d421d8a5a0c520facb830006006c3b9867500990646c1b828282eb1d140cd415982b22e0c00d8cdf02ea5fc4026417599be01340ac8b83055e1d2466d83950e3660241268bd306c605d465b415982b2336c0c886450506082c3688a2c83231d6c66f415982b2339c132801b0e0a0e540268cdf0a5209a4141820b1b522f4c096c3572cc1047610582cf0bfe44e208ad25111de2104471911911ca209cc2a91a52a0a54ec939808503220ab405f848d1b8d006e1338cdf009a006c672814111ca206cc04811f040a) (ReplayFast.packedGroup 6 0x1c4141809b041612da038c09b0506082c0a088eb0ff6058c07c85df0006036c0768dc100362dcc0388a7f059e092a038c2830416239440d82fd05de0bc436a830311de210444a8003020e04146558bf719622ff48db807106ca0d9c0db854d0a9e2fc442540ed81360a0c105814111ca206c18180db05fa1b3c473816326c611ccafd82533236041c54f40db8d32177c001811f25de1c341a0409b80060a0c08f8b8f14ce0814a8e88e5103603b4181400f971e0b3c6044003813e0554007809b02aa04dc00182f3330e003c17b82eb02822394413881b0bc6036c13582fd05fe081407b876901f60d740e18ba9049a095c03e833d221604cc16e998703be1a742f194d50d6e5d2206dc1370006661c34e800f05ee0bd417586eb0282239440d836905fa081407d844b0b1e13641ae82fd05fe081407b85ba801f000c375816302aa178c02e800f0a1e3402007c003026e178c0e380db02d20c5405a82f305ee1bac3858155001e020c1ae8beb08822ea20b4c69b18de0834885400f82aa050400182f3026e036c05a800f027701746548bf705322aaa007c1630a4a003a06dc15500ba000c17982f5026e1a6c175814111ca206c2f1870d2fba00c422484110276036c17f8b75020e291209bc00305ea0bcc175814111ca206c0aa85e305061c3409b869b033e05a4bee80310892001c00d819b021208020cfc1370006055404f819f0d360f9a0cfc5e3038e1bac0a088e5112a058c223843b116a006c0d8805d19c2619421b96d503d9066e02e9737171904de0aa809b00060bcc0a088e51036055402e81370ed20814155413780060bcc0aa805d0282239404f837106ba1a7438680118ef20c62001c1550006004404dc70d14d200c2008c011013e1a6c00185e30e160be40a088e32232055402e870d026e083404d86a51a02066caa0409b8bc65074aae978709be03bc079809b0455066e00881370972055404f805d1a02331c2c0818da32a006a09bc155013e01740a088e32232178c09b89fd0d4a3404b099540826f06c404f80030bc61c2c17c84cd0282239444a815500ba1c3400d978719c2151c2a4843702665f7404dd69500610046008870d0a7205542f1823100060c9c04f805d1876087c38583ad0d360be4266814111c64464472889502c600c433980f92f9608dc8129747031a0772008c00302aa017438680310ce6001c0e08d00800704dc0018011016a058c0aa870d013619cc10a400f80ba003a04dc09f016a0174cc3869d0bc61c2c17c820d18de026c00d84df01e6066c9e98d01159e331c603833917bd066ecc385e306ba020c0d3409b8336067a008c09b002204de0aa805d222d026e0b1815500ba1cdc04f827918b900462f1870b0022021617c96b30c6207a4c1f401182aa000c2f1870b05f213340a088e505be1a740a088e5104e178c02e8369002261f43528bdf010a301a008c36900ba09345ef82ed066e301a001c69d0bc61c2c17c84cd028223940aa805d0006027c0d893990432026c0f48011026d07a61aa863104ba0ea2008c5e30e160be4266814111ca21e440d88e302c60554305828300ba0b7c37a857f190a264c5e58c6109e213bc107988b01fa3e041e981e900210b7e04f815500ba1b1443c881b0c160a0c4db8ca918f62f8466584f109de0bb410786f901fa49241e988dd040e00462ed80108137000c0aa81410bc61c2c17c84cd0d3a027c0d8805d2732086426e809b0aae4f4c472813700ba4f4c34e88ed115a238c88c88e50b6606b468095410d4a3c04773837106ba00f204dc8e32232017404d421991c64464472889500ba006c6708547086e026e9ba86a52a823402001c1550d3a178c38582f9099a050447688ad11ca225402e809f273208641ae8083000652e400d8ce10136459416f421980ba0862193c14111ca206c02e8c9d1a8a0c0c0818a2e85cb1a6424342c9a49227c2153ca75257a2f2214fc47b14e50a663eb8bc0852b4944472882710363e0406288d48503610c00d427980ba5f7a135c05d17bd07d60a381f484cf583cb588f5283eb0d5c64192ac83871a7414a829f053505ce1ac843a80bb058c02e81f504ce01740e1826b17721cb40b9869d0282239444a81c305e63d4c12e93d306c204cca6686a50d1210dc9c7801b0cc2275c54f426b813e05cc34e827904ce01740a088ef1082239444a81630386274c5dd826b05e64f4c09982812c122a8c33080932f3e006a140c173141a232213cc05d0386099c07c8163177203e40b9869d0d8e0da45ed426782e61a74133826f065e0504472881b038609e446a83a084f3050474188e484df0da40d842678e6201740a088e51036027c0e1826713a6231c2b7924904222c5a135c09f1819099e02e816303ea0504477884111c64464472881b038605cc1328bef2a7660e49398085091a02fc0c582a7130654bc1d941f58ade2cba02ec1c318b2070c02e826b05e605cccbe98ff013e0504471911911ca225445b81630d3a03e49e9826703ea19840998093040a31b400d84372bb217da135c1c331fe027c0a088e517f2231cc9c985302c60504472881b104e01740b9809f17f24e4464e815917ee070cc7f993906ba09e4592405d838603ec102805c83bf028c13541c3838605cc3518d4303bd086e0cd94b90102088a0efc21b0386058c2f6870d0ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc47b40b7816e051c1ab825d1822112c1a6806505de0ddc3bc40b781fa1cb4c048357016e046c12e93d3069a1ba41b093a5020a070c3528646823702dc1ef877902aa046a05bc1053012000c05b819501fa1cb42b0970e832b04cc07e854b086e1a7407c8092816f0bcc03080fd02420f7c3bc8373016e026c2b095e900b1046e04181950d46046cb2f953d2c9a45da12bc3752175006e0a3801a83a71d2406b81f5139e04da0b1d1a72232178c082814102c610dc34295350d4a4f0c07e41a589261b34b13417b8162029c05692aa82db0c243c1414582da02d4c8981e9000600240e0814482db000c0e1828303d200243f041458ba65bd403c413d80121a3c13f80c9822a035c8ac8140811315bc3f284d709ed01ce12b8a068013002442e400d826a095c11585be801303dc3bb81d306b6308c004832b02da03dc0e9835b02f61ddc611808901924efc1de800d00e6029c0d2948101f20c3c182855308520cdc0a2408981ee074c1ad817b184605640d28777027a0b5c07c832d002a065c044413d827a05640e9877706b60ee417180f702f6069495a841117560aec15b8c2305aa564419b82ab051a1b84346428d81ee0d6c0bd81a507724ad419b82ab05aa0ca4374868c80130ef418c80c9051a00221bdcf2d024a3eea1bad0c50a8a3dfa0b1c105221a050207dc357028e0d3a076c16301da15dc07d4371881a0f921b6c40d07e90dae20683f2862b108c18a43658ca20c521acc65706290d1620983148683146c18a433d87da0c5219cc51306290cde2a185a2866b150c26f432d8a86478200dc55d00350c9e2af801a8627112400d42ef889a006a16fc55100350b76227801a85af162c00d42c78b2e006a15ec59500350aae2aa801a829b053400d4147828e006a153c4db00350a7e26e801a853306a4200407780c611a202fc05f00ed0a560158792850b1db43f642798d362272139c02b174109be3bd87b8837315a40dc426b85ee111212bc5ed0d5d094ecb483cc80171acc383800a846f026c2b8811484634044827823b210908b6382935f0e4508ae1ed8314829304340ed814929a23a7a112cbdb1a8a522210dc36b1ab62daa10cc6a3075505160a2801a8007000c67f421580060b5a0b6c00302d9083e0018a3e841b000c4234201800621320fac003070507b60018c5a83d3000c68141df80065bfa0ecc0033139071e00198cc8387000c87c41c1800628020dbc0032e0d069e001940c833f000cabb419b800634ca0b4c0032dc1058e00196fc82b7000c8b64155800626f20a0c00319a104ee0018b9e826f000c6054121800631fa08ac00315ad04260018b78820b000c67a40fd8006341a07dc00319a903b60018cf881af000c5f2409f80062f1a04dc003195d025e081963e80f3000c5c84071868a596a02ec55b00350046c0d801a800f0bcc17c40038006058c008800700ba047c1028f811789000e02e811f040a027c0038be72492208c4778011013e000c141951d195900460a088e51036058c02e807100f229dc08f8205000e0044b6482c880bb025c03c809f000e01c4001805d0e1a644c680829517bd025e02e800700e201e41ae809f00061c34c898d0117be301c66783632a0a2b24472404186ba020c5f580972b66088c020821b1751025e34e85eb1e02096c15e82d880f3026c04f800700e2000ccb486990bbe047c11a8a51012e2d1c221938701ae0d6c0cb9425175201e4945837b240602bc8f083af2ec9035e001811f270e027c0038097168e006c03882050bbe1a640a088ed115a239440d870d01ae005c3008041007e3284bdb8671094a02bc25c91e10e1e06c40bc81ad0b6e16d466140d78006047c9c3809f012e1a642ef82350e1a4a24c549203058e035a04bc007023e08140b1822d0023027c0038cd91f025a42003c011157601c4008800700061c3401886990bbe047c9778aee802301c404b811f002260240fa80ed06260892076c5df0d3265a406394d7042d00463868071012e1a641ab80f90021025e0388357000603e4179998101f603b404b40fb8e1a03e444f40ed8cc2097403b93d32de6583c0a1975931c64ac49a282732df662ea04bc0f9114501c6001807101da03ec55d809681f70504472881b01da0a7c07e80fb040a0504472881b060603fc16440fd81da177ccb480710d3a000c08f978d040a19141e6809f0c42006c07e8ccf11ca206c9248bdb054e04245e240fd81da03f408f807132d2027c31085df079a5e34322820500065b3c1428ccf31522394352881b2492159c1818d37177a041c53640fd80061c34338933701db027c0a088e51036017407680f90d8a238c0b18003198a01c434e826505061c34137925b020a2b4c4948acd15562ad4538856d31125804924820f0bae176409080fd076e114c34b41058282239443c881b01f2058c02e81051782492410280fb016a07b2082c05d289e62045e540ed80ba058c08280ed15a632a4a3f81d8820b0504472887900ba04ec0828a71289e2f2a082c1410276239440d805d2386620459d8a7d0282239440d816300e20994141805d125229c49248207022903b60388f5306c20d5412e814111de210402e869d299a1a94780921705960e6460340dba9ee453c0ad40978d3a025a038c07101370504472881b050601743868031171203e4c158bde80e3) (q (ReplayFast.packedGroup 6 0xbb417e882110fe22b400581050242007c07e809b0e6e0504b11918b0afe5dd2019c00b023e070a005c00b00661a3c0a081c101fa024c06b805906d2021c0e981f50115016601981c10282026c39b81052c4601fc02c83132da9024e07c8022810f00cc001831302821bf40e0809b0e661a3c1b48087026e074c06b8363022a024c352874f13ae241a049c68f0d120934063408ba2a6045203fc10500fe026a043c0230ede0682019c7370d1e177c043809b0282133c0498607001603f42c080330d4a56fc48388950a8e10dc23a846f01162942019c0870282024c00580fd0b02177c39b868f0d0a10dc1108087013605040198093001603f42c086fd1132242c8dc889710f61cdc0559479041d02ae347800903ea035c00d819a813f002c07e40938d1e024a019c0870d1e00cc049c31327a2177c34582c10c0e073c23a94310117006c2f24033ac46041404d8141099e177c2f684530e6e1a3c2bb808b2e625c6c0f486ff0126059428283ef0066462c8de8877094a469c2a384370d164a2c23840338aee133c04f88a910f222549fb8547006610f44308370813f16cc2d880c1095621bc436884910be0dc432f8033149d024e2bb84cf0b59022e08281410aee588c04d85df0e6e1a3c29c80932f1a181c156867102c6229c2d8836f01165dbc2c64093820a05042bb918b10ee058c0ae408b81da0a44881408794ee65a4347809b04a6045406b85df2bda62040f38819062648cc345824d04b64e6c0998195064e0a7c013400b8282026c005853d0362278c1078087021a083cae088791152021c0818105042a04540da85751d3e51b40ed4087a8ea02ac06b400b88b605bc22d872f00d21dbc10780930972002c1d283df010e1a7ca5491d909c5021e00181c107961e2c084949b013d002e3b78069010e024c25c85cd0aea116c397819b011602d409e820100d21dbc1af800b0d3e0512045c19b0ede01a40438093097217342ba89e3041e022c04d806908b61cbc527843724ce0704c42408b8ede01a425c85cd0aea116c0b481a10432067c3c8809f027606cc0454093810e01a43b7853f0b96173c2ba84bd0126066c05e997709c502f6064845a8127083c034876f07be026ca3a80d6810f577c107809300d212e43b783a5010e07041e5809a812706b44f1820f0336026c045d69f2b81021e34f817726cd01fe0cd98a680d301fc2d280690e62007c09081ed05da52ac3c5820510f6026c0a096230d56047c001407f8242041422d856500d21cc400f917300fe01e40a9806880ff04143b7844b020a116c090856500d2007c0cd963e80d301fc06b812101f202ac04382e100f20a0c08a820b04fa01a40458d52810f0b2c05e81b680ff2aec06b407b8d424f5a00fc1550386071c2ef807f003e035c31882fb05ba05b200fc07f08b6041400f807b0135021616e802680ff02140e3807f104221fc04d868f06ba0eac0829779041d021603f882110fe1f6440c809b09a204840e381c303b21cdc347811503360d4c27a80d702b611941bc83ab041901fe04d8709038e070c03f876f0896045409f81e701ad01fe03f809b0e12071c0e181152302069c09f919f01ad01fe05580d705da050c082407bb14e050203ad35b022e0a4202ec7b3050500fe90b81f128b5008e011960f04ba0d54b7995a480470bcc9e9825d06aa5bccb3a8f530d3a22240498023002a01d4c82924b055e2bb417786e702e1008e049802305e64f4c12e83552de61a74444803f01e603ac0b9848b2eb100fe17993d304ba0d54b7996750d3a222497981cb2eb2060c0b9402385e64f4c12e83552de61a744448093007e0054011814d00f6021c053805c80f71a74444803f00460bcc9e980f3002a3d4c12e809300f6492c22186890d4a1a74444843b06c207a40ea820e807f09740498355007e01fc5878cdc807f0bcc12e8f53061e1a7404292f3007e032a0eac115026e03f40d98ad0839f0c4c237415d83d21bfc19e91a082971cb4397845b01f901a603482e1036e344413e414381365e4410740ab81561a6400d413f8bbe0214b43811e818f066c50440b78e12442c17c401f8136040c107401b86ae007cb4a80b7111202ac08d801b03b2177c9de87792336031c10b401b8136006c2b1872f05e60d5c00f834b06c2024cb4a8137036e44e200fc0f9026e02dc099801b0136158c08d80fd003e0d849278140815b1cbc39c97e9039d02ae04981d48153126cc1140a1aaca13ac3ac405db046661200fc2f306ae0d2c0a1813f0692006c1ca85630e5e007c01ec11d0505007e05b88890d2a097c130812107161de4bed88628037051c05b803d00ca028405480ab015a007c00d8411333900f61ab8319007a052c0ae819500ba1bac14f834b069e009c15f96d280bb0d5c049805d064e170c189978483931b9c3749795064d052e16b82ef003500f61ab8319016e052c01e82ef00360c9c25098f882970d5c12f834f069a1ba4cad403d832a0d5c0ae814b007a4c44baa8027069e004497288e882971de40e4814a832b0a9c16e83268237024c03c40b786ae0eacb938389016e54d43f9876a816f0d5c384838904dd024e55d8357016e056400f967f028e050c0ca807106861a74049811b070a017cb079265292a4bccbac870b02e6107c19a419586ae09749ff416f8ac6026a08dc69d003e) (ReplayFast.packedGroup 6 0x2e600480b8823704dc08d8c9d000600246528283041204a409d8df105c22ddc10588f91fd904eebf88002826f04a4004800302363274382828302561dcc5fb83c708962dda095c0030c8a63241ac412980ae2ab2090c0571555046e08d8120824f015c4e14121801204841b085a503622fdc52597fd142d048650e8009023616940d88bf72ffa4eec1b188b110825b2c14180091be23d4c5e2411b943a145c64340f585e6625c09992bf028d03be0048bfa81a71f142db409f847e3f7202ecf0700ba3f32030c06120a6090403cd2690f41018611e823b24d2424202ec12702523a72014c7e5026a0c52008c003013e00a40088ffd00c219a402e4061a18e0a0c00480111ffa090411e907124c20002008c003005201e4333915f085600a431680030052199c15c8a9d2b661c0c00880610c7e1b9c1d14079800600a403c90c70cd2000c3828a9d2b660044030807ba3221bac1d140798006004404f86450e0a013414180792b22202c39e848b00f6611c17c40238012500a008c01105e6027c06993d30023000c0048121013e0a0c014811b0e0a04ac17b80ef20e2290407a8023026e0a7c005986707ba43140088fbb01c627dc1278ece826f000c00482f700421c1411c83251882605207ac0030052199c15c90c72b6609047fe40ef8012000c38282f724da49e4191826b302a03bc15b85e301e904860018029231e10cc8aa411b801200a4095809f01a6046c7dd81211391046e00480290256616c08d909a8257084c001412186ba30ba08dc09f13e229041b18009013e27ea06dc0db043d00a601490c30236101c001812100521c0c393873f2cc1048600481211f7600a4861809f0256043435e8ecf2bd2271a095c003024200a4c7441218012000c01490c303b6304c3b987270e06102408dd0b1038a429a014c53b013e00a203cc09f01a5008e04f80790045045e3f2821d1939027e08b8fbb013e430c094812b1e5a2414767409f8006046c09091fb022e10cc8c7813706f63b3c01c98e52ca6043402580e5325a029c25d92e5013e004209bc009024247ec08b8fbb120a5644767817902d606fca73411b822e046a090c003022e045429b811ba98e01440298ecf002a028c091837a822f000caef82130012000caef926b23f6076cc338c0531d653bc0ce804d0cce3af208ad513000500a600180d300e63b3c014951281a70024212959680e704341ae87ea8053000c00485370ee600a483882e124da045403980d3074a075a014c009050616947d694f72bbe01440298e411f76005401480a302be1cac09181871e59045600480f70a760b8408a807380061dcc42e917d00e504569fe885c82130d946824105826649fc0a340f98012087c0ee843905c2354a076c009043e077421c82e11fdd03ae19e8cd280af0a0c001800901f22fdc0828c9d0ee600ac42e8a1d196250dc0d9872d178a015c65280ed01d663fc0d08b7680af000c0048bf7143a00ac6589437178a125c02b4105820a00245fb81bb021220ec454839b06c2002400185a503b604345fb81bb0e0a321c42e8a1d01261fbc8ed97191d3e15d4658871f0ecd04260048bf70faa206c42e8df123860bfcaf78bc505d604cc9e9410580122fdc0dd839f107a1f040048bf703761694643885d143a1fbc09840f9943a03e49b18283001203fc5fb81b3020a296c41d881b0606084465241058012000c0d8802b0ee62fdc07e81a1196252f45e240fd801237c207cc003036215cc24b8c5880af00245fb805518b22ddc10580568127002442e809281db084442e956481d75b74bd0400980060cac00440d78a0240a2064c75b2ef500260018009239210cca5640c7826a196a062c6fb0dfa333205ec57f19e502d6bc98c5880e701cc85340ab868a0dbc77c4009800609a408691c90a760024765958526be3b341b78ece813f608c12b409b828e625a04cc3c3197d024e0ed89c92c2102360818203123d022e6528cc7180e2c0468040878006635c1a8407980f2607451a40798b0201e203fc4ff199901e62bd8a2280d30a0c1088bde80b35314001403d845615ac12a403390a6563a018c00b105d008e14890c4803f52dc2ee84868037531c777400b815e472a001c09f0062000c00d801f020a06c404d800b0e5a236c43f814103364fda001c0d70136016406b8731003e06c4018800b0e72208c41680c5003e008c00180d70362002c0ef94888047002c01880d7003e06c453b803c803f00c400f809b004600cc02cc23700b20502019c777032d00c61418031003e099404d81210ade002c03480fd0e5a1ce441180330236056406b8105012e06e40a040338136007c08a9881004500c604d81210ade002c03480fd0e5a1ce4411801f00f260ac011c0f901ad007e0188265003e045409b82370016066cb1f970901ae056c01180690432041496c95ee806300c400f819b022a026c11b800b27e2580c0d2814b2c45007e005809b026e00cc07e8069003e006c06b809900fd006e34d801a80ff00cc07e809b003e002c01ed489011a01e2019c1370e92026c005803301ae07d401e81210ade025c107403d81ae273c0c8807880671cb408d801b06ae0bcc34d81210ade00f200fc1b10ac6116a005c00b038e0504005801f0066008c06b809b0e6e0166a3a820e8067002c0e1868f06d2015406b8033040a))) (q (ReplayFast.packedGroup 6 0x7c4a2a88bb058a06940fe82d90e7a0562011c57503e20cac85990cd004660d4c1e81fd034a056439e823480470c5486581f101d6008c39e80ec804707c401180ed834a0562075c16301d5008e39f945501da008ca29803e86570c548658a81034a056439e95e1215242f40f88491002211bc22a8c7118c615fc64043158c8a0c3e0d2815c8613069c2e5426180164faa0c5c2f30315089626b84a7193903ce192831f05e60882078c0f301e20be20cac1a70b8d0076010801d002e4bcc130868681d312f403e40e7af06089204fc19b026a135c0ca4033813e531c01940e38e7e1faa04fc28300e701cc019926b021a47ec1ab817c80e703a401980730f6e47ec934921124d6069408698e501c60394073992d065207a4015806106ba0a72030c01124d21edc04f926b061e0c543f7831d00c20c2409b815f1f5d0c76008902302be408218ac2e30f5e3fb204fc6450f42018404f430f857e0ffc7f640e98066484401c9979014a6394b29975701d210ec11c422d86120ffa045c09d08950026004808a800708b400141498012052203bc077000501060048040805700ac00142098412000a065c0090195003e004800e809f013c001404d809a000a184c00927990bee294800284b3096400142ef8722000a0d1c1a3000500b6016800285d30cfc00142e78012477a171c0092c3101c6004807085c30ba400142dd8012619a14ac009052a000a142c28500050b5e35f800285a7002421c42bf8012109215dc0090f010ae618e8002856f002499d42b58c3e000a156c00905a50aae0048434854f0024c2d429f801256b2146c00914990a2e004828a84ff0024958427d8012582a139c0091e4109ae0048a3884d3002478f425f801249b212dc3310005095e00494ee84a70024b344251a892000a127c351000508f6004923684773af400142378012489a115c00930b1088e139800284430024c06421dad72000a10cd5f30005085e00494e6842b0024686421380122b6a107c00924c1083600498e2840363b400141f780123d5a0fac00931d507ce0048c0483e3455400141edb192000a0f4c0093049079ebf0800283bf5ea400141dd80125d2a0edc0092f2d0766b25800283af597400141d5a31e000a0e9d1c10005073e00494f2839b00243ab41cb801247320e3d12f0005070e8af8002838314dc00141bba2ae000a0dcc723000506de38e8002836b1db400141a78ee6000a0d2c7050005067e3818002833b1c04001419b80122fda0cbc00917dd06560048bec8323002453f418b80120e4a0c1c009180d060600482e682ef00240ed4173801227ca0b8c00913f505be0048c0882db198c00141698cce000a0b2c00905c1058e334800282bf1c84001415d8e52000a0acc727000505360048b5a829700244ee414580122d720a1c00916ad04fe0048c02827b0024606409d8e3e000a03cc009173901ce0399211014a6394bab80e901ce566a039c0030cd201cc0308fdd204608fc03c407380e64e1cc72407db1d2000a019c003013a01f4334813f2d82000c09e8ef102863b1409f809d00fa00441e48717004200940fb81f103e63aec75f8045085a4b54ce28eeb1dca3a7477b9327017e062c2448032827b000c09f809d00fa19a401d8223013a01f42168eeb0906051491281431d8a04fcbb78ebb054604f20a2c1431d8a04fcbb78ebb0546004496a8e9d017e027403e842d1dd6011c1ea8187031239e41868edc827b078c09e826503e6094475f4143a5b604fe00480031d6204fc762828302b23b1410880090006027403e866731c63bec0a1813d0cd233f434e936b1d7618642168eea8287000c004809d00fa4ac4936813d04ca199c3a498e31df61a749b58ebb085a033c77592bb0c3214bc75f413f827e0a0a0a0c14f23f61fa4048413f80060b2c758813d013a01f4333823b1d7651548fd8292827b0024001809d00fa19a41708ec5086a087c8f18eb0826f0024108843480fb002403e8ef905c2051203ecef9028a0024001809d00fa1db409b955b2fca1c0c0a699790f624b8c74e811b06ba060208dc009139101f60048003013a04dcbf2814d02363be40088283027e05047628e9d24da168477b8cf70b523bd438f814b06ba0e940c0831900fa501209bc0091df2050c141813f1d8a49b40018009027a053404e8011026e16820a1c0030012050c0ac8ec482b7000c00481598f3256920aac1cd000504f60a6811b1df200440ac81551df604f40ad8eeb0c1a34120adc3b5081504f677b813d013a39e415a84fd08563bd20acc003027a0044b2e8153060a0a1415a4155829a3be41419147027e3b120a9c003061a59720a6c0091df24ac40a2414b8012076c4e68e9c8237000c004809d0022046c09bc2d33191046e08d813d0362052c77b857f02863b1409b828319da08445528a308287050c77c414b80121d2477c800b25ca0b9c0a2cec5028704fc141413d80123be404e8283027e3b1409b813d0b4a050474e8bfb037e289a0a0c009027e56b4762413d998e192c09e8cbe827f08fc1208ebb2ede3ac209ec45d000502760288003027a3b1404e8ef907923b94a7b8091038a3bac3148ebb003200ec75883b10e3104f600180091dca027477c83c9038a3bac96980192562100a04ec09d33263b1204ec09d11f23ac209bc009019e0b8435092a30c11) (q (ReplayFast.packedGroup 6 0x129cbad802718b100c68fd80e304ad009e0df808c8047087c1ff82bf1fc900760bb811b1d29003e29d8001819e03540004007801e0a0a000c001000e067c0e1816902b205940dd400ba8de47949c3803b25d2009a003c0cf034a05742168001034a05740b18645022a05940088007003a002c12d9074801704540f8800b01790076000821f004605942d38d451ff6036c7f24007800206940ae8165000e0bcc018801d01d6101417981a502ba03ac19281590e7e19fcac8834e803b0bcc05981a502b21cfc39e811503e2007411c832109461a140c6829100e20722018c11500fd001e05981a502b21cf408a800102ca001c97e8279086e00c2003c1f105ce06940ac873d02ba0004075849b189e12b41fd4001838a1cb401f81a5022a00040ac815d0046191406781cb02c6031401c80b108f209fc00386a5092a127c2508011015e00c40c083c501a21d3483a890712120a8c45b804509f2030c0e6832105d6233430a81ef012a0db2061d6b32b2617acb60404581860a8c1e280c5008a03bc666836b0c2a214442b885310be47d41df865f087a10fc0a783670bf2115c6238cbc81a313ec0ed40af834a056400380390936125439e846e800f00e406780d10aea02bc2598006815f03442ba803904fe0454011803f000203b401881d1086e41e405784a281db00e406783fd039606940ac873d007e07c4ca0817b04ba0b9c25640d1834a033c0ae842d0072029c0f880ed05ce034415790d081a3033c07681f100720b9c05380d109660abcbe140d1807209fc0538115004600fc00080af0062004415780d081db06940ac803904fe1cf408a803f095a1a1403fc437088600c201cc03903ca033c0d2815d0862001e00380108073033c0e581f1041a03b2003c0cf034a057421681cb022a008c01f80010352122c93b839d000e00e4a8c90b500fe3cba01cc42d02c6169c64e8bdb041e13ac11982352fda00e49228110841f428c10790ac8353033c0d2815d085a072c01f8001008a045401181f5120a06a464e823509d6040c08390a3215a3ed485584890562030413b42359da63b5c766820f89f6186466641e5822a00fc0f8981881db06940ae80cf02c6072c0ac873f0e7a00fc0f892ff1406313c22c40cf834a056408a80cf01d906a62d785a71f7d00fe0f2803f04be09fc95c403f83ca083c0d281590e7e1cf40ae8115035200fa107c1a502ba0454a2a82d502d203b20f2c1a5022a05640ae873d0e7e0794a2a8169041e03b20f2d76f053507860df819a838b07c408a81c519ee334c2858cb0838b045401141bb834e03b20d4c16301d90356218830e815f13040e58237030200c430c8437015e13ec66640d18d4a10dc07681cb20ea0354068800081ab1a9413190cf085a5464855845518f902be07681cb03e251345939075170a434406880af00010346a2a818c815f098c21890ce806307c406a8031289a2c9c64480d1217d00c60f8802301da072c0c080d503c200440dd81c500020a8c05781e525ca09848608031093208d42d0831b03523cca0f2d0d1217e19dc33e868105b102be0f880ed03960714057800b21a242fc33e9959034a0e74bb241c583e2071400582c521a107160e594550472005c01081a502b2057439e80eb2e8506ee0f8802301da072c0c080d503c20a0c0f2823b00020a740dd81c5001d0a7600582c3213d08ee30c8ccd19e6145c51e41e581da072c00881e5046a0a0c0f88361038a003c0b78d0504760d8c5f181a52b85071607681cb0022079411a81f10c1a1864000823b038a096e8678163043e0aac8f19000847703b40e582dd037508d60f88fbf1f72002c24c80bd8c7a02f42d041e585061a940e581f1004616bc67b8cbf027e33cc06284f9072e1e5430986191e02517c00082eb05da60f49ce8bda83c341bc83a849925ca513401882610c7a16840088fa520f241a40d482b306363c6a06ac181004613ec0e8906f03b6004424780d51f4a16a465f41d181da072c0c0802309f6333417181d10022076e2d38cbe83a3072c0f88b27170a06ec21881e0837751548f581a528b605620c0c0ed030200445938c89037642bc068c0d1241d06ee0dd81cb82d2070a0ddc437164e07c45c284310376057439e86e10d09060601181f1030216bc2d381cb1f6d0606076828320da030c0f88cf7197e04fc4d482cd03023edc0e8847f0b0607943d141d183e2072e85a81c5839e4a9a0c0c0ed050641b409f82cd0f2a26a406181f1035a213c0c090b525ca0abc0e5418188fe0fdc43587a281db008c07684c1002207441a394f7214645c46078c63067231c2076d4f7004607c40e280ed03a206048a88010838b45c463a4181a9ee07440e28011215641ac06884fb09920b8c247936c81db008c851834712ea004206dc4fb05c5008e01180ed033e056439f873d038605a412d907329ee036c7ff829d23c60aaa076c023038605a40cf8159019f09fc067914f29ee0ada011c1f100464324972800b0302098414180ed03b64f440c6945529f600ecaf141db83e24b9424c80311f790636344868d0e7a1b840ac40ed83e2008c86480ed050600441488d7d027e0c54865818d032e076c0b185e9030503b60f892e5001665cc9ac92cd017b06a411d402383e2008c66680bd1a09008e18a90cb00460a0c0f880eb21ea083495194fa81d7) (ReplayFast.packedGroup 6 0xad417581c7153202a49b8868b00760a4c347802313c246c2025c0210022018415a82f503ae4a54a9c802d31f600ac0da81a500ca01d4051804a80cb0c9c032808480c3000401081a505ee10641944011838e00b401081a50dce1ba4194936f002219f4193402d8042069417983890572071c194867f08d900960868223004a00ac0d88003298e077c07382830fce03dc320883b005a4f3c115985d037e01ec1cf402da91255945ef86cb00590096058810c8043000400181d30616071c45d97570002069400181d30616071c45d81fb03ae0184111855303fa07e4012802100560cd416f82c70d161d140ee406180020c2c18881a50006074c0e388bb03f6075c8d6802b02ee063c08581fd03f2078c0128021066a008c16f868b0d3a059415d89e11cf63a447498e711d2e038419982a10f99004600081b5034a0c3499980108007029400180010126087a001c0010056057c141809f014a059405a82230006142414a842b00d61e3405b860900c2054c1168077063a3f7411f8fec80ef00ac14a81650f1a182411691fb02ae029c7f48e051e1a658403b40a785c602f480e80d71e2501de7f48ea71c0a3fac7868ff12422118c28085ab23b2317a030c00102be027c0158283014a059405a8003052a02dc3048223085601ac3c691fb02ae06c40d280770dce174437482ef0fce02bc03089052422639419480a723b2036407283a7021e4d6c06480b907f23594b37826a817302e40c281390f96214c05e8fe91fd64a1c7fa40bd847e3f6c70083c11fb102e67b0823f1ec502be000815f034a39f40bc81332b221fcc1948361074e02bc10d40b7a3f61d140be40af8f1a36bc05e80ae80ef00040af8283013e000c0528165052a00ac05a8223085601ac3c691fb32f20694c3682990c0a1f9c05c8e7d02f2068c3f9855301e236bc1e8832d101602dc15e804900ee086c05ec1251e1a08fc78440b9b2f2069405c406b80020a548fd9979034a01ac18586e703ae154c0bc80b9aeae594c1f440b582ee043401182bb13c23a8c74980b304823a32052c02b0162046c05280b1036a02d4143828b063102d6000810d005605dc141815f10ba02ce7518e932ede08fc74740a5800202c4086802b02ee0a0c0af885d02b602947498e8d04823a8a058c1b5089502be46c89f0800700040af81b500050296015811a813f00ac29d4011805606d400840958002024e0af875a80d70004185806b038d01ee01b8071172600ac5c381b5033a0afc5548b7680e309f400082bf055a00dc03d8b8700e20bec4a782cd05a20d045bb80878dfa0d8c18b82ed28ea040cb898563297a188c3df8907035e04bc3a791b90a6612340a8407b857e13cc13e4071806e0aaca978819223201c45c38db104f901c600082ab05da0d8c3f3881d035a087c3a4832f034a04ac038815f0382403c0f4805280e306940d3807d0a0606e2028c03716a5013601580570ae20134028872d0e621b3cb518bce80a3015c02281b30056015c2b8828313ae084441d8aa503ee0e6a026c355034e10ba022c02b034e0aac022845f0d89011615581b3005615c4680943717be00fc8f980dd1e6100fe0d3868f06fd007602b8571021a00fc05c801d036634841cf97211076206c43c85f328f2331a00ec00102ca15c4156801d050500fe00080570ae204341568d25007e0114141804d035a007600e97bd2b5209c200ec02b034e06840f389f10f5a007440d912d147501360d38275073e27c441d81a12f7a5822022c03f021a015c0d98e93042a06cc6928571073e210439c8e930056069c347837f073e088441d8ec310f251e40fb403f821a015c2b88023043e3a9c1ff81b3073e20ec43c94790f5e2b8201cc2fb0719008e007885d04ca043414182cf004605dc0b2811b1d25008e0078283059e082c42e8265021a008c104821f02ca3a9a011c26510ba0a0c105800f059e04340b288f91d4d003e0078170803b04ac0634017835603ba007c28310ba082c181882110fe066c07794a703210036225977a800300340ea800f08660002008c07503ad003e006802b001d003600e825100020704141803901ee01344029587230e542400b935f2bbe0ba4051801102460034011803f06de1f9c7fc400d80020704aef82512a1253dc07b8265008a11dccd5800d29a1013600e8001038200540284039803a0a0c026803900e20804086407180020704128866f0c1623e475494f7100a4d7c0488ecd1d964f1c008404d803a00040e081a700e100e6141801d000207040d3804d007201c61278016809b17b410f821100020704a638ea8807300040e081650556531c760401d803a024c02694f7010e00049af95df298e004473e975b00e23b2c112809f007231c2026c16900620132038c16b0982004408180b4808b3ca47658e3d26fa3ed200ec1a5008a17b400e8a9d28b256cc03d401d80e202540078001008a10cc0268f0f10e20294092803101c60072052c5ed050608444059002812b069416e807101e605dc245823928aa008401282f506460be4153833501f501c60fa95910126003c000807108660132038c73f154e441200bc1a500a6014405280a3002e005411c81232536062c18f404580e2011203fc5df090d01c6000821d0a7501166768009801228da01fcf2b1f6e049476640398362000428484c10022)))) (q (q (ReplayFast.packedGroup 6 0x32c401f8003004e069c02684cf0a2206940f681b9009e007c0d08be728ea15c41d28ad8803f0a0c5c982d304160c0c1c0881f026a1fec680824b0d3e007c084404d8006334a013ccd3036214440138cf6807f000c09e402f89261b343679476800b0014026803f000a19140b18283005e27a40b883c7146d00be01f800500b21a9c14181630fce087c0b2864500c60aac03482270c3200ba035c4eb01f900be14181630fce087c0b2864523f6140c2168e0b203208c405d82ab005e118c255886d245a01bc03682cf0d26055c10b805a80d3091cadb87f70c82040c5bb4063a3f6140c2168e051fda3fa4ac68fea80b71f9c82d82aa80b300fc00280490d4e01640b1828302ca087c3f38fef05560a0c024864523f6140c2168e0f063a405480d80bb08c6186425595b722b621b202cc005009b012c024860b071a0162020c05714d500fe34e8005009600fc0b8845f009a27c4141860b0cde28dc108957b30ee5ef40d681e7008100fe002803f00b601e4141869d00c601340c1406385da09ec0cd947501dd016e34e8068807f0a0c34e8265000a1914353803f0206018c02d8bc500d30d5412e994b00c9018e01f8283000a0844081804b10ba45f4652403f8506099435386a90d4a00fc1028211040e018c032811f00d1019634e825d0195018e1b194bd141206bc0de824d1b8e62a44d8403f8606206c41d86a7000a1914141826500b600fc5e2812900be099a01fc303103620ec35380050c8a0a0c132805b00961cb4352803f02ae08041d281b104da019403195892fd900fe002864505060c0c40f87fb04961a9c132805b0d3a00fc026c16300fd00fe18188210fb200fc5ef8acf05e64f4c0d985712d4100fe181881b1076207c41b869d0e92222413280050c8a1a949fc873700e201ac026803f00c501ae08d80770735016e6d492f130ee149c16881af03d500163ad828300b60d94002807500d603dc42e8085020602046528db9078e094c5bb4085946e28741088135202d01ae305828306ca531c03584071ddd0206141901709621f9a03ac8f900b7087402d406580ca01d202dc2830102192c02d4081800a32940d281ed146e06c467681bf0a4601d4101874b282d016e0aa828300b628c4108809880ef0d841b1906517b5016e14180050e5a06c42ea86fb0c161d2435282111cee1a3c4448071279e5ef4020825d00b61a242bd831280831d244f88041023661da02dc74911123d4c02d83610226272a038c1bf30ee01c403a8b7702522f147a98361022501d60df85230326549a038c74b0afe46fc6438387107501963a591be80371cb451b8a310bd2284a002c2830036001430584068037066c002836502e2040c032801a80d7531c4ba80ab1dd1001635386a90e9206940f68005034a06e439f81ed027e182c0cd81b102e2040c0d280ef047a51d41b0826f00f1001609f81710a1203bc0cd81b12b8251d414b800510ee01e40c88361234e03d2002c249249a4fcc9f780c1030e04940024065867a03ba031ca7304022f6a030c51116fd0176031800921ea0b041398843170a0652000c2e1000101461838000809706dc000404982be000201dc30d000100ce04e80008043015c52f4009801205a4aef4009804200ec024805d0066012c0bb8357035a06c4a1780c900121e2c8ce8051042609b4164405d807605dc8fd926b03e606640bf405180065c8402882d300e20a0a025c0030e5a03e2004c0030022066c64e828300122f14108987680930004010803b011605da01dc19f03da577a01bc19b30ee32c2019c095004100c6b07825d2cee4e22016c19b004b00dc5bb4021833e06e40d3803102ed00660cd8b77006e0e7a009c7ef0a46321a008ccb100070084001803b2c75000e016800303a619140088013050627c41768295006609a41f189e880270a5400880250006074c0158013036201248fd850302b600cc0bc959100ba0a0c00c8c9d03362ddc07e81fe8033040c04680911d320d1c21680188093009400181d323f6140c0198e7d0091004e00880250006074c8fd85031cfa004c0198049aef6058c2ef8174806702dc0ad91fb1d11004e016802b00262f6c0df8078802706c4b1f809703c205aa008c03b000600ac0bb80250026074c28191fb002203fc04880330236006201dc003100a074a00cce9f1d32563474d40118002004418680030056009400981d30a0647ec182828502ee046c5638ab700ba145c7e58fc9078237fa009c1270002000c0e9850323f600441828285005a27c41868361005605dc0128023139603346fe8107026602447378df71bf257e46f14011805a00840e381d7002219fc340806131f64a54a9c832703ae071c008867f00c24a5401698fb005605dc01280210006074c0da81a500ea028c12f801323f6201428192a30f0a006402b8dd1020205046f640198056071c008867f00c2000c0128013158e074c340995d0a0647ec01082b505d62174bc88d5b1525004e01681b5034a049c4f8811913950046008800303a6004c0b182e48027075c00181d30cde071c025801300320b1c024993a8033012c00c80130042004403082b505d6075c94a95390aea00ac0da81a500ea097c01d933d036210dc032808107460a4a032c02316e22784b0d85468077075c01581a5036a01d412f872f00960064010801100c2) (q (ReplayFast.packedGroup 6 0xbe0078165043e1f9c0318218805700ac01280050e9200ba018c10302e100be0b88007801e012410e860b0fca001c00b402b8022060a012c283005600945e2803307bd00ae0cd8363306e2dda012cc592926646c0cd80050df646d43968025051e0d845e28b7706ae0bcc08e8565013500462f68011033600ac39686fb000a00d4141864b042246d40178ac3006239dc13d82eb009e00dc62c402f8022066c01580050df60a0c10891b50c9600d4305802f00ae010454981a506aa0144348808f02c100be008819b0056001437d8283042246d401a802f0d222ec47a9805f2c1e0d84165828e805f0a0c108864b040200ba01bc691000a019c0b08565050100d61418033002200d41d28128806b00cc008819b0056001437d8211236a00c41ef804e8063192c0cd83c7169d00ae019801102520a0c015802d07be000c5bd887d179100ae0088283005632c2017c1b100cd00ae108864b005606c4c7f8066805b00cc225401180660a0c016800302060044b10803113da00bc1d28a14805f0a0c108864b0ade00ba018c0330422192c34995b92af622fc4f8882307be0bf43898a14802300cc01681030506192c396803100220f7c7f08a128023004400286fb005a040c141821113e20b248da881f2dbe052a008c03300620e9400286fb005a040c14182110c9600444f882c9236a207c0b988371e310046018802d02060a0c325820105e600143968fe1141e3d4c9e98361002100ce025800e806356ec016402f8d22019a016c283005a000c10887df0066192c10886410ba61cccc0b803f06060f5c1f08819104221fc520890711821bec002874d0c3600bc01884cf27e900be17884d30dad00b614180330c96084432085d3000600b40178511006a059caa7873307ae0f8427083031032334c37d822f006100d63da828280670844154402f805a192c10886410ba600bcaa783d707c25304181882110fe570427884d319a600c648388c1000a1d3430d861d0912011c114846706d500be45e88bf10fe208cb16402d8c96174c09a88c2803f00040074017b3261b0484940158cde003a005c169001d001e00592d52bbe49ac44d92d7002a4a3c1698009057e003c0b18017000e0a0c13e802d000a0a0c00780490a221f9c81340178012001c00781630556174c15f802d05960a0c024864500ba09cc3fc97d904fa1444c6082890285002e005800f298e05a40038163242203dc1418645021a02dc25d977b00b5002e0058283005a003c02482bf020600ec009821f0fce1f42009c00f02c60e32005c00f0026002c218842d002e0afc8fd800f02c6087c01682830fce040c03980911d5a5634757401785a6003c0058169000e1bec0b1842d08621cb4155802d0506087c09b82a50596003c02486451f323accba99015063a406c05f818904560f841eb84e5008e11f43ee922907aa08a406f8414801700b4007804900160afc3f28017003e040c759401f823e084a00bc00f00920e5cc104013857e0a0c0078049006a3f1474b806b1f8500460998147257e15ec44c890b0ea5003e3ad8003001e290450e8a370bde004450995a90ade0952008c00f146e000c0088a410bde0a0c0d2872d02e2287400982bf02ca4f3c10f828d1b52202c09589f1001206c41ef9139014200ccba94013801e000c0088a4102e21a8c12289f105e6096400987b73125004e351808306ba4ff40bf82dd039e5dac6f540118006003c09380110ae2041c5208a370e5a275c41d800f02e2049c08681a5050617bc01f81ed02ee046c1cf8e8d059602ca008c9cb001f004c007885d0402069400981ed0506003c42e80110206066c0168b77041636a40968bc480270044396800f0206066c0d8816b0506004c5bb8c1d0eb63292009c00f10ba040c0cd816b037e004400180f70026329453b8055178a193c01b4013850606c4396819b042261dc5e282f3002647cc1b09897013604cc2bd80ac80270d74c7f93fd053e0b740e780308023003c0818010801f007c009819b002e069c07784cf0a221bf40d281ed050600bc0a2800f04160c0c1c0881909ae04d40cb81832e5e5e3403c85d1311500be1418013002e06940f6819b01de1444267802f030600e403c94750ae204ec0c840398d42069c1bf402f8336084409a8380804f0bcc04d91a901e9005e009819b004e0a0c3ad81830422005a013c13f002700bc02c8013003e1cb401c875b004d00e665f81b1078651d4102806517b500be1418059003e06940f687e500d200bc021806d00de2d4c5e6820b099e0e0409a803917bd01be8e1807b182901b60d281ed0259010e0118a66805f01640d281ed0fca069c02181a106aa0764347802f09624d8a021c059034a07b43f28069003e080434e8a7307ce010a034c57103660232021c7e5297a470c0de882110361f0c43f883b025e0224939804318c60b3404340598026007c64e81a7034a06e4284812904020a0c0d2802d16ee082c1818da9103e208440d8bc50ff61f0c41d82f3048604bc1cc82272551013e01180208027007c00985a5036201360df85230119004e0df94bd0b4a06c4009804d1036225417f82eb190e2f1409493f3020a66c2026c5a5036222a42d9857f190d006608b81b1011a04c406981290f861294bc9883f003254f462c403f86b2031a013c1b11a8a5e0cab2401f8006) (ReplayFast.packedGroup 4 0xcc003800f0092002414185cf094a04a40078645026a19942f3885b0052272a003c1b1050604a442e803e800b060c0028283000e003c0198211033619140b481350cca06441ef80791b56112c1154007800205ba002c1830336065c14180310601000600880050002060a002c0110006000400b8007036200740028ca5009a33c2002cca5000a148c6764005820600140d88203120e510c1b0836319da009c5ef401d800e005c0008003003a0044562812115a62c0455a400780020074003801104022b3a00bc0350003003c10e8001043a001c010810d0252217400b4021843a12c200ec157021a003c02480570022008451b801d19da148c0a4401d8022055c0868021146e015c0838045003900860ab8057020e0082011c7e500d1008610e800f0002005e007804902ee046c5028e9e800f0a0c0038023028a001c5338017043a001c010800f00920594083810d004a277c763402584d201840344017800e00840088a65020e05341558165021a279c00e81771e99001e00180071726001c141800305a6082c007864505b6495c1814007850600cc01280050e921cb4305802b005e003c10e8049000e0a3c1b08363002e27c4b97835705e61184b498563023a27a200bc7e5002d001e0038268805f00443058015055600bc01ac011146d))) (q (ReplayFast.packedGroup 3 0xa0c02480210fce087c0b28fef0fca28da004c015001e01240108009036215bc63b80e900a500460018015001e0a0c0248645004200240038005026a08442f3885b120e004439b81b10bfa01f40168309117e129410f81650aea208c01482fd0606290436484e92ea646e2008c00700420054007828300060024322803f1cee12fc07b810300464f3c00786450402004400d402393a64ff45c94021800632c46528283000e008400a8009001e01244ba807c80430844396800f0c8a06c464e833b007a31640088b76801b00cc006401d80660b5a00bc0330775004601983a4800f001c0908005159e008c51b4007802a) (q (ReplayFast.packedGroup 2 0x142400e8cab0a223332002c0130009000e00f8003001e05b40008cf30006003c0b6800102de32ac51e8103037e0062001c00700060024396802d01f1002601080110012040c51b4009802200240018021000e0014680800d23e20052006c017001a31da00bc017048a2f7a006c45309ae00349f24015801e) (ReplayFast.packedGroup 1 0x14001800b0002001c0098003001e28f4322828319f632ac1e3810300d22e3c1808ad5248a31f2003c0030002142400e8a3d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38810 : (runProg 6 (evenMask 217) (s38810,get4 s38810 0) p38810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h106 h107 h110 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38810 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R Z7528 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R (R Z4839 u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5632,Z1797,Z1797⟩,⟨(R Z2607 u98 98),Z6946,(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨Z292,Z3715,Z7701,Z292⟩,⟨Z1105,Z4990,Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2761 117),(R Z7058 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z453,Z3879,Z7825,Z453⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5121 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2207,(R (R Z5861 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u121 Z3045 121),Z7173,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4527,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1588,Z5286,Z1588,Z1588⟩,⟨Z2413,(R Z6562 u28 28),Z2413,Z2413⟩,⟨Z3321,(R Z7359 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z7557,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4867 u76 76) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R Z5664 u106 106),Z1835,Z1835⟩,⟨Z2643,(R Z6972 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z318 71),Z3755,(R Z7739 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5773 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2816 126),Z7079,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4083 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1389 91),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2254,Z6111,Z2254,Z2254⟩,⟨Z3117,Z7241,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4639 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,(R Z5522 u106 106),Z1635,Z1635⟩,⟨(R Z2452 u107 107),Z6702,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3385,Z7421,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R Z7595 u28 28),(R u65 Z69 65)⟩,⟨Z983,(R (R (R Z4902 u56 56) u76 76) u120 120),Z983,Z983⟩,⟨Z1899,Z5692,Z1899,Z1899⟩,⟨Z2664,(R Z6996 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z343 7),Z3786,(R Z7758 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R Z5800 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2876 u120 120),(R Z7118 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z629,(R Z4187 u84 84),Z629,Z629⟩,⟨Z1476,(R Z5181 u84 84),Z1476,Z1476⟩,⟨(R (R Z2293 u76 76) u107 107),Z6226,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3204 126),(R Z7267 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z778,(R Z4734 u76 76),Z778,Z778⟩,⟨(R u1 Z1663 1),(R Z5545 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z6898,Z2489,Z2489⟩,⟨Z3434,(R Z7451 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3665,(R Z7649 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),Z4929,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1936,(R Z5719 u107 107),Z1936,Z1936⟩,⟨(R Z2691 u56 56),Z7023,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3854,Z7778,(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5064 u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2138,Z5827,Z2138,Z2138⟩,⟨(R u121 Z2955 121),Z7143,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z665,(R (R Z4409 u56 56) u120 120),Z665,Z665⟩,⟨Z1553,(R Z5248 u106 106),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6390,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3257,Z7307,Z3257,Z3257⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4774 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1732,Z5576,Z1732,Z1732⟩,⟨(R u121 Z2542 121),Z6927,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,Z7534,(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5644 u56 56) u120 120),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R Z2612 u98 98),Z6950,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨Z296,Z3722,(R Z7710 u98 98),Z296⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7063,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z462,Z3883,Z7849,Z462⟩,⟨(R u91 Z1370 91),(R Z5132 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,Z5939,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7202,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4567 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1592 91),(R (R Z5300 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2426,Z6594,Z2426,Z2426⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7564,Z35⟩,⟨Z921,(R (R Z4875 u76 76) u107 107),Z921,Z921⟩,⟨(R u68 Z1851 68),(R (R (R Z5669 u56 56) u106 106) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6978,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z324 71),Z3759,(R (R Z7744 u28 28) u98 98),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5014 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z5778 u106 106),Z2052,Z2052⟩,⟨Z2843,(R Z7085 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z553,Z4097,Z553,Z553⟩,⟨(R u91 Z1393 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2258,Z6134,Z2258,Z2258⟩,⟨Z3121,(R (R Z7249 u28 28) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4661 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,Z5526,Z1646,Z1646⟩,⟨Z2461,Z6886,Z2461,Z2461⟩,⟨Z3412,(R Z7436 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3635,Z7600,(R u68 Z180 68)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4909 u84 84),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u117 Z1905 117),(R (R Z5699 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z7005,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),Z3799,(R Z7763 u28 28),(R u71 Z363 71)⟩,⟨Z1177,Z5040,Z1177,Z1177⟩,⟨(R Z2081 u120 120),(R Z5805 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2941 57),(R Z7128 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z637,(R Z4219 u107 107),Z637,Z637⟩,⟨(R Z1495 u125 125),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2318,(R Z6310 u28 28),Z2318,Z2318⟩,⟨Z3211,Z7285,Z3211,Z3211⟩⟩,⟨⟨Z787,(R Z4745 u76 76),Z787,Z787⟩,⟨(R u65 Z1700 65),(R Z5550 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u110 110),Z6905,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3443,(R Z7464 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z267,Z3677,(R Z7688 u28 28),Z267⟩,⟨Z1079,Z4968,Z1079,Z1079⟩,⟨Z1954,(R (R Z5729 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2706,Z7029,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z422 65),Z3861,Z7792,(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2149,Z5837,Z2149,Z2149⟩,⟨(R u121 Z2962 121),(R Z7150 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4431 u106 106),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1569,(R Z5258 u106 106),Z1569,Z1569⟩,⟨(R u62 Z2360 62),(R Z6410 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3261 u125 125),Z7318,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1738,(R (R Z5595 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6931,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R Z7514 u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7539 u98 98),(R u1 Z18 1)⟩,⟨(R u26 Z879 26),(R Z4853 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1820,(R Z5654 u107 107),Z1820,Z1820⟩,⟨Z2623,Z6957,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3729,Z7725,(R u7 Z304 7)⟩,⟨Z1121,Z5000,Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z5763 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2789 62),Z7070,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z3975 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1375 91),(R Z5142 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2246,Z6059,Z2246,Z2246⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7206,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4595 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1598 91),(R (R Z5310 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,Z6646,Z2435,Z2435⟩,⟨Z3337,Z7393,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,Z7583,(R u1 Z43 1)⟩,⟨(R Z942 u27 27),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1863 68),(R Z5674 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2656,(R Z6982 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z3764,(R Z7749 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5020 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2056 u56 56),(R (R (R Z5787 u56 56) u106 106) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2851 u53 53),Z7090,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4139 u84 84),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1459,(R Z5165 u84 84),Z1459,Z1459⟩,⟨Z2262,Z6154,Z2262,Z2262⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z769,(R (R Z4681 u56 56) u120 120),Z769,Z769⟩,⟨Z1652,(R Z5532 u106 106),Z1652,Z1652⟩,⟨(R Z2475 u64 64),Z6890,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3420,Z7442,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3644,(R Z7610 u98 98),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1046 u53 53),(R Z4915 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,(R (R Z5708 u106 106) u107 107),Z1919,Z1919⟩,⟨Z2676,(R Z7010 u98 98),Z2676,Z2676⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3822,(R Z7767 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1199,Z5045,Z1199,Z1199⟩,⟨(R u57 Z2089 57),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z7133 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R (R Z4243 u56 56) u120 120),Z647,Z647⟩,⟨(R Z1499 u125 125),Z5227,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z6342,Z2332,Z2332⟩,⟨(R Z3234 u64 64),Z7295,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z799,(R (R Z4756 u76 76) u84 84),Z799,Z799⟩,⟨(R Z1706 u98 98),Z5560,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2507,Z6918,Z2507,Z2507⟩,⟨Z3449,Z7484,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z271,Z3692,(R Z7692 u28 28),Z271⟩,⟨Z1089,Z4973,Z1089,Z1089⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5735 u56 56) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7038,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3866,(R Z7801 u98 98),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5105 u84 84) u106 106),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2159 u58 58),Z5842,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7158,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z683,(R (R Z4459 u56 56) u120 120),Z683,Z683⟩,⟨(R Z1579 u27 27),(R (R Z5268 u106 106) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2367 62),Z6518,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3294 126),Z7332,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5608 u106 106) u107 107),Z1782,Z1782⟩,⟨Z2576,Z6935,Z2576,Z2576⟩,⟨Z3505,Z7519,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7547,(R u65 Z23 65)⟩,⟨Z897,(R (R Z4861 u76 76) u106 106),Z897,Z897⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨Z2632,Z6964,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),Z3739,(R Z7734 u28 28),(R u7 Z312 7)⟩,⟨Z1126,Z5005,Z1126,Z1126⟩,⟨(R u71 Z2018 71),(R Z5768 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7074 u98 98),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z515,Z4067,Z515,Z515⟩,⟨(R u91 Z1384 91),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2250,Z6094,Z2250,Z2250⟩,⟨Z3107,Z7227,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z733 71),(R Z4619 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5511 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),Z6682,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3375,Z7407,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3614,(R Z7591 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4892 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1873,(R (R Z5684 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2660,Z6990,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z336 7),Z3778,(R Z7753 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5027 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R Z5794 u107 107),Z2067,Z2067⟩,⟨(R u117 Z2865 117),Z7098,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z621,(R Z4163 u84 84),Z621,Z621⟩,⟨(R Z1470 u30 30),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6174,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7260,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z773,(R (R Z4699 u56 56) u120 120),Z773,Z773⟩,⟨Z1656,(R (R Z5539 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2485,Z6894,Z2485,Z2485⟩,⟨Z3427,(R Z7447 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,Z7639,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z4924,Z1054,Z1054⟩,⟨Z1928,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1928,Z1928⟩,⟨Z2686,Z7017,Z2686,Z2686⟩⟩,⟨⟨Z387,Z3830,(R Z7772 u98 98),Z387⟩,⟨(R Z1207 u56 56),(R (R Z5055 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2102 57),Z5818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),(R Z7137 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,(R Z4383 u106 106),Z653,Z653⟩,⟨(R u126 Z1541 126),Z5240,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6370 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3247,Z7300,Z3247,Z3247⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1723,Z5567,Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z6923,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3456,(R Z7493 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z288,Z3708,(R Z7696 u28 28),Z288⟩,⟨(R Z1098 u30 30),(R Z4981 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z7048,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z444,Z3875,(R Z7813 u98 98),Z444⟩,⟨(R u121 Z1279 121),(R Z5113 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z5852,Z2191,Z2191⟩,⟨(R u57 Z3021 57),Z7165,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4475 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1583,(R Z5275 u106 106),Z1583,Z1583⟩,⟨Z2403,(R Z6550 u28 28),Z2403,Z2403⟩,⟨(R Z3315 u120 120),Z7342,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4832 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5618 u107 107),Z1790,Z1790⟩,⟨(R Z2584 u58 58),Z6939,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3510,(R (R Z7523 u28 28) u98 98),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R Z7529 u28 28),(R u1 Z11 1)⟩,⟨Z859,(R (R Z4840 u76 76) u107 107),Z859,Z859⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5635 u56 56) u120 120),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2608,Z6947,Z2608,Z2608⟩⟩,⟨⟨Z293,Z3716,Z7703,Z293⟩,⟨Z1107,Z4991,Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2764 117),Z7059,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u26 Z456 26),Z3880,Z7827,(R u26 Z456 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R (R Z5866 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u121 Z3046 121),Z7179,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R (R Z4541 u56 56) u120 120),Z705,Z705⟩,⟨Z1589,(R (R Z5289 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2420,(R Z6566 u28 28),Z2420,Z2420⟩,⟨Z3322,Z7364,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7559,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4869 u76 76) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u4 4),(R Z5665 u106 106),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2644,Z6973,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z320 71),Z3756,(R (R Z7741 u28 28) u98 98),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5011,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z5774 u106 106),Z2024,Z2024⟩,⟨(R u126 Z2818 126),Z7080,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4091,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u91 Z1390 91),(R (R Z5155 u84 84) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2255,Z6114,Z2255,Z2255⟩,⟨Z3118,Z7243,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4640 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5523 u107 107),Z1637,Z1637⟩,⟨(R Z2453 u107 107),Z6710,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3386,(R Z7424 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R Z7596 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z991 u4 4) u28 28),(R Z4903 u76 76),(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨(R u117 Z1900 117),Z5693,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,(R Z7001 u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z3789,(R Z7759 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,(R Z5801 u107 107),Z2078,Z2078⟩,⟨(R u57 Z2938 57),Z7119,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z631,Z4199,Z631,Z631⟩,⟨Z1485,(R Z5182 u84 84),Z1485,Z1485⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,⟨(R u126 Z3206 126),(R Z7270 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z779,(R (R Z4741 u76 76) u106 106),Z779,Z779⟩,⟨(R u1 Z1666 1),(R Z5546 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,Z6899,Z2490,Z2490⟩,⟨Z3437,(R Z7453 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,(R Z7652 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,Z4930,Z1070,Z1070⟩,⟨Z1937,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1937,Z1937⟩,⟨Z2694,Z7024,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z3858,Z7780,(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5065 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2143,(R (R Z5829 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u121 Z2956 121),(R Z7146 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4411 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1557,(R Z5249 u107 107),Z1557,Z1557⟩,⟨(R u62 Z2354 62),Z6394,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3258 u125 125),Z7309,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z811,(R (R Z4775 u76 76) u107 107),Z811,Z811⟩,⟨Z1734,(R (R Z5578 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6928,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z7510,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,Z7535,(R u1 Z15 1)⟩,⟨(R u26 Z875 26),(R Z4847 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5650 u56 56) u120 120),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2613,Z6952,Z2613,Z2613⟩⟩,⟨⟨Z298,Z3725,Z7713,Z298⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R (R Z5760 u106 106) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7064,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z3885,Z7851,(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1372 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7203,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4579 u56 56) u106 106) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1594,Z5301,Z1594,Z1594⟩,⟨Z2429,(R Z6614 u98 98),Z2429,Z2429⟩,⟨Z3327,Z7384,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7568 u28 28),(R u1 Z40 1)⟩,⟨Z924,(R Z4877 u76 76),Z924,Z924⟩,⟨(R u68 Z1853 68),(R Z5670 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2651,Z6979,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3760,(R (R Z7745 u28 28) u98 98),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5015 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),(R (R (R Z5780 u56 56) u106 106) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7086,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z559,Z4099,Z559,Z559⟩,⟨(R u91 Z1427 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2259,(R Z6138 u98 98),Z2259,Z2259⟩,⟨Z3123,(R Z7250 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4663 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5527,Z1649,Z1649⟩,⟨Z2463,Z6887,Z2463,Z2463⟩,⟨Z3413,Z7437,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3637,Z7601,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4910 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u117 Z1909 117),(R (R Z5705 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,Z7006,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z364 71),Z3800,(R Z7764 u28 28),(R u71 Z364 71)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R Z5806 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2942 57),(R (R Z7129 u28 28) u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z641,Z4223,Z641,Z641⟩,⟨(R Z1496 u125 125),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2319,Z6330,Z2319,Z2319⟩,⟨Z3231,Z7288,Z3231,Z3231⟩⟩,⟨⟨Z788,(R (R (R Z4748 u56 56) u76 76) u120 120),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5553 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u110 110),Z6906,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3445,Z7470,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z268,Z3689,(R (R Z7689 u28 28) u98 98),Z268⟩,⟨Z1082,(R Z4969 u106 106),Z1082,Z1082⟩,⟨Z1960,Z5730,Z1960,Z1960⟩,⟨(R Z2713 u120 120),Z7032,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3862,Z7794,(R u65 Z424 65)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z679,(R Z4435 u107 107),Z679,Z679⟩,⟨(R Z1574 u27 27),(R (R Z5265 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2362 62),(R Z6411 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3263 u125 125),Z7320,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4782 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5598 u106 106),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6932,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z7515,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7541 u98 98),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1821,Z5655,Z1821,Z1821⟩,⟨Z2625,Z6959,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z305 7),Z3733,Z7729,(R u7 Z305 7)⟩,⟨Z1123,(R Z5002 u106 106),Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2790 62),Z7071,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z3999 u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1376 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2247,(R Z6062 u28 28),Z2247,Z2247⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7213,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4597 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1603,(R (R Z5311 u56 56) u120 120),Z1603,Z1603⟩,⟨Z2437,Z6666,Z2437,Z2437⟩,⟨Z3341,Z7398,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,(R Z7588 u28 28),(R u1 Z44 1)⟩,⟨(R Z943 u27 27),(R Z4887 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1864 68),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2657,Z6983,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z3774,(R Z7750 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5021 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R Z5788 u106 106),Z2057,Z2057⟩,⟨(R u117 Z2862 117),Z7091,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z599,(R Z4143 u84 84),Z599,Z599⟩,⟨Z1461,(R Z5166 u84 84),Z1461,Z1461⟩,⟨Z2264,Z6158,Z2264,Z2264⟩,⟨(R u62 Z3181 62),(R Z7256 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z770,(R (R Z4683 u56 56) u120 120),Z770,Z770⟩,⟨Z1653,Z5534,Z1653,Z1653⟩,⟨(R Z2477 u64 64),(R Z6891 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3422,(R Z7444 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3645,Z7625,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1049 u53 53),(R Z4916 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,(R Z5709 u106 106),Z1924,Z1924⟩,⟨Z2680,(R Z7011 u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R Z7768 u28 28),(R u71 Z368 71)⟩,⟨Z1203,Z5046,Z1203,Z1203⟩,⟨(R u57 Z2093 57),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),(R Z7134 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,Z4251,Z649,Z649⟩,⟨(R u126 Z1530 126),(R (R Z5232 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6359,Z2334,Z2334⟩,⟨(R Z3235 u64 64),(R Z7297 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z800,(R (R Z4757 u76 76) u84 84),Z800,Z800⟩,⟨Z1717,(R (R Z5563 u56 56) u120 120),Z1717,Z1717⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7486,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z284,Z3694,(R Z7693 u28 28),Z284⟩,⟨Z1092,(R (R Z4976 u56 56) u120 120),Z1092,Z1092⟩,⟨(R Z1974 u110 110),Z5736,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7039,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3868,(R Z7806 u98 98),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5108 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2160 u58 58),(R (R Z5844 u56 56) u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3018,Z7159,Z3018,Z3018⟩⟩,⟨⟨Z686,Z4467,Z686,Z686⟩,⟨(R u91 Z1580 91),(R Z5269 u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2368 62),Z6526,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3302 126),Z7334,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4827 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5609 u106 106),Z1787,Z1787⟩,⟨Z2579,(R Z6936 u28 28),Z2579,Z2579⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,Z7548,(R u65 Z28 65)⟩,⟨Z909,(R (R Z4862 u76 76) u106 106),Z909,Z909⟩,⟨Z1829,(R (R Z5660 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2634,Z6965,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z315 7),Z3750,(R Z7736 u28 28),(R u7 Z315 7)⟩,⟨Z1127,Z5006,Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R Z5769 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7075,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z517 u27 27),Z4071,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1385 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2251,Z6102,Z2251,Z2251⟩,⟨Z3114,(R Z7238 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z736 71),Z4623,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z6690,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3380,Z7409,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3615,(R Z7592 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z971,(R Z4893 u76 76),Z971,Z971⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨Z2661,(R Z6992 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z337 7),Z3780,(R Z7754 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5029,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R Z5795 u107 107),Z2069,Z2069⟩,⟨(R u117 Z2866 117),Z7102,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z625,(R (R (R Z4177 u56 56) u84 84) u120 120),Z625,Z625⟩,⟨(R Z1471 u30 30),(R Z5176 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6178,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3200 126),Z7261,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z774,(R (R Z4723 u56 56) u120 120),Z774,Z774⟩,⟨Z1657,Z5541,Z1657,Z1657⟩,⟨Z2486,Z6895,Z2486,Z2486⟩,⟨Z3428,(R Z7448 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3653,Z7641,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),Z4925,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1930,(R Z5715 u106 106),Z1930,Z1930⟩,⟨(R Z2687 u56 56),Z7020,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3833,(R Z7774 u98 98),(R u1 Z389 1)⟩,⟨Z1210,(R Z5060 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z7138,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z654,(R Z4387 u107 107),Z654,Z654⟩,⟨(R u126 Z1542 126),Z5241,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6374,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3254,Z7301,Z3254,Z3254⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4766 u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1724,(R (R Z5569 u56 56) u120 120),Z1724,Z1724⟩,⟨(R Z2530 u53 53),(R Z6924 u98 98),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z289,Z3710,(R Z7697 u98 98),Z289⟩,⟨(R Z1101 u30 30),(R Z4982 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2755 117),Z7053,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u26 Z446 26),Z3876,(R Z7815 u98 98),(R u26 Z446 26)⟩,⟨(R u121 Z1280 121),(R Z5116 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R (R Z5854 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u57 Z3029 57),Z7166,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4504 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u91 Z1584 91),(R Z5276 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,(R Z6554 u28 28),Z2404,Z2404⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1791,Z1791⟩,⟨(R Z2585 u58 58),Z6940,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3512,(R Z7524 u28 28),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R Z7531 u98 98),(R u1 Z12 1)⟩,⟨Z864,(R Z4842 u76 76),Z864,Z864⟩,⟨(R Z1814 u67 67),Z5637,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2610 u98 98),Z6948,(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨Z294,Z3718,(R Z7705 u98 98),Z294⟩,⟨Z1108,(R Z4992 u106 106),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7060 u98 98),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u26 Z457 26),Z3881,Z7828,(R u26 Z457 26)⟩,⟨(R u91 Z1368 91),(R Z5127 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2210,(R (R Z5867 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7193,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4543 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1590 91),Z5292,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2423,(R Z6570 u98 98),Z2423,Z2423⟩,⟨Z3323,Z7368,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7562,(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4870 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1849,(R Z5666 u106 106),Z1849,Z1849⟩,⟨Z2645,Z6975,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),Z3757,(R (R Z7742 u28 28) u98 98),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R (R Z5776 u56 56) u106 106) u120 120),Z2030,Z2030⟩,⟨Z2825,Z7083,Z2825,Z2825⟩⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,⟨(R u91 Z1391 91),(R (R Z5156 u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2256,Z6127,Z2256,Z2256⟩,⟨Z3119,Z7244,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z746 71),Z4647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5524,Z1640,Z1640⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨Z3388,(R Z7434 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R Z7597 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z992 u28 28),(R Z4904 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1902,(R (R Z5695 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2666,Z7002,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3793,(R Z7760 u28 28),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1174 71),Z5036,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R Z5802 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2939 57),Z7123,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z632,Z4211,Z632,Z632⟩,⟨Z1487,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1487,Z1487⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨(R u126 Z3208 126),Z7273,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z780,(R (R Z4742 u76 76) u107 107),Z780,Z780⟩,⟨(R u1 Z1672 1),(R (R (R Z5548 u56 56) u106 106) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z6900,Z2498,Z2498⟩,⟨Z3439,Z7457,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3672,(R Z7665 u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨Z1943,Z5725,Z1943,Z1943⟩,⟨Z2695,Z7025,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z418 65),Z3859,Z7787,(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),(R Z5066 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2145,(R (R Z5835 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u121 Z2957 121),(R Z7147 u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4412 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1562,(R (R Z5255 u56 56) u120 120),Z1562,Z1562⟩,⟨(R u62 Z2356 62),Z6395,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3259 u125 125),(R Z7312 u98 98),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4777 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5584 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z6929,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,(R Z7512 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3533,Z7536,(R u1 Z16 1)⟩,⟨Z877,(R (R Z4849 u76 76) u106 106),Z877,Z877⟩,⟨Z1818,(R (R Z5651 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2619,Z6953,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),Z3726,Z7714,(R u7 Z302 7)⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z5761 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7068,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z3886,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1373 91),(R (R Z5138 u84 84) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2244,Z6031,Z2244,Z2244⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R Z4587 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1595,Z5302,Z1595,Z1595⟩,⟨Z2430,(R Z6622 u98 98),Z2430,Z2430⟩,⟨Z3328,Z7385,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7578 u28 28),(R u1 Z41 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R Z5671 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2652,Z6980,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3762,(R (R Z7747 u28 28) u98 98),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),(R Z5782 u106 106),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7087 u98 98),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4111 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2260,Z6146,Z2260,Z2260⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z758,Z4665,Z758,Z758⟩,⟨Z1650,(R (R Z5529 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2469,Z6888,Z2469,Z2469⟩,⟨Z3415,Z7439,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3641,Z7603,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1023,(R (R Z4911 u84 84) u106 106),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R (R Z5706 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2674,Z7007,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3816,(R Z7765 u28 28),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1187,Z5042,Z1187,Z1187⟩,⟨Z2083,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2943 57),(R Z7130 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z644,Z4227,Z644,Z644⟩,⟨(R Z1497 u125 125),(R Z5192 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2320,Z6334,Z2320,Z2320⟩,⟨(R Z3232 u64 64),Z7293,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z794,(R Z4750 u76 76),Z794,Z794⟩,⟨(R u65 Z1703 65),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u110 110),Z6908,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3446,Z7479,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z269,Z3690,(R Z7690 u28 28),Z269⟩,⟨Z1083,(R Z4970 u107 107),Z1083,Z1083⟩,⟨Z1966,Z5731,Z1966,Z1966⟩,⟨(R (R Z2714 u84 84) u120 120),Z7036,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3863,(R Z7798 u98 98),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5072 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2154,(R (R Z5840 u56 56) u120 120),Z2154,Z2154⟩,⟨(R (R u121 Z2964 121) u125 125),Z7154,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z680,Z4439,Z680,Z680⟩,⟨(R Z1575 u27 27),Z5266,(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u62 Z2364 62),Z6442,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3291 126),(R Z7322 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4783 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,Z5602,Z1773,Z1773⟩,⟨Z2560,Z6933,Z2560,Z2560⟩,⟨Z3501,Z7517,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z7542 u98 98),(R u65 Z21 65)⟩,⟨(R u26 Z884 26),(R Z4858 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1823,Z5656,Z1823,Z1823⟩,⟨Z2629,(R Z6961 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),Z3735,Z7730,(R u7 Z306 7)⟩,⟨Z1124,(R Z5003 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2013 71),(R Z5766 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2792 62),(R Z7072 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,(R (R (R Z4039 u56 56) u76 76) u120 120),Z493,Z493⟩,⟨(R u91 Z1377 91),(R Z5146 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2248,Z6066,Z2248,Z2248⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7217 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4599 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨Z2441,Z6674,Z2441,Z2441⟩,⟨Z3372,Z7400,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3611,(R (R Z7589 u28 28) u98 98),(R u1 Z45 1)⟩,⟨(R u91 Z954 91),(R Z4888 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1865 u98 98),(R Z5678 u107 107),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2658,Z6986,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3775,(R Z7751 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),(R Z5023 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z5790 u107 107),Z2058,Z2058⟩,⟨(R u117 Z2863 117),Z7093,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z609,(R (R Z4151 u84 84) u106 106),Z609,Z609⟩,⟨Z1464,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1464,Z1464⟩,⟨Z2266,Z6162,Z2266,Z2266⟩,⟨(R u62 Z3182 62),(R Z7257 u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z771,(R (R Z4684 u56 56) u120 120),Z771,Z771⟩,⟨Z1654,Z5535,Z1654,Z1654⟩,⟨(R Z2478 u64 64),Z6892,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3424,(R (R Z7445 u28 28) u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3647,Z7630,Z194⟩,⟨Z1051,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨Z1925,(R Z5710 u106 106),Z1925,Z1925⟩,⟨Z2681,(R Z7014 u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R Z7769 u98 98),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R Z5048 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2095 57),(R Z5816 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7135 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,Z4371,Z651,Z651⟩,⟨(R u126 Z1535 126),Z5233,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6362 u28 28),Z2336,Z2336⟩,⟨Z3245,Z7298,Z3245,Z3245⟩⟩,⟨⟨Z804,(R (R (R Z4758 u76 76) u84 84) u106 106),Z804,Z804⟩,⟨Z1718,Z5564,Z1718,Z1718⟩,⟨(R u57 Z2516 57),Z6920,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3452,(R Z7491 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z285,Z3696,(R Z7694 u28 28),Z285⟩,⟨Z1095,Z4978,Z1095,Z1095⟩,⟨(R (R Z1975 u98 98) u110 110),Z5737,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u117 Z2746 117),Z7044,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z436,Z3873,(R Z7808 u98 98),Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5109 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2161 u58 58),(R (R Z5850 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3019 57),Z7163,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z689,Z4469,Z689,Z689⟩,⟨Z1581,(R Z5271 u106 106),Z1581,Z1581⟩,⟨Z2401,(R (R Z6538 u28 28) u98 98),Z2401,Z2401⟩,⟨(R u126 Z3303 126),Z7336,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4828 u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5610 u106 106),Z1788,Z1788⟩,⟨(R Z2581 u58 58),Z6937,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3508,Z7521,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,Z7550,(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,Z5661,Z1830,Z1830⟩,⟨Z2635,Z6969,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),Z3752,(R Z7737 u28 28),(R u7 Z316 7)⟩,⟨Z1128,Z5007,Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R (R (R Z5771 u56 56) u106 106) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7077,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z518 u27 27),Z4079,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1386 91),(R (R Z5150 u84 84) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2252,Z6106,Z2252,Z2252⟩,⟨Z3115,Z7239,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z739 71),Z4627,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5518 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2450 u107 107),Z6694,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3382,Z7412,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z7593 u28 28),(R u65 Z66 65)⟩,⟨Z974,(R (R (R Z4895 u56 56) u76 76) u120 120),Z974,Z974⟩,⟨(R Z1894 u53 53),(R (R Z5690 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2662,(R (R Z6993 u28 28) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z338 7),Z3782,(R Z7755 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5030,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z5796 u107 107),Z2071,Z2071⟩,⟨Z2868,Z7107,Z2868,Z2868⟩⟩,⟨⟨Z626,(R (R (R Z4179 u56 56) u84 84) u120 120),Z626,Z626⟩,⟨(R Z1472 u30 30),(R Z5177 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6194 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3201 126),Z7263,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z775,(R (R Z4724 u56 56) u120 120),Z775,Z775⟩,⟨Z1658,(R (R Z5542 u106 106) u107 107),Z1658,Z1658⟩,⟨Z2487,Z6896,Z2487,Z2487⟩,⟨Z3430,(R Z7449 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,(R Z7646 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),Z4926,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R Z5716 u106 106),Z1931,Z1931⟩,⟨(R Z2689 u56 56),Z7021,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R Z7775 u98 98),(R u1 Z392 1)⟩,⟨Z1222,(R Z5062 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7140,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z657,Z4391,Z657,Z657⟩,⟨(R u126 Z1546 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6382,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3255,Z7302,Z3255,Z3255⟩⟩,⟨⟨Z808,(R Z4771 u76 76),Z808,Z808⟩,⟨Z1726,Z5570,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6925,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,Z7496,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z290,Z3712,Z7698,Z290⟩,⟨(R Z1102 u30 30),Z4985,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2757 117),Z7054,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u26 Z450 26),Z3877,(R Z7817 u98 98),(R u26 Z450 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5117 u84 84) u106 106),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,Z5856,Z2196,Z2196⟩,⟨(R u57 Z3030 57),Z7167,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4515 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u91 Z1585 91),(R Z5279 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2405,(R Z6555 u28 28),Z2405,Z2405⟩,⟨Z3318,(R Z7356 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z853 65),(R Z4837 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,Z5625,Z1792,Z1792⟩,⟨(R Z2586 u58 58),Z6941,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3517,(R Z7526 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z7532,(R u1 Z13 1)⟩,⟨(R u26 Z866 26),(R Z4843 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5640 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R Z2611 u98 98),(R Z6949 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨Z295,Z3719,(R Z7707 u98 98),Z295⟩,⟨Z1113,Z4994,Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5758 u56 56) u106 106) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7061,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u26 Z459 26),Z3882,Z7844,(R u26 Z459 26)⟩,⟨(R u91 Z1369 91),(R (R Z5128 u84 84) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2212,(R (R Z5872 u56 56) u120 120),Z2212,Z2212⟩,⟨(R u121 Z3055 121),Z7197,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4559 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1591 91),(R (R Z5295 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2425,Z6586,Z2425,Z2425⟩,⟨Z3325,(R Z7375 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3591,Z7563,(R (R u65 Z34 65) u67 67)⟩,⟨Z917,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z917,Z917⟩,⟨Z1850,(R Z5667 u106 106),Z1850,Z1850⟩,⟨Z2646,Z6976,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),Z3758,(R (R Z7743 u28 28) u98 98),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5013 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z5777 u106 106),Z2041,Z2041⟩,⟨Z2842,Z7084,Z2842,Z2842⟩⟩,⟨⟨Z550,Z4095,Z550,Z550⟩,⟨(R u91 Z1392 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2257,(R Z6130 u28 28),Z2257,Z2257⟩,⟨Z3120,(R Z7248 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,Z5525,Z1643,Z1643⟩,⟨Z2459,Z6885,Z2459,Z2459⟩,⟨Z3390,Z7435,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,Z7598,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4908 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u117 Z1903 117),Z5696,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,Z7003,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z3795,(R Z7761 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2940 57),Z7124,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z635,(R Z4215 u106 106),Z635,Z635⟩,⟨Z1490,(R Z5185 u84 84),Z1490,Z1490⟩,⟨Z2316,Z6307,Z2316,Z2316⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7276,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z783,(R Z4744 u76 76),Z783,Z783⟩,⟨(R u65 Z1698 65),(R Z5549 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u110 110),Z6903,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3441,Z7459,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3675,Z7683,Z247⟩,⟨Z1077,(R (R Z4934 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1949,Z5726,Z1949,Z1949⟩,⟨Z2700,Z7026,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z421 65),Z3860,Z7789,(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5067 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2147,(R (R Z5836 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u121 Z2961 121),(R Z7148 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4419,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1563,Z5256,Z1563,Z1563⟩,⟨(R u62 Z2358 62),Z6398,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3260 u125 125),Z7314,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4778 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,(R (R Z5585 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z6930,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,Z7513,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7537,(R u1 Z17 1)⟩,⟨(R u26 Z878 26),(R Z4852 u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1819,(R Z5653 u106 106),Z1819,Z1819⟩,⟨Z2620,Z6955,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z303 7),Z3727,Z7716,(R u7 Z303 7)⟩,⟨Z1119,(R (R Z4999 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z5762 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2772,Z7069,Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z3898,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1374 91),(R Z5141 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2245,Z6046,Z2245,Z2245⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7205 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4591 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1597 91),(R (R Z5304 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,Z6638,Z2431,Z2431⟩,⟨Z3333,Z7386,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3606,Z7579,(R u1 Z42 1)⟩,⟨Z940,(R Z4883 u76 76),Z940,Z940⟩,⟨(R u68 Z1862 68),(R Z5673 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2655,Z6981,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z3763,(R Z7748 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5019 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R (R (R Z5786 u56 56) u106 106) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2850 u56 56),Z7088,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4119,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1447,(R (R Z5164 u84 84) u107 107),Z1447,Z1447⟩,⟨Z2261,Z6150,Z2261,Z2261⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z764,Z4671,Z764,Z764⟩,⟨Z1651,Z5530,Z1651,Z1651⟩,⟨Z2472,Z6889,Z2472,Z2472⟩,⟨Z3417,Z7440,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3642,(R Z7605 u98 98),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1044,(R Z4914 u84 84),Z1044,Z1044⟩,⟨(R u117 Z1914 117),Z5707,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2675,(R Z7009 u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3818,(R Z7766 u28 28),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1193,(R (R Z5044 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R Z5810 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2944 57),(R Z7132 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z646,(R (R Z4241 u56 56) u120 120),Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5225 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2321,Z6338,Z2321,Z2321⟩,⟨(R Z3233 u64 64),Z7294,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z798,(R (R Z4751 u76 76) u84 84),Z798,Z798⟩,⟨(R u65 Z1704 65),(R Z5558 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u110 110),Z6911,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3447,Z7481,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z270,Z3691,(R Z7691 u28 28),Z270⟩,⟨Z1088,Z4971,Z1088,Z1088⟩,⟨(R (R Z1971 u98 98) u110 110),Z5732,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7037,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3864,(R Z7799 u98 98),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5104 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2157 u58 58),Z5841,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7156,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z681,Z4443,Z681,Z681⟩,⟨(R Z1578 u27 27),Z5267,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2365 62),(R Z6494 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3293 126),Z7326,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4815 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1779,(R (R Z5605 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2572,Z6934,Z2572,Z2572⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R Z7544 u98 98),(R u65 Z22 65)⟩,⟨Z887,(R (R (R Z4859 u76 76) u106 106) u107 107),Z887,Z887⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨Z2630,Z6962,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z309 7),Z3737,(R (R Z7733 u28 28) u98 98),(R u7 Z309 7)⟩,⟨Z1125,Z5004,Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R Z5767 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2795 u53 53) u56 56),Z7073,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R Z514 u27 27),Z4055,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1378 91),(R Z5147 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2249,Z6086,Z2249,Z2249⟩,⟨Z3106,Z7218,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5510,Z1614,Z1614⟩,⟨Z2443,Z6678,Z2443,Z2443⟩,⟨Z3373,(R Z7401 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,(R Z7590 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z958 91),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨Z2659,Z6988,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3776,(R Z7752 u28 28),Z334⟩,⟨(R u71 Z1161 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2061,Z2061⟩,⟨(R u117 Z2864 117),(R Z7097 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z620,(R (R Z4155 u84 84) u107 107),Z620,Z620⟩,⟨(R Z1469 u30 30),(R Z5172 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,Z6166,Z2285,Z2285⟩,⟨(R u62 Z3191 62),Z7258,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z772,Z4689,Z772,Z772⟩,⟨Z1655,Z5536,Z1655,Z1655⟩,⟨(R Z2480 u64 64),(R Z6893 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3425,(R Z7446 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R Z7633 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R Z4919 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1927,(R Z5711 u106 106),Z1927,Z1927⟩,⟨Z2682,Z7016,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R Z7771 u98 98),(R u71 Z370 71)⟩,⟨(R Z1206 u56 56),(R (R Z5054 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2100 57),Z5817,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7136 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z652,Z4379,Z652,Z652⟩,⟨(R u126 Z1536 126),Z5236,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6366,Z2339,Z2339⟩,⟨Z3246,(R Z7299 u98 98),Z3246,Z3246⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4762 u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1720,Z5566,Z1720,Z1720⟩,⟨(R u57 Z2521 57),(R Z6922 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3454,Z7492,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z287,Z3707,(R Z7695 u28 28),Z287⟩,⟨(R Z1097 u30 30),Z4980,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z5740 u56 56) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u117 Z2748 117),Z7046,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,Z3874,(R Z7810 u98 98),Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2162 u58 58),(R (R Z5851 u56 56) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3020 57),Z7164,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z692,(R Z4473 u106 106),Z692,Z692⟩,⟨Z1582,(R (R (R Z5274 u56 56) u106 106) u120 120),Z1582,Z1582⟩,⟨Z2402,(R Z6542 u28 28),Z2402,Z2402⟩,⟨(R u126 Z3306 126),Z7337,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4829 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1789,Z1789⟩,⟨(R Z2582 u58 58),(R Z6938 u98 98),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3509,(R Z7522 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3568,Z7555,(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4866 u76 76) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,(R (R Z5663 u106 106) u107 107),Z1832,Z1832⟩,⟨Z2640,Z6970,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R Z7738 u28 28),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5009 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5772 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2815 126),Z7078,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4081 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1388 91),(R (R Z5151 u84 84) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2253,Z6110,Z2253,Z2253⟩,⟨Z3116,(R Z7240 u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4637 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6698,Z2451,Z2451⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨Z977,(R (R (R Z4901 u56 56) u76 76) u120 120),Z977,Z977⟩,⟨(R Z1897 u53 53),Z5691,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2663,(R Z6995 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z342 7),Z3783,(R Z7756 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5031,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2074,Z2074⟩,⟨Z2869,Z7113,Z2869,Z2869⟩⟩,⟨⟨Z628,(R (R (R Z4180 u56 56) u84 84) u120 120),Z628,Z628⟩,⟨Z1475,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1475,Z1475⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6218,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3203 126),(R Z7265 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z777,(R (R Z4727 u56 56) u120 120),Z777,Z777⟩,⟨Z1659,(R Z5543 u106 106),Z1659,Z1659⟩,⟨Z2488,Z6897,Z2488,Z2488⟩,⟨Z3433,(R Z7450 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3663,(R Z7647 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),(R Z4927 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,(R Z5718 u107 107),Z1935,Z1935⟩,⟨Z2690,Z7022,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z395 1),Z3837,Z7777,(R u1 Z395 1)⟩,⟨(R Z1229 u84 84),(R (R Z5063 u84 84) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5825 u56 56) u120 120),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2953 121),Z7141,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,Z4399,Z663,Z663⟩,⟨(R Z1547 u90 90),Z5247,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6386,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3256,Z7303,Z3256,Z3256⟩⟩,⟨⟨(R Z809 u76 76),(R Z4772 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1729,(R (R Z5574 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6926,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z291,Z3713,Z7700,Z291⟩,⟨Z1103,(R (R Z4988 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2758 117),Z7055,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u26 Z452 26),Z3878,Z7823,(R u26 Z452 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5120 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,(R (R Z5860 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7168,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z703 u110 110),Z4523,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u91 Z1586 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2407,(R Z6558 u28 28),Z2407,Z2407⟩,⟨Z3319,(R Z7357 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z4838 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,(R (R Z5629 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2590,Z6942,Z2590,Z2590⟩,⟨Z3519,(R Z7527 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38810 ok38810)
