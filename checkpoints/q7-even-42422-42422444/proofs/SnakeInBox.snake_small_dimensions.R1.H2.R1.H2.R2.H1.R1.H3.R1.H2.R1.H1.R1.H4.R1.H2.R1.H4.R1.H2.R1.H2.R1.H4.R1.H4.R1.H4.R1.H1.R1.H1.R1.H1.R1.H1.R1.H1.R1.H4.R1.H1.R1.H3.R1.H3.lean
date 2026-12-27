import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870016523) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 8486403096093294919738) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557845983430) (lf 999881586957123606) (lf 127557845983430) (lf 127557845983430)) (lf 974899)) (node (node (lf 95118293049477) (lf 6862963500321660567580) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1026932871938129996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 7969885242734605287460) (lf 6107619411) (lf 6107619411)) (lf 1810621)) (node (node (lf 14295408787) (lf 1144008871808172072) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675349635222) (lf 1103503964563554326) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17114587295) (lf 972891874627551300) (lf 17114587295) (lf 17114587295)) (lf 3178785)) (node (node (lf 8117414157133615890572) (lf 918828888023990316) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7121298999747529801888) (lf 134704133701700) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 128108608413863) (lf 3539285))) (node (node (node (lf 1138823) (lf 6040223755) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 1144016568389943354) (lf 11745419427) (lf 11745419427)) (node (lf 51132458639373) (lf 6494019610548032061466) (lf 51132458639373) (lf 51132458639373)) (lf 1859763)) (node (node (lf 1433745) (lf 837755298369716252) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269854716052) (lf 936839987327434790) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 2105599)) (node (node (lf 12416458903) (lf 954873077803057192) (lf 12416458903) (lf 12416458903)) (node (lf 105015911276699) (lf 134701180813348) (lf 105015911276699) (lf 105015911276699)) (lf 17248690337) (lf 3457325)) (node (node (lf 10671579287) (lf 9371972904725949218860) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 1103509466953613406) (lf 42336097181763) (lf 42336097181763)) (lf 66527500738601) (lf 3391845))) (node (node (node (lf 4630618117) (lf 112156226453515) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 139650862661696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 792721499911225376) (lf 7449747535) (lf 7449747535)) (lf 7986798679)) (node (node (lf 5435957261) (lf 7822338307344378200092) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 126459138850916) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248486494280) (lf 891809487940780080) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3178761)) (node (node (lf 102815008792731) (lf 125351037157416) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 1103503965637296166) (lf 69823350956091) (lf 69823350956091)) (lf 1892579) (lf 3522875)) (node (node (lf 1319071) (lf 1026930672914726964) (lf 1319071) (lf 1319071)) (node (lf 12027736550504451858498) (lf 675621312529612820) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16040681643) (lf 3424633))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 13422510152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 7305658340891777351716) (lf 16040845519) (lf 16040845519)) (lf 1040507)) (node (node (lf 1812127763) (lf 1035913683048022044) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1103473178103300116) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 999907981276201030) (lf 6241869909) (lf 6241869909)) (lf 3326223)) (node (node (lf 88521223397525) (lf 7379535393577343860780) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866543) (lf 1103496269726875696) (lf 140200551866543) (lf 140200551866543)) (lf 1099008067021611234) (lf 3457353)) (node (node (lf 11208532131) (lf 126450683002932) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 8560181044298291658772) (lf 48933703852101) (lf 48933703852101)) (lf 15906676909) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 327691) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 918836584605384762) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8191246163922941165590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091)) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 9371972922318135263308) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7305703377987562766374) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118)) (node (node (lf 14295408773) (lf 6040223784) (lf 14295408773) (lf 14295408773)) (node (lf 2039993) (lf 1103472079396962336) (lf 2039993) (lf 2039993)) (node (lf 14967087265) (lf 1044957166320730180) (lf 14967087265) (lf 14967087265)) (lf 3326241)) (node (node (lf 4228128799) (lf 954857684774584364) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 134706147213380) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9076870068535266394310) (lf 3211609))) (node (node (node (lf 1335435) (lf 954865381221548043) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 891797393312874522) (lf 121509793849485) (lf 121509793849485)) (lf 991349)) (node (node (lf 1695883) (lf 9371783744745506291740) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1035953265466703958) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7674737338654227218470) (lf 52232641372183) (lf 52232641372183)) (lf 2105537)) (node (node (lf 14564139157) (lf 1117002666804314152) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221082) (lf 1103503965503078436) (lf 855787295844221082) (lf 855787295844221082)) (lf 1153043565163184288) (lf 3244337)) (node (node (lf 14966579351) (lf 864793387331960884) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7305604284502109274124) (lf 46734412161093) (lf 46734412161093)) (lf 128108608659657) (lf 3359079))) (node (node (node (lf 11074183301) (lf 1026937269984591883) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 8412634141893413404744) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 7305766425083811184672) (lf 6375989319) (lf 6375989319)) (lf 17114783975)) (node (node (lf 3288604689) (lf 112160655638556) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 136354877866086) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368585) (lf 7674737344151785357360) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 711654513434574986) (lf 139646433148968) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575611) (lf 134702523826218) (lf 12953575611) (lf 12953575611)) (lf 1859747) (lf 3408193)) (node (node (lf 106113677893777) (lf 954875276826345524) (lf 106113677893777) (lf 106113677893777)) (node (lf 927851487757353094) (lf 828753600833699860) (lf 927851487757353094) (lf 927851487757353094)) (lf 130857723052202) (lf 3539321))) (node (node (node (lf 1269899) (lf 774704900767809564) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 126457259802696) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 7010555471708161441828) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1007709)) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 1103490770289606676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820701) (lf 1044949475108126800) (lf 6241820701) (lf 6241820701)) (lf 3326229)) (node (node (lf 103914386186389) (lf 9150422824656682041388) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 1103512762401538096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1892455) (lf 3391821)) (node (node (lf 11476983971) (lf 737332) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 7305604289999667413014) (lf 7047028805) (lf 7047028805)) (lf 13503584176538181550126) (lf 85770966892555)))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 954865381624414266) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198019) (lf 6272613645666841002010) (lf 13893198019) (lf 13893198019)) (lf 2023669)) (node (node (lf 385041) (lf 918820090991247388) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 14227783764) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 891813892429758502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310388959)) (node (node (lf 152834129715218) (lf 954865381221548072) (lf 152834129715218) (lf 152834129715218)) (node (lf 32439015923739) (lf 134702523744288) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248805073) (lf 8191327255104513048646) (lf 17248805073) (lf 17248805073)) (lf 3408169)) (node (node (lf 6375596059) (lf 1026915279752052780) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1103509465343000646) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 3391835))) (node (node (node (lf 1597603) (lf 12482723851) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 8412634137495366893632) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472298815690) (lf 7969885237237047148570) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2040053)) (node (node (lf 1433759) (lf 8412580074508629049372) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1144040757645852758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 7969930279830390702118) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 118759605059732) (lf 1026932871938015272) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559227) (lf 1103478676869480486) (lf 12953559227) (lf 12953559227)) (lf 6913040483) (lf 3424565)) (node (node (lf 35736342732817) (lf 12482723892) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926090784102505085681668) (lf 747674508521160716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108541542600) (lf 3285391))) (node (node (node (lf 1630343) (lf 125351037190155) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 954873078205808712) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 999887084515262496) (lf 14027448519) (lf 14027448519)) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 8412670146501176623132) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1103478675124649996) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 7969930285327948841008) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1286173) (lf 15435874344) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 1103492970789290026) (lf 12953575599) (lf 12953575599)) (lf 57731139018789) (lf 3195205)) (node (node (lf 1581217) (lf 1117004865827602484) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 7305766418486741418004) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315693645) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 918820090991149084) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 954875276960628812) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 7969786163542802956324) (lf 14027432137) (lf 14027432137)) (lf 2105581)) (node (node (lf 14161240211) (lf 139648446742556) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 1103469879702585366) (lf 16577454265) (lf 16577454265)) (node (lf 1810589) (lf 999903577189679166) (lf 1810589) (lf 1810589)) (lf 3293463)) (node (node (lf 103914654638221) (lf 7527172396562072010796) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 134704671424600) (lf 175926223028256) (lf 175926223028256)) (lf 65428391780423) (lf 3211601)) (node (node (lf 15235113123) (lf 1144039658134208564) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485877828) (lf 828753600967917590) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 17114718415) (lf 954848891969896476)))) (node (node (node (node (lf 1138821) (lf 11543830572) (lf 1138821) (lf 1138821)) (node (lf 1324083581899038754) (lf 1026922976333447226) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535388921869) (lf 8560027925209495666714) (lf 44535388921869) (lf 44535388921869)) (lf 2023651)) (node (node (lf 9961593105864873607178) (lf 1026906483658752028) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449468967) (lf 1144030862041104468) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269854716114) (lf 999900283486847014) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061708850118846)) (node (node (lf 1302679) (lf 918839882200645672) (lf 1302679) (lf 1302679)) (node (lf 11585104749883086422042) (lf 1103473179177041956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832771233) (lf 8560262142076933308496) (lf 14832771233) (lf 14832771233)) (lf 3244331)) (node (node (lf 10805829787) (lf 11543461932) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 1103512764549021776) (lf 15235342531) (lf 15235342531)) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 303109) (lf 13422878792) (lf 303109) (lf 303109)) (node (lf 10920940892388331929636) (lf 12885639232) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062970472298815628) (lf 747685503637438496) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 8523817079)) (node (node (lf 1187857) (lf 900805693153017884) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 1144039658134208602) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 7674737340853250474026) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 50029859676187) (lf 1026937269984591912) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559197) (lf 1103490771497566246) (lf 12953559197) (lf 12953559197)) (lf 15504023779) (lf 3359035)) (node (node (lf 10805829789) (lf 12885426228) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 7305703363693911605260) (lf 47834058006599) (lf 47834058006599)) (lf 16040960227) (lf 3391859))) (node (node (node (lf 145140367032324) (lf 15301959780) (lf 145140367032324) (lf 145140367032324)) (node (lf 26941055131661) (lf 9150539933640156676168) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7969885240535582031904) (lf 14966972619) (lf 14966972619)) (lf 136904835801273)) (node (node (lf 14027202705) (lf 1026906483659030556) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 1103509461450686476) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357895706) (lf 118759604551748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162383)) (node (node (lf 18143888187405) (lf 918828887084269612) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 134702523875376) (lf 140200686117023) (lf 140200686117023)) (lf 107598678058756990325784612) (lf 3227975)) (node (node (lf 2885984291) (lf 14227767348) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 999880487445495828) (lf 4899528773) (lf 4899528773)) (lf 1941733) (lf 3506557))) (node (node (node (lf 112709673787525) (lf 1026906483658653724) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 9371900864724097204300) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 891813892295540772) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007261)) (node (node (lf 29139004465157) (lf 94563771711528) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819161239) (lf 1103486372377247766) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 972886377069330500) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 109962706092076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557105825) (lf 134702925643838) (lf 106115557105825) (lf 106115557105825)) (lf 128108608643271) (lf 3391829)) (node (node (lf 55528894275619) (lf 7527136375461634375738) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107668971721) (lf 101165136642070) (lf 128107668971721) (lf 128107668971721)) (lf 1144045712428351662) (lf 1026906483658555403))))) (node (node (node (node (node (lf 155653) (lf 9060401192) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557846040777) (lf 1044917583901917206) (lf 127557846040777) (lf 127557846040777)) (lf 1007715)) (node (node (lf 112710479093893) (lf 7527046286976412385308) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 13690945612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 8560262117887677497380) (lf 14295916739) (lf 14295916739)) (lf 1153055660864929980)) (node (node (lf 117108525670547) (lf 105557411659816) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989973884518550) (lf 1103509462121775126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 139652943691934) (lf 1044949469739221060) (lf 139652943691934) (lf 139652943691934)) (lf 3211553)) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 134704670638148) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407143526599) (lf 3359063))) (node (node (node (lf 1204359) (lf 1105972) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939107644646129676) (lf 828755800259641370) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1728691)) (node (node (lf 1695889) (lf 837755298638151708) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 972868784883269670) (lf 52232775721031) (lf 52232775721031)) (lf 17249067201)) (node (node (lf 14563942551) (lf 109956934729768) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 1103490771363348516) (lf 105015911211163) (lf 105015911211163)) (lf 1153043565163249872) (lf 3522861)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692867) (lf 1103512766159634536) (lf 46734143692867) (lf 46734143692867)) (lf 57731139051561) (lf 3424613))) (node (node (node (lf 4630683653) (lf 1026932871938015243) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 7822338331533634011208) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 7305703374689027883040) (lf 5302214727) (lf 5302214727)) (lf 17114800375)) (node (node (lf 270353) (lf 918820091662532636) (lf 270353) (lf 270353)) (node (lf 106114751766673) (lf 9371981942711529554020) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 936845484885573680) (lf 14564368585) (lf 14564368585)) (lf 3211529)) (node (node (lf 102814874558611) (lf 126450683002920) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956079) (lf 1103509463195516966) (lf 69823350956079) (lf 69823350956079)) (lf 15504007363) (lf 3309887)) (node (node (lf 12953329823) (lf 1035937872303685684) (lf 12953329823) (lf 12953329823)) (node (lf 12027736550504854519879) (lf 7305586274501646270484) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 15235375275) (lf 3449251))) (node (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 8486529204579442917448) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 1007707)) (node (node (lf 10134659219) (lf 10469720092) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1103478675661520916) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 1044943977549987910) (lf 6241869901) (lf 6241869901)) (lf 3178773)) (node (node (lf 88521223397517) (lf 7527109346167288709164) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866527) (lf 1103500667773452336) (lf 140200551866527) (lf 140200551866527)) (lf 1099005867797004452) (lf 3162443)) (node (node (lf 11476967587) (lf 704564) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 7969930269934786052116) (lf 5436416069) (lf 5436416069)) (lf 15906480301) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 1138728) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 112162668904506) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 8781541974282720559126) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811059)) (node (node (lf 7526974222789667537028) (lf 94568469331996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 136353133035596) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 8560081975002093977638) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544902529086)) (node (node (lf 117108525670533) (lf 426024) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1103473178908606496) (lf 1531963) (lf 1531963)) (node (lf 14967054545) (lf 1071984262045827140) (lf 14967054545) (lf 14967054545)) (lf 3162407)) (node (node (lf 6375612447) (lf 954857685043019820) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 1103496271203270726) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9076870068535266394278) (lf 3277145))) (node (node (node (lf 1597579) (lf 102260353220619) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 109964048269376) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871693) (lf 1044919782925172762) (lf 130305886871693) (lf 130305886871693)) (lf 958565)) (node (node (lf 1302663) (lf 7527136358968959959068) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 15301640278) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 7969885243834116915238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162371)) (node (node (lf 14564139169) (lf 954875276826345512) (lf 14564139169) (lf 14564139169)) (node (lf 855787295844155546) (lf 1103509463061299236) (lf 855787295844155546) (lf 855787295844155546)) (lf 1153043564894748832) (lf 3309873)) (node (node (lf 14966841503) (lf 918836583665713204) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 7305631306099873546252) (lf 55530505183301) (lf 55530505183301)) (lf 136904835915977) (lf 3457383))) (node (node (node (lf 90169886736517) (lf 1106006) (lf 90169886736517) (lf 90169886736517)) (node (lf 12550774955) (lf 8486421118188385828936) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 891800691847757856) (lf 7449731143) (lf 7449731143)) (lf 2089207)) (node (node (lf 5436088337) (lf 9150503880653881835548) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 9372063008604333998182) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 7969885249331675054128) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 837756402579759242) (lf 737320) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405487) (lf 1103486373719425066) (lf 106115691405487) (lf 106115691405487)) (lf 1876069) (lf 3440961)) (node (node (lf 10805813393) (lf 112155958018100) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 7305658332095684329492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129757540335786) (lf 3187075))) (node (node (node (lf 1400971) (lf 85765396955164) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150620998433449492552) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 792723698934480932) (lf 114912858317001) (lf 114912858317001)) (lf 893021)) (node (node (lf 10403111059) (lf 9371972895929856196636) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 1103503964429336596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241755165) (lf 999917876880851032) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 103914386186381) (lf 9371783753541599313964) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 16443179076) (lf 1581121) (lf 1581121)) (lf 61029942616135) (lf 3457357)) (node (node (lf 12013854883) (lf 139646433181748) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 720658408315027478) (lf 5973352521) (lf 5973352521)) (lf 17114718439) (lf 9060024331)))) (node (node (node (node (lf 548899) (lf 918828887084204043) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 8412670162993851039802) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 7305631313796454940698) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007267)) (node (node (lf 647185) (lf 954848888547082268) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1117009263874195540) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 909828290939273254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310388927)) (node (node (lf 1252047977422446610) (lf 1026922976333217832) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11585104751532957909034) (lf 134700912377888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14966988961) (lf 8560262136579375169606) (lf 14966988961) (lf 14966988961)) (lf 3457321)) (node (node (lf 4228112407) (lf 11543429164) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1103512763877933126) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 12483387450) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 112163071557696) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989769868) (lf 7305649331493499338784) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007269)) (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 16643981398) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 8191327237512327004198) (lf 48934106603593) (lf 48934106603593)) (lf 3293443)) (node (node (lf 118759605141654) (lf 13690830888) (lf 118759605141654) (lf 118759605141654)) (node (lf 12685107373) (lf 134702523793446) (lf 12685107373) (lf 12685107373)) (lf 6913024067) (lf 3473717)) (node (node (lf 10625612834976808796176) (lf 1144016568389681204) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681079912863791333380) (lf 7305658327697637818380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117020816129425608) (lf 3309935))) (node (node (node (lf 145138219352068) (lf 1138778) (lf 145138219352068) (lf 145138219352068)) (node (lf 6862972516324592599178) (lf 8412670170690432434248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 1044923081460056096) (lf 14966989007) (lf 14966989007)) (lf 1693419988264583272)) (node (node (lf 14026940557) (lf 116558702215196) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 792710508485935116) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 8191327243009885143088) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 18143888236565) (lf 16643981352) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1103500667370799146) (lf 12953575583) (lf 12953575583)) (lf 59930162274341) (lf 3342661)) (node (node (lf 12953329809) (lf 1144026463994478644) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 891794094777991188) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 3416479))) (node (node (node (lf 80999653353768227677749252) (lf 954848888546983964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 954875277229064268) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724066449) (lf 8191147092427720228900) (lf 114912724066449) (lf 114912724066449)) (lf 2105565)) (node (node (lf 1220629) (lf 94561490010152) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 1103473178237517846) (lf 12416508055) (lf 12416508055)) (node (lf 14832804045) (lf 1044939574134472766) (lf 14832804045) (lf 14832804045)) (lf 3326231)) (node (node (lf 121506840682637) (lf 7822320301741961707564) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926222913568) (lf 134705074077790) (lf 175926222913568) (lf 175926222913568)) (lf 61029808136231) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 15435874356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 747680006079299606) (lf 119311039013063) (lf 119311039013063)) (lf 17114718383) (lf 954848888546885643)))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253730) (lf 1035930175722405946) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 59928551710789) (lf 6272640667264605274138) (lf 59928551710789) (lf 59928551710789)) (lf 2023635)) (node (node (lf 1187979) (lf 10469408796) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1044936279760633894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153061708849987774)) (node (node (lf 10805764245) (lf 954868679756480552) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559979) (lf 1103475378200330276) (lf 105016045559979) (lf 105016045559979)) (lf 17248755921) (lf 3260715)) (node (node (lf 10805829783) (lf 1144008871808548908) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 1103503968992739416) (lf 14161633475) (lf 14161633475)) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 565253) (lf 13422362635) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 8486529200181396406336) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7305658338692754096160) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 139277) (lf 900805693421453340) (lf 139277) (lf 139277)) (node (lf 35737416605713) (lf 15435874394) (lf 35737416605713) (lf 35737416605713)) (node (lf 1549287205854937160) (lf 101166881472560) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3449251)) (node (node (lf 50031738724379) (lf 14227767336) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1103492970520854566) (lf 12684992669) (lf 12684992669)) (lf 1876195) (lf 3391803)) (node (node (lf 106113677910173) (lf 918844280247222324) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687899719) (lf 891813890684928012) (lf 56630687899719) (lf 56630687899719)) (lf 16040960171) (lf 3252619))) (node (node (node (lf 145140367032336) (lf 15436144742) (lf 145140367032336) (lf 145140367032336)) (node (lf 26941055082509) (lf 1026930672914841672) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 7969930276531855818784) (lf 16040714443) (lf 16040714443)) (lf 9445854497302812360920)) (node (node (lf 936845490254913676) (lf 10469687324) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1466531) (lf 1103512759985618956) (lf 1466531) (lf 1466531)) (node (lf 104576584816600607743361050) (lf 122058139484228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535)) (node (node (lf 51129505521685) (lf 954857684640104492) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325103) (lf 1103486374122078256) (lf 12819325103) (lf 12819325103)) (lf 107598678076773038304034852) (lf 3260743)) (node (node (lf 2886000675) (lf 1117009263874179124) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 7674737328758622568468) (lf 5436416071) (lf 5436416071)) (lf 1941709) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 10469310492) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 13690912844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1044936279626416164) (lf 1728595) (lf 1728595)) (lf 2007229)) (node (node (lf 46732801187861) (lf 1026915279751708712) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454231) (lf 134700241289238) (lf 16577454231) (lf 16577454231)) (node (lf 69825364451415) (lf 999907975236206660) (lf 69825364451415) (lf 69825364451415)) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 9150485875051465343020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288670369) (lf 1103490773108179006) (lf 106115288670369) (lf 106115288670369)) (lf 131407277777095) (lf 3424597)) (node (node (lf 29140078370853) (lf 8412580091001303466042) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766045382) (lf 891795194289618966) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1007735) (lf 10470088732))))) (node (node (node (node (node (lf 286725) (lf 6040125451) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 9150485882748046737466) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 7674737329858134196246) (lf 1663051) (lf 1663051)) (lf 1007699)) (node (node (lf 112711552835717) (lf 7822194192156302082076) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 1144026463994593356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 828755801064947750) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 10537312389) (lf 112155286732840) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 1103490770692259866) (lf 1581241) (lf 1581241)) (node (lf 14967087321) (lf 999917870841004100) (lf 14967087321) (lf 14967087321)) (lf 3244321)) (node (node (lf 2214846491) (lf 9150503889449974857772) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 134705073340484) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 135805726941383) (lf 3490135))) (node (node (node (lf 1335431) (lf 425995) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 9371972912422530613306) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114897932) (lf 7305676349792728727578) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1108019663920054450)) (node (node (lf 1302667) (lf 8412553052910864777244) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 737366) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 999890383050145830) (lf 52232775720983) (lf 52232775720983)) (lf 2105593)) (node (node (lf 14564139159) (lf 1026930672914726952) (lf 14564139159) (lf 14564139159)) (node (lf 102816351084699) (lf 1103492970386636836) (lf 102816351084699) (lf 102816351084699)) (lf 999920078052524192) (lf 3178801)) (node (node (lf 14966579355) (lf 136350985551916) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 675616914483101708) (lf 46734412128323) (lf 46734412128323)) (lf 66527500509225) (lf 3457381))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 918844280918343752) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 101165807730720) (lf 6375989323) (lf 6375989323)) (lf 16712130791)) (node (node (lf 401425) (lf 918820091930968092) (lf 401425) (lf 401425)) (node (lf 864788446912544912) (lf 136354743648356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 972874282441408560) (lf 16711885013) (lf 16711885013)) (lf 3227913)) (node (node (lf 102815008776339) (lf 704552) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956063) (lf 1103512761730449446) (lf 69823350956063) (lf 69823350956063)) (lf 15504007331) (lf 3350935)) (node (node (lf 12953329821) (lf 13422362676) (lf 12953329821) (lf 12953329821)) (node (lf 113812943986883) (lf 7305631310497920057364) (lf 113812943986883) (lf 113812943986883)) (lf 130857723248842) (lf 3473785))) (node (node (node (lf 614411) (lf 17046757502) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 6494019616045590200356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007675)) (node (node (lf 10403094675) (lf 1144000075715526684) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 1103486372243030036) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869853) (lf 1071965575314260038) (lf 6241869853) (lf 6241869853)) (lf 3195157)) (node (node (lf 103914654638235) (lf 837764094731173932) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 1103503966308384816) (lf 17114325167) (lf 17114325167)) (lf 1099008066820260004) (lf 3195211)) (node (node (lf 12013838499) (lf 136347495612468) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 6272586621870053474326) (lf 57730333745221) (lf 57730333745221)) (lf 1957999) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 136348502523944) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 9371864826031473524794) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893214411) (lf 7969930271034297679894) (lf 13893214411) (lf 13893214411)) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 837755296490618908) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 139651667968076) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 855785095410728998) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544902398014)) (node (node (lf 954848892909928580) (lf 136347495333928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 1103475377931894816) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248805081) (lf 7969930297422576746566) (lf 17248805081) (lf 17248805081)) (lf 3227943)) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1103500669249847366) (lf 1597507) (lf 1597507)) (lf 9076843046387410583718) (lf 3342681))) (node (node (node (lf 1335443) (lf 102260621656075) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 7822338327135587500096) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 7453376403172240179226) (lf 121510062301325) (lf 121510062301325)) (lf 958549)) (node (node (lf 1433735) (lf 7822284264148849655836) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1144039658134208598) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 8191246172719034187814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075)) (node (node (lf 118757994446996) (lf 112155958018088) (lf 118757994446996) (lf 118757994446996)) (node (lf 846779546229620890) (lf 1103512761596231716) (lf 846779546229620890) (lf 846779546229620890)) (lf 1153042465383121056) (lf 3375413)) (node (node (lf 1318945) (lf 102260353220660) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 6493992581253686394892) (lf 55531042054213) (lf 55531042054213)) (lf 1117020816129425608) (lf 3309929))) (node (node (node (lf 1237127) (lf 1138774) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 112163608428616) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 936836688792551456) (lf 7449862223) (lf 7449862223)) (lf 2023655)) (node (node (lf 5436219409) (lf 9371864809538799108124) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 139654620758136) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777865) (lf 8191246178216592326704) (lf 1777865) (lf 1777865)) (lf 3178765)) (node (node (lf 837755303000948874) (lf 15301640232) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405471) (lf 134701583466538) (lf 106115691405471) (lf 106115691405471)) (lf 59930162520101) (lf 3522881)) (node (node (lf 12953329821) (lf 112156226453556) (lf 12953329821) (lf 12953329821)) (node (lf 1035937878814244998) (lf 7305703368091958116372) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130857051963562) (lf 3219847))) (node (node (node (lf 1663115) (lf 837755296490520604) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 136352864600136) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448525) (lf 7305703376888051138596) (lf 14027448525) (lf 14027448525)) (lf 1711434936395595868)) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 1103509461987557396) (lf 12819308711) (lf 12819308711)) (node (lf 1810645) (lf 1044953873154637912) (lf 1810645) (lf 1810645)) (lf 3227927)) (node (node (lf 88521223348365) (lf 105564659515436) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 134703463465030) (lf 35738356162593) (lf 35738356162593)) (lf 61029942616103) (lf 3490125)) (node (node (lf 15235080355) (lf 15301640244) (lf 15235080355) (lf 15235080355)) (node (lf 7047094345) (lf 7305631311597431685142) (lf 7047094345) (lf 7047094345)) (lf 16040911055) (lf 112159246352395)))) (node (node (node (node (lf 9518817198302440800260) (lf 954857684640038923) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 125355869642884) (lf 116560715481146) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 6493992588950267789338) (lf 1679437) (lf 1679437)) (lf 2007251)) (node (node (lf 647199) (lf 85767678754844) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1026937269984641108) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 936849888703545382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140203773386943)) (node (node (lf 152837887868951) (lf 12482723880) (lf 152837887868951) (lf 152837887868951)) (node (lf 11585104751532957909018) (lf 1103490771094913056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248805025) (lf 8781623065464292442182) (lf 17248805025) (lf 17248805025)) (lf 3162411)) (node (node (lf 6375596055) (lf 1116987273641639980) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1103509465611436106) (lf 13624729795) (lf 13624729795)) (lf 57731273498697) (lf 3490139))) (node (node (node (lf 106501) (lf 12886007872) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 116561118134336) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 8560027928508030550048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007253)) (node (node (lf 1695919) (lf 7527172387765978988572) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 17046683734) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882133) (lf 7305703380186586021930) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 118759605141652) (lf 1117004865827602472) (lf 118759605141652) (lf 118759605141652)) (node (lf 12685107357) (lf 1103486373450989606) (lf 12685107357) (lf 12685107357)) (lf 6913024035) (lf 3506485)) (node (node (lf 1297054836638056464) (lf 918839882200645684) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 97926681115941660810297348) (lf 828755799320117260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136355080093896) (lf 3482023))) (node (node (node (lf 145140366835716) (lf 15301927012) (lf 145140366835716) (lf 145140366835716)) (node (lf 1417261) (lf 8486457146985404858440) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7453376406470775062560) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583256)) (node (node (lf 11879587985) (lf 9150539909450900865052) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 1103490769752735756) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961290) (lf 108863999754308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293453)) (node (node (lf 18143888236557) (lf 17046683688) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 1103503965905731626) (lf 17114341567) (lf 17114341567)) (lf 107598678076773038304280644) (lf 3162439)) (node (node (lf 1335331) (lf 116554273030196) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 936830091722784788) (lf 44535120453701) (lf 44535120453701)) (lf 7315497005) (lf 3441021))) (node (node (node (lf 81000833945388945089052676) (lf 85767678656540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 8412670172889455689804) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 8560081973902582349860) (lf 14027432081) (lf 14027432081)) (lf 2105533)) (node (node (lf 29139004465171) (lf 918828887084204072) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259559) (lf 1103475377260806166) (lf 12819259559) (lf 12819259559)) (node (lf 14832803997) (lf 7969885257028256448574) (lf 14832803997) (lf 14832803997)) (lf 3162395)) (node (node (lf 103914386137229) (lf 900814489246040108) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 134705745166440) (lf 106115691389105) (lf 106115691389105)) (lf 108203214782563847118798918) (lf 3260753)) (node (node (lf 1351717) (lf 16643981364) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 7305658333195195957270) (lf 128107132035271) (lf 128107132035271)) (lf 140203773452495) (lf 85770967367708)))) (node (node (node (node (lf 1335429) (lf 116553870114827) (lf 1335429) (lf 1335429)) (node (lf 1324114368627277863) (lf 12482953274) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 42336231399437) (lf 828753601236353050) (lf 42336231399437) (lf 42336231399437)) (lf 2023603)) (node (node (lf 1187975) (lf 7527109337371195686940) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 9371972926716181774420) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109332) (lf 1071957877524906022) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1153061708313116862)) (node (node (lf 12416376981) (lf 12885426216) (lf 12416376981) (lf 12416376981)) (node (lf 105016045559963) (lf 1103478676735262756) (lf 105016045559963) (lf 105016045559963)) (lf 14564335777) (lf 3309867)) (node (node (lf 12819112095) (lf 125355869110316) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 1103509466550960216) (lf 15235375299) (lf 15235375299)) (lf 57731273269289) (lf 3342691))) (node (node (node (lf 1409392645) (lf 13422911560) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 125357211287616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 7674593220167616217120) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 2214731789) (lf 109961632350236) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 16643981402) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900403601495457864) (lf 1044936280431722544) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 1117009263874179112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787617948) (lf 1103496269055787046) (lf 864795044787617948) (lf 864795044787617948)) (lf 15369789635) (lf 3440955)) (node (node (lf 10805829789) (lf 954873077803057204) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512367419458) (lf 1044936278015803404) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 15906463915) (lf 3375481))) (node (node (node (lf 1138699) (lf 15435874315) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 13422477384) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 6494001601647080685604) (lf 14966972615) (lf 14966972615)) (lf 9445854497302812360888)) (node (node (lf 1543675923) (lf 1116978477548617756) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1103464382010146836) (lf 1466515) (lf 1466515)) (node (lf 104576584825607806998102042) (lf 936857586492899398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 51129505521677) (lf 11543150636) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325087) (lf 134701986119728) (lf 12819325087) (lf 12819325087)) (lf 128108474425509) (lf 3293511)) (node (node (lf 3422871587) (lf 6040502324) (lf 3422871587) (lf 3422871587)) (node (lf 5973286983) (lf 7969885233938512265236) (lf 5973286983) (lf 5973286983)) (lf 1941677) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 1144000075715117084) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 1117004865827684428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 8560145024297365651492) (lf 5839167571) (lf 5839167571)) (lf 1941725)) (node (node (lf 10182836931262867980292) (lf 11543085096) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974287270054) (lf 1103490770423824406) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364451407) (lf 1044943972181000260) (lf 69825364451407) (lf 69825364451407)) (lf 3326235)) (node (node (lf 8117414157133615939724) (lf 7822338316140471222316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197695665) (lf 1103509464806129726) (lf 141300197695665) (lf 141300197695665)) (lf 131407277777063) (lf 3473749)) (node (node (lf 55528357437477) (lf 7822320309438543102010) (lf 55528357437477) (lf 55528357437477)) (node (lf 118761216090310) (lf 936831191234412566) (lf 118761216090310) (lf 118761216090310)) (lf 974947) (lf 1116978478555529244))))) (node (node (node (node (node (lf 548869) (lf 1105960) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 7822338323837052616762) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 7969885235038023893014) (lf 50033081294923) (lf 50033081294923)) (lf 1007667)) (node (node (lf 112711552966797) (lf 774704903854850076) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 125358016593996) (lf 1433647) (lf 1433647)) (node (lf 116562394103954) (lf 828759099599880230) (lf 116562394103954) (lf 116562394103954)) (lf 69826438225983)) (node (node (lf 14295474325) (lf 5771788328) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 1103509462390210586) (lf 16711688377) (lf 16711688377)) (node (lf 14967087313) (lf 1044953867785797700) (lf 14967087313) (lf 14967087313)) (lf 3277089)) (node (node (lf 2214846487) (lf 9371864818334892130348) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 134705744511044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 131407143297191) (lf 3178841))) (node (node (node (lf 1204363) (lf 1138740) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 136351925076026) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 7453250302382673575962) (lf 114912724082829) (lf 114912724082829)) (lf 2007157)) (node (node (lf 1433739) (lf 102265050841116) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 139646433181782) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1044926379994939430) (lf 48934106488855) (lf 48934106488855)) (lf 17249018049)) (node (node (lf 12416458901) (lf 13422362664) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844221098) (lf 1103500666968145956) (lf 855787295844221098) (lf 855787295844221098)) (lf 1153043565163249824) (lf 3211569)) (node (node (lf 12819095703) (lf 9372062976718496792620) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 6272586616372495335436) (lf 55530505150531) (lf 55530505150531)) (lf 13282196222757367775272) (lf 3506533))) (node (node (node (lf 11074117765) (lf 116554273030155) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 918844281186779208) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 891813892027105312) (lf 7449731147) (lf 7449731147)) (lf 2040055)) (node (node (lf 663569) (lf 8412634117704157593628) (lf 663569) (lf 663569)) (node (lf 105564995961004) (lf 139653278580836) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777877) (lf 999895880608284720) (lf 1777877) (lf 1777877)) (lf 3260681)) (node (node (lf 6862900449933387776138) (lf 136347495612456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 1103478677137915946) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1859779) (lf 3375425)) (node (node (lf 1319069) (lf 1117002666804314164) (lf 1319069) (lf 1319069)) (node (lf 127007083520195) (lf 6493992585651732906004) (lf 127007083520195) (lf 127007083520195)) (lf 130857723248810) (lf 3506553))) (node (node (node (lf 1155211) (lf 17046683659) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 9150611991234194735176) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 828759099465662500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007725)) (node (node (lf 12013707411) (lf 8486529180390187106332) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 134700107071508) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820749) (lf 972891881070067792) (lf 6241820749) (lf 6241820749)) (lf 3227925)) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 1103509463866605616) (lf 17114325151) (lf 17114325151)) (lf 1099008067021611172) (lf 3342667)) (node (node (lf 15235063971) (lf 139646433148980) (lf 15235063971) (lf 15235063971)) (node (lf 5973286981) (lf 693636810550755350) (lf 5973286981) (lf 5973286981)) (lf 1648378493358686254) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 139647037456424) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 954865381355978810) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 8781623039076013375510) (lf 13758980291) (lf 13758980291)) (lf 111830139851395718072385586)) (node (node (lf 7527046286980775231620) (lf 864776894657495068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1026937269984608340) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 101166210383910) (lf 48933972254741) (lf 48933972254741)) (lf 141304358887647)) (node (node (lf 1237015) (lf 864793387331960872) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1103478676466827296) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967054497) (lf 8560226107782356140102) (lf 14967054497) (lf 14967054497)) (lf 3309863)) (node (node (lf 4228112411) (lf 116559775957036) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1103503967784779846) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 918839883140268096) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 7674737332057157451802) (lf 130306155323533) (lf 130306155323533)) (lf 958517)) (node (node (lf 1695879) (lf 864776896402423836) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 15435874390) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 8560181054193896308774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195139)) (node (node (lf 972878685320429716) (lf 112156226453544) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 855786745484361882) (lf 1103475378334548006) (lf 855786745484361882) (lf 855786745484361882)) (lf 1859683) (lf 3391797)) (node (node (lf 35736342749213) (lf 102260621656116) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 828753600296828940) (lf 55531042086981) (lf 55531042086981)) (lf 136355080093924) (lf 3309933))) (node (node (node (lf 1368199) (lf 139646433148939) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 9150503904843137646664) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 972865486348386336) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 10805715085) (lf 954848888949997596) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 1103473177566429196) (lf 105564995944592) (lf 105564995944592)) (node (lf 2040025) (lf 8560181059691454447664) (lf 2040025) (lf 2040025)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 1117018059967332392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117051) (lf 1103490771766001706) (lf 140200686117051) (lf 140200686117051)) (lf 59930430971973) (lf 3547567)) (node (node (lf 1319057) (lf 13690830900) (lf 1319057) (lf 1319057)) (node (lf 1035941177416278150) (lf 891813891221798932) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1941613) (lf 3375485))) (node (node (node (lf 1155085) (lf 864776894657396764) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 139651399532616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 7453277329477995986980) (lf 14027448521) (lf 14027448521)) (lf 2105589)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 1103512760522489876) (lf 12819308695) (lf 12819308695)) (node (lf 1810637) (lf 891817184522174526) (lf 1810637) (lf 1810637)) (lf 3277079)) (node (node (lf 103914654638229) (lf 9150449846254446313516) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028272) (lf 134703731900490) (lf 175926223028272) (lf 175926223028272)) (lf 57731273252903) (lf 3178833)) (node (node (lf 12013887651) (lf 1117018059967332404) (lf 12013887651) (lf 12013887651)) (node (lf 7047159881) (lf 6493992586751244533782) (lf 7047159881) (lf 7047159881)) (lf 16040911023) (lf 774704900767711243)))) (node (node (node (node (lf 1106053) (lf 94564040146955) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9371900854828492554298) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7305649328194964455450) (lf 44535388921925) (lf 44535388921925)) (lf 2007219)) (node (node (lf 647215) (lf 85767947190300) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 14227816532) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 972878685722574886) (lf 119311307530389) (lf 119311307530389)) (lf 1153061708850118878)) (node (node (lf 1252047977422446610) (lf 1116994970222805032) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11585104751532957843482) (lf 1103509462792863776) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832836817) (lf 8191327260602071187536) (lf 14832836817) (lf 14832836817)) (lf 3195179)) (node (node (lf 6375858207) (lf 1144008871808516140) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1103509466014089296) (lf 14161600707) (lf 14161600707)) (lf 57731273498665) (lf 3539291))) (node (node (node (lf 172037) (lf 12885426187) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 1026926274868330560) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097464460) (lf 828753601639006240) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023543)) (node (node (lf 7600842271574581133446) (lf 7822320292945868685340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622121) (lf 15301640282) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426882121) (lf 1044928579018194986) (lf 66526426882121) (lf 66526426882121)) (lf 3326211)) (node (node (lf 1269787) (lf 1144026463994478632) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 134701315031078) (lf 12953559213) (lf 12953559213)) (lf 13060754226330580041762) (lf 3522869)) (node (node (lf 1297071879269629968) (lf 105558888153140) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1630279) (lf 792710504794947596) (lf 1630279) (lf 1630279)) (lf 136355080077512) (lf 3359091))) (node (node (node (lf 1188989886728896516) (lf 15301640203) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 26941055131685) (lf 116561655005256) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7674737335355692335136) (lf 13893198023) (lf 13893198023)) (lf 1693419988130267224)) (node (node (lf 14027071633) (lf 9371900838335818137628) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 891789700288266252) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961242) (lf 114361557975108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326221)) (node (node (lf 15944730714125) (lf 900814488306352172) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1103509463463952426) (lf 140200686117039) (lf 140200686117039)) (lf 107598678076773038304280612) (lf 3211591)) (node (node (lf 2617548835) (lf 1026937269984591924) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 972858889278619668) (lf 48933166964805) (lf 48933166964805)) (lf 1639370194458083372) (lf 3473789))) (node (node (node (lf 81000834017446539126980612) (lf 85767947091996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 116561923440716) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399313) (lf 101166076166180) (lf 14027399313) (lf 14027399313)) (lf 2007277)) (node (node (lf 46732801122323) (lf 954857684640038952) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819259543) (lf 1103478675795738646) (lf 12819259543) (lf 12819259543)) (node (lf 14832738461) (lf 936857579513495620) (lf 14832738461) (lf 14832738461)) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 900814489514475564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171377) (lf 134706147819630) (lf 106115557171377) (lf 106115557171377)) (lf 108203214782563847118798886) (lf 3342673)) (node (node (lf 29139809902627) (lf 17046683700) (lf 29139809902627) (lf 29139809902627)) (node (lf 128107668906183) (lf 792716002353086486) (lf 128107668906183) (lf 128107668906183)) (lf 140203773452463) (lf 85767946993675)))) (node (node (node (node (lf 1597573) (lf 5771788299) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269666) (lf 12482986042) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 44535388872717) (lf 7305658335394219212826) (lf 44535388872717) (lf 44535388872717)) (lf 1859795)) (node (node (lf 1302673) (lf 7822257242551085383708) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364884) (lf 891803990382641190) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249067257)) (node (node (lf 14563860629) (lf 918844280247222312) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276715) (lf 792723702625468452) (lf 105015911276715) (lf 105015911276715)) (lf 17248755873) (lf 3391789)) (node (node (lf 14966595743) (lf 9150611975841031946284) (lf 14966595743) (lf 14966595743)) (node (lf 1017928978064261315) (lf 1103512765085892696) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 66527500738633) (lf 3375461))) (node (node (node (lf 2483134469) (lf 954875276826345483) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 136352327729216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 7305676353091263610912) (lf 6376005711) (lf 6376005711)) (lf 8523800663)) (node (node (lf 3288473613) (lf 9150485866255372320796) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 17046683738) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549304248486510664) (lf 7305766433879904206896) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 1144030862041055272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1103500667102363686) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3506491)) (node (node (lf 12953329823) (lf 109956934729780) (lf 12953329823) (lf 12953329823)) (node (lf 12027736546106405347394) (lf 7674737324360576057356) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 16040878251) (lf 3408249))) (node (node (node (lf 106507) (lf 16644104312) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 1026930672914874440) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 828753601907441700) (lf 16040714439) (lf 16040714439)) (lf 9445854497302812229816)) (node (node (lf 1812111379) (lf 1026906483659063324) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1103469879568367636) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 972886383511928902) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 10478164980977407000588) (lf 1116987273641361452) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 1103490772168654896) (lf 17114325179) (lf 17114325179)) (lf 130307766132901) (lf 3342663)) (node (node (lf 6644097059) (lf 125351037157428) (lf 6644097059) (lf 6644097059)) (node (lf 7047028807) (lf 8191246162823429537812) (lf 7047028807) (lf 7047028807)) (lf 15906676941) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 774704901304713244) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1144026463994560588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 7674737337554715590692) (lf 6107603027) (lf 6107603027)) (lf 1941693)) (node (node (lf 10182981046450943836164) (lf 1116987273641295912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287270038) (lf 1103500666028621846) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17114587343) (lf 1044946171204288580) (lf 17114587343) (lf 17114587343)) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 918828887755554860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197630113) (lf 134703462531140) (lf 141300197630113) (lf 141300197630113)) (lf 135805324288199) (lf 3490133)) (node (node (lf 29139809902597) (lf 900822185827434554) (lf 29139809902597) (lf 29139809902597)) (node (lf 127557309112518) (lf 972859988790247446) (lf 127557309112518) (lf 127557309112518)) (lf 974931) (lf 3489988619))))))
set_option maxRecDepth 524288 in
private def p25681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b23dbc7d90cd91ebe3e8866c8f3b1f5c33646b78faa19b2307c7b70c1d175e3d785d68a6f1e7429b40158d6e0052359c6b300291ac635880148d5f1abc00a46ab8d5600526f2c0c31bc936a60708da89c5f06147174dc78c5e371a6b1c06b1ac509a60358268882701b4209408f80ce023a046c067011908a6027822884a701ac1294d2d80d634b232dc6310cb5126e31a849a879701441e5408b80ce022a044c0670111158631985608acf18cc2b345638c66158a2b2c6330ac9128631a84a0893b18d424e44998c6a126224fc635093d1976318865c8cbf18c432f4d1d80d234720a4c0690291051e0348146829b01a40a643cd80a20f321e7c051079d353e1ca8d4e9c6b1a843414e33855e370a718c5df0d0537966f280529c5f018406f8153027938b62a38032856317cc15847218f6a1c823cfc0c50f3d05e62178d3a82ef05e434081769c570a34064836d05791c6e2f1843087a301441e846fb8e361bea3a1c0d708f10e263cc874287030e2433a83808ecf1d143b346f58f961bd2714c05f017e096c01f80729c4f03740884e258506388e06882cc9c4308046954e1f833602da70ec1e10421386e04f80a30a05386618283849c2f13342964e1581b2384e22980b68d6b1ad403b4e1185460b326bfc255057d1b661168002813302646bf86d89c1f1d543604e0d882a11e236dc0990db61d963e687649c1701ac14e80b69c130f8c2324e0788c2140a702c03500ed380e181812105f9380605182cc9bff1b1438c46dd81321b746fec6c500ad37ee36287729bf31b6404c47b98fa61ee43074df7867e0c0a6fac22b0072014a6cec6c50e511c3e061822d0516000a10cc03b07d20152001c0030f321c3c10c800f000a3672001c6c90de2000a6d0c0991b4206da6f9c2550589369600a80991b4a1aba38ec7990e39350621f8d409be31dbc2344def83c60a023afc7450ebd1ad635a80989bdb011c1358deb83c6082a6f4c6db0131350604c84691a821b626f3cdd106e537966d881b29b8301246e04de38d8a1b426ebc0b11bad08f6031823c9bc3372c11c87130f89372e3148dca9bbf0ae41b94ddd86820dba6edc7e10e771f4c39d4dd98186061c0d981110dda1c1238dc7b10e35375e04f82cc9bab0354166470b80ce0344137870a9ba707442964dd18f821d2a6e7c6531b9b19b43df87d30fa11c4e3da87128d7b1af43bf4dcb8c72194a6e4c7e10f231f4c3c847c387ea11e23e0c7c30f811b7e36f80988ef31f4c3bc47478c5e0b4c17347398e8e1ce26e3c2d305c937162c98d2a8fbb1f7c3ee8d848dcb1b943e686c29b87115405b4dc183c2082a6c8c09f014a36426dfc62f05a636fa38bc23f0132369438b47158f961c52386c7bb0e1936c638286c58f761b123cfc22d0f3d045e04c8db1022d36fe17281ed062936f63ef87389a5f18bc1728d830ca51c9e38b8727057d1e7e01b80528d9f1f3436747258e4a0afa35fc60f0cda34bc3db468d8d7e1a3210ac60f042a1e7a385c04701111b863e687168d7307341c546b58db21f2c36646ad8ebe026435c86e0800f1c2c38786ad0d6a1b043ae80069b771b7404c4007800e015a6dcc099077e1b743acc7bb0eb136de0ed821a8007014c00181108e4f1f343934db580da36ce22780b68ddb1eec3764db18dda1eec36e472b8d6a1caa003c007077d36be023820a8dd71f2c3754dad840225726d5c0531b2702646c986c09b3336643854da9831a04426d3c7cb0e151bde3e686f68eab1f2c3aa4da58f9a1b6a6d1c701036936866c98700829701a40a54d9f813e0b126cec11100a6366e3758d998f961b026cbc7031b2b1f3437242158fbe1eda106c20d003a08520a7c06901d6053a392c0990e4a364e3e586d89b23011404449978c7a265a6c7c01f0062082a35fc7dd0d7e1f3e3e7866c9b1b01a40a74d8b88ba140a690c6391a4135ce31a84f3093107b66b9873883d707ac0f686248d7b1af43e34d898c6a1a0a6c3c07d0871361631c8d769ad735ac39c4d838f7e1cbe3e9872e8d771f0435d874b06dd3606159836e9aff1ab43b784669afb19041dd84aa9af7191c31886a7060e197a6bcc1e700651d1e35f87469aef19843464d758fba35ce3ef872c9aa30b9c398c66d1aa21cc232ac6290ca91dee3e1877a9ae3190c34c4d6f8f2a1e6c39f478f8fbe1e3a6b6c78f1ad71f7c3de47838fbe1e0a6b4c7c30e61359e27b807d039605f26b2c3390d05358e15382529ac318b4259847d0921357e0f281e3065909a60f1826904a534f61ca8d3c9abb0ccc1964d5b8d46356619b8682879301441e446ef8f621bba6abc3cb0af315e42bf86249aab02a405780329aa718ac2ad87a38cda1e8c6a8c7c30fa9079e0f281e70c49353e0288457079135364d28333144d352e23080b69a9313bc21c4d478bc61a0a6a2c6310c86197a6a1c0d506f60b326a0c7cb0edd34fe15185f89a7b01b422b84129a77148428c86829a73144428386829a6f19b41b787d10fa61d2269ac4f70d0534ce26a8d318cda1e3c697c7df0f9d34b60f482529a5718a432985570f7e1e863e987a09a53097c693c66d0e421ed43eb4d2589de1a0a27ec66309fa1374223868888df11bc23b80b69a4718a431c86610b1a163c2c885e51a43194c34587bd1a3f1f7c3ee4d1d81e2052268dc483090a00ca328c6290ca1) (q (ReplayFast.packedGroup 6 0x133c32f4f598b5215827abc1fd0ab536961c98da49eab07441c54f5380da019c2ed84368d1717943454f518f7e1cbc3a34f4f80ce01ac140827b0bc23cca7a6c4c309313d2e2ab87338f321cca7a0c33900ce01a47a04f499016168442c4f478e62371a7a2c7bf1e871cbc6e34f4189e207340be4f3f88fe124a3c0c49305ce1cdc3c04f3d8d461a6a79dc4f909ad3ce619b8067003201ac0148d5b1e6f3a741414f358f3a1e642aa4f33803200a41084f318cca1e6a792c7371e493cbe1698d509e5b00d402a8de30f5d3cae033806909e2071c0be46bd8d7a124a794c0a701360b22793ced309213c963e486529e470a940f482288fab1f5410c4f21927224ac1d589209e3f07bc0f886249e3b07841144f1b9daa0cec04546ab83ae1aaa78cc065088a1d8a78bc23719353c560d18323028d3c4e06a8f11833a02da787c0d51e1b067c05b4f0b88be0f3a784c29d05913c1e22884789e0b0a741328f0383c6094a780c59f14d13bfe2cc859314c91f763ee87bc9b93372426b4efd8b9a176c209440989a61022713c0431c4d3bee03582a7016d3be62ed85c69def123c25d46e587ce123c02a86e501fd3bd60778d8c9bff37fc11e4ef384b2076c11e4ef18a8619343124ed988ae3b62777c3231ac53bb619f823b064d0b3e068808c858f0b3c05082c68e9735a43a54eeb86923ba616c83269dcf13dc04381809dcb149c29484cd08f13b8e4fa890b0b4227b270ac38b1c2a14b2770c5310aad3b7e35386829dbb13b424c4edb855209a276cc39507953b5e317879c9dab034c0464ed38efe1eda304c7790f42155430484908847139c1d78422862f0d0418b473d8e7a35a43a34ed184963572764c4b51d92124a767c53b0b893b360e683849d970cfc1944ec98efe3b1e3e386549d8b18e432a4ec38a7e14f40194ec186661a0a756c4e11d5906f60e581bd016d057e07d815e9d7f12d47584ebd8496171a75dc66d0bf6195275cc7cf05a636f418c4eb79b9a194275ac24b064d3ace16983189d63373432a4eaf8f821952756c47f09b5002e6dd800b04353aae03284470ec53aa603380cf016d3a9e00d820a9d4b19fc34084309d4701241084ea1877e383c02b4e13833e035c7094e9f82b201ca74ec63304213a6e01d80c5046e0fa402b4e998a82171274bc0bf083a010403b46b5817e107402086b49d2b13c40c04e9380760f641df8e0f00a93a466628ccb07ce3302662c3d907ba3312747c5e3086d14ae26685258a5619cc2924e8d85420b2272bc0731cae06d26f2c36d03123792088c19302213a2e0608041083e01da728c5d91ca13a2616480b508f13a1e01c80569c5b15247164e85805e039c07483d10b07160c2c286249d0713d4341439987320e5c312437f85420dd473d437986fe0de43414e8182e234ea13fc27504fd39fe25281129cfb11fc26a4e7b81b20b3273cc43f0ec5069e02681a7016d39de319820c9ceb0ddc3414e73806a0f8c20f8e7180aa39be6f180749cdb1ddc2344e6b8bb6172a734c5f10d2d368e3758da29ccf14ec2b04e6586d20cd47304e6385460b1270fc04d1c3d063e2798682827b0c3c14986f50e2a04f40078240827b0c3c0c7813c8fa709cc3e94e6185b20cb21a6c34d016d385615081ab1c29352e0d58d4a9cbf17e472ec5410b95396e1c783bc9c67069c0268e329cb306d403a8e578d9e1c0a724c4611c91395622e83d09a970abc6a54e5388ba0f3a728c53b0b95393e37386d09c9b36c40da4e4b88ba0f22724c6951c6d1f7e36286e70dda1f7c02a4e47806a014a722c2d30625390e20f80749c8311441e44e3f8af60f423e9c0cf0fa538f613c82770d0538ee25481129c731d8c6d14e37855e17e2713c48f01fd357e6af820a9c13009410546fb827a1bec1204e05861604f2109c1e7042537e606283eb0fb136fe1c783be9aaf11441e8427f885e023213dc27f0cfe09ea6a2c5db0d0534862ee82808fbf03fc259811283b30a240ec47db83221d8a3ecc44108cd1f5e34f8d448fab1b0437581108e4f0a2412b81d983b21c9c11f47d382f211e235ac05f0d691a36330868c8fa301446ab47cd818e38223e5c43f08d11eee3308d208f6b061c71347b3830e044a387c1870e1d1ebe02f8e048f5719946df47a98092082a26ec66309b9136633184d889ab198c26a45598c56156209ec061027901de02f8076847f018c11f413f80c204fa039c05f00e5102e032840a88130194204407580be01d2174c62f05d10b9e31782e685d718bc17544958c5a1252249c62d09250b9631782e48483018c12046538c52194a344c6610d110c4e332831289b7198c26d44d78cc6135a18cc66506310c5e3328316862b199418a46578c52195a248c62d09211a2e330868a8ab718ac2ad45558c5615522abc62b0aad1e6e3e987ae8ed31f4c3b4471f8fa61c7a37fc7d30dfd1ac63dd86b08dcf1eec37347638f9637e2355c7cb0d551d3e3e587628e9b1d3c3a647418e9e1d0239bc74f0e6d1c8e3a787228f2b1e6c3ca47858f361e123bfc79b0efd1db63cd876c8f4b1ed43d5476b8f6a1daa3b0c7b50ec11e663da87a48c1f1f7c30747458fbe1ea229bc7450a6d1e363a2878c8eef1d143bb47538e8a1d4a2ebc7990bad1ec63cc87b28f5b1e643d6478b8f621e2a383c7b10e0d1abe3e686ae8ea31f343a8466d8fb6) (ReplayFast.packedGroup 6 0x30c00b802502a20cec659820b18f12f0e28b8051009a04a45e18bcd15d20df46664bcd80a201345e18bd1018602b473d86d9179933363878bcc978b01445e28129188d2f6e5e983e3178214440288cdd02522f6a659ce4d00a532065e983e907c62f0428883d3199a32040288bdb17c219646594ccd97a60f8c1e980af013a01447278ccb8bb611e2659c0af013a3e32606c25b00ed2f4e0288bc119aa14440948bd297830f642838511181a01345fc8129178132c628e8c44995b3e041bec37d1ce92f46027805117960a2c14b8bcd17a20dd47c04c81825214425eec33502912f5e39b82ea8a231444011801709e213b45ee810d17ad2f8e31e865497bb008c00b810d00a20f741f38bd297af01445ee83d917ad1446026851107b20f745ff8507181a14462838051009e01342888cab17c62fd2288c051009a144460383e717f51446283851100a232045f18cca99030a2c11680c50a0e06540014c5b8ca6360c1734c4f895208b44014be3894a212a288c51117c60f641ee8bd697c72f8c0568051009a2f3c096837b1cf52f8e0288be317ba0fac5ed4be387ba0f6c5f145118a2201446278cdf07ce3352627c3d907ba3362288c5070a220df47c04c0d8952212a3d4cb8d07ce2dfa3acc3db07b20f74680451189f2049c2934507815a336c28887a907b60f641ee85070eb230346738d430a5930361e983db07b20f74283851106ef2e0c05780ad013a336473d837708f1141e68285071a011d663d483dd07b61d6466d8511181a1d6466d87a907ba0f64027804d18b6313c5ff8ca30e1e331262dc513024e33aa0efc3d303bd30367dc8ce68f53336c02887a9181a31661f383eb19ed30360288bd59a1a0f8c67c480d852236da3d4ccdb00a22f543ac880d0a2631640618b8d009e32ac66f85070a2202b40128cf9007630346fa8053190208b43d48ea31d2217847da8682981b01340288c070a2631640c380c3009e32ac05686c70e0e06dc1b58e7b0e1e332a5eaccdb101a144c026813307ce336c40685130a0e14441e980af015a0274028847918962dfc5ea8e911cf60dde1bb8d4705912f56028804d17f6013c3878c9e901f0acc1168c60901b014468883e719f5144605680510d5220344078bd50a2233325eac0511f0233241f58cca901f1aa405683db07ba203c2888f8119a1203e6698d16901b013c40683db07b20f744078d05009a14542888c0d18b5203e659851119612036028804f101a32b42888bd4901b0a2c1168fbd018a0144406870f1f7520361f7880d0326000a406c6a50d42203c3ee880c9f7b01440268c0718120fac2888c049f77344428a8c588fbb1f746e54fb9824e14b27dbc333028d3ed61bb8e7a9f67190c32d4f3f815a02741644ce189c23cfa66dc75919b60f641f180511f66142c6704fb380a204a47274cdb8eb2014466d850b02521a9c66b4cf198960f6c6264ce182523382663ccf106fe331a66dc12919b53e3623c85df0b6d2f7e66b850b19b52f6630082e697ab01440278cab07d632a23acc05117aa1d647c68bda8eb301445ea875917bd2f561ec83db17b22f543acc04d0a16144c09641df815e027423c41dd83be077430740098eb61d643778dbb0012044a7d8c5b70b6a14e42b24faf815a02742db85e105913eb629885549f570a5c0014c0d8e1e30327d4c72f05d5393e66e83d919ad304e0ac8e4e97532ea4609815717552ea60ac815317513e9e306860109553e96279849e9f4718e43444fa18bc6021c21c4f9f868236127cec7bf1f371cbc1724f998402371a7a8cf510cad393e03a8e4f01fd3a8600980051d413e5e01d80551f2b0ecc7c9c7510d853d5e2e98f569f2311f46be4f8f830e1d8a7c6c05107b60f8c5e946a787b60f8c66a43078c8e0c1c3534f8b8bc21a0a7c4c47d09213a4e1c78e9298c301440278c61046232227c3c73305c93e166ce82be99a739ec6694f838ea20ec2666ce7b19993b9e19d8ee69f0302b404e82cc9eff08b41158c6698f301441158c789e6f19ec79b4007800e086a7bec61f0c4607ca7bdc38f07ae0ef204bc3bf012e086a6fecdfd0ee53de622f83ca9eef15042e64f758bda15042c44f738c961a627b8c28f017e36ea69ac3351a6903860c680e1022536261ce8624843f0a4410f4d6f8092159239fc1d308ea14a231bc33b02fa3a540728d8c80fb18f4552863b0c7a2abc35086010c6e17fc2fd86291ee20cfc1b2836706be287403e873f09f21a542a08d891ade173c33687cf0e821e3c18984d5047610142e64d6f8a8218042ff8e990b8e101411d84d51ade0c4a6c4c4df09c6138453d8a910bb6362239fc6a10c6e1cfa426c1bd1ed501f6350807d0e7f17ac34b407d8d0219fc19f884d109613e427f8695016e150474c85c7080a08ec189873f0f2a137426a813b09c6236c53d807d08ea10e27b8c63d0c6e18ec55786a10bd61a62775c3311dd53dbe19886829edb192434b4d598d5235626abc4011aae100a174c60b05d11e062ff86010f013dae27885289e7b192c1aa8f3c9ed3067477d4f678c72194276dc53b1ca23b6c2e24f598a723d623b6c76d0f4d3d9629d82450b8d1dae3ce876b084910d63398671081a10d27b1c33b0bc6021c1404f618ba607f415c82629cbb01b40358e5c9e8f18bc7a34f5f991e0f6464846a78d4e19727aec6431eb7))) (q (q (ReplayFast.packedGroup 6 0x13c61c800b0742000c1ef83d906ee059409583d3015a04445898c530cb239ec7d7851706f9044600583a100060f64283837702ca04ac06e8c410f3e1b0437583470a163142005c3a106ee145c1d0800307b2141c1bb81650772002c06180dd015a142c28d8519030e037408886ed0e0a06d40db815906d639ec5db4519830e030c056809d002e044437686ef0e0a1b1c0da81b71bea05441b58089059a2d7471e8c6a82230d1c0888cc68773061c06183a100060f7c1ec850706ee03741e9804f0a16146c26783b90a320d1c65245198186027402780170dda1c140da8151011602242178ca7166e38f47d843b986ee142c0c3850701ba000c0278bb1194a05646d1834687470f64681400b830e030c06e879f045a0a2c36086c50dd6369c3d983bb0772002a1d0c507000605941bb83d907b60e841828f8119850e861ed83d90742013c1168ca08743031401b80530d820f6c1ec812b009e1fac4018ca1189a0ee41458f8e8713121c312437780060f741ec83db1a02141c079804d025a144c28c852100060f641ee83d3009e328c6828377189e33121bfc61b0c460c0a0b2c1650186000c1ec83dd06fe32c466c437f80a2000c1ed8e4e82cb000c1ed80511c9e141c0b2800307b20f74056809d009e33645b58c8f1bea1e7c63b8cbb059239ec13885171ab10d1e0ca8e3a82cb1b04375800307b60f641ee8507009a336466b8bf901ba14745ef8c4509521eca001c051000605941a386a70a3a33721a3c507009a0594079813083bb096c0394165800601442838165025608f20b2c3d3015e027466581dd00a2013c026812b1d221ea41a38c07195603743cf86c10dd6044467a8d3b02ca36a4618434780a2013c02683e717f6327c06e879f0d821bac028804d17f604446778d3b0a26059467d8c29032239fa148c29107c60fa4687429199ee0fb467e423d98b22f520eec37b1f01051e0c98faa81570fa45bf40038a0e01440ee8c470746310c0018f3f04ea02ac04e80170116014458a84f1195902ae79f827500a22c54656842d0155000e028804d17da03740278c3b006e2eac02f80bb0006051c368807300ea09545dc8c331bea075c36183a10d5d051e028804d17da0374376811118920dfc055cc4b07c6315a001c051175602ec0268bed01ba013c61d8037015a02ac04e802302a22ea40a3830b052231240c982970222000c378822b071230cc1a3836b058a0954132823d187d0a4601180ab028e0c2c056809d00a20dd478a8c3f1be608f602780511876076c14880bb00be08f438c871d0d621b543d783a18742312a1d1c50700a201340ee8bed01ba013c61d80ab00461e7c14586c10e2a1bac0888c49074605443558bab17523c540a38c3f06163bca355c50703ba01441d18151009e30ec3cf86c90e560a2c11680c5013a005c6bf8088874701440268bed01ba013c61d879f0d821b0c6ca86cf018a00dc07f86d918ae312c1d483a300ea2f6c5d58c3f1bda30cc35580650fda109c62a46d980a2118c1f18cf083bb014402681dd0db21d843c28187180a0f8c5fd47858a0e030c01b8051009e1e146548cc9045a32ca3c2c5070186014402783e3036a1c1436287850f3e327a3c2c05119811d8628386d90f0a0f8c3b08051009a2fea3c2c6d903ba141c028804d180a1d8606e8f8106d6376236cc1dd0a0e030c055809d00a2013c0268023002e05440ac81530ec232a46028bbf185e061c044814704aa0c2c36c870b04ce31fc65c8df503ae0a446ff46d9809a0144602804f195233243c286d88ec3141c0a883e30ec202ac01181488f0b0144011828b052e0a4465f8f1519691d860a980511851144631e84ab0f0a3b1a1f8c0ab013a008c00b816b1f6e02220eec1dd030e0134028818b1812141c079850b0259077628380c3006e03cc04e8017182e1c14362805303ba2c141f88f1b0ff602b404e8051002e009477382c90416203a1f8cb050d8a030c01b805107a6013c02683f117ea2ce406e87df095e32aa1f8c0c301e60f4c0268df507e204b4257c51717810fc60288017004a3a7459141dd8a0e030c01b87050d8a014c38186cf08c603cc028804f009a144474a8be90fd204b425884c7099e1fc43fa87fd0c5a11f431e85a50ca21f143de87610f060fc425783a9074603745e986af17662b5c0ee45118a0e030c01b87050d8a1c0c36783d3015e027460985111c1a01d2407c80f18c237d46364bb9802e3822288c6810cf619fc02880ad009e2eec5d9879f0a222ee2609c0ad01560274028804f004605440ac8ba91766051c3cf83310666304a60bc0c317d206d2609c2c517712fa60558151004601442838b0502922ea2582c15302a202ac04e8023002e022c277842717d2052402883d3160a30a45e083e718612fa604e8151002e02240a980c3006e02ac028804f009a008c13682770666051c6168c17184a30a460f8be9072237d406e8bdb0d852f4e0ac8bd297b7018c0ed86ae97a702f403a4bd18dce1be20b2c0ab0046059418e8146979f056472c4bcd807a02f46094bcb8ac22f1630f849e978717ac2c74bc18a361a0c057809d085e11e208ac6ef022914461be8e7a8a0f1444028804f1782141c64881291795141e5e9803b17821444283805119022f6c28b851d0a362f140c58bc3179e2db43418bcd0046005c263810c979b) (ReplayFast.packedGroup 6 0x3cbe2028eac9e4f10142184f1b9b2a1d5a789c78f09ad32c61688cb08cbb0c2432e4f018bbe158275fc02d0062121a74fc0311d3d35861d48d609d7718f475f4ccb89f21a6a2ffc5ff19953ac675d873705ca181c3008eb09dff13dc2ef8d869dfb0ae41b7402180d200847654e9f805a121c74f4ef385c20c9a76fc0d719f13b6e22c845b19893b3e0ce817a97cf18a45f34ecb86520cac03582e0907301a4035832a8007000c41c42e185be0b840194ec980d2019c0bf4d518c5e354275dc7c91d753b1e15486989d7319c434c4eb78b7e1892750c0ff1b2e06d274fc63305be14fc3124e9d89ea041c748c4c909413a1625884a098a711ec3068c529cff0b441724e7583f60b923f8c4fb0fe139ce27d8fa29cc3177c7ac4e598c66177c69a4c5398a6127a72bc1e70415393e7cd87e098c312046304e4385b20d7c1944e3b85b20d7c1934ce78cc6339a710c5df0ac9331634f8cc49c1318f46534dff9b9637d669587bf0c163e6a6f9c6011f0d379e02280889bb330a432b47338e663b826e2c48109a936de32685450c4936a6101820111fd368e02280d1011136262798d87810610e26c1c6291d612a9e31c863d154d360631d863d156135fe3148eb69ae31f7c6524d6b9e960baa6a3c2d906b60c9a696c049093d345e6c281371d95344615c8d3695332a642718a789a1b18bc3cd46bb8d76194a682c2d9065d331e1598cc699f7174c3cd4cf989ee361a67bc4e109ce2a0267ac4e109ce27323aec7b10eb933c62588cca99bf1cdc66f4cef8ba233ae1d78cca950b13842738a8499cf11fc6654cdf8c020b9266dc3af18593366067808899af1844309858899ab07ec49c47458e8a1ef2669c5310c763712668c33f1b01333639982ea999718b47934cc7835a0dca662c6430d2d32b631d8cac811f011c0474cbf83a2149a65dc39b1b112f5e5eb866c9973116c05b4cb586620b641a48328996703ec5fc4c31808e022a456ca2d09d622b25fcc781186118263048bf898d703ec3c08c6a996307d41724cad8b26194a655c7350e6e1dfc3368605092932a61af864b0d352fb65f68494994f18bc7584ca5829239823fec7fd0d35328e16c8ca186ba0c9a64fcd5d19030c9c63fc1a3029131e63d1855698ef19142c74c6b98521952630c4fb09a91a3631f84fb0d19303619b8c0c98b318a431589ee97eb1a7c5fa4c579f62159a1b4c2a703460da235fc6410d7d315609b8eb298a703cc1734c5188e602da627c6310d4a1a0a626cde70ca9312e3508f6c989303ec62041ed83da3912623c665188b18bc7974c438682372c6b58e448f4f1dfc3d34c418e8e360c6e54bff8c92163a3f1cbff0fc530fe25a84b914b930ee25a89e2987306840758148986707d42b24c318caa2fce3df872f0ef22fca617cf9d0cad2fee3308bfa97b31e6c35b87bf1ad22f643294c2d9da61252614cfa90f7d30963a58372983f033404c4c178b423882601c47d1805304e00f8210981b18c476f4c099d6607b46e34c079ece19444f3c63d13cd30161d68d608b57163c2c585ab07911f1e3bf87c71ecd300e07d863d1d913006104856497ff1f046e54bfd91de03ec5504bfb8f361efc6e54bf98f7e3d9a5fbc29d05992fd6321869a97e7124c5f6c60d05cd2fae3328eb897d3198431c8eb097cf373432b4bdf8c7a3ac231bc4f10c6d2f6e05e8e5682cb03240b243a1817a0e825eac6771e6d2f4e02f8f70979f030c0da4bc188be3a12358c4630d610fc62ee83f0807f00fc6064bbf8cfe3b6a5ddc5931e0103060608e4297730a847894bb7807a3a7a5d9c0c11ce51f2e06587ca8f7718a43dd4bb189da3d325d5c1a502912ea601e8bd2974b13dc7d04b058bba3d9256bc4ef1ea52b2e0698f1a84ff034c13f47af81761eba3f5c6a30fd5247e2ec8ece8a33069428c4269854e09a2462c69f1f65226634f8d7091130a9469640078ae6001a435c06100c63aca407c46110070aa405b47fd8c3a0c9a3fdc20304c11fd63c784da8fe318fc34447ed869e1a623f5c3551ee51fa62cb81fd0ba63b823efc02d003608423d9c4131ca1158e29d85628f533bf42e3479f818a001a3c2c62306011d866cd805487830e3c1e0421f84ae38aa003cea1000d076e0ed821e8e3b1a8434d471980920432378c4e109d2139c46246d98c8218f431f8aca8dab036406a85248d630f6c14846ab875e0eb448f46a794ce3bfc531465983c6083a290c545006514660788d8c8a0f176c2a3840f0b8912be257850710fe0804444450783f607f444c44af90d221e4101886a87e3092c13e41df838a0ce43518384822317442aa400b8a62164c32987bf0f421ee43338554800704440058003009a0f741ec8bfe83bb13dc0c0416582b20772088c00b02ca000c28383d30a320f6408881df006e142c28e804d015e02742578beb18022e94061818b1c1a2f3a0efc04d15f504461ec850b0a3a013408881df031630020efc04d17d504461ec851d009a2fac1ef83d90a160f4c027804d0186077c6008bf318062e94224811107e22fdc5f3828b0f3e01846c941df818600dc5e7841503bd1466001800b009a0f641ed8bfc8773138423f8490874300f45e7437d8d76195a1bbc51706ed09a618d826886ef146c3414111815a027432c8e7b1f5e16dc16485170c663562005c00b00060f641bb81650256)) (q (ReplayFast.packedGroup 6 0x41f631a833b1d0541ee1018df2a0f3189417a858ea0ef091c6ae50758bd616223d5c13b0f5541ce1008df2a0e317ac3f5500d88c24032662c5eb198918261d484e70ba2167c3044c8b8c9217ac2c54c6398c608b41158c7498c7318c1188c8aa0df07847514d9da0aa08c46ce4dff8c72174c6ff4ea181ba061c750506d808e3b52195c24b06560c9c0778baa8acf177c2b340078896001a7cac03b072210747ca906b8176015a834c451079d0d6635183590d35419e27984a0a0cb148c06b852692a318b4274879a921b2544832895291ff253c486820311fd27be0fd81fd13dd2546833894d0b262542833c59b0b422b02832cac50b2e2b222d1c5a31589415601c9054a0c708dc02d50618072015282fc03500e541762f7824d0b8d416e78f82529b3b367415e50598c9e16da82bc44f08f136861468da0a0ab08c40295053894e12ea828c39308860efa827c03500a9413604f80b308f1412e26383050269412627684c70a592e9e0318061174d1b5e3a986d6a08f032c0da504588ae0e541e850438546380469f502d8bb240b26fac4c7153937ce6fa85fd1be537d66fa865297f303ec2748bf888cf10ec23347c788fa12d43e38492a0831164209503f89e610e20dfc1bf06a60e020e2c305038a0e027eac4cd1fa940f631484eb17f5407625a901d1d8936ce2698c1c8f3f0a2c3cf46f7833201a406b8db2827f00dc06f8153018604fc37b80549fdb06542528fec9ef711247bd503b887a129c7bd503988860e4c1de503781be061409f4e7187ce107473841f184a607c42e2503581d62eaa372c0370dc940ce1c783d7091e0ec2818c0d3089e109c045902f803e104a816c53b0b8d409681287488faf13443eb4ccb867e332a3dac0c500ad1d8606187b5006e1d82815c5411d7935d66ba8746a05306b40965027866a0ca2812c73b20470b4c18a502189ea3592307c66505a6183a80fc72f0cca0b4c307879b09be314a35ec6bd0ca140763df87791f11406e028804f009a1934801862106053ad61998eb49d7b177475e4165807a0592708c0871c213d6e2f18c0087e30ccc1f8403f817e00fa5dbc0bd176d28863308a2098b318bc62c46a58c8e1a941848f5a801718ac0055019830e3fb267dc3e300760152002c053000a086a612cc250e8d0b0e3158cfa85830b0c16080b6a02f138c35b50158c9217dc34c4d6d8ca635b426b501381f61d1a6b0c4e71ac13d763508f5ca02303bc0a4500f898e1272806c2a31e1d0d661ac8357016d32fe2638cbea0173bac1a48265070d40262e388890b1d3996033806d086d008619a806900d602940538e650041401e29e856099cf138467346f78dee1b0a802c339039a3a52801c64d0b192ac601981431d951b6636c8ab099eb33d44ea84e313913fce1698ff2a003131c68941ff83fe371a664c1fb19913ffe33289b29443198c3328a209ffb095c7224ffb80d201ac1964ff98cea06027fbc3411df93fd611d83169fe70d0418a4ff1853a0a8c2e34d9f8162367a060c04101813fbe0d18d8c9d4f00b47534fed81ba044a7f5c39b08253fa626384a08d1314ec3444fe785fa049418143cb88ba0f2a7f2c34106e1332677e874b1b8d330e66183d919913f8e3268fdb0c493f3e01b80549eff3f3c7bf8c5e9fc30ae412e4fdf83f608e27eec1fb1b8d3f6e16d8fda9f9f08c47e746898d12171a7edc2dd00653f661568228997b32f41168c9a9faf120427d8d7c837306040bf81b91b192fae3178bea9fab071c2924fd386820c4a7e7cf7f190d283e50784fb14213f3607380e90c493a3e11b822f190d384627b8e8e989f3d146e546898a7617742b085dd1c223f240fa85e50b22177419d84f1189e3f347e78abd159a289c5598dc70c7e1a2231bc1bd016e01ec31b4fd18c7a25227e6c5dd067613c46278fcc8d1313ec3444d818ca6372c6c04ab18c762ac27e7cfc10ca61efc3978dc7143e28a650e8fcf14513f367e689f49f9f13ec3f14fcd936227dc4dc83410f75384619d828304fa01ec70846898e5a1cdc68f87c90d12194c5664fcb82c6059c09a4fc98c6614ec2ee824b0b8e172c22d8fcb08260e6c7e44fcb869a14ec2ee824b0b9601b42e3833b010e13dc6008f63081e0a0c1518207059a027406a8033028605f23f1c7e31f453f26125833b05b238ec7788e37064d0d361258eea86970d2c1a64a998bba13c46ac4a85950a2a627e3c9e3096e27127e1c1c71f8535ae1018d6a9f8b12d45524fc388e214aa7e0c639156b18f455a4fbf8b2627ca7dec4fb13c537fe1018dfe9f77148c29684ff037916562ca8ac89f73138c6e444ad8c7e12b27dbc59f0b42249a7daca9709c629da7d9c5a112393eae1d78faa886711fc27084f1026e135c75684f9080a14940b184329e273c4c3e74faf957a13845504363866a0d8c0a083289f570eb45274fa1875e0eb45234f9d88e2385a763c3611d8e0c9a7c7c47508da02da7c6c1071bef13d424f4df39be6155a290c5430a4112b63c18d1f090213ec2568d77021e37da7c3c4fb1a2d3e0630684d69a2f1efc3de87911a3e345c26b4099819602627b8c74f0d993d9e11d825e9ecb3c4c3964f53875e0eb45264dc98c7e120427d8dc91aed3d2e04181dc98a304dc0bd465f8612197a235c46b18a13cfe1cc83d08db71b6c2054f378c921a625f4c62917d1) (ReplayFast.packedGroup 6 0x176486351058402155a189c33f0625155e317879d0cda1e6439b8556a147174c10187a10e5e155e85185568d1714bc2fe868b0b8d3d167a28ec4a1ab43542c54f539ea6295c1d58a769c0f06ac34a8e06a207061c0da51018c9213fc2fa86969f03164c31d8d2e87071a8c1c28383201a1a6218acd850fc21cec3c88f8106291aae3558925126143fe1cc83c89e4327044dd83af1379249679086ab07522492355c6ab1e4143f63548f6e9d9b0c1476650478892128c1de909d0975024e3ab86c3077a024c02a4f939a7a411c1fe43b5846a154402c8f930769411e22784129b2f411c6cb8e26a1f7037c3724409888a102271bc049008e05fa6d2c0651b49180e35b86030aa9327e199824b1c6e3f2464f4c0d8bba3032560c0e502911a9e07281990291167e0678599808a022a2cac6a70b2a167c2cc8ac08b2b165456250c98c22432287cc02d0036083a87bc5dd04960ccc14142e98f421cbc1748556a1eb08041698d2ea1e732d4775834901d63c8c1814111875e0442695c6031a550c4e11d8312a1e30cec0bd4aa780fa2a9a877c4ed0a5943b60e7852a97bb2f7419350eb89d222ea65cc06d009e0ab465c4f0d80da116478650e988e23522873ca830ba22ada872c33107093f667ec85c6a1c71aa419c8ecca1c3178c23c50df8bc215927c3c4811f0d399e2ec8e66a1bb12d486dc47d075e139c24850d98bba092c2e550d781a60222741c3350c6a3a0a86ac6210c320bf27fcc43f032e1d8a788c2af1e2139e63398ff89777032c73c46a78d4e2eec53650d38bf2116c2e54f0981a2099c78450d1881a433e2ed8e98a19b0f4c6a750cb807208c402b86c9215f1cac8574dfd807637f2862c479218a43262f18d589bfb0f8c6fe41eb83d608a2132c29d04c936fe21e83d51b7d431e29d8564a18b13bc23c4eb783163c626e1c0d91b85202634a8e1a8dbb202436e46938d263ada6a0c18b1a81430e1fa8e40a18308b43da50bf882a34f26e1c2a31b8542f60628054a177030c02a401180220d1a004c009077942e636587770f95366e6cd805aa16f0fcc8345055818a415285ac3f31a9d0f0e25483c284cb09941644d9983263662859c0d51c3d42c621d840b8722102a857c28904ae0afa08ac1150eb542b60c4828d0ec5366603182931b7508766cc821c8f63033423445e78f62179a39ec73d20450c6e18d833b1ac539d677e874b1ce9261e2e985d1130d31be1998c6ea15713dc2184dfd818e37f47a4472781921c9a70ec6331c3942a60b68f76a117129c1714f2d81763cb27bbc04502193d2620b8466891b031c1f5848c9d1f24e44a784b512812c0625384a316012ba657e8b8d15d2422c1714e5f88be0f426aec1170012004600883bc997b32f463d822b193532f6117823518bd31be6ae81a3064d31a60e0852698cb3a3c65e4c63834a052a62ecc5d18c530562ea8260924317444b847e98fd224820c6c18d17863d225f7c47d096a124a32ec5df09e6399232dc4f11c6913462768e90831b218c0c680a900560f44054802b031a0f242c884d10cba191405480a700da01ac462865b0ce2397a5d6c3311ff51ab62ee8e5c8cbb01b40358f76860f397c2e442918b220f7c148418d814e026c43183070cba0634162c2cd1e9d063640583070136029c1628235046e01b4033805d003201ac0148069041642a46338c6f182a31b45d68c6504520bcc176844307260f7c05d856917de31a41df818d05261ab232ec6470b2219d432e50a9814e026c00c8029058a082c62e43078b220c1a62ec22f046e08d462e4da588863692853c48109ad429616c8ffaa14301ac03482d91ab9424e035806906be3412848c155036941d6324854120e941ce166827a9f7f16841008c291b952f162798bc51c413e6e3358e6d8b4241ca71bc53b005e092c75e8e511803116c2094bc380d601b47284a7d8bc2300253dc24b06660fc44f2c28301a2022a4edc53f040e3882491c923172d252622d8e368f5f378c3d748b99172276a4a1c3e3170d24b620685c492470f6c5c848dd9f7e27b245cc3af13a121d63d085599f36182c2ac42e3a142424c171476d8ba237ca313c0c7018a2d82246c055084b39b436542e393c6428407d90910cf219bc171887511ba279425c820111723e7453d42e381e619e425890a1091a123c84886330cde10943b6852d155603cc2588135025a0bcc850848d0916123c84886130c2218c43138201128e24b425c85d112460b8c5fd909512862f0c4a4476d8cf218cc33786310ed9109633d8679030201bc319866f0c6210943b6cf9d0b6e2e1a212c633155612c433c866f0a5a118c318842514f629f2212c5d1084a1db42ad4a7b9be6174453d50a38c160b92850c6351521427e31986310b6d42763aa8786a137383c81c5057884e034c82b4dcd9b9a32b283dc5d320f542660e6852685c714c431d865300161efc17187a10ab1085610a8554a12f075c10dc28b043542561fa8b8699f714c479a4a93818e33ea46ec63111b92796319909513bd22fe07d88be91bb27943188635152603ec46e476b8ba21daa84ac0fb11b1424e4f181c701f6236a848c9450c622acc31985a11555423e33c866f08ee42360e7852ca067010c819508b894e12945c750898c9a0c0a843c5dd0a82171a842c201189d420e2a090818bd6171a83fc0e51755)))) (q (q (ReplayFast.packedGroup 6 0xa9e153831b0cee1774325905a917f342467f84d318551af652d8a67096a1af2349c9c7137a270c79089c10aaa26fa18dc2a70636094c0f881ef0d2a17ac349863113050c6e12488bf0c621a7c18d48bf917e184c2e286950bd6260e2ca85ad172a2c1c5d08b8709a6297c7d08a50917f0924350831a90cb1744532431b8d060c6c45e485f94b23eac533485b8c4a21560018e2c909722fc52c48358bd640aa417c3610be61a62411c66314c120662f58f6c83bf0d540ef48078bba1a0a32fc5410bd6171c3388f6c8b63139478945738b622312057c6631a6502b600180671eee346c6b9409d81aa2fda028c5410bba17344448c76809f0e3c1d840178ba2343a001c017000501362ee85c6802f005c182865e804b198c6e740238c6a13b471a4017900e009400b8023009a084442a8309015a027402782cd0b5e3172026c855000620d405780ad013a014400b802510be192c26682cd0bf230b4403882310b62194425859b22561f14389804d205a08ec621882f1306082c40c81fb05723f7c2b98c6c809b014402687e31796128c2528c0a90bf008c184885f10aa216c41a88070006013c026912b0f7e1f24397874d1046431c0fa82e505d60b440798303067e0dc4266902890ab008c42a864d06120144027885f17d61504691886490ab201c001833f203616a4027804d21120b64011830910aa217c411882f210a2fac4324d0f8cc6405a635c33b010e178c1424c0f8d423cda32fc04f009a133432f8c0e8047013400184cd0266071c011804f009a197e32f8edc981f000c2668c0e985b1a9442f4c0f809a04cc0e3802297d7014402785410bd62ffa5e5c051009a34542548c0e8d63094419643258c4a0c9482d43a38d620e8c68746478bbe13cc5e545a598d60b9c303860d1859132e32384ca8b4713d425043c382762faa08ac1151f6e29942d2894c822b29b42d18952801b06542548115078500266ae800d0011458e312916188b23faa8afcbdd1b19457609d8dc8a2b70ae44d2514da29a234a8acc4ed0941455e68d849e8ed7139c1d7876a9b730e3c2258db89a83032c6a051558d4240528a9c1c709e243c28a8c5e321d1453e28186a10d31453637888cb89d629da461c8c11196230c3788eb09f6728f47d98a3ea297110423451498a5a067c29151478a76448c88451458d421c7429387a70a45116e86c845b1d79450e0238210a283404c54d4d9b8bba152412485c68227366c089513f8666092c6904bd78c5e13a407d8bd697bb2f74197480f80d6203a3edc0610fb544f625280e0a277028405a8ee49f0b031411b8f851d35063e31a818ea2730cc419348b789d6139c45b4c1f8882307a535c44b1d25014e01b80c300a5260e125902c9253174c2e889828e67271c5028a6b125208047cc85970e6544de0fa8dc6a26b0cec4775025826e4092899c4c920cd07ce124854903e526be3318665135d44c67f88e7a97b318a45ec512f8bd63a62189c73b062544b61a083148aeb182c2ba512b8c76166c329512986823742189c6750bd63dcc1899086a24f0cec45e5025a04a0dc26e8c3711ba2372a086c02f003e0432723ca0b0ba2288a454c8a905d5008e00b80231c8d44965538c5aa24717bc74c4f6587ea15826edc13b1eca1d1a50bcddb0e090c5609d84e5062922a64d988a901f6285a723c10d0261376e37680e0988b02ec7234c219f3e376c7f94c1b817a01da0f5c62103d5304627480fb18892f966108c1118361c3c5f24297942a229c07d89b085270a5c1498c849aeb35d47cf512182a63f92659c8e913da2a6c6598ac4a23f188430e858b05ea1a62255c48109f612aa88ec63d14b9442e08081090065417e0c2905ea203150488547a781ae1e9a879c2dd21e504fe0c2813e878711241e1432b86660caa842c5a12109418e0629062a0970744825415f89d2057a78bc22d1e2d42c620b90b0997f1aa465f50998d524262876c47721d9432627790c89cc703647314c8b8a82322a82ec54520b9413e05d904ea0d700d4835508f899a423a7bdc4a31ef540de0a99036837f0c140df40218056008236cc64f0db11cfe277873ea1231a84880459f82da167a353c1610d4d2e9e02f8ba6829f06840a74ebb89da3fa2758c62d1d752ac619a8ab0995718bc7584c6b8c5a32aa322c4e918d516ae32285aa801718ec005500b866e402a3fdc5d30ff5008600c80208db318e436c4f9d89de3e726dbc2db1b6d1cfe354873e900717142e5845f100535e60248d78a0bf02f4848478584b2417a36fc1930dbd1d660d18efa8cbf186c3c2423d8eb208f22c9c4ef0bbe11c421845558a62164c25a85548997132c32f43838d460e0a6bfc5930ba635fa2aac5551f113b3619c8ecca23717943f150e3844a07ca70ac6a909e20ce470a90e2a23313bc71a511789ca04ec78951158bc641f2628c0f318a1444e29c8e2097f718a45fd509989e24262888c1c71ed5443e2f18ec09f1718cc7c547a788aa3c422aac7a70aa932fe2768cbe8c1312e4304501fa0ca11e42914cad995a1efc80f87bc9a4f01c42758d2704c544360fd81fd13d9442e2f58e990b9a17744444a538c5618b452951098b961714770c2a90bf11c5e0318716999b09440f942ff999a3b820f5c2ff06020aac0f55107990a0c3c646438387061a6a69ac5db1a69373e3148dcea18f) (q (ReplayFast.packedGroup 6 0x15c61aa87eb060a212c1c044cb81e63a12028c64b060a0e0a005c983001622f42728a60801727fc26588c50b22014434f800b104629944e2892714024412265c9c514da2994005811520f615544bc4313a11a02da005c051099627fc005430d85a6316a005c98300a218d441184ed107a280c5328a6d00fa22f452e8a610902290c2e7830d1c6a271452282d30ae2194c00587bf062629a245fc8bf0d2d29162c8859513fb42444fe4a4389ca18a488b8dcf09f216546258649117d281627284eb148d28062e78571061a0ccc0c749ff898e014245ac4e3116927f62f58507079241d24e3ce8d0709270e07989be89971a7c26549c186ca45522d1c1070b4526fe7738cc718d526f619d80870371085619d82149377389413e498392e601424bdc1a31d9d25ce08384c70b4525c63258cb51e7a43cc28081488b5b13c42d649218c7a373a001c00322ad203e001880e917f000c8a248b7800635e244cc0032215200e00188028f4f000c3d3475980061d62432c0031c290e0e001838290bf000c786452180061482426c0031b69212e0018dc28fd3000c78847b780063f8a3d1c0031d850d6600183588f3b000c77942c180060b0237bc0030ded1e66001900c8efb000c558434b80060d2a3aec0031f1d1cce0018fda8c6f000c31b446b800611aa170c00305c11afe0018eca8d7b000c7b446958006382a349c0031e1d1a3e0018efa8c87000c5dc461580063aa20dec003037917a60018e128b9b000c6a540b7800602da237c00308dd00ce00180328b77000c68d405180a2295a2aac3330b99014635280508a5f215475e405194ba014427784df0bd216ec1868a53104611f42aa852e8b77294c5338a5b1492297c43285bb1a1d17a627880508b9b092c71d430d8ba22932028c051061916ee31e84b51d5d15c62e98978861b0c3452e8a6d138a300c45e4555896a15544118bde8a5f1edc42f89c70efe212c24a40518d42014419a852f1a6a19dc30b86111ff60d8c76385708b5b000c3508fba8ae3000c7c786a1222213fc67c80b68a5f297402883350b762994028852f0bd640ac2b884b514d915c62b8847d104616b45278e09137516b64118cea8a5f299452988230b2a16b47a98b871c6a173c2ee86930f6e354c3bf82030a5d16ee27084e7148d15ce6a7858e8ae3174c490455589d2139c45a452f92f625c486e8974880f000c059904d10990f2e2f18d5a8787000c0438ee7174a384437b817e86370dbc11d82b31ec50c3e2a09008861b138487541bf859206fa17ac5db21010146352805114ad08562f180870505044627c911680a329840288a651406044408a8a6d0ba625e42ed821514d244bc2f59087081a09144e282d3000620f403e8c4b18b6140407d86371179085623f89c5001718ec1698d2f0aa6002a088ca5300a2299408884e108fe294c10a80030c96176c35084ef15ae3dcc34b836506ce13e47c78f27015d08562f58a68822315a439984e110463732028ca4d14ae298453283af10ca014410a830d0c8618c466285410a32069477a862480a3044430a861b0c3e188c10a869f05ea0c3c66285eb225e4404028839908ba16aa187ca4d14ae299410a8a53061e298210ac2150b6e0c4683a8c8b1a7a440210aca4d0b2a219410a8a5114b2295431d84e30d1d0bd630d8feb22c239a210ac4e70b2a21945298a65075e208c67d8a688223044433e8215062215048978d3d05e90c465268a5710ca085453283af061a298210ac1110cf219cc33e82150c9215042f5912f0d3234f483c4215949a16540888865042a295452c863b09be1a3a10ac5ad0b2a29941d78c2b14c2280c09d84f1117904460888d3d042a3b6c209839d05ea0c4452642f58c62190c31285eb18ee0bd444c431194ae29844328a65075e0c36534857309620ee43be87991f5a165c4934215949a044469e82150b6e41d210aca6109c6165443288230bd2138c4328a6d14d229947a9855514b904460888215149a0a9c34f830d14c221941538a5309c62994187897314aa208c3ce87990fd10c3e2718865075e208c2b984b11da60ee2186c6310bba172c341852f0676293453088b710ca294c52b882308fe280c53489c514ba0b4c35f421582222934153821514c10a9e2a085eb0b990856271886514a6208c2ca85ad14ca17a42718685104611fc1d78cb7117e30ac67f8407054e0c3c1888cf30d2a1734685852f0a8e0a5410a83cb19fa15c418d9050854f0ebc5028a010aaa27fa088c23b054e0444318869f0c8622645fa8f1f0be616ec27c82530d060cec5268a61116e219452988bd0786208c23f91171405044615386bd104604441868a47149e290c4b88a49149618ec2708d7f096a2912186c2a714c20c3435ec6490bd63ae4897430d89c6219452988230b2a16b4532830d0bd3296452a863b1b9d0c3623f83af19e60c34615431b8eba17a2186c823140629b4534830d0c7614c410a4111949a044453085dd225e08ec18d4111949a29842ee912f224e21942d6859514a6299427185dd225e208c0888a5914aa18ec347c8231b9d044627185dd075e2e1c45f86830d1e171429787a302210a9e11d82a7149a298443286bc878727f41e189bc8d7b13ac50183c313890c6e43284eb14a61a4c18d83c313f90c6e43284eb104611fc07d8cdb0b2a299c531863b0d79) (ReplayFast.packedGroup 6 0x225e4578a2f09ca22aa449c9d5112e138444949d589d213944ea4a6394c62a5427288d09b8723a409d8ab68a4314843db4db5846236aa6cecff322421d1a6bfc5d117f51e8e32e8bc51c42040408487a28c07194c3df87c10f42180a6bccbc513b608240014d7580d6019c14148af89d6138c4574d65953a12d455646698cd619a26aeca91096e295a2c9c4cd1cc2164c2388d349ab7032471c4d539122138c44b4d4b913613944f4432d820e0ccc7fd832d113134d682283fc865b0b7c123832d18de2b022b3c5df1f62159a699c0490cb134ae0fa80f31789349e1fc85b69a472f14710810b020619743d14d0b81963a82203c0b1080d051605d8d0a804f009c0a248c58d422312307c62f0c1d0336066914a895718fc255478581761e12684c5fb1a110e6e22c839a97971aa45e543678d420d9a29ec53d1e01346e2418fa49a2f18bc6e646038c56180a1dac039076934562d090f4983f0a3c60f4d0b808239c2492c415124934263338d2a9777032485647a983162eea1cdc39b0f51250e1f6894294f7177453d4299818a3672003c299000d1e7e116879e907319947a346898bba1a223cec8390f3933fe27289cc998b353c2184c21837a05ea025c08300950b3e2708c2084df09bc1674bb99536168449d4aaf899a2ee2540ccc509d62a022cdcaaf0b3625125dcc6a91ba5232e35481d11f3919a637888cb0cd124be272892e9187230c44984e71121230e27484eb139119a633486f11772230a67ec1d1026933ee07d8bee90f321e4275893099ef21ec2cd88ec99e713ac4744cef953612d45554ceb80921282605c5bb1e990516199802f00361e7435f8243028a02da5efccf714ea138c54a48c7918e2f7c4684a799512139c54e48d794f2235c27388cc94f313a42758a78915b22b427484e71155231e27484e7118d29461988a509807302c2748c028f4f1e9c13e4cdd99ba232427188e299bb13ac2728a8299b70fb41ef8cdc998f034c6184cc591be138c4634a8189ca2a0265bc3b913d118163028490995b0cec7c549e18c7a18ec4f04caba05a39442f8841284533c8c1144c77852e0baa17ec93b0b362a7a160c64b05f9074e16081d3066e0e1a639c6f122990bf618282fc98db011c024818098d306f40c04c4b862613fc45f4c2d89e21aa46b24c2b8bc23562610c4e715051fa63f4830297f32fe443d4c17927612d44a24c0b925613ac4394c0389ce21c2114c229053e09f2088c1110b22399a5fbc899201d2fd67918fd88f4f30c414045018f4e04b21b3c64b06ce140434d4beb9d8a1f243a687bf0e760d047a28ffd1bb91a361a0868c841f00c400f820e97bf13ac53a41f183e217225e5c4c703a243ba5dcc4e3119d296631a85bb0f6d0c060958123060127fe1b280b686bb0d6c1ae80b68a8713cc24c84f309062264250449b8a8a187c2a188990935228645084fb11450e1613e91430501089e0d580b68223193c48682270b42193c08a8945070a1aa42d0830503a228141a88f9d10f62454499894b0cca17442758481022224ec25a8cee82230744354830506a224543328a0510f618a40888cbe870b193c1138fb3022a0e1477145b189f644b21c2c5a1128a18a40c6838510f6299c49d84ed12961204272854f12aa297c27d912d122a0b644ff85b10ba63ad447e49ff8c9a06342c8833f06b60d7434680b70b9e27fa2a7d09113820c4a1c2c5a10a9e168425a8385106b13844a547e789f63e7a2d6c07d1f810e165f187bf0ef20e12230cf3d08c21faa0efc30503bd153e74e893a870b3e242a7855119550c562408232844f193c113890c86231754693423389ca376a113c64f031a1644119830503a2089c188909114b20452188c2330d520c140e8835114462aac2d688e90c9e2b1c08a81d10d523e745438ab7090213ec3308629222e0c542ea833f133a0cdc1c242338c9e045411989c121222aac0c685910626137c27684ef156e2a6c54386631d6217544ce8835062108ce327811513da16b44748ac7147a2aac4a68bb9156e13ec8968a2305b21204326859104660cfc2d88eb50b9e2aac5638ab709f6253451e899d058e083488682b90baa31cc4ff8a870a0644cc2388d911a9116c627286610c521f3c05785b11a3e101409b8fa30652179433f8e98846713ec2728dc91b0a1f843f3872f0e9a0dbc1b8823302a60baa5dcc8e90c9e2a6c25a84e91965296602886810627133435088c508de0c4a1a8c34921c9089e1a8822714b20e02558c4e522b9299e2748c0294c713a427088de94bf386c8764a598c9a0a8415190d48e97371c3a58ddc8b5b193c2d6890c917f1a8445f45ad831a29644e0864f0b5a045252ccaab0c9e0454502894d0c9e04545638a3d09e2071c4f68ab709f6296451182d9066a296c74e8a9a94b713ec24084b509c2345c5f14a59868235d46108cc901e604dc878899c940b0c1426688648b5b1a8427884cd0b5a231423745f7844a400a2fac5f70bea02da028c35500a122ee39986248d170cfc34548b5940a22d445d4a55982e249a529c0f31bed29461a5879c878713dc1e14a4f842e08e2525c4ef0a59292619d8a47810e13dc0be4a4584761a2a521c6a91ea921960e68f4110ca4262500c5ed0bde02da4ffc5ed1eea115c74c45738ae63a624c1c635204123162808c688d3f14c431d86291959))) (q (q (ReplayFast.packedGroup 6 0x376c517834912c6241c31e890892c707f44ae494192ba244e0fe8348921328bc012890880a30cc4852805090f3431c6ed896312e2244c43c86651b9e18f44a0497192c6431c0e289ed0c9e1a8c1aa864b10fe3a642d78a23133a370c0fd8c1892c707144b0c34f12e221fe2f58c0e838b04440e242e99fa2373a0e2c87f038a0ba44638e6d12a9256e7368936918f1744546487f838a431c56341c5838a21fc46348f589ce23d249cc24b14f6006c00f89010c423bd47684901a1b2116c20948f58ba23432463c6a905d2071419b90c703a224c44638cbf09f21f7419f8e18918f231c48088f5210a282a463cdcb0f7e1cbc4638bfb1c8e450447448f59d8623d2498c6a903a20d42480c5d111eb39b46018bfa85d30ba44fb4351860a0d42479c9e71b9d0ba6863864f1dc6071417488f310ff431c327887f153123ce479855b8c6a156a479c8c31afe273a43fc305140a18262db8b748ab717742b642e9a18e27b20e2d0c71eaa07141748987022241ec73689008693342463c8dce85d327dc0e2cf55218e182443f81111bfe372c3df88f31bb6156c47a90850402258c17483491dd603cc0e28f092009156e19c81111bfe23f46ff8dcb0f7e1e847cd908504020ba42ad80f307561344807897712ea25843118f8691e737fc47988f51bb63da2479cdff0ba223cc81e886891e717446ff8f6890ff04446e587c10c523c82304c1111b961efc3308f55218e18246ff887f11f624e243fc1111bfe376c7ba46098c1204444988dcb0f7e1e847c5460990fe04446e587bf0f4225644ad88f30ba22814304487f82223e3c43f8dff1ed229d62e88a751f7e03ec441487f9eda04446e587bf0cc20b0c4ac895b10fe17444a84f55a18e2b1c7d08f55218e044431c86611bb62a046e74fa18222431c6ed8edb97be2fea498c8fb0cc2372c3df8931127237fc485493991ea23cc47b84e71a1924c6498893909ce3b6a7c7cc031db53e2e7ab89d9075e273a7c4c3af13b1255e1d7855a8c130ebc304855b0402255a7bace6d17f6256c27389589edb3e6c4614f699cda2fec43f84eb12b13d56083904a9c770abc1c345ff89ce12e41d485fe84530cd471d4221844208a27a9c5d51505266e50589cf1b3a2322302c663133517fe31486050f7e19442fd85fe8c0b1de43024f4d88fa183a0f5c61f03d53d1e27a801b021606e27a0c35507013cde16d90e28d730ce418286b894870c14521438183a20c141c04f278d520d543f5846106ce074c2f8438386aa192c1c149838d46260a790cbf313d2343c4e74cb7996e2762671cbe717e725742ea89ce8f0303ec3c08bf30ca114ae0e8852a93bb338c5e5489593ba04ec44a4ce193b233844f447af8f5e311278fc1a5016d1816302879a9e23101478742219e4608844dd4f0f8bca247a786c1c7030124a6275886e877312e41dc48fb925223ea76dc6390cc2372c6e787bf11f60b0c2e888f493230ebc4c848fb91f617544984c8b9db6259a148c29107fe002a235cc8b12a50bd62358438854f150417a82a68af31a0433a84c720c90b1604d80a705890a9e15385788cbf01ac033809b014e41ca153c65f22c20a9a38ec5eb20590d96285875d06ca1c722b9c5410ae5322e8ad8a3e8af315042f58c8b0af22ffa158c361049e0ac277dc40d016d3bd663781488be317cc2f880b684df011c1374ef394ee17544c74edb8baa282a761cec312990d5e351835720293b6611d8ed3880a3942767c46f0a593b2e2e88a769d8f17445054ec38ba224ca75cc8fd0baa24ca4b2c6630cca2592661c9a11349206632485dd0a8220648b1912e998333046614e099c122a2a625c4cd18953abe2e585c50be63c0a34ecfef1b1a069434e4ea98b8e17242a384129d33052c0d181a50d3526862ea8a8a930f261c4d04d5d987e3572554c63d0c762aa263cc5fd18f1262e86b843091a7234c27484e111c5221644284e909ca262a69acd3508613a3609d84da9d13288c2e98966910f282c2738a14910b2214270888693432a242ea89a09d0b011470a4e718a823be4444858a9a3313bc2ed8d189cd302140194dd39ba626922dcc5490b710b2e7f882ca9c5b15048918f030b9538962e9888a8b7321542dc806b0e19386e70d8ac49aab028405185f88b7321542df85b9014e355253aca750ba2174c4be43c5872a0f148844e1b8ba22a2a4f2c9e504f929d64c685d514e90aa62ed8e6b0552171270ac4711c27176c6a44c798c5631e26aac5470e1a35542fc4e0b881e39aa704c3af154137de3328a249bb724a44ce85d5150d374e2e98ac49b9b176c6804d03881e39421f6cd0307de0fb2660c3e307b63302681c3ed07ce0fac6814d1988623b6414843ed87da0f8c1f48d189aa713ec0574ce58bb615be27984368adb13b46ac456b8ad615b42b78ce48ad732442b58c9c9a0f32441ed8c949a03434c2e34cff88221712154c2a904a51ca63868d3f21a6151c6aa470d8b8e1724036885487db341c1f68d008aff15fc87f4005818a0a2c15e87290d8a1c3400243a3818606da148c2910745338e06c8e8899b7336c6714ce98bbe063a671cce907b6338a164d0c50591234e54b84e511a50b3e1678fb48e8b1d143294a95910a13ac4be4a2f9aa613ac67f49d593aa13ac271888693ab220c2728980915f22bc27584e3114522be50484e51139) (ReplayFast.packedGroup 6 0x22ae0429150913f421c2e585ed1fd50eae1d683ab145922762798975081e09ac21b489789e2071c70b4895866a176c6c4868b0bb6103c85548918e5e1cec3be488f89ee361a35fc40f0d7d220e20780329103021c2ed84f7042a31ac1228e7b08711ebe3d78bbc88e711cc67c43c78bb6103422a90aa878b0f1c1e2485b8b76216a43bc7f3116d21ce0f18ea290e3141c77c8251006521a60828f4a9033176c77c85c5049e3bea3f9c03118251df63a38c5120451a2e345877c8f1308340e246f18bb617c449646e18476420a35dc1f50d3d1a5e87b869f010a0b82345c2510f3916862e9895c8af3092c34543b9875a0ee2012d0c7004a2a1c1d3d0c7004a33cc863802502220e9c2bc85a10c7a373c3318ab68b4304444ef89e501e603ec75d8a8e8af3044446c863d1b9e198c46f44cb85be261a1d3d0c7074e431c01284cb1446044433585cf004a431c2d088e90d2e1a8401185ad10b22aac32980f51b862adc3df84810f22135c27c85788d2f27c455682d30c7a316c32980f30f7e403c39d8791157211ec30f813b09b60c64202823b0b95132e31c81110ca6132c01290c70d2e1aec2fe8bd88d77431c0128a228d2f1ef468f88d9114a1f9c46f45fd8f7e1f24397873b0e9a36722d0d0c7004a19ac2a6c64f19de32ca265c1c5218e009451e430d8cc237da174c2d90d3d081635080f483b31a843258c4b014203d61b3864b0be21a5c7b984ff13fd009618681d901ea0444174820512720092102c0f503b20c3417484ed022215342d08e6d10e217f41028665125e2f9c26589e4840b22bc1028663141117f607a81d9061a0ba44ad85a1822226ac33289cb145e24822a6c111004b273c83d897f0c7a0092174d0c7074e431c5ec81110a9a194c3df87bd0e5e391c17487468a9b01f4546430d861a153449c811113791536088830d17f603d40e288971b961f243a687bf0e761cbc4cd430da18e0c341d3c9391bb50c3607a81d90222372c3e4874d0f7e1cec39781c51336372c3df872f0f7a18e44da89f918820ba66e380f30a9a183c23d900e83b303d40ec82e909ca13a453942e98de223020ecc0f50222431c0ec82e905b20c346ed83a70b4241ec4f280fb12f916862d08904874f300c448430d94f63b4475a801b18fd0ba608882e90bfa0c341d389e501f6281c3328dcf0c7a29c21d3c9c91356199475889ca861b227444888c10cca27942478be685d304444648bd914ee282c546807d01f60c320ecc0f502220714863863917f6372c2e987c90e9a076416c82e9074e1a7c47d8a7512b11a7e75a8cd107e1154e07d82eb0aa62fb21d3ca2d136a03ec7df891885d3071445588831d6a0fc419f82b30d7507660888dcb0f921d343df873b0e5e2fec2e980f5038a07644cd8a2d136a31244fc41d99b961f243a687bf0e5e22ac44e88911bba3f9462190851b8e03240ec40f599ba0ba42e881110bfa0e9c86383ab001603d44f280f309a1181631e89e281eb1744088834901ea24e44f486631b9e258c45642e985d2181408885d120f639b407a83a706be0b642fe83af1d6a23da302c8c30ba204447c485fc874f0e9c27184eb11c50e9e07a8111074e04442e8893920f62fec3028902874f17445fd88f30cc627aa174c4eb09c6139c46740f58ba2220473680f509d6138c43b40f585d217444408e6d0222431c2fe89e5075e0eac1d380f30016134407a42058c6a27940798dcf17ce345c31e84b10942127433986231032286a07ac11113ca37cc0fc82050c5224443328dcf0cda2f9c3a0886b10e603d431e84bb0d5e1e22174c881022217444478df303f239b4434825505d213ac27184e70dc21fcc34f88e511c2310c1a0823b0f76179484347b78a821eda446cc43068229123f9c4eb10d91b8646b889f0fe618e4621834122521aec144823f0fba1eec06486e1089a062c6f442e98ba239b40888bfb14420ba2440ca2f022221a444085dd0ba218a444686651b9e19b4300863d0e822784841823b112a0c62446c9af0222373c31e89ac910317444468a2f0cca2fec47948698ba204444348e6d145e1744736894090d30444863890b20f621a444089d50ba217f44f283ab01e613440054881822241ec2e889e70bfa0ebc47b48698222174483d88810cca240c2758868920741ec5fd89971b9d2206440903d12d522b631e8906911b223481e89b2911f071445685d1022239b444789a909d619946e7863d136d22b645681c5121e199408889290ba22f9c258890313ca03cc8ac48ad838a22b42e881110bfa0ebc48d49138ba220be1d785fc8b4316844ac8a951225180e4178c4a8bfb18a430185fd0bf63cd2012d07b13aa00944c04c03a0f6220a5ecc7fd13d92a562e985d112b1281607d89e493cf2a5427384e9110527965ec85fb0c0e316a4decdcb17f61efc4ea90a3145d261e2a48ccc87870cec1e149098bb224224bbc5451e6d0e6e30f839a92eb151c7054971890635ca4b2c4f11841074e04d81d292c33b2463440ad89ee26f2022c04501591dae316876a85830d541604909816a451a1dac3e9076921e606290ca838b0714351835502223b340e28879066e1774793806b003227923fec5d1139d0cae125832b0ff923e683d88fc90f3071443c90c71bb62584484897120f6275447c8965124125c643c8909218e376c7364909a18e)) (q (ReplayFast.packedGroup 6 0x2fc481a814f02a21e141918c8493df01dc03a825902a23c546424447813e028404d844b088e3244649875d1a7906be364872b0d861b3c3628c87051e3dfc62f81651c52096c5e4815102aa0af460e81af01ca2f4c5d5844d1931270e02f80351efe36aa4d6caed0d05267e6c78ea7090d252615c81fb0cd61efc3e4871f0e5e252413149198c6624624bcc17f04763152493c2d30cae3d4461789270f91253e3a3872d1b7a0b4c19d821518d608ec1598319184a04dc0d68a46912306b4448494985d61d3477e8ddf03120e82470c4b31f2110d6347880f229d0d4e5fe89f483930d4c1c341bb867607245e184f70c660cec6a281bb010e178432d8d3b0d1210d412281bc86f31aa476641bb867606ec0e4cee7148e03948638bc311c227e20ddc4f70bc218cc1bc81c903763d8c1228e11109a2e92321cfc90c8524a6809872d0f1e36f47568ed91d651e9e7f887a6924f07d43a689c28637249c07987470e5a1cbc6de874906363912493c4f7010e0cec773817f035a40922d2c62d0b4923fe3198928917b08ec76984da916b030c71c483b9cba2802411c57d055a3c72343c391083a10247b88074844f114c113455b8ab623fa2bccc6d0415156e2ad89ef1b52257a2adc94f13de267a250c55b0d4a29b44e284a1140615e40fa8dc70e6e1f2488e86528af315e453790c70015128625088bd066a15e4537800b0c66176432d4579894222f43528a6d0af21a1c51586a514da372c3e084a1117a18a43198823149a30b42e78d0f14c1208e3438a2b138a1a945368dcb0f7e1cbc86381f51b8e280c31984a1117a13dc2ef90fc8d0f1a945368dcb0f7a347c3df8791104620ec19f84a1117a0d0450182d9204e04dc53086a514da29742408e7309bb1794343891f080a137241dc4a10d4a29b46e587c90e9a20ec3dd87dd1ba20dbc147844d0316356a411c6a514da12842bc88bc894312844e246e1840e08244be44a18ab61a945368151094200940fa88b50c52208c370883d8cda337c6e746e18d4a29b40a884a1004a07d42ad89270c6a293441e85cf0ba217545328979040e082429d897f129215543258a030c4a2984399813b200e302437085b4929329342ea89790ba229943528a6d14de313c50188f585b2327a250c6a514da128447a455b8d4a044453644a18d4a29b4088855b14ca13cc3528a6d218e07d44a484b109422974079863d135925263528a6d0ab6299486381f51bb203cc2639066924f1a9453688f582221a945368a5709d223d20f6c1ed0e8d23d66ae87808f3b044462781f51c41190e29d8f5b0c660ccc1258ebd21b2340c3ce82e112923b446378d1d0f6d156e3528a6d0a96002c0888a6f1b961ef468f855b1b0a298427d8a5c8ab7208c352854b001629b453781111b961efc5108a5720f625e419f855b11be28ac1a08a028af3002c5378a65138a18e408886530f7e15e45348531145a291452645798016044453786390ca61efc53289c5138225e441e85410af22934043892703ea313c7d48a0301e6237c22d913f0c863b9a2bcca65001629bc4e089790bba044431c86530f7a347c3df8a4511ea280c2bc88de91eb2994411800b11ea295c2ee8a6f111a156c5154a458ba22952516ca65001629bc4e289c112f2044449381f5189e3e047d48a0305a203cc75a835b0785249e043800b14de18e453289c521ee280c68a892694431de439789510aa713a42a94a1b83ea0712195cfc9065528263df8a0783ea3d0a4e0c1111bfd265e7768d288a47265c51e439b93320ae44a541f3a1220d9c4e080b682df130c27686350d4235cc2388a4b20ce351470a86230a4645247428ea502de0cf40678e3d04da16ec1cd8cb903e527fe199824b194927e61048207006527ae4f58237045a32ba4f5cccf045e32224f3c0c300b5279603284431b7526364c68cd513ad27860888348913b081c2ef84f3113a22646bc462b9ca2242478144218c5617543d0871f0f363d5c210826293bf353c834843093ab18cc0854279808e2b2c83682791a7127262bd8f0a859302cc04f80b11cf60fe416449bd8876105c3e640118dd61d542548449002126de01d80551526030c61e45738bd615ca4dac0b51c0126ce65d84128217177c692404b8216012a2fcc4550bf126b679282ea9357125c1fe49a99922112464c499b82221eea4cbc94d0572267229fc53f12fe2ec24c5c75d0b5301fc6a443c58b5241141e28e5f123d0276141809d0509260610490c68a7f178429f82070ac925fe30f8a7d0b7525f627684c70b7612624b5c4e919f5258e0838fe892b7331466049599a3a2b0480749418d42177c07a893988ea33e2497d04520d242aa496c4f91fa924a62ec8c2c924307d486346478a76340229ec53d0a7e3c0229ec53d1132191a48dc1e117e9246627b8e30922323ac4f880fb15391ca67f88728921f24342d78c7487070d9c1c181d10d0215c455749078666390a482c2c7022a16dc63a49038bd60c3a47dc2b912b907f60fe8dad11f907f60fe8203121523de2e988fc91e719c433f838a88db176c206846d086113162628d7a91cb23bc2728abc91c3103c70848df85b23ad246bc04721ad07066a78436823304640e08132919f3df424c48c389e6262c2b748c194023be2138c5e304e20092457c06b00ce0a021b2c3670c960d92456c0811e8d) (ReplayFast.packedGroup 6 0x39ba08fc11f192d0c960718f76863f01648278c65197a1c2c5d7405b8f9600060c580cb0ee61dd400086c50e0e413c02d906107462ebc15b8c5f0e16321a12cd07f1839094e0398415083e084e2cc8bae84170f8c25041ef894a392c64c41b395261b2c3bb89bd0365079621f848c8367353c64941659526105c1c88f830d85036e84e84bc81ab0f74067d09b209d03062538a5c81733ccc43b409b82462fc203bc441087e32743cc8c9880e7026c5d780d1190e036c64c8077186e01cc64a81650182321405c826b1efe42e44f340c180c616f205cc09b175e034464380db193201dc61b818b00e6325421f80c10c42187431180b901422ccc0f78253064a0c7c60e8c8d00c20db46d0409b81b6109203bc0db19320304051809f0142185406a8baf190e01dc5e4809b0df206cc12a8259019e321460e819103de094c0ab80df1c0906ce04d86d1013e02840518615175e01cc64a8e8b191d026e04f80a1014618543b18bae80ef027c05080a30c2a2ebc01a80c10c3a188c0b28073192a026c59980e7036601dc0f288b7071a0844105854b04aa323c20f8e8b0dae0eca03bc09f0142028c30a8baf006a03546438073192a059405c8f7f18be41ac12d86c30d9e111c03b41b381aa321c04f80a1014618545d7816500e632540248f7f18be323c835825b1bc63a2a06dc0c102ca01cc05c80db186e06cc64789b70d8e1c1c0da8c8f02ca01cc06d89b70d961ddc3638707018230dc0d98c950172084c5d780d1190e03340db8c9d06da2024646421381b6084c61b80c1013e05548088c1c8427054464780c101b630dc0d9816500e602e472689b6836706240c38c8d05ee2fc20cac13f1839036e647809b014602843498c87013e18545d780c10c3a188c0b28073192a02e4599841f01b630745d98f2d02ae095412d8bc918be039c02488b704260e342a58f9681b7027c05080a30c2a2ebc0398c95083e026c3498c8702ca3cb4067c0c10c42187431180a11666095412c83251909030664780db01822ebc0678073192a0344643819502ca11a44db86cb0eee03344de8c9d19260e546a78e550af6100a060cc8f0eca026c05181950142030461b8693190e036c64b816500e632548278f2d0d821b2c12c874f0eee32146fc8c9d0b8242c464940c1991e00d40b290bb0d861b3c0398c95013e107c0608ba90365036e06d8c8f08d332440b280b900760154365877700e6325421e8165017211a21ffc3ff0941036e0ca816500e632540518b33191e15fc64d80db175e03446328c871d361b246fe87ad192641142b484678222169a06dcb3301460654647816500e6325405c841f01b6321c3c287d9193a119c79f86911a7d119e6478073192a107c037819502ca02e459985830ee2119c64947858ec61dca3b8ce1322c1036e0ca807300de0acc28780da8aff0fdc2bf8e528ecb01cc2238c948ec70594362904e8deb26f43b88765216116f61448d408833170464e41959932065420c8c93084a2ebc06885bc884b109464c45bd990e0a3c14485bd193910960398c95087e059405c842502ca413a20cc073192a10fc20c87710eca01cc64a90b1191d10660b28073192a02e42328419175e03443d88c86832b01cc64a8c99087e06545d780d1019e321c37a8c3700e632540b280b900031dcc3b786c50f52000402a46f582ca01cc3d88c94832b01cc64a8c99087e059405c805f0f0a2fc40ca87630de91e1602f8073192a326421f80b90146028404d89c3186e42cc3c287db1ff2307464680eb006a321c0b28073192a02e482786c30d9e111c4f749c380be01cc64a8c99087e1ea43c2c16500e6325405c86f58ede1194223c41f191d06ce4e18bc882cb01cc64a83e3191d01ce05c80d3175e00d40b280551ebe01cc64e80d9190e034c5d78165188a3c5c01a80b900aa0f4c4e4416580e632740b28f5f07a6323c4e483e9193505960398c9d01ae30dc0b2818b031232647038c8c82cb1b1c38386c30d9e1b0437a80d7186e034c5d780d9190e02e40508447179205640b28bb703661e1462f825506da321478181e3191a0c2c7778e2f1839111e36186cf00e632740698baf01ae30dc06c8c87013e111c4e187850b79270e0a881551582307235acbab1839196679685c384b216f62e08c84888f1b0c36780d3175e03646438c93088e324425083f518ca323c20e8e971f2a00fc12a82590a96317c6998c84888f111c64b86c10eaa01cc64e80d3175e017c06b8c3701b2321c221903920a22eec2518569191a392464c444781ae30dc22380b901a62ebc2e18bc90b7a0fcc25045c38d8e1c1c0ac81b4888f062c22345bd99221b042858c99035f004408f8bf080e701cc64b81af088f142c64c41af81ae30dc0c580d3175e113405c80d9190e0a3c0398c97191e2f4c3628e9b19360fe48278f5f1386430c6a78c930d6a09546c74073991e0364643828f01a62ebc01a805f01ae30dc05c83e721761b040398c99089a062c3b14073817203640698baf01ae30dc647803507ce42ec0d786c70e0e1b0c36786c5190e028c0508b33088e30740aa8185028a1e1403a8073036643ec5e98c93190a105412a836d1792112c8b08f03191a0124648831f0b8616f432c83951eca1f442b044478d861b3c36080d9190e0a3c0698baf00be035c61b80b9088e2eec3b18c8d030e))))) (q (q (q (ReplayFast.packedGroup 6 0x26253843d00e62ccc0cf8c9910be14545d5850918c60a1c01780092082064c6a2831d1919067e21e80111be1066e2028195817605a20bac4271a79039e22e83951a7a10540368035179201cc6a78e5507a605d402781a5033e06ac38187010e12307461b8c8d0d9e1ddc0a980e7027a325464285c108ca110464e41758a8202dc28188c10d1e45520b4cc97192600d45e4803702d2079464a416d806a2f240cd81a1032a30da0b4cc97006a2f2401b8c8f22b20f9c24780550d821b1c3aa878b1ef6130464883952186326c7338bb882c3426c02a4133992a2ecc647412f806a2f2401e90bf0765047e28e8c96820b00d45e480c3020a1b1c383811f02a205648188bae823f142c0da818b193104160618035179200dc227807300aa0f4c23c40e9806a2f240a980df192e389c64740e7806a2f2420a842717522eba071c073109a113c01a8bc90df238bc0718c870d2a0a8488340e3830a03240da40e1a1f6323a066c1ad006a12c40974075806a2f2406f8c8f1ef63c6c713404f806a2f240d4819f034a2fc461b8c1d02a6440a022cc8f192a325c1f0803500e62a4c0d986cb08061ddc4de8c9300da115c8228e1f0af632740668cfd190e0a7484382c6808304d401ac041006a323c0278c91008a2fc40718075192a094c070816102d10386276811b0a4a14b40d486a11b1501d60278c91191e00d40208b3308a201d407084ed0932186c311848321fe430c1e9803b063d03860228bf101c6323c01a8c9707ce05b203ac04f1922114403a83c9009e324401a8041072e3b74086407580e601042388599175e1b1c383804517e2046c61b905f18723072022c04f1922323c01a8c97008201cc5998045005e039c07480e5183a041401d8075192a047c18f86c10d8e1bac38380e1227a07bc64c84710a26166461b905f175d047e22883f50fa101d6022804f1922323c599807508822f0464e410581d2039c017804f1922323c01a8c9716660f4c1f083e5023d01166478035192e0f9c0878045006a04ca022cc8f006a01040398b33020a326428a819f0a26142464a825302c201d45d784411bce166464e8e3d101e42a44678044820b041460e8035192e129489e86f30dde1e3436384bb091205b6020904f02d33ddc5d741058d4e00d40878132818300ec85d404f991e00d464b804107ae030424484ed093203a40278bf1094e414c3c386eb0022038435a8c98809f030401a8489191e325c1eb804100e6046c61c8c37183a00ec06180550d861b1c3a88707009e417c20a8212818301040608baf020a0c945f8410582d200d464b8c8f07ae0edc2538a5d08e20ff2060c169006a325c64783d702da32542388105018105a603980410b322ebc0b68c95076e00d464b810517e2129c0b489a90a2630dc12c8a1720bd041601a8c97191e0f5c020904f0d821d547bd8c99206a04120b4c041006a325c64783d7094e396c3ad86ef0f16038425f8c1d004a039438c40c181822fc20b0c035192e0fac82786cb0eee1b1c38380bb0082119421f84410876326464e8c93175601b432c8c1d190e417c03b8c36823f325464d84510fa100d6647816902c22ebc01a80bb023e06bc64a851d0a16114461b8c99031605d4649820b183a08641d1836b00822b040d18c8d06da367c6434219817600d41058c1d00d210740c5807316661c1438187010d8a1b3c78c8219188a306c14382b5193602dc1648c8684170554343417582ea047a0d7c4cd041505a60b08baf04aa06bc64a816907a6111c796416982d2324c6a7811e82d306bc64a843b02d106be12a8073008205845d78035023e2ccc28e85170a16146c22883f3186e3264870818b17b63b040aa8c1d01ca05320b0c07300822ccc6f385990bc6058462f8039035e325428e850b084e0ddc61b8c99192609cc13680c3031611140328c87190a0a246da41af88c601cc020859909de379c08f871b02eb13346a7416180e601042cc8de70bc62ccc13b816106ee326464a843f02d1047e648811f192a05b621e816980ea323a0b0c5050a1a38f208fcc8f0a3a30dc2858c99018632441ec803b00aa06bc36040758082094c5498dfb0f9901060a88041175e05b40b38c37183a06146478075192a032c0da80958e0a1b145494075991e01045d7816d186e059c60e818502ea05440398b330076030c0da87050d8a01541e983e71ebe325c2288479085e0dda020cc8f0176025464b811f17e201040a880731766325428e8c3722061c1438186c50d9e413c10c80751ebe326c20a84510f85047e08f8095884a2fc404a8105983a0f9c82786c70e0e417c08d8c36812b10945f880e302a201cc0d08169012a32441eb8417083e107464a8c93109a36341278d46812b058461b8069084a2fc4071804102a201cc5998095082a01d43698707036a062c0c48c99191a117417b82fb06ba041479f83990a32148204ac161186e01040a8848d00ea1b34369874f0e0e06d404a8d3d0816324a212c4b1084a129464c804102a211a403a86d30e0e440c0e38c3688d3043c20f8c950a2604ca212c4b110ca01040a884690eb61b4c212807519221054246c41d1a7a324a234c1510dde1c1c0709103183a058461b4425871e0f5c020903b1ef60ef481c8c95193202542258c930a26327461b8bdb04aa398c2e18c86882f01041d9d04f0176) (q (ReplayFast.packedGroup 6 0x324c6488443002230dc6478f5f0026326401e80418a26325201ec0011926002654980c70011004664780011926009c01e818b0002324c01a8bc9191e010c0088041009e0f4c1f9808d1921013e0088c8f007a000464980351792013c5d780bd083a2ea475b86cc809f013c6488f5f0121013e02780770081024600880351792323c021803d03160004649808d81862794362805480ef01cc5998e41003e00bc22880531e0e10b41bb867502d60534760808880a710bc8708ed4809f013c0008c93191e0e4401e80351792307426990370dfa1d9c20483a9027d013e01a8bc9191e010c01e80011926013c60e80df02a6134c02980fe809f030c0278bf100220004649803d088a062c03288b502a230e2027c0410a2e146c00880351792323c0218001192600f4222818b00ca01cc59980dd1d42013c08b8151175e12a46488e41005e007c0a6808b221e0222020c0110002324c647803d088a062c0328041192d01d62288e0c80a72f4481b401180ea024414380351792323c0218001192600f42228053012a0f4c02a86c10132324474984a30022325c5f883f900ee023464d8c87031a212c2b5409987a600d45e4807307e611441fa8c9719363fb40c68bf1011a02da04acc8f000201cc25083e91ebe326c22883cf0af6433c3e1408d8002324c0d08db302d901d604880351792323c0218001192601d45f8808d012a32447af8160812b0a1c03984511c820f3c52e802b07d2069c64d8c8d0af60a6c64e408d806a2f2464780430002324c01e844507a6015436086c70eaa1e2c72d8c9107e63bdc64b407780e60a34144828f191a321464e806b1c6501d601a8bc92032014e37786c70dda1c140488287006a2f2401e818b00a606dc1b582b71cf6321a02dc037217636c45e7404f883a2f32020c3e70186364c060403d807a06b4020404581be307201ecc99191e0004649850b004f1bd464a40098d961ddc7a44001806a2f24004803d186e00045d78159026642d40008baf007a30dc01a8bc902b204cc64780430012041420a8f5f0765000601e8c37004e32640c58045084e32540278151008a109c64a803d186e009c64c843f0196105403a800108c9009e0138c91007a30dc0228427192a032c073404f807a30dc06580770369009e01e8c37004e30740c2806100b6013c0228427192a1054647806d00e6023414380b70356323414d8419052502361ea843d0131009e02d8045085610a40048b33004e05ac2868682804f013c039806d00b6069405b8bab18c6006c044802706c2140a02dc045084e325464783d5087a00f461b80cb082a326403b818b036a11940a88000809f01142138c95191e0f5421e803d186e032c20a80351792116464c8077031606d4232815102a61dbc60e801118722fc2022c03d186e323c0228c950196013c22b84591922326403b83d5031606d40a8805a809f013c69e8c90809f011464a8c8f15261b1c383843d012a00f461b80cb001201b401a8bc900e6013c05b828701363074820850d0a0600bc00f839d0be21a7475e808c813701840c281531169025601e8c37008a32540658c8f1932062c03b81b502a20f8c02d4077812a323a03acc8f07a60f546a78c90808b00f461b8105001100f6004851d191e00240368073192a031c01e80451922115c6a783f71936048c5f88075016e060c3ea407580da002464a80451922115c8228d4f07ee326c0918bf10ad2323c54986c90f5a1b141f180c700ea31942334075816201cc03b82a10d2a32346cc8c84808b002404d8009007a323c54986c10dd60d1c2878c98807b00d45e480dd0135004e1a384a90de61d7c72d4009807a32640098c1d00122ebc64b840502d203840628c95190e109c0ba826f19220f74022815100e90116251803517920094647848f01b63dea01ec0351792004c60e80df00122ebc64b803d082a109c64a8c8f1526031c36186e50ea2054c8198c3719220114098403d88b200245d78073007a40bc046403d88b240bc64780351792004c60e80df00122ebc64b80730116054471386e3017630dc0b9803c817700d45e48c970026307406f8e270dce06146cb8c95017606a4066403d8bba054422c8c1d00da00d403990f110be0914642813d191a1734754401380122ebc036807301c6326422c81a5016e004c0a88bab029600b400d80ef0116022475a842b04860ccc2e682a1160a0e12009c03d192a325c0048baf01c6326422c8c8f07c200d45e4848f00860694039806d016e03a45f880dd1c4e1b8c37487150eaa1d4c81d8c911a7a10541d88013025e318c0b18d0b186d04be143830b049e090464240e981c632640048baf1f9640d2071c405007a3254070c0c702d100f6599807300122ebc01e8c99084e113c64b8035179234f42098c8f19220e3424783d7208d00f621390412062007c0b5808d0bba34e2004cc97006a2f24037803d001230dc05e8159033632640708c1d191e123c0718ea117e1038e81a814f066a3a52070c009186e066c64c8035179205640998c97019a06a405d86e701d102ee38280e28013325c01a8bc90176002460e815701c1002620281951932144c20281951932325c0978c9107ba02ec64a813302a240d40048bf0825f10140ca8c99006a04bc60e85130266054481a8130825f00d45e48157219a04ba0cfc5131931) (ReplayFast.packedGroup 6 0x10c44fb840518c101e646584a0809f01e4276804f13da2f644b189cf1136009427581f513c1013e027808d1f8e02462ec8f58809f27cc31d8079139e27a433184e3009e023403c88271f8e14fc0888bf31b9d013e03c89cf09c6198c32789f30c762f640278dce811b27a403c89cf0cc6138c04689f70c7202445ec8d82812302344fb8ec50f8201e48638629104e1b84790408d80f2273c271866309da18d4350807d13c61204046889b004a19546c187bf0b9e2fcc5ec87911c6a3b0405d408d89da1a8403e80790c5219543e0808d13da32b4790408d80f2273c31487fd1a1d01e632780bd00f2176c04686a11306445401a408d93ee209c03c864f0bb618d4616808d13d202446e587bd0f06347c05e89b913c602643f384fb08e226c43ee833f112902664f189c51372193c3f38e731fae26c42f289f3205600d2048c0791d3a3f1a03cc079019a131c4b84079904e02f44f685ad13c6352c4f48111019e3f1c048865113e61efc3c880d500f202140f985a1013227da06ac5db104e33946a4840508ea37140f984fb13ed033e2618e8520cd024605e89ed0a6227a44f184810b5a198c08886290121033605e89ed13d2278c24085ad0cc6044431480cd13e614c40678091938a3f1c1dd86510f7e1ef43dc87831f4e12ac27c89f71e7a02444dc40cf8bb613cc23884c31a69033641387330b5a278c2ed89e9022213cc2a08a5920ba0894066847121d210c4206831314be27dc04484fb2236366a066c64d13c604447e385730ca227dc25687bc81970eec80040bd92e6278c08884f30c6a193c41390c71cce352c2638fe9021222746b98dc11bd6164c3118fc70b6a0a9c4fb809b180d02ee5df89b1080a3a3204dc7bd1a3e1efc3c889e909f612047398f1109a9024e4ed897f012502666a5811117f50256048889313b2226c3508827035a13bc03e8f9d13c6357423e86550f7e1de43c88bef02a6026404a83650a51026629380959e7627a2048c6a1104e13cc4f18091035a131c82488c51f3a25c4293854308ea39043ae89c51f8e27a427c84810a220eec4f985f50936088c5ff40918c96352c0484093898e35ca048c4f306d61a8441380911f8e180c0b7409193c601f444d86a1082a209432a8c4d0f7e1f243c8874d06e20cfc146869b09f227a433184811b8a360c26b851108860e4c2e7813b0272063c4d8833312ba0aec36d408d822227d203bc35f05b22f7203ac5390bb21c74781856480e713bc46586091ab1016e27b833b010e25e410a40538c761d142bb404f91ba27d2022c081050101061a0899a807b139c4174035807a00d410682c70082148c4ce8a3d129a27b40fd890f120a2c7c32680450cae30bc1be8c710f8a0b4419f8fe70e26293a022c99d008a2aac55b863d0ca6373c2718948808b21646ed8045158e33bc27981d8808b376c258899d03f621643a58de11d12085c16c89870a8633ba020c03d006a083416381fd008201144b6804f0b6e12844828c7b00a6320c25b899280a704ac61a8c5d06da0bb463e404f92ba37cc6ed85cf1f36013c3df872f0f223ea4172860d01e6010c23891330862263c202899901f61354496888a809f194c31e8992808b00d401e804103fa342410685d3008a26e447d8349120a0f4c02786050ca5013e2e987bf0f921e8438f84210e9a3d5c1318ddf007605741d94045806a00f483d404389de13c4012404191f2242a01ec111006b2694163846b041a156c48280351dc62c7c6e98c591f6600f44728e9d1f5d00f64a9866d1a52344441c874d0e461cdc11d833f144e377c13182eb05b20564193833511dd00d6163820d08d6156c58f8905121e374c5628035134a137c23582c718ce0f4c43189f5147e254c2a790a3159a1c443a4874b0472377c77e8a27042e0cfc0c482d9211204745e3815b00b500d62ab89f4804f0c243eb40138d461fb2008c67f0ce2271c479400988be11541fd4001991e002464b802707a600d45e480370026004461b800119262ccc1c8848f02ca32541fa8c9b076a317c01e86c3209e016418f8baf18ca05c40bc826e807b00d45e48009192e123c0008c930722004c013803707a6059464a83f519360ed462f8011186e01cc3a88d950762105420e8baf186205440b180451c4d002601383d30026000464983f3192a00246474027802230dc01e8c950082009c0cf4041807a32546478011186e0f9c08f4027807a325400980270792007c01a8bc9002230dc0398b3300823f3c82780c5175e321c0298e810fa63362020c001192601040098027079200bc6478391002230dc360874f081230740cc81c70291010601e8c95002601cc03a403d8002324c37a8c8e804f323c0098001192611440134013802230dc0098c91007a0f740918c96807b00d45e48037008601040a8803d0002324c6488393002230dc0328b33019e40e40498baf0ebe36540b186cb183a01647e780df018a1abc07e8c8703ee3a0462f804704fd010e6838c95018e0004649803d192240e43af86cb006a3f3c5e44041807a004461b80130002324c6488393006a2f240398123006e325c06a83dd175e40e4049875b0ea2323c3c59033091e105425e8c31074d00f60088c371922010c64b84a3193201046488043192e0f7401e4043802230dc0918012807b00f46474013806a2f245f880dd0002))) (q (q (ReplayFast.packedGroup 6 0xd203ac6a300e902f65d680bc808b0cec0224159867622b2098c6190261055e31a856c822f1aa408b40c187ce03020a7c4e11cf9052e2a285f681d31974074413f8cba14f209ec04f13e904e62f690d0826b0f4c68c41339cca0bd2052c0a5080d04c630981ea823f15042dc4005845a001208bc09f03a501ce2638498807b252c01e887b023e245409d807312aa045c49d8945090213b432584e510161a942638953117e01f408884f91ad9047e08b893b00e625541b3803d10f6252c27286630d4a25644a9811f00fa04446e7411f8d4232a427f835f06ce192c6828907086a073c82484751d71045e485803d10f62514533811e820b03ec23f813b0466332c39e4073807a21ec4a584e500e62474082891502760d046e48944820b00f443d894b09ca01cc16c86a512a603fc4a287bd1a3e1efc3c884fb09023e1c73984d506661794202891f006900f6082895512e61a944a98639007a242c079811118b6310448a833505a204e449d403d807a071c08b84cd0269045e4a2803d0d4a254c2508973127604144aa8073022203fc3df890b0ef235844998117129a00d42db89c1010e1eba08bc90b0d4a254c4b9810512aa06ec099410589e2202c35081c7020a045c49d84c30a5a11dc1024117807a04143eb8953121601f44a281c71296198c35084f109c212d465385cf099a3e7444b852716e23ae419d8d38820b252c35084a1022e254c03e890b020a24ec27084b90caa1efc4a2872f0ef230146b0894d1266159c72c81f51b8e2452082c073022e254c03e86290942252c3508945096e19543df87c10e5e04142e78d0f1266178c2ef8034820b242c741907d122a041401a41179eba00f6098890b022e01cc01e89731016193c01a813312822552099c5df022223f449d8073123a03fc3de8133122a0cd416c81399296296c4a241339a3e18e46208beb111a122c307411792e624ec499803d1d7213c408b81318612254a08bc4e7101604445fd85ff12aa0764250403d89e20cec1848953022200f431981bb0bc238d448590c712aa07d462788f5122900f61848953022225cc49d894d022e24cc761803c822f0c244a9811112e6242c043807312a60cec27881c7030203cc44081f5182e3762039c0731216045c4b9893a80e71a944a980730942242c08b893b098e251425b8131004a1e8c2db8115060a33b2098c0730942251425b890b03a21aa40fa813112aa3d141a889148263242c08b893b1796131c27681d1101623142b840739216045c49d8cbf1796114c26384ed00e621ec40588cb08ee24cc01284eb03ea33ac605803103c6294441c8914822f045c08fc6a512a5045e2448c1717f213c403981170d521a944a9811f129a18cc2ec88ff1ede21ec608891482470ea4250411f80e6047c08888f8823f04444058f2712aa20d45fd40738b9e048c08f894d1d8623dc606895302220c14039411f9296048c2e786a90c663dbc48a8c2d0262255443d811f019e254c262893a8263048c04c85cf0c6630b475c853b10f61aa47b789150cd6252c4a2813b090238840fa8eaf1b8e04be20287f50e59048e27884ed09de21ec49d8ec312963ae4067834d1229047e04c8eb90a761e7208bc6631295042e314883c820b24846e340ff8222372a07ec7df029101d619b834f0655004e2f58649002601d207ac53b0bb2007c53e8cab218e3c0c75780b5816a104a077c9b51bae036473d86951a8d03a62798d7881cf2b341a08a3e81c72e441ec8b8681c324e410240df9fe2388a06ec4eb01b7175435b40d59b1e37ac3d940cf827624a2066c969134e0d044b740bd869644e205dc4e90f01025633d8624811b2804815404f809e276461d80bb00fa1a8404a808d0a7617644d8804f13b227a42708663104e19546c187bf0ef21e4465b90c7017a226c09d8ead080a106c07a83671d5e273c050898a817b023402780bb00fa19543df8779218e3384079879113d2198c04a89d909c2360c35085d90c66196c0e3833b177e278c5f984051b8a3ab427c81372222109c0bb407586ae01d205dc095017627dc31c89b1009e27644f484e10cc6023431985d90a7602f41a089b9022223fc6e780cd17e61014277846d0552442475f8db6817b27dc04685d90176257431981111336372c2f287c9123e1d3420280cd185a02f44dc40bb93ee27a404680cf123e179405d40cf880a27dc04a89b1011a18cc0668a990d1213c44dc823b0676431c13581111b9644a43df81ad0e7605f409b8316819b27dc31c8095136227a402789d9113604ec75687930f82026e0888652812b27a4046853b012a3af42f2809b13ee02ee0888fbd0fc5026e2aa8095811a17643198095066a196c02789d91876025419a808d0bb218cc4fb84f10d0630b44dc853b009e27644f484e1104e3b145f487bf0f922fcc3bc87910e9a338407990c71272026c0d6851f1a760dc48558eff08660cfc35f409b866a31b40bd8137028605047568871107610141e39108812b013c4ec8c3b0222013c4ec89e909c2023431486570f921f043a680bb13723c8404a89f70136278a05ecefd121502564ae80951bbe242a05dc08d009e27644f484e10cc618cc35483310216338a04cc633185502364f689e3009e276425a8be30f7e1de486d89cf0f22209c4f486630772138425082c312ba178c277847103b2) (ReplayFast.packedGroup 6 0x520adc0030d65040e001872481fb13946de878f027622f4759408992fe1262032c39b1471009e55f8065157a009c250406580ca1284429819880cb022407e89e9143e128455386a100ca040c55b80ff13d1040e86381f51b8e1cdc3e4809a80cb2a9c4298a8321ce1754863899903ea14fc0b2811100c903fe736803c81fb022407e800b13d2287c51c80e505a6044407f8a970206238c7e28926820703ec89240ff90a605ba07ec08913d2287c2508e611576044431d815d0ca502262aa808901cb044403e40898112177c4f484a110a6398455d81110c76194c3df872f01ca11cc29d90c71236012c16581f505620b9405b82d106c503964f488e31cc22aec31d81110ca61efc39790c703ea0bac03080f322662a5a044c5550432431c0fa835f05b226645418a390baa2a9c1b3809b0f7e1c7c753839b1ece2f7203ec9e9133241ec55b40658ca61efc3978dc71146018450840638142028c31b405b80b61ce44df406181f60bac5538f2480bf08f41fe84a080bb114c78f405381e6016a001c24300061efc143401780fa026a001c0170006090c02e855501fe014c04d405d80061cec121809b0c7a207c435882a802f005c02e881b104a080c42b405d802e1c7c02f806300ba09842e98856802f1c7c86381f5002d0176001872f048620440bc82e480a718f4427401784e6017c03182531035000e412873b10d620c43c8872f0e3e0184032805f00c603f4001801703ea0b943068053053a0984131884080a7018403288130526205a00bc00301fa090c0af87c10f221cbc38f862900be018c863802509ea314c13787fb1026005c40b400382be1cbc139800303ea0bac07982e50c1a03f438f805f00c6014c02e88171fc2201202ec7910e3e0184032805f00c6136c33584e504c21fba029c4f3093e187c8338d1b0bb60cd4029863506ee223a029c04b066a176c02e868b12720d72025c5db081a0f1c2e2400382be13cc07e872f0006431c629804b0f221c7c030806500be018c04487fb102e014c3f7408980c2019442887f900a7139426d400380ba1cbc0af827709e6176c07e8635000600c4017848312e2141c2078547073e216c46184310b0a0fcc497400380ba1cbc0af827709e603f40ad805304a2000c13b805300ba094444c40538c16017410b810301122e9c07280530065040e02e806100ca018c6138e6b01ca2152044c05d081a014c019810301ca02246c8832f0142090210bc60b09e6017400180538486044402e802d099615244bb8871042e21742f2805282b703f4139824302be1cbc1b5864f05ce03cc0ad42778c460b4417380f31f4903f6139815f0f921d34397805d049609dc4ba8697066609cc074824b03ea0bac17280f305a23b4475a8ca1067e0dc40d68ee701f909de139824302be1f243a6872f04ee07d434f80250c460b4452982e684ef1cbc0af80e90f220b94306826f108a090c088876c84df0184032884305262142074d0c703ea0bac17280f305a203a464f415f8e76017413b82a702be20fc13f882904de05cc424426f8486057c08882a70f921d34423881d0f221cbc121806100ca0aa40fa82e51be61834131c66b09b5057e13b82a70f921d343c8872f0dfe0184032805f00c63ab415481f5056a098c137815f05d6092c19987f701e6351c0438f631dce350c5da42b580ca01843c88ead10810aa613982e904dd0a9e15490c703ea0ad415381f50e3e09cc02f806304a7094c12e42b58e3e09cc02f8063102a097415c880085531c7c139805f10ae0aa440a8f6110010aa642b871f04e6017c03182a70ff63d843ff42a780ca01843c88ead102d09de13b82a705520ad48638856856b019403087911d5a1c7c0fa829d102d0aa6154879104c50aa6153806500c21e4475684150e7621ac42888f510610a9e20a873b0e3e212486381f5053a205440e886b11ea20a214ec05f00c6305213bc76904ee090c2e887c10c52343c423429389c6136a139c27304860a1e07f809b00fa219a139c273106d09fe435881c84ef019402f85d1084509be3c8873b00c20194131827710d609ba13bc7910e7620a4435826284e724c441887bf0e7621ac027824284df3ab4416426380c20194131426d849605cc0264263903a3ab4410425983f600f2129c2b90079090e35288608483017405b806100c62e9c611861501a20bbc1768be48473047c86c408d80f6020404381410286092c1f8808d0426047c3944233899e35ea112c61f090a120c109890102b200ca111c54b0433193c01a41cf8bba00d20cac4f70bb642ac21c8083039d02a60888194814f01ac03680a701520c1a10acdef0509084e01885dd0a9207ca105c06b036907ce12481b483df00cc170907683d734b410841e585ca04f20e9c67d042235d20e7c06d110506d62e38c010b9506ce3368d510e6e0b4c175891703f625a20d7c63b0ca61efc3e2872f0f4a15d417241a983c2450a0d2c2010b2e0bfa0d1c5410af634f42e2400980123b820d0c4b30941067e79483808337073c23a904883330c141c14195a0f6013a026c53b009a191c6aa87a6831f347424e417d8676201a0bcc601013505d607981711f5105ce2aa864282e3080401e416d866e33a20b5c7a1040215620b4cf7f007905962788cac82c314ec780409d8ce2027473c415d8f7e281c863415b978a)) (q (ReplayFast.packedGroup 6 0x19bc31a8677018241bc7518719023a049c2c78af3042a078c7b18af715e2115400280d31dca0db42e68af8818318c431980010b5e15a40e083d301822b9c56e803b00322b8c179821d15c103063188633000216bc2b481c107f20f4c01b8aff15fa04b41718513160100de01b801905e6030459b821d16b9030601b801905e6030459f821d16c503061798121006e18cc10682550032123c1458b0f1662030436086c31b4e1b3c0ed8bb7168e37b4568428b824218d418282f305de087451a8b3506da2c2a0e0c4a1213e02ac31984510fe60f22000cb6b003218cc30986110c622d6401d81c116ea16dc2d783f507a615a45b6828b0002163c11690c10f3e1b042218da716de20342e08b48851700645ac80c5104629ac5bb421d845a0a2c10e90c0838300645ac8119846e00f206cc93d075e24d200cc2a10032046406c845108f20a8400c8d4f0cf219dc0e08f090c26172a08cc11900320a846a786330c6204545ca8b970dea2e1a150c0190942427c055429f87de0f9c5c340e3807600e459040ab81c60f7c0554119a13e006608c801900d600a40338bd51e51046614f82a905420462154c30505510ac67498b7885430aa414f867b0cde0a8470c41198cf219bc26681191d9d0aa6154908f05990aa630986771fe10a7e0e88dd505420a7c30886171c050a9e31888ee854718c454541338266071214ec63112190a4e842803c816702cc4b24291848a3fc4690405b81e6016a044c4ed011109b6053833304d901ee03d808111be0b641ae8ed108b6050c42a4277a25206b41a0877c84e3260431980270c96431c04882070b6a16ec80388ba817f02fc12d82bc84c7005c3df872f009e371c744424d8bb214ec327823d8b6a15820eccd6311120dfa0aec2011f320a5c7d440e180d601b4735408385be1ac2034c08309ee176c0a0814300d20cd44478c6d086e3b7c37b85f1049e0d8440c862122bd01de7ee803c804f01dc013807d86763cac2aa836700c60812013c0770d42005c3df879101c232a419a8e4309f204dc0ae802709ae429c23f8a90804f038403b86a1002e1efc3bc81110d0a009c03e8a97154a358472c8a8282bb013c03b80e1066a044435082cf03b22464072907b09c22a6a070c01700160384027815d082a0764126823d1471093600b84e1146a08f64a4803c83b3263c270899882bb0b3c070c1d9002e1efc03b862902ba26bc3cd8bf30bbe2f0c070415d83b20574085c0170f7e1cbc08890c703ea042a0aec1d90bbe01dc0ae883301c105760ec815d002d07660058218812b2214449907b14c501de350800b047a01dc12689d5067a32a427c8091002e1ef43c181d9152e2a7c5488095090212846ae8d7c83b31a84005823d00ee09344ea833d195213e48498091002e1ef43c184ef04c623b446d81d911c21282131c04f001608f43508077049a275419e9093022213bc05d81d9187d093600b87bf047a0934333866b009e153471285d31442263a126c23d002e1efc31488d30f36198c072420f829e37145484095801608f4350807713aa0cf432590c71c2a3a7c6d74077809e009411e86a10c9609341b3835f0d32098c16c864b21f2083c03b8149090e16fc04a8e4284c708f4012864b049a0b64319853b04c5093632786690499042e143810a849b08f412687bf002d093601281f50c521cbc17282870c0e1e6a11ec0170f7e1554126864f027a00940fa823c849b177456b820508ea16a20bec4f102f9077e126870c83a7198c7894117827a289c3d588ee8017002c5e18f270016193c00980170fd61efc2f990c70e5e07d478e82770581002e0ef800b11961fac2f98461004a045c106419f97b2371c763400b80161faa09ac8e9009e02ec54d400ba0e241640cf800b004a04d43f98f79052104d622a87428017067c838864f0b2a04d419b90590bc6002c1bd8b752231002e09a85e3033e0cdc457800b0a26115406b90c906b1002e8388f0b033e41640058cdb02560fb20cfc19f20e241647858290833f1a8c09a8337033e0a8c71d419f88aa045c09ac355033e41c41b387eb20b2002c7a0884b026a1e2208bc33706aa0d9c08b80b7005200640e98f4f04e23ce2143cbf31b8e322a13fc0910b6909de16881e484e719047a6426f9b8e22a2131c99f0c49024604890c703ea013c00b87bf04c31cbc129c2eb040703cc75d40918406193404886330a720b64312899f218d080e326853901220b64850863308b643640b989b2812309842ef8539009e005c3df872f012230cc6e3409184c2094c0dd8967012209640274091802e1efc397804f0122080c129826103760b94168864d0c9e159c6c78ea70a7218cc1c44261809e005c3df872f04c2431c0fa8dc71415098602780170f7e1cbc86381f51b8e080c0488779142a28746b084a084a7080c02780170f7e1cbc86381f5042d026627780988487005c120c7bf047b1cbc10bcdc718ed080e101804f002e1efc3978539218e07d45e186330c9a081c4bf8e7f0c49080e048804f002e1efc39790c703ea371c32685d91c5a353c481830f0bca287c00b87bf0e5e07d46e381111451026e00b87bf022218a43cd8bfb0cc62afa00bc0170222372c55a809a8333036c546410b821617ec3038d2e8007000c45a4179800636e20b7c0030dbd05960018bba82bf000c60f40158006) (ReplayFast.packedGroup 6 0x8c4062828904ae015c364872b057a0dac01a400f801a00241e98005000200641fa8b671656038c11880c500ae1b0436186eb1b4e1b3c84b8b4302520aac595801916ce19ec33b81e9001e035c0698b17050a2b647778e2902aa2c1a007c06b044e069c3ac8ba1160644f4583400d80120f4c0028001003219e433d866f0cee15a400683f5212a2d9c59580e30462031402b86c30d8e1d44383904507a22e5400f838d001e26b424783b1082a107456c80d301163b544bd868f04f9003e0178b950c6a04340a8814515b242a40b38b17160e06145e7400d801210042b4800c801318cc31880090b6e003c5ce40098942001400080190cf218cc31886350cee16dc5b38b2b046203140558b870d56249485b8e6520aa15a4228801916ce1b043618da70d9e425c01f8b4315b20aac2c380d320ae2e8c05b8b95051e060c7554005800a00242b480190c26184401c810f07a60fcc1fc858d1722335c5c38b67055a0e3c11880c51d0e1b0436487550e560efc8288449172a2e8403685e9006e2c5a087c039000a427c5ba801916ce2df414686330cf619bc318812b070e2c5c01a836d04aa0a6202ec01916be425c59c4039800a000431986311a4e2caa002c0090ad2000400c800500ba0f4c01c8b1d16562c8c0718b21071e02fc3608755077e112c596857d043a2c6205fc019217a2c7201cc05d07a600140048569003218cc33d866f0c6200e408e8b5f17222dec11880c5051a015c36086c91b4e1cac84b8b390afa2e4c43c810f169e2e3c03582a50bd20e1c05f8b14823b00e4004800500ba046c1e985690032100408e8b7916ba0a3411880c500ae1b046d38121170a425c59b857d1712112c0b28513162504860cb8120823b00e41e9856900320e3c08e812d04562d64598857d16d2112c1df875f0d9642ec587812715c60b8c28984a316c904b601c83d30ad2006402c86c10eaa369c1df809708962cc42be8b6880b30f4c02c411d846200f208dc3d30ad200645ce8b63171a00e411880c51706015c1c786c10eaa369c1df844b173e15f459f809783ae025a02ec0050c6618c402e85b71739017625083e707ba2dfa002c001000a18cc31883f50b6d00165ce800f212a2cac01c801916ce031411883d300ae1b1c3c587070d861b3c5be86790cf619bc33b847100ba00144d6848f098200940a88de51c5243ec58b8ad902c62c1a002c0050a26046c5d084a51605001600c8b67000a2df202ec01916ce2df433c867b0cde19dc17189ad00ba167c002c005162d0176595801916ce18cc33d86350cee0a1456c825b007e26444c4400f853e1282004c00d16fa002423884a1001e0a7c5ce400f88e219e433b851d13be2c5c0008b2b0072003a004c0010cde0034595803916fa00645b3867b001214741c38b1706da003c31a8a350c660fcc5c384a107520eac518400980ba000433786110d3600345d08b7d032e2cac01c801916ce08c414680c50cf22e740908b9108a2407c14f811d001204a643c8b5682430f7422486dc823b00645b38b2b16fa2e845d180c5046200e4146810f832e113436e405d8a2600640068b6700022cac11880c516fa038c319867b0cde18c458b8387001e0174364872b017f38ac12a803480bb015c1e98e52806f00645b38b7d06da0a3430b867b043e38ac05f8b5704aa2b64152888901a60174194400f831200645b3828d046203145c880ab00ae1b74364844b08861cac5d18b95043e17045ab400d8c6618c42d74005818a06241b681b68003003400780f3000a16440e08001003219e4319867b0c6218d433b81e11c3a08340d48ee3070a0a940888aa101f60a9c636896102561144200400d801e00140e080010c6618c4006890d024a0f4c2b48036801b184430b8303001e03cc002818d0b2207043098611001a16342c583f30a01003e00286330c622434002818d0b2207041e98001003219e430986110cde043c1f981210b1604a408e8127001e2bdc5878b31018608bc0a38b5b0a4e044e33c866f055e06ac767400f800207041e98005021e0fcc0908129024e047430986110b22162c2b4818d0c66031411b90630d821b246d3872b1cee04b443980c5003219ec33b828116a62cbc57a8b0d01a6086c0a38187001e2d2c08985cd094a2d52096c25505120afa094c56900322b8c5738ae100760872090c0190c66161c8378aef041a2b8c573828f04aa3e12087c5910032184c308863108021634094812b05da04441828ae315be2b941b68a3e801b0014319829c800b070400086790cf619bc33b800507ea00344d6801916ce0474581863320de2d0c093870f162d00360e0800507ea0fcc0008633001a1fcc6ab400d87ea0fcc5ce82e3212a123c079803b07a615a40068b03025a12942898ba0801b00641458b66800b07041e980010cf219ec3378677000a100409489ad001a049458140c1870a0832006c76102562c5a002c1c107a618cc31883f90b5e001408785690c6608347998001003219ec33b80c1025a078c0f08385054a17a4574800d0241078e087812d01ae184c30886170b1e11543f441219736422c57540c18c661f7c1068f33003219e430986110c2e19ec33786350cee41bc7518719024e163c10a81e31ec611540698ee50b9a0c0a002c6310c6600042d78569041a09543ef8f33003219e430986110cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x26ac0028402805700c4015897c80d3000454c40098d4a0022032c07b21ed00ee664803c806f07ec15c862f132e34da00ecdcb0f921d343de8d1f0f7e1cec7f98c4322523e7c6ee804103220a54064844d0e2d00260368ab7003a002455e80170f7e1cbc7e490c703ea27a46e38a1e8013266403480350a7617640328abd002e1efc38f8009218e07d46c781b5006e3d9a004cabd002e01a404480350f7e1cbc00e8083157e002401e803b13d102260348a3881072af400e84f700d200d403280170f921d346ee836f067e0dcc0d68a1f066a0b6419382510af2431a036c06d007a08044f4406d93d201b4034854b006a2af400b87bf0e5e3ea46e380f300d2007419d82c50bba152c55e803d1576287c736854100f644fc87382911baa0772036c01d00d2152c01a833b157a18ec669803d13d2439c68a8087174a287c077913e80d301a455e800b157e27a44988293143d01a60348931143d01a603489e880d714ec2ec81b51e0602d43154069957a044455b8abd00162afc4908c4e80c314ec2ec8e51036a104400f80d5218d016e19a82d906ba0c9c813824f028202da02bc0010c9a1edc7e680f102fd00fe02d894e803b00743528abc80530eb4250401d93d2005c00e8027157e238c01487bf0cc200fc55b402991c6007454b811113d22484030401d80ae005c3df801d004a07d41308a2f139a17444f0401d803a131c4298542803b01a402b82db0052152c263801d01c901a650f8057002e1efc4f4872f02e2371a02ec7c90e9a1efc39d8fe51bba1c9c7e9405793d2238c55b805700ba1974049405d80ae0094104820710a625f202cc4c70111015e016802503ea005c3df87c10e5e0b94303862913320374541402d8c9e04fc2c9827e803b150c016801d12e20cb412381ef18de063a02ac3f10666092c87b8d471c4500fe5108a9680773f7450f40399262193408885db1cba39c42f285ef0fc613e439f81bf140100de7a98998803300b412882df1902020a007c4c70a861524016801d09de176c35088c503361bc42f881df016d00363df87c90e5e1d3417581531bbd00261af82d90452431c81380691bd5001622f8e3e800300f40078005000200340048677003219ec319820d070a07541168b3d165e0a2412a8b3715261b0438a823e8013003c00c8633000a00240008631168e2cc4313822f16ce16dc5ae803b07a615a402a86c11b4e076a007c001003218cc007820d1bda095401c8b6115a200dc5ae4039807a003c319820d04aa37b40028001045a2cf45678b37006f107c1f18f2c801f001401e800d801a08c41168b18801b006458e822b1661002600280190c6618c42d7890d16ce2d0c116803c800b0064319867b0c6219dc00285af121a3c8c5b38009001a2cac13e823111f9003600c86330cf619dc0f080c0801318cc12a820d00322d9c595825716ad00163198039001e083400480050ad2000401b857d007e00345c5403f81c6006400086270ad218cc30986110c6216242db83d300ae2e4c5c48b2d1b7e383c01f4057888200f41188b231d262c8201cc009000a000431985810b0e2e5c5d1803d04622dd4595894303520bb41798b8715b22df401c8b02801f002400280010c6618c40078b8b172215f42db8b9307a600f41188b6d164606a417682f316fe2b545bd8afd0073107c0c9815e801f0014000800f0afa00de49183fe801f09540048569000218cc30986110c6216242db83d3001a003c5c4803b1b7e1d5c3af86cf0d963a2c01f8adb03522cb2007c43d0032000431380090ad2003c7498b6a801f10f417682f3001e3a4c57d400f887a0ac4147843d0bce05ba006c0190c4e2e645358b80801300142b4800100322d9c5b085810afa031c5af8b6907b62d6417682f316b62bdc14d819302f22d72002c001003219e4319867702322d8400481a916ba10e40028ad08013006408c8b1d046a00f2002c41f02220a8a000c009000a000400c800d16c62c745ae82350aa218cc31886351d1d003608c8004801300143198631099a0452003c9310069001600483d3000a0fe400080e300322d9c595803f0d821d5428583f307f22e445c3838f07a62e8422483bd09522c0c0928b74800b184c33b8005089e11542e24005801200043198631000a2e7459383f5023616ba002c00907a600140008019001a003c0718037000e015c01c86c100b22c748608b1880b30f4c00c803f166208ac02c403980321d546d3803900d608c4062803f212e1b248578b2e8073006458e8b19163608b4406400787a6006405586c10eaa369c02e8b1d16462c6401c80c5045a001c1578b2c80bb0f4c00c805d00d72d7c5988b5d071e08ac04b405d87a608c484b805d166e0e3c8288f7b077e2cec5a0844b00da044c5a2403780020024002800d001e038c1e9803700d60bb402b80ab0d821d5458880c316da2dac7498f7b08962dcc0898b768157006485d8b0f007e2c2202bc0d70d7900de15583d3003219ec33b827d006e1b0405f83d32176006433c86330c6219dc01f8b0f033a18542ad8133006900fe11887b4806f006433d867704fa0aac1e98755007200dc5a68b4f1ef641445aa8b51035601b4237403987a62c8c590838f20a23dec1df8b251652112c03685e902262cb201bc75507a6006401b8b5f16ba0f0425382f915ed00de1e986330c62) (ReplayFast.packedGroup 6 0x33fa01cc0150a82038402b80730942044c16c84ef05ba188c32680910072021c19d8881017206e2039c5db115604ac39940398122005c00a82d90072015c0898073010b010454e8a3513ae03fc4684073822212e407240578122010400a82d90072176c16880170f7e1cbc3278035018e0254027826305ce263407d84ae807313bc00a862300e500c6048864f004e001408740158122005401880338c9e1e2401a40318066001401385db002a15043268031002e1ef468f80910082193c09580390bca2b1c02b8fa28073150477c8ebf090e03b4078803903b1015e0198091000a009c0208ac71556012627d8008807332d401a4033802a0244020864f006a16dc0058039158d00562a0864d0062024432785dd0d5a005409c81130066121400285b70182052c2c48101010a40fc2b791310b82012413d40338066005405081390d5a193408880910082193c02b85b70182052c09a8113067622040de886904210396020813480af009c089804109de17742a0864d006204ac4558009090e03c402b8ed1158e23a45558a3d0b62288a02bc6ad0a820cec0438056806702440208cef0962005409c86ad0c9a024432780050b6e03040a58542802b039400a8091008200cc67740e582220244020866b0066009c0728a78802b1504326812100660052090c03108b63fac86c40338d5a15043268031090a120c054821300660094024c0491d75005604885dd0a821934018847b002e1efc00a889f047604440208027061a2f9c5ec8a23189e310c0fa81c514790056013809100820c343bc872f0ad200f43148a9d1512289455689f10926124416981ff0c7a03dc6e383a50f7207dc29b8014821f16dc4fe40a18a82038405080b1048a230204dc0170f7e1cbc86381f5050e0444085809a81ff17f450940539b961efc39d872f189e014c50d40e580823b6a071c041144500066968000805b00b401340df8b6a04fa064c3351c6e357a054c4830c3e17741058224808301042e880ff009d025e2ee827d01be0a0a03ec1eb038901763f382771395015604b80e480830154020805d126228ca02ec05d00aa282c5468293009d01760208055001628ca020c0410152032427686a100ba0ccc071405d821e017402a804f024201f453f863d1a2a24da090c055004a282400b407d80fa02a208dc33b01a9032602a8a8d00bb0444064804f1b964214169805d189d0326064810f80aa282a064c111008202a485088df067e1eec2f28d9b1d7a187c2a38bf6815b03cc7864041822202b40878041015a01540648a0b0152177400b87bf0f220b6446f824b1da20cfc09b899b0bca04942e440c9804e02a42ee811b008202b400b87c90e9a1efc3c8811100aa231c50680c905b23b4409b812112a2233402281259e5e0022090c0a90d76342208dc0ad00aa01044988111002e1efc50580a90bba1e8409081f5008602aa020c0a90bba0104081830b002e1efc39780550a96046c50d819e8237005c3df86291e61040e26f80aa8083199405680170f7e1cbc01380550c520104463879b09ce274c6e38201126d03260138a40808302b4088810f015a049c33280170f921d343de8d1f0f7e1cbc02a80a904aa152c3148a331f3e3f946ee80410f361134064818b051e040c7cc8bd8821f139c48940ad80aa29dc02a8ecb002e1f04314810e80c7027c0314055809e005c3df854b00aa07d47d480f30fbe02b4054833305b2092c6a38ca1078627fa056c54b0152013c02a80170f7e07d43ef8fa901e602b40548113024a046a02ac055024b013c00b87bf007a08041304055826602a444080a902660154099811b809e009c09684a1002e1efc3bc872f022202a412a8145075a04940b5887510fa21bc08d886c828b28d450a8027009e005c3df872f022202a412a8dc71f3207e400e893e826704b4327854b0b6e013c088830502e231ea096c12d02e2013a096c0a90266021409685e30a960514199824b126200641088114828b005c3df804f1f521cbc6e3812d000a0a5a099c0a9025a152c099833305b2092c87b8ca11ae104ce002812d009e005c3df872f02ba00f2096c0a9025a13dc19d80871e1904b6027801702ea1efa095c47109de103c21841299e66197a06bc33909ee035a054c0a90446005c3df872f03fa24c44b38dc7009d049e2708008813718a43cd8bfb1ffd02560888095013504962a984e9140904862e88956823b009c00480170f8218a4687809b17be33d42708f9b1255046e0fc801c81b307d40e28ac51172080406c4079896601e201fc83903ea00fa044c089042101160a1824b047243642e480450a82410a08cc62f0f9d04561998d471375044e2f184ef0155043e6878008821b257407d898e80a7371c3a381f500a500060008e56821300040be41018002216a077c00104f102e600080b881cb00043db40e38002201a06ec0011975035e0008d4481ab000432d40c7800230b2062c0012231030e00083ca8183000487f40bf800243f205bc0011c6902d60009078815700046ac409780023bc2044c00103cd020e0008d3880db0004341403180021892002c00109e6132474e9133020212644b881090c36187c31185db01c2216c238903f086210340028ded0b8209240f48e211b4634d42d58035060a05a2002c5db08e244cc08484c912e213cc24c81010e1a)) (q (ReplayFast.packedGroup 6 0x2fa033c5dd052100ae033807a803f007c01540c192b6128205fc5d9078902ee5e18172817318bc05440b58012139402140b3800a037a058c5e30189000e0018ac4815b000c08b40a9800606ca050c00301cd027600180cc8137000c1a9409580062b22048c00317f9022600189a0810f000c70440858006330a040c0031c3501f60018dd280e7000c235406b800644d2032c0031a99018e001886280c3000c559405d800628fa02bc0031309014e00189d0809f000c5454043800623ba020c003159900e60018968805b000c513402780062652012c003128d0076001895e802f000c46a401580062a82006c0031349002e19183688007005c3df872f002a000c00690c703ea0cec00584f111fe013c344826b015a0baa00ac01d001a002c0128003002a0104327890d158e288c029813c803b000c2788041004a000c006833b00160054327890d158e288c09e8a3d1b020d0489488910f7d00360068015004e000c29d85d90c9e00742b08eff08e216d200ec025002a431c00580270c56103429d80030c9e37ac6e680b10a063f0c00e4027804a002c86381f5004e044404d800b004a221c0278c4f1509009e013800d801a013a013c00b004a0054327853b218e00cc6c7806a8017193c0058027007200d42ec853b218e00b46c78deb036900e6013800b0c9e00d4012802d01e9009e00180270072187c7c640398006009c021802502b200e2021c0030b46009a01cc003004e002c19d82c50072010c00a864f0b6a192c2ee907d007a041c02b80891236188c05483011dcd015e19d85dd012e088462e82670139010e2ee864f0a7609c201cc0271d3a000a012c0390006009474e80268073009400580150c9e15541268034804b000c0128039218e176419a84f100da3f2429d8bc31b1e03240a0804300c20944127857908de072c28f83fd1f26200a021c53b0bb22f0c025893900b500e60018335002a24c416c90a500ae010c01c40578c9e24c40e74043849601ec7688d47227e050c02b402580060cd400a80251262429402185dd0496019403d8d470fbe44fc02bcd01208626d473d811f111e3aa2021c025007324c410c4025802a093200ec5d90a7608f2001c039004a010c001801d040e26045e1897c8087000c2ee8015003a009c1368039004a07d4027805719ee010a02bc027002a1b6400185dd003a09b401c802503ea013c10b80570e6e19143e484b50b36194a02bc0030bba005400e802704da00e401281f5009e0bf40138d810f7e3d0c50a4039803a00e4863800317860014013853b02e63c042c881f5009e00548a8826b1b0240b43df85e50e5e371c13782eb0fc6283c07d88a08073005432785b50071010e1208d808073058400ec003003a1774013802306661a84005804f002e1efc094872f040a066c012913701c5007600e80030bba055c00b87bf0e5e010400e8931061a1ef408880151552013c00185dd04aa00f432781031b9e00e447588e711a223644528273203a1f1c6e381ff0a6614d406c80f702b610542eb4039802e1efc3bc872f1262010401c8a131b8e07d40898024807301044b590131431007602780410222010c00e803911d62a746b280ba803b005c3df8779009e0104042801d114a25ac50c401d802e02143df872f009e01043a39013122200744584043802e1efc397811100820054027804300ae018c51d89fb146e371c0fa805d0049018e00b8041009e00742fe8a2280bb13b400185dd002a193c00284a10b66277c25b80ca803b005c3df872f0222013c0018255007a01044528dc703ee007202bc489009e0054020864f1586289455687471b8e03cc0fa8025000a346c25085b3079a12dc1dd8df51a25010e0208ac70073000c46f833f0666092c00b87c90e9a01042ee899b0bca366c1c282b306de28f2001c04f0006003600b87bf0e5e00f4020864f006a26744988fdd1445000e00a803d0c9e14ec01c81fb0006003401980170f7e1cbc6e38a0b114e13ac085400d800600f401c81fb0485000e01c803d03f6005c3df872f05d603cc17282d505ae180430687c90e9a1ef468f87910e3e0444498830b0a760054327804300ae1054019800911a6003447888b305723bf46ef8343068a0e84001825d0df613f2006c03d03f61efc39782e505aa0b5c30682eb0f921d343c8801501f603e454f8a3515463bf46ef800d06860d140d884db09ba36940d74057807200f40fd80170f7e1cbc17580f300860b9430387c1022218a402b8c7303322fec06d8ef301f6232202bc015007200f40fd80170f7e1cbc17580f309a20932021c5d90a760054863891b05b2009c325835f060630e41268e430d023a4201cc53b002a00f43278039218e268c445803303ea44ac0868c28807300940fa853b0bb2005401e864f1346222c89587bf0e5e0bac079810d09a208f2019c0050b6a3c02018c4ef017d005604885410c9e193400a86230066002c43f85eb0d4202d488f80350bba00c40d14033812200e401980410122005416c86ad00720c3416e82db05a2188c00b87bf0e761cbc2a080e300ba2f6417282e703ea03cc0e2802500860cec04b81b90476091404083190e6604dc059805680bb002400b87bd1a3e1efc39d872f0f82044402086290f36047468784df150201f45448a310676017202bc6ad00c617742a086371402) (ReplayFast.packedGroup 6 0x5402e80190082001c093813d004200b401f80228043176c0104023827a00540938017107204f412c800c803304f402e8685002a005c00c802d0142008c02784e7008a311a011c02d063600ec00640198cc200ac010833505b2176c02784e7006d005e00c8085001204f400c8017004600b404088ff0095008e00c88f50101005e00c8017001600b409e8019002e0284040804b0d1208ec05e81ec8037008c01640198036006400185d30c9604f400a807d01621a84004806b020a019200dc0190b9e018403e8041004600b427780ab00120264050801a80470d34005401b9562010a00cc66b0b9e14ec00c801500c211f427780090aca008c02084fb005e17943f887e10f22135420284370862006c315402f80c20024011804109f614ec33585cf0b8a1014107801500c20024011804109f618fc3ca87e51aee1e4c3bd847d0cd600bc2498593034100be2e78011014200b4010809a804714ec2e7856509de192c35080b700463be413486988047192c29d8f0109de2f0c2f585f3189616d200dc02111ad00660dd80150176010c016813d019e0022003c061009e0024271813d0c5e001c33280170e620064006813d00ee001a00cc6a102120024240804f09c6001c09e862f00c6005c021813b188e03cc04d84c7201e13b430d88bf09f2074a003c019005a013c028800700360b1c006813d007a010c31781fb062201c40478b1e8037014403940198aaa00b200bc009010a173c08d801b0e5a006400a847f010a0204044813d0b9e010c07e802d00ca01d400b80b68037006400a864b010a020409e86a10212010c02f80cf0059006604285cf0032006c016813b008601ac06a401b8666008a00cc0610902020429d8085027a19ac00d801921b204bc074401b810a173c27a833b016d006601680610902020409e8043019204f401682d3010224840f2400b803244fc12590f705b23b44037800b136a1f7c041401985b23b4412583331946002c00c801b02910066005801905b23b4412583331a8e1774053802f01e203ac02a81311a0100be16c8ed104960ccc6a38ca30bba029c42a8d011a3a015200cc24b0666351c2ee80a70016006400d802f008e022c0518086808f177405388df049601fc1ae840d0b921154277871a8033092c0058333008e00644ba8e68808f0b6412588df05e217740908855008e0452037c0bb11e90116004804512e60052022c00709c6105407981c709e2019c316847f012e02b420280bd01a2029433f8675008a04dc0bb80d300de225c296812319e101be20a81c701e605dc037846301de431c3b5800281a7071c278913b1ed607c406984551dc9011623f84e309ae13e429384b1099a0112052c00d002203cc0e384f1030205ec09b84d709f203643388f6b0a4e3b54266801b014a363206cc02d00ba019c06a879b00821d247fb803c81a30044003802d00ba03cc0e384f100ce0cec2ee90f101aa04dc020866d0e823fcc09e40bd81e6001c008802d038e13c42e78085067643c406a8137014202f204bc007005a004402e80f3038e13c43cb80970e82173c0428081067643c406a813700823fd434440ad88fe071c278814f09b613e409b915302ee05ec33f867522763dac29380d3099a3b9482b845503e1025e31680671a6101c603882c700e62b4c1884007800e1764010405f8a76048465890c68097010c0678014802f021400b824b005a08ec040813d0012431c27881f5181204ec0214017810a0204340867d0096008c00b405b8992017a025c53b012d005e040853b0c96021400b802d05b2048200bc08103ea3944202813d09e2137c33980091b8e1cb43c7830b0c96005c27c869b067e02b200bc14f09b204ec00b40458246339a010c335008a0084053800700560344044853b1ace012c02d40d192e60054316800909c2198c16c8335008a0ca419f800b196a01740398d36808b24c402e8021026e00244b9801509c200ac020813d008a0cfc6e48060813f138c027408d8c5e04f2003c00b000d021e2098306808b0b6419a832902860504193800909c2198c0228037806e00f2022c021014e17541278251009e1d740ca402b80160032010c33501a9002e2aa833500d213c401080870286027c00583210bba0114046835b005644fc6ea82cd1d2a31b442a852f1a02381c32680550daa037424b8486817b01040308fb9009d027e19a824b1dd102362ee8021011a43da043c0bd1f1a027c0e384f121e203cc7e480030012020409e8087009e005427185a4817b188c768409f838e292204cc685005a028402e831b0279020e0a4814d013e31bc05e803480cf198c004404d819601a419b85e10132036c02680d1198e2f0c29d808300ce036423740d1a18e032a026c0cb218e034406580990bc20cdc03480df009a3c1452140df83a21aa480540d181b6032c068852a81b716d406640d98386027c0658069066e02642f08f3d0d5214ec02690df04ca0722068c13d001201a4008807509f201b2066ce6701970334089890d012a000c008807d019503360018081007a025400881a50279032e298800d1ad604f2064c0fd0e59031e00885cf006201b6021802d062a0182008c203002208cc04d401181e640141bc8339039a13c4354801106ea1ae2008c38b00da034413a8010818b00f42ce84a0817f0eec250407b8a76))) (q (q (ReplayFast.packedGroup 4 0x4c00080a0802f004c00d40158082004e0318007001e000a008c00100b9002e01a80018016001c00184f30186001400089fd002616da005c00900220184005813d00d2005402084fb00d900561a6800b801a00540058663002202d44988017010a02e40294017926202d43318011027a18bc0548061008213ec063401592e6000a005c4e30baa198c4988011017204f2000c04d0016032c0008015019a01ec001800b000a000406590c71b1e300448485f900b5005606680cb218e002c065855d0abe000c8168deb1ade1342005c0cb0b6a158c04a80c50b6a032c6c783cd001600f400a801100062f846e089dd13d5005605f8060801704fc00140018196000c00386a30bbe00cc279800502da187c30c800118ad000e00b8003001604f400a85df006200b4093806100221d1c39a877f08fa01e42494003802e002c00a8003005a176c0184003803202d40308003027a11f400887470e6a1dfc46580290929006635480d6802f00f400c800b002a013c273862d002e001c02086610cda1cdc034813d002a002c0219013069a00b200cc13d002a013c273862d002e001c02086610cda1cdc005800d1fba24c4016400b827a008c12a8019016a005c0488c47005a019400580b1000d008e09e80350032010c00a80171242019c5eb4019802e) (ReplayFast.packedGroup 3 0x1fc40204005880a3c3c0054001801a004c01080150e42005c09e862f0006018424080b50016177c00284f30002444c03982c703ea030412f88d7047610dc20290831aa6010200bc0030166002a00ac663004202d476b813c8027004c00189730169004e0098041000e04f4016866305a6002c0018d511a5620e2009c013005a0184046868c80271a14000800b000602d42718013004e015c01c809d003a18fc27d8d231aee0b4c0fa8e4e802700b427180b50016000c09e801303ea348c027400b800625cc00540139b8e1cb468f82d3068239d4012863f009235da005c00b002e004c00a804300122ac40304013802e)) (q (ReplayFast.packedGroup 2 0x178400f81f300b10016001800b0002018c0494001802200240008085000a010400580030cba003a002c00b0006000486381f50a7604f433585cf00c200143f885e50b8a101463087931ad2094a002c00304c21f82000c001013e04f40008061000e001427d8040800b1204331862f0232347c00380af000a) (ReplayFast.packedGroup 0 0x35280050006002c000853b00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25681 : (runProg 6 (evenMask 217) (s25681,get4 s25681 0) p25681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h109 h112 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4151 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,Z5527,Z879,Z879⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z7269 u98 98),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,(R u57 Z2941 57)⟩,⟨⟨Z290,Z4923,Z290,Z290⟩,⟨Z1126,(R Z5726 u109 109),Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z7548,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z470 76),(R Z5072 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1391 91),Z6222,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2437 112),(R Z7808 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3469⟩,⟨⟨Z704,(R Z5260 u109 109),Z704,Z704⟩,⟨Z1653,(R Z6610 u98 98),Z1653,Z1653⟩,Z2649,Z3715⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4283 u90 90) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R Z5565 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1942,Z7332,Z1942,Z1942⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z321 71),(R Z4970 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5786 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u98 98),(R Z7607 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R u76 Z578 76),(R Z5128 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1485,(R Z6370 u98 98),Z1485,Z1485⟩,(R u112 Z2500 112),Z3531⟩,⟨⟨(R u71 Z742 71),Z5302,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,Z6702,Z1713,Z1713⟩,Z2681,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4523 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),(R (R Z5651 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),(R Z7436 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z338 7),Z5002,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R Z5854 u56 56) u120 120),Z1210,Z1210⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7705 u98 98),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3351⟩,⟨⟨Z628,(R (R Z5159 u84 84) u107 107),Z628,Z628⟩,⟨Z1557,Z6438,Z1557,Z1557⟩,(R u121 (R u117 Z2544 117) 121),Z3596⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R Z5357 u90 90),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R Z1789 u3 3),(R Z7045 u98 98),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2761 117),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),Z7494,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u1 Z398 1),(R Z5031 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z6118,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),(R Z7751 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390⟩,⟨⟨Z679,Z5223,Z679,Z679⟩,⟨Z1594,Z6514,Z1594,Z1594⟩,(R Z2607 u98 98),Z3656⟩,⟨⟨(R u65 Z840 65),(R (R Z5385 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z7156,Z1829,Z1829⟩,(R u126 Z2816 126),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5534 u109 109),Z909,Z909⟩,⟨Z1893,Z7275,Z1893,Z1893⟩,(R u57 Z2945 57)⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨(R u7 Z1132 7),Z5742,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7581,Z2136,Z2136⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6294,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u112 Z2484 112),(R Z7815 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z5268 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,(R Z6626 u98 98),Z1657,Z1657⟩,Z2660,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4383,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5585 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,(R Z7370 u98 98),Z1959,Z1959⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4978,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5802 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7613,Z2207,Z2207⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u76 Z588 76),(R Z5136 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1496 u125 125),Z6390,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u112 Z2504 112),Z3547⟩,⟨⟨(R u71 Z749 71),(R Z5327 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6925,Z1723,Z1723⟩,Z2695,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1056 117),Z5657,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),Z7454,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5009 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5866 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2283 76),Z7713,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3357⟩,⟨⟨(R Z647 u109 109),(R (R Z5164 u84 84) u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u91 Z1580 91),(R Z6454 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3615⟩,⟨⟨Z798,(R Z5363 u90 90),Z798,Z798⟩,⟨(R Z1813 u107 107),(R Z7097 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u117 Z2769 117) u125 125),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R Z5699 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R Z2055 u48 48) u56 56),Z7513,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z5044 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),Z6142,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2367 62),(R Z7761 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3420⟩,⟨⟨Z684,Z5233,Z684,Z684⟩,⟨Z1603,Z6530,Z1603,Z1603⟩,Z2613,Z3672⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z7181,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2851 u53 53),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5543 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1909 117),Z7295,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z305 7),(R Z4941 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,(R Z7590 u28 28),Z2157,Z2157⟩,Z3254⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z5105 u84 84),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1464,(R Z6310 u28 28),Z1464,Z1464⟩,⟨(R u112 Z2488 112),Z7827,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3509⟩,⟨⟨(R u7 Z720 7),(R Z5279 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z6646,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4411 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z5602,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u98 98),Z7379,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z330 71),Z4985,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5810 u107 107),Z1177,Z1177⟩,⟨Z2242,Z7623,Z2242,Z2242⟩,Z3321⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5142 u84 84),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 Z1530 126),Z6406,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2509 57),Z3566⟩,⟨⟨Z772,(R (R (R Z5337 u56 56) u90 90) u120 120),Z772,Z772⟩,⟨Z1734,(R Z6963 u98 98),Z1734,Z1734⟩,(R (R Z2715 u84 84) u120 120),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4627 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5664 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2010 71),(R Z7465 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z363 71),Z5015,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6058,Z1235,Z1235⟩,⟨(R u76 Z2288 76),Z7723,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3375⟩,⟨⟨Z652,(R (R (R Z5184 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨(R u91 Z1584 91),Z6470,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2576,Z3633⟩,⟨⟨(R u112 (R u76 Z803 76) 112),(R Z5371 u90 90),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R Z1817 u107 107),Z7138,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 Z2789 62),Z3874⟩⟩,⟨⟨⟨Z267,(R Z4910 u84 84),Z267,Z267⟩,⟨Z1115,(R Z5708 u107 107),Z1115,Z1115⟩,⟨(R u112 Z2067 112),Z7518,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5055 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),Z6174,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7773 u98 98),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3428⟩,⟨⟨Z692,Z5247,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6554 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2630,Z3690⟩,⟨⟨(R u65 Z856 65),(R Z5407 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1839,(R Z7217 u28 28),Z1839,Z1839⟩,(R u117 Z2865 117),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4242 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z5553 u107 107),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1928,Z7318,Z1928,Z1928⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4946 u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1148 7),(R Z5767 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u98 98),(R Z7594 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5116 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1472 u30 30),Z6350,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2495 112),Z7844,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3521⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z6686,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2674,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4502 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z992 u28 28),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1976 u98 98),(R Z7415 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u57 Z3019 57)⟩,⟨⟨Z334,(R Z4993 u107 107),Z334,Z334⟩,⟨Z1193,(R Z5827 u109 109),Z1193,Z1193⟩,⟨Z2256,Z7668,Z2256,Z2256⟩,Z3328⟩,⟨⟨Z603,(R Z5151 u84 84),Z603,Z603⟩,⟨(R u126 Z1542 126),Z6422,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2535 121),Z3589⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1770,Z6985,Z1770,Z1770⟩,(R u117 Z2746 117),Z3835⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R Z4684 u56 56) u120 120),(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1079,Z5670,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z7470,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3117⟩,⟨⟨(R u71 Z370 71),(R Z5023 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6094,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2319,(R (R Z7744 u28 28) u98 98),Z2319,Z2319⟩,Z3382⟩,⟨⟨Z663,(R Z5197 u90 90),Z663,Z663⟩,⟨Z1589,(R Z6494 u28 28),Z1589,Z1589⟩,Z2584,Z3645⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),(R Z7149 u98 98),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u126 (R u117 Z2803 117) 126),Z3878⟩⟩,⟨⟨⟨Z286,(R Z4915 u84 84),Z286,Z286⟩,⟨Z1121,Z5716,Z1121,Z1121⟩,⟨(R Z2079 u120 120),(R Z7524 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3205 126)⟩,⟨⟨Z457,(R (R Z5064 u84 84) u107 107),Z457,Z457⟩,⟨(R u91 Z1384 91),Z6198,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z7799 u98 98),Z2401,Z2401⟩,Z3445⟩,⟨⟨Z700,(R (R Z5255 u56 56) u120 120),Z700,Z700⟩,⟨Z1646,(R Z6570 u98 98),Z1646,Z1646⟩,Z2642,Z3708⟩,⟨⟨Z873,Z5510,Z873,Z873⟩,⟨Z1861,(R (R Z7249 u28 28) u98 98),Z1861,Z1861⟩,(R Z2876 u120 120),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4154 u84 84) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R (R Z5529 u56 56) u120 120),Z882,Z882⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z7270 u98 98),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u57 Z2942 57)⟩,⟨⟨Z291,Z4926,Z291,Z291⟩,⟨Z1127,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z7562,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z473,(R (R Z5075 u84 84) u90 90),Z473,Z473⟩,⟨(R u91 Z1393 91),Z6226,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z7810 u98 98),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3470⟩,⟨⟨Z705,(R (R Z5265 u56 56) u120 120),Z705,Z705⟩,⟨Z1654,(R Z6614 u98 98),Z1654,Z1654⟩,Z2651,Z3716⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R (R Z5574 u56 56) u120 120),Z956,Z956⟩,⟨Z1949,(R Z7333 u28 28),Z1949,Z1949⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z322 71),(R Z4971 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5787 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z7608 u98 98),Z2194,Z2194⟩,(R u126 Z3294 126)⟩,⟨⟨(R u76 Z579 76),(R (R Z5129 u84 84) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,Z6374,Z1487,Z1487⟩,(R u112 Z2501 112),Z3534⟩,⟨⟨(R u71 Z745 71),(R (R Z5304 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1714,Z6710,Z1714,Z1714⟩,Z2682,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,Z5653,Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z7437,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z5003 u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1222,Z5856,Z1222,Z1222⟩,⟨(R u112 Z2279 112),(R Z7707 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3352⟩,⟨⟨Z631,(R (R Z5160 u84 84) u107 107),Z631,Z631⟩,⟨Z1562,Z6442,Z1562,Z1562⟩,(R u121 Z2547 121),Z3611⟩,⟨⟨(R u112 Z794 112),(R Z5358 u90 90),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1790 u3 3),Z7046,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u117 Z2764 117),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z5693,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,Z7499,Z2030,Z2030⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z6126,Z1296,Z1296⟩,⟨(R u62 Z2356 62),(R Z7752 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3412⟩,⟨⟨Z680,Z5224,Z680,Z680⟩,⟨Z1595,Z6518,Z1595,Z1595⟩,(R Z2610 u98 98),Z3661⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z7163,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u126 Z2818 126),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5539 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z7277,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2946 57)⟩,⟨⟨Z295,(R (R Z4934 u56 56) u120 120),Z295,Z295⟩,⟨(R u7 Z1135 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z7586,Z2140,Z2140⟩,(R Z3233 u64 64)⟩,⟨⟨Z484,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z484,Z484⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨(R u112 Z2485 112),(R Z7817 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3498⟩,⟨⟨(R u7 Z714 7),(R Z5269 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,Z6634,Z1658,Z1658⟩,Z2661,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4387 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z5595 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1960,(R Z7375 u98 98),Z1960,Z1960⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4980,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z7614,Z2210,Z2210⟩,Z3317⟩,⟨⟨(R u76 Z591 76),(R Z5138 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1497 u125 125),Z6394,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u112 Z2505 112),Z3550⟩,⟨⟨(R u71 Z751 71),(R Z5329 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6939,Z1724,Z1724⟩,Z2700,Z3789⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u117 Z1058 117),Z5658,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),(R Z7461 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u7 Z343 7),Z5010,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),Z5868,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2284 76),Z7714,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3359⟩,⟨⟨(R Z649 u109 109),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1581,Z6458,Z1581,Z1581⟩,Z2560,Z3616⟩,⟨⟨(R u112 Z799 112),(R (R Z5364 u90 90) u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1814,Z7100,Z1814,Z1814⟩,(R (R u117 Z2770 117) u125 125),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5700,Z1108,Z1108⟩,⟨Z2057,(R Z7514 u98 98),Z2057,Z2057⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z424 65),Z5046,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6158,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R Z7763 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3422⟩,⟨⟨Z686,Z5234,Z686,Z686⟩,⟨Z1606,(R (R Z6538 u28 28) u98 98),Z1606,Z1606⟩,Z2619,Z3675⟩,⟨⟨(R u65 Z851 65),(R (R Z5396 u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z7194 u98 98),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2862 117),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),Z5545,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u109 109),Z7300,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z306 7),(R Z4942 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5759 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,(R Z7591 u28 28),Z2159,Z2159⟩,Z3255⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5109 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1469 u30 30),(R Z6318 u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2489 112),Z7828,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3512⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6650,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4412 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R (R Z5605 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1972 u98 98),Z7404,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4988 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨Z2244,Z7627,Z2244,Z2244⟩,Z3325⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 Z1535 126),(R Z6410 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2521 57),Z3568⟩,⟨⟨(R Z779 u12 12),(R Z5339 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1735,Z6964,Z1735,Z1735⟩,(R Z2716 u84 84),Z3824⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R (R Z4640 u56 56) u109 109) u120 120),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1070,Z5666,Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z7466 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5018 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z6059,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z7727,Z2310,Z2310⟩,Z3376⟩,⟨⟨Z653,(R (R (R Z5190 u56 56) u84 84) u120 120),Z653,Z653⟩,⟨(R u91 Z1585 91),Z6478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2579,Z3641⟩,⟨⟨(R u112 Z804 112),(R Z5372 u90 90),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1818,(R Z7145 u98 98),Z1818,Z1818⟩,(R u62 Z2790 62),Z3875⟩⟩,⟨⟨⟨Z268,(R Z4911 u84 84),Z268,Z268⟩,⟨Z1116,(R Z5709 u109 109),Z1116,Z1116⟩,⟨Z2069,Z7519,Z2069,Z2069⟩,(R u126 Z3202 126)⟩,⟨⟨Z440,(R (R Z5057 u84 84) u90 90),Z440,Z440⟩,⟨(R u91 Z1375 91),Z6182,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2391 126),(R Z7774 u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3430⟩,⟨⟨Z693,Z5248,Z693,Z693⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6558 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2632,Z3691⟩,⟨⟨Z859,(R (R (R Z5409 u56 56) u90 90) u120 120),Z859,Z859⟩,⟨Z1849,(R Z7219 u98 98),Z1849,Z1849⟩,(R u117 Z2866 117),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4243 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),(R Z5554 u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1930,Z7320,Z1930,Z1930⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,(R Z7595 u28 28),Z2185,Z2185⟩,(R Z3260 u125 125)⟩,⟨⟨(R u76 Z573 76),(R Z5117 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1475,Z6354,Z1475,Z1475⟩,(R u112 Z2497 112),Z3522⟩,⟨⟨(R u71 Z736 71),(R Z5291 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),Z6690,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2675,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4503 u56 56) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z5638,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z7416,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4994 u109 109),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1196,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1196,Z1196⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z7689 u28 28) u98 98),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3333⟩,⟨⟨Z609,(R (R (R Z5154 u56 56) u84 84) u120 120),Z609,Z609⟩,⟨(R u126 Z1546 126),Z6426,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 (R u117 Z2538 117) 121),Z3591⟩,⟨⟨Z787,(R Z5352 u90 90),Z787,Z787⟩,⟨Z1773,(R Z6994 u28 28),Z1773,Z1773⟩,(R u117 Z2749 117),Z3854⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R Z4698 u56 56) u120 120),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1088,(R Z5674 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z7479,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3118⟩,⟨⟨(R Z386 u68 68),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6098,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2320,(R (R Z7745 u28 28) u98 98),Z2320,Z2320⟩,Z3384⟩,⟨⟨Z665,(R Z5198 u90 90),Z665,Z665⟩,⟨(R u91 Z1590 91),Z6498,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2586,Z3647⟩,⟨⟨(R u1 Z823 1),(R Z5380 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),Z7153,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u126 (R u117 Z2806 117) 126),Z3879⟩⟩,⟨⟨⟨Z287,(R (R (R Z4918 u56 56) u84 84) u120 120),Z287,Z287⟩,⟨Z1123,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1123,Z1123⟩,⟨Z2083,(R Z7529 u28 28),Z2083,Z2083⟩,(R u126 Z3206 126)⟩,⟨⟨Z459,(R Z5067 u84 84),Z459,Z459⟩,⟨(R u91 Z1386 91),(R Z6202 u98 98),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2413,(R Z7800 u98 98),Z2413,Z2413⟩,Z3446⟩,⟨⟨Z701,Z5256,Z701,Z701⟩,⟨Z1649,Z6574,Z1649,Z1649⟩,Z2645,Z3710⟩,⟨⟨Z875,Z5515,Z875,Z875⟩,⟨(R Z1865 u98 98),(R Z7265 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u57 Z2938 57),(R (R Z4110 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4159 u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5530,Z884,Z884⟩,⟨Z1871,Z7273,Z1871,Z1871⟩,(R u57 Z2943 57)⟩,⟨⟨Z292,Z4927,Z292,Z292⟩,⟨Z1128,(R Z5731 u109 109),Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z7568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3211⟩,⟨⟨(R u76 Z477 76),(R (R Z5077 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6266,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u112 Z2481 112),(R Z7812 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3471⟩,⟨⟨(R u7 Z707 7),Z5266,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z6618 u98 98),Z1655,Z1655⟩,Z2656,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z5576,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1950,Z7336,Z1950,Z1950⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z324 71),Z4973,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z7609 u98 98),Z2196,Z2196⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u76 Z582 76),(R Z5132 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1490,Z6378,Z1490,Z1490⟩,(R u112 Z2502 112),Z3545⟩,⟨⟨(R u71 Z746 71),(R (R Z5310 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,(R Z6909 u98 98),Z1717,Z1717⟩,Z2686,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4543 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R Z5654 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),(R (R Z7445 u28 28) u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5004 u109 109),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5860 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 Z2280 112),(R Z7708 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3353⟩,⟨⟨Z637,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z637,Z637⟩,⟨Z1563,Z6446,Z1563,Z1563⟩,(R u121 Z2548 121),Z3613⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1792,Z7075,Z1792,Z1792⟩,(R (R u117 Z2766 117) u125 125),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4726 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5695 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2052 u48 48),Z7501,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z418 65),(R Z5035 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6134,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R Z7753 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3413⟩,⟨⟨Z681,(R Z5227 u109 109),Z681,Z681⟩,⟨(R u91 Z1597 91),Z6522,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2611 u98 98),Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5388 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z7176,Z1832,Z1832⟩,Z2825,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4182 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5541,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z7283,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2947 57)⟩,⟨⟨Z296,(R Z4938 u90 90),Z296,Z296⟩,⟨(R u7 Z1137 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,(R Z7588 u28 28),Z2149,Z2149⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z491 u90 90),(R (R Z5086 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1459,Z6302,Z1459,Z1459⟩,⟨(R u112 Z2486 112),Z7823,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3501⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6638,Z1659,Z1659⟩,Z2663,Z3732⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4391 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z5598,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,Z7377,Z1965,Z1965⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z328 71),Z4981,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5806 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z7615,Z2212,Z2212⟩,Z3318⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5139 u84 84) u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1498 u125 125),Z6398,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u112 Z2506 112),Z3563⟩,⟨⟨Z758,(R (R Z5331 u90 90) u107 107),Z758,Z758⟩,⟨Z1726,Z6948,Z1726,Z1726⟩,(R Z2713 u120 120),Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z5660 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1997 7),(R Z7463 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z344 7),Z5011,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5872 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u112 (R u76 Z2286 76) 112),Z7715,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3372⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1582,(R Z6462 u98 98),Z1582,Z1582⟩,Z2567,Z3619⟩,⟨⟨(R u112 Z800 112),(R (R Z5365 u90 90) u109 109),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1815 u107 107),Z7121,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u117 Z2771 117) u125 125),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R (R Z5705 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u112 Z2058 112),Z7515,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5048 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),Z6162,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7764 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3425⟩,⟨⟨Z689,(R (R Z5244 u56 56) u120 120),Z689,Z689⟩,⟨Z1614,(R Z6542 u28 28),Z1614,Z1614⟩,Z2620,Z3677⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1837 4),Z7195,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2863 117),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4215,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5548 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z7309,Z1924,Z1924⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4943 u90 90) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5762 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,(R Z7592 u28 28),Z2161,Z2161⟩,Z3257⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R Z1470 u30 30),Z6322,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2490 112),Z7829,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3517⟩,⟨⟨(R u7 Z723 7),(R Z5283 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z6666,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2669,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4458 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5614 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z7409,Z1974,Z1974⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4991,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1183,Z1183⟩,⟨Z2245,Z7636,Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5146 u84 84),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1536 126),Z6414,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2522 57),Z3569⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5341 u90 90),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1736,(R Z6972 u28 28),Z1736,Z1736⟩,(R (R Z2717 u84 84) u120 120),Z3830⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z4682 u56 56) u120 120),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1076,Z5667,Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z7468,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z368 71),Z5019,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z6074,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2316,(R (R Z7741 u28 28) u98 98),Z2316,Z2316⟩,Z3378⟩,⟨⟨Z654,(R (R (R Z5191 u56 56) u84 84) u120 120),Z654,Z654⟩,⟨(R u91 Z1586 91),Z6482,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2581,Z3642⟩,⟨⟨Z811,(R (R Z5374 u90 90) u109 109),Z811,Z811⟩,⟨Z1819,(R Z7147 u98 98),Z1819,Z1819⟩,(R u62 Z2792 62),Z3876⟩⟩,⟨⟨⟨Z269,(R (R Z4912 u84 84) u107 107),Z269,Z269⟩,⟨Z1118,Z5711,Z1118,Z1118⟩,⟨(R u112 Z2071 112),Z7520,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u126 Z3203 126)⟩,⟨⟨Z446,(R Z5062 u84 84),Z446,Z446⟩,⟨(R u91 Z1378 91),Z6186,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2393 126),Z7778,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3441⟩,⟨⟨Z695,(R Z5249 u107 107),Z695,Z695⟩,⟨Z1637,(R Z6562 u28 28),Z1637,Z1637⟩,Z2634,Z3692⟩,⟨⟨Z864,(R (R (R Z5415 u56 56) u90 90) u120 120),Z864,Z864⟩,⟨Z1850,Z7220,Z1850,Z1850⟩,Z2868,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4275 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z942 u3 3) u27 27),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1931,(R Z7322 u28 28),Z1931,Z1931⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z319 71),Z4968,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5778,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u98 98),(R Z7596 u28 28),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1476,Z6358,Z1476,Z1476⟩,(R u112 Z2498 112),Z3524⟩,⟨⟨(R u71 Z739 71),(R (R Z5300 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z6694,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2676,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4504 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5640 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z7418,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4999 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1203,Z1203⟩,⟨(R Z2266 u12 12),(R Z7695 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3337⟩,⟨⟨Z620,(R Z5155 u84 84),Z620,Z620⟩,⟨(R Z1547 u90 90),Z6430,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2541 121),Z3593⟩,⟨⟨(R u112 Z788 112),(R Z5353 u90 90),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1787 u3 3),(R Z6999 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2755 117),Z3858⟩⟩,⟨⟨⟨Z194,(R (R Z4699 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1097 u30 30),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z7490,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3119⟩,⟨⟨(R u1 Z389 1),(R Z5027 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6102,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2321,(R Z7749 u28 28),Z2321,Z2321⟩,Z3385⟩,⟨⟨Z667,(R (R (R Z5205 u56 56) u90 90) u120 120),Z667,Z667⟩,⟨(R u91 Z1591 91),(R Z6502 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2590,Z3649⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1827 4),Z7154,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u126 (R u117 Z2807 117) 126),Z3880⟩⟩,⟨⟨⟨Z288,(R Z4920 u84 84),Z288,Z288⟩,⟨Z1124,(R Z5723 u107 107),Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z7537,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1389 91),Z6206,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R Z7801 u98 98),Z2415,Z2415⟩,Z3449⟩,⟨⟨Z702,Z5258,Z702,Z702⟩,⟨Z1650,Z6594,Z1650,Z1650⟩,Z2646,Z3712⟩,⟨⟨Z877,Z5522,Z877,Z877⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7267 u98 98),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u57 Z2939 57),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z5532,Z897,Z897⟩,⟨Z1873,Z7274,Z1873,Z1873⟩,(R u57 Z2944 57)⟩,⟨⟨Z293,(R Z4929 u109 109),Z293,Z293⟩,⟨Z1129,(R (R Z5740 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7578 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3231⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1427 91),Z6286,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u112 Z2482 112),(R Z7813 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3472⟩,⟨⟨(R u7 Z710 7),Z5267,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z6622 u98 98),Z1656,Z1656⟩,Z2658,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),(R (R Z5584 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1954,Z7337,Z1954,Z1954⟩,Z2965⟩,⟨⟨(R u71 Z325 71),(R (R Z4976 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5795 u107 107) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z7610 u98 98),Z2198,Z2198⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1495 u125 125),Z6386,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u112 Z2503 112),Z3546⟩,⟨⟨(R u71 Z748 71),Z5312,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,Z6920,Z1718,Z1718⟩,(R Z2691 u56 56),Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4559 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z5655 u109 109),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z7446 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z5006,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5861 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z7709 u98 98),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3355⟩,⟨⟨Z646,(R (R Z5163 u84 84) u107 107),Z646,Z646⟩,⟨(R Z1574 u27 27),Z6450,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3614⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z5361 u90 90),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1794,Z7084,Z1794,Z1794⟩,(R (R u117 Z2767 117) u125 125),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4727 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5696,Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z7512 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u65 Z421 65),Z5042,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6138 u98 98),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),(R Z7759 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3415⟩,⟨⟨Z683,(R (R Z5232 u56 56) u120 120),Z683,Z683⟩,⟨(R u91 Z1598 91),Z6526,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2612 u98 98),Z3670⟩,⟨⟨(R u65 Z847 65),(R (R Z5389 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1833 4),(R Z7180 u98 98),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R Z2848 u53 53) u56 56),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4186 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z5542 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),Z7289,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2948 57)⟩,⟨⟨Z298,(R Z4939 u90 90),Z298,Z298⟩,⟨(R u7 Z1139 7),(R Z5755 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R (R Z7589 u28 28) u98 98),Z2151,Z2151⟩,Z3245⟩,⟨⟨Z493,(R Z5102 u84 84),Z493,Z493⟩,⟨Z1461,Z6306,Z1461,Z1461⟩,⟨(R u112 Z2487 112),Z7825,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5274 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6642,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4410 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z5600 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,Z7378,Z1966,Z1966⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z329 71),(R Z4983 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,Z7616,Z2213,Z2213⟩,Z3319⟩,⟨⟨(R u76 Z595 76),(R (R Z5140 u84 84) u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1499 u125 125),Z6402,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2507,Z3564⟩,⟨⟨Z761,(R (R Z5332 u90 90) u109 109),Z761,Z761⟩,⟨Z1729,(R Z6961 u28 28),Z1729,Z1729⟩,(R (R Z2714 u84 84) u120 120),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4619 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),Z5661,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2007 71),(R Z7464 u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨(R u71 Z362 71),(R Z5013 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6050,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7716,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3373⟩,⟨⟨(R Z651 u109 109),(R Z5181 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1583,Z6466,Z1583,Z1583⟩,Z2572,Z3620⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R Z1816 u107 107),(R Z7130 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2772,Z3873⟩⟩,⟨⟨⟨Z247,(R Z4908 u84 84),Z247,Z247⟩,⟨Z1114,(R (R Z5706 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u112 Z2061 112),Z7516,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5054 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),Z6166,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7769 u98 98),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3427⟩,⟨⟨Z690,Z5245,Z690,Z690⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6546 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2623,Z3689⟩,⟨⟨(R u65 Z854 65),(R Z5406 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1838 4),Z7204,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2864 117),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4223 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5550,Z917,Z917⟩,⟨Z1925,Z7313,Z1925,Z1925⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4944 u90 90) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R Z7593 u28 28),Z2166,Z2166⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z5113 u84 84),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R Z1471 u30 30),Z6342,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2491 112),Z7843,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3519⟩,⟨⟨(R u7 Z725 7),(R Z5284 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z6682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2670,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4459 u56 56) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z5619 u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u98 98),(R Z7413 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3018⟩,⟨⟨(R u71 Z333 71),Z4992,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1187,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1187,Z1187⟩,⟨Z2250,(R Z7665 u98 98),Z2250,Z2250⟩,Z3327⟩,⟨⟨Z599,(R Z5147 u84 84),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z6418 u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2530 u53 53),Z3570⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5343 u90 90) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1765,(R Z6984 u98 98),Z1765,Z1765⟩,(R (R Z2718 u84 84) u120 120),Z3833⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4683 u56 56) u120 120),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1077,(R (R Z5669 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z7469,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z369 71),Z5020,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),Z6075,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2318,(R (R Z7743 u28 28) u98 98),Z2318,Z2318⟩,Z3380⟩,⟨⟨Z657,(R Z5196 u90 90),Z657,Z657⟩,⟨Z1588,Z6486,Z1588,Z1588⟩,Z2582,Z3644⟩,⟨⟨(R u1 Z814 1),(R Z5376 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z7148 u98 98),Z1820,Z1820⟩,(R (R Z2795 u53 53) u56 56),Z3877⟩⟩,⟨⟨⟨Z270,(R (R Z4913 u84 84) u109 109),Z270,Z270⟩,⟨Z1119,(R (R Z5714 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u112 Z2074 112),(R (R Z7523 u28 28) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u126 Z3204 126)⟩,⟨⟨Z450,(R Z5063 u84 84),Z450,Z450⟩,⟨(R u91 Z1379 91),Z6190,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2394 126),(R Z7798 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3443⟩,⟨⟨Z699,(R Z5250 u109 109),Z699,Z699⟩,⟨Z1643,(R Z6566 u28 28),Z1643,Z1643⟩,Z2635,Z3696⟩,⟨⟨Z866,(R (R (R Z5416 u56 56) u90 90) u120 120),Z866,Z866⟩,⟨Z1852,(R Z7240 u98 98),Z1852,Z1852⟩,Z2869,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4279 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1937,Z7325,Z1937,Z1937⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z320 71),Z4969,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u98 98),(R Z7605 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z576 76),(R Z5127 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1484,Z6359,Z1484,Z1484⟩,(R u112 Z2499 112),Z3528⟩,⟨⟨(R u71 Z740 71),Z5301,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1706 u98 98),Z6698,(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2680,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4515,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u53 53),(R (R Z5650 u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),Z7427,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z337 7),Z5000,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5836 u56 56) u109 109) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7698,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3341⟩,⟨⟨Z621,(R Z5156 u84 84),Z621,Z621⟩,⟨Z1553,Z6434,Z1553,Z1553⟩,(R u121 Z2542 121),Z3595⟩,⟨⟨(R u76 Z790 76),(R (R Z5354 u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1788 u3 3),Z7017,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u117 Z2758 117),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4722 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5681 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),(R Z7491 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3120⟩,⟨⟨(R u1 Z392 1),(R Z5030 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z6110,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R Z7750 u28 28),Z2348,Z2348⟩,Z3388⟩,⟨⟨(R Z677 u30 30),(R Z5206 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1592 91),Z6506,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2599,Z3651⟩,⟨⟨(R u1 Z827 1),(R (R Z5384 u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u4 Z1828 4),Z7155,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u126 Z2815 126),Z3881⟩⟩,⟨⟨⟨Z289,(R Z4921 u90 90),Z289,Z289⟩,⟨Z1125,(R Z5724 u107 107),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z7547,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z462 u12 12),(R Z5071 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1390 91),Z6218,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2435 112),(R Z7806 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3452⟩,⟨⟨Z703,(R Z5259 u107 107),Z703,Z703⟩,⟨Z1652,(R Z6602 u98 98),Z1652,Z1652⟩,Z2647,Z3713⟩,⟨⟨Z878,(R Z5523 u107 107),Z878,Z878⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z7268 u98 98),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R u57 Z2940 57),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25681 ok25681)
