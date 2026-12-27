import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085067) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 1035953265466703912) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679437) (lf 8412724213885960978504) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1071939182068793366) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900799099506311300) (lf 6346382606463792283672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1035930175722176564) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839052823) (lf 1026938371241181270) (lf 5839052823) (lf 5839052823)) (node (lf 69826438225983) (lf 8560199067492894195748) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 8855401009271242670104) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664186958) (lf 8560027915313891016712) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244331) (lf 909835988728627270) (lf 3244331) (lf 3244331))) (node (node (lf 101715631349911) (lf 900814488306286632) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 828750302298767380) (lf 131407143526599) (lf 131407143526599)) (lf 3391845))) (node (node (node (lf 1597573) (lf 900819990092513334) (lf 1597573) (lf 1597573)) (node (lf 1017911383462019235) (lf 1008900880973856812) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5302214727) (lf 8855419052257054507084) (lf 5302214727) (lf 5302214727)) (node (lf 7584211049) (lf 101165405077530) (lf 7584211049) (lf 7584211049))) (node (node (lf 95117487743109) (lf 8043555118842196099096) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 1008916274136809524) (lf 7449485359) (lf 7449485359)) (node (lf 5839167561) (lf 9150612004428334268512) (lf 5839167561) (lf 5839167561)) (node (lf 3260681) (lf 8191246172719034187814) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 1026906483658653724) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1080963974583681078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794657) (lf 1044936277747367944) (lf 794657) (lf 794657)) (node (lf 3408183) (lf 8560289153779092930622) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957989897477251082) (lf 136347495333928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 127008023044291) (lf 14362329174) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 891813891221798932) (lf 66528037642343) (lf 66528037642343)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 14228217940) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 123156845821996) (lf 56628540153895) (lf 56628540153895)) (node (lf 7584096329) (lf 963886876946251860) (lf 7584096329) (lf 7584096329)) (node (lf 1666396739890462770) (lf 891813892027105312) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 112160387203096) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 1117009263874179124) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510157849) (lf 9150666049822886068324) (lf 6510157849) (lf 6510157849)) (node (lf 3195157) (lf 130849266237482) (lf 3195157) (lf 3195157))) (node (node (lf 954846693886673028) (lf 8633895967397272535068) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550815898) (lf 8855355991966666555450) (lf 12550815898) (lf 12550815898)) (node (lf 15772442787) (lf 7305586270103599759372) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 1946329101) (lf 15301640232) (lf 1946329101) (lf 1946329101)) (node (lf 4899512329) (lf 131956697071716) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404901) (lf 6493974572352735019030) (lf 132506789404901) (lf 132506789404901)) (lf 3473785))) (node (node (node (lf 1122439) (lf 1138814) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 8043744281021662281772) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569923) (lf 8855491114249139077204) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 828753601907441700) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 8855337958876459368472) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1080989262411497524) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 6493920521460625080328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 1071953475719954480) (lf 3277089) (lf 3277089))) (node (node (lf 963870385950048390) (lf 7822320292945868685340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819284142) (lf 125357748158536) (lf 12819284142) (lf 12819284142)) (node (lf 61029942616135) (lf 7305703363693911605260) (lf 61029942616135) (lf 61029942616135)) (lf 3227993)) (node (node (lf 6375596059) (lf 1008922871206674472) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 8855355999663247949896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 8191147084731138834454) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008889885857349639)))) (node (node (node (node (lf 548869) (lf 425995) (lf 548869) (lf 548869)) (node (lf 123156108116112) (lf 125352782102568) (lf 123156108116112) (lf 123156108116112)) (node (lf 5167947789) (lf 9150593976835685220424) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090831) (lf 7010483408616565243930) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 221195) (lf 7895909108658213191704) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 14362001460) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631447) (lf 9150666042126304673878) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 828759099599880230) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403094675) (lf 8412697165899917639704) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 999910180299456586) (lf 3522861) (lf 3522861))) (node (node (lf 101715094446217) (lf 1026915279751708712) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904068) (lf 126458065109076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 8560027921910960783380) (lf 131407143297191) (lf 131407143297191)) (lf 3539301))) (node (node (node (lf 1204363) (lf 900822189115768890) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 1080958476085526572) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 8855446073854818779212) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138928) (lf 1044919782925172762) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552868493) (lf 819738698689445912) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 109959619084340) (lf 4228243495) (lf 4228243495)) (node (lf 8120967255) (lf 1035951068054077536) (lf 8120967255) (lf 8120967255)) (node (lf 3195149) (lf 101166881308714) (lf 3195149) (lf 3195149))) (node (node (lf 83418980732527781374738436) (lf 94568469331996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 116560715481146) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 909801896486141960) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 1044946171204288580) (lf 3309887) (lf 3309887))) (node (node (lf 120407060603027) (lf 963870381587218472) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486466154191170060422) (lf 128657491050586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 7305766418486741418004) (lf 62129454227529) (lf 62129454227529)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 14630469643) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360931) (lf 131952938975276) (lf 100617059360931) (lf 100617059360931)) (node (lf 12396716473472743178256) (lf 8486511196778003169364) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1859795) (lf 1071957877122252832) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 123155503644696) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 1117010363385823284) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900401952093700120) (lf 1117019159881777254) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3162391) (lf 101166881472560) (lf 3162391) (lf 3162391))) (node (node (lf 47832447000599) (lf 109961632350236) (lf 47832447000599) (lf 47832447000599)) (node (lf 434221) (lf 8412670162993851039802) (lf 434221) (lf 434221)) (node (lf 57731139018789) (lf 6493974566855176880140) (lf 57731139018789) (lf 57731139018789)) (lf 3293515)) (node (node (lf 88521223348365) (lf 16643981352) (lf 88521223348365) (lf 88521223348365)) (node (lf 860233) (lf 131956831289446) (lf 860233) (lf 860233)) (node (lf 136904835915977) (lf 7305631311597431685142) (lf 136904835915977) (lf 136904835915977)) (lf 3416479))) (node (node (node (lf 1122313) (lf 1008916276754251848) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 9150593961442522431532) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933445) (lf 1117009264277127252) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 828759099465662500) (lf 16712130775) (lf 16712130775))) (node (node (lf 139273) (lf 8412634115505134338072) (lf 139273) (lf 139273)) (node (lf 3557187621) (lf 1117019159478976564) (lf 3557187621) (lf 3557187621)) (node (lf 122060489244826) (lf 6124994647185017716744) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 8781560002974881234992) (lf 3162407) (lf 3162407))) (node (node (lf 1677910037) (lf 7896161312436369653788) (lf 1677910037) (lf 1677910037)) (node (lf 5033746499) (lf 136352864600136) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 909828289194442764) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 1318945) (lf 1080980466318344232) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 8855392028460266979400) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139978) (lf 891813891356016662) (lf 130857656139978) (lf 130857656139978)) (lf 837755301926486044)))) (node (node (node (node (lf 286739) (lf 123154362794036) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 126452293746728) (lf 2885984291) (lf 2885984291)) (node (lf 13758972044) (lf 9150639012831959007304) (lf 13758972044) (lf 13758972044)) (node (lf 131407411994831) (lf 828753601236353050) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269899) (lf 10200875032) (lf 1269899) (lf 1269899)) (node (lf 11812577444) (lf 15435874356) (lf 11812577444) (lf 11812577444)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 16644964576) (lf 101166210383910) (lf 16644964576) (lf 16644964576))) (node (node (lf 12013723795) (lf 9150593950447406153752) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 918834387998048310) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373654) (lf 7010555456314998652936) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309873) (lf 1071978769453793374) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635278484) (lf 426024) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 98531217785703672605851654) (lf 14228111444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 828759098391920660) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457383))) (node (node (node (lf 1597587) (lf 1080966174479351866) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 7822257251347178405932) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 1080976069211586636) (lf 16040714443) (lf 16040714443)) (node (lf 16175145137) (lf 828753601639006240) (lf 16175145137) (lf 16175145137))) (node (node (lf 112711552966797) (lf 963853888912785432) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1080976068271767604) (lf 12819243183) (lf 12819243183)) (node (lf 8120885273) (lf 1080987064327864416) (lf 8120885273) (lf 8120885273)) (node (lf 3326221) (lf 1071953475719790634) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8560199052099731406856) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 8781560015069509140550) (lf 3195205) (lf 3195205))) (node (node (lf 981870491076804746) (lf 12482723880) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4899528773) (lf 125359358771296) (lf 4899528773) (lf 4899528773)) (node (lf 57731139051561) (lf 8191264177221939052564) (lf 57731139051561) (lf 57731139051561)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 7896107278036934131756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 8486529211176512684116) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 891800691847757856) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 131951596797976) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 119855223881780) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909905995) (lf 1117024657439916144) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293463) (lf 1044936280431722544) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279848181766) (lf 119857237147676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 8855491099955487916090) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727093284) (lf 8191075021639542636556) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211601)) (node (node (lf 86321998758028) (lf 1117002666804314152) (lf 86321998758028) (lf 86321998758028)) (node (lf 15570903238) (lf 136355146301546) (lf 15570903238) (lf 15570903238)) (node (lf 136905372803273) (lf 828753600967917590) (lf 136905372803273) (lf 136905372803273)) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 1008922873824018516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940892388331913224) (lf 954863182198259764) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295908500) (lf 8412724221582542372950) (lf 14295908500) (lf 14295908500)) (node (lf 16577650871) (lf 855785095276511268) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 136347898544180) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 5903651732698609958920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 909831590682116158) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 8634031075386093895708) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 119860458373196) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 8560289126291302236172) (lf 131407277777123) (lf 131407277777123)) (lf 3490139)) (node (node (lf 87046200935750735069642768) (lf 1026938369496236072) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206509461699) (lf 8265105225299742343240) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139978) (lf 855766397136388118) (lf 130857656139978) (lf 130857656139978)) (lf 9328558120)))) (node (node (node (node (lf 1106053) (lf 9060728884) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 131949851967528) (lf 12013838499) (lf 12013838499)) (node (lf 647243) (lf 1117002667207360584) (lf 647243) (lf 647243)) (node (lf 1080995317913600174) (lf 1071941381091835930) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81000833945388945089052676) (lf 774702702281457688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1032244) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 1080983765792981082) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 1044936279760633894) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 774704900767809564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150548930943806783542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 101164197117960) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 1071961172301348926) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 123151745187880) (lf 1269787) (lf 1269787)) (node (lf 127007083520195) (lf 126458199326806) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 8560081965106489327636) (lf 1908841) (lf 1908841)) (lf 3391851))) (node (node (node (lf 872488965) (lf 13422362635) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 112161729380396) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998051014) (lf 8412679184486756958292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974899) (lf 8191147090228696973344) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 100065759117336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1008922871206674484) (lf 16040583343) (lf 16040583343)) (node (lf 8120868937) (lf 9150621013826612281444) (lf 8120868937) (lf 8120868937)) (node (lf 3260687) (lf 122058139484202) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 1035913683047710748) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772475619) (lf 5903633720499123699724) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 8781650089261079969866) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 14227767336) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899528713) (lf 136354475212896) (lf 4899528713) (lf 4899528713)) (node (lf 66527500509225) (lf 5903651740395191353366) (lf 66527500509225) (lf 66527500509225)) (lf 3375481))) (node (node (node (lf 73735) (lf 15704342539) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 8265096202707324796972) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 1026937271729553492) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 8560289137286418513952) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190414745734) (lf 7822320290746845429784) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 1080987063388209204) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 5534689829625983565832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 8781505959779352690736) (lf 3244315) (lf 3244315))) (node (node (lf 118209782145171) (lf 128653330300956) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732696719070564040734) (lf 116561655005256) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 127558718603428) (lf 828753600296828940) (lf 127558718603428) (lf 127558718603428)) (lf 3391829)) (node (node (lf 4228128799) (lf 1080976068271767592) (lf 4228128799) (lf 4228128799)) (node (lf 127556839325832) (lf 16644030584) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621465800) (lf 828759098526138390) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 10200743947))) (node (node (node (lf 110511187370117) (lf 1080981565829988363) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 12482723892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 206716307161192) (lf 999900283352629284) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 954846692342661144) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 116560447045686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 828750301493461000) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 111063023042628) (lf 3457321) (lf 3457321))) (node (node (lf 88520954929301) (lf 9150548916650155622428) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530236715075) (lf 128656551526476) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777095) (lf 7010438369321756573716) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 10625756950164750401552) (lf 1035951066443415592) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8634004080183119200394) (lf 8265123239698251857992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 8781505945485701529622) (lf 69826572574823) (lf 69826572574823)) (lf 123151745089543))))) (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 88521156264080) (lf 1053967664244621352) (lf 88521156264080) (lf 88521156264080)) (node (lf 5167996997) (lf 8486511190180933402696) (lf 5167996997) (lf 5167996997)) (node (lf 110620845065368920025317422) (lf 8781541974282720559126) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 900803497552822404) (lf 6715317487938654404632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020251173) (lf 13422362676) (lf 3020251173) (lf 3020251173)) (node (lf 47834326425623) (lf 9150621006130030886998) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640414) (lf 8560289139485441769508) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812111379) (lf 9150548914451132366872) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 6494001586253917896712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 999907981276201030) (lf 3260715) (lf 3260715))) (node (node (lf 101715094462601) (lf 954857684640038952) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 119860995244116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 7010483405318030360596) (lf 131407143526567) (lf 131407143526567)) (lf 3424613))) (node (node (node (lf 1204359) (lf 12482723847) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1026915279751774252) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 9150566957436944203852) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 891813891624452122) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112709673787525) (lf 8264916047727113371672) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 1035937872303685684) (lf 3154468903) (lf 3154468903)) (node (lf 8120885333) (lf 1026943868799320160) (lf 8120885333) (lf 8120885333)) (node (lf 3293449) (lf 8560289140584953397286) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 1080949679992406044) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1116992771602710582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 1071957875511640072) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 8781695118660283990078) (lf 3424567) (lf 3424567))) (node (node (lf 85232590957988797898440714) (lf 8456142888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 999900282278887444) (lf 62129454243881) (lf 62129454243881)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 14362001419) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 125355869110316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644405983100600336) (lf 8412697198885266473044) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2023651) (lf 909828290536620064) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 116558433779736) (lf 647215) (lf 647215)) (node (lf 62125695639569) (lf 116556688949300) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967193) (lf 1080989263351119972) (lf 8120967193) (lf 8120967193)) (node (lf 3227925) (lf 1071965570347876394) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 9150404801462079504412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483381) (lf 918836587021303866) (lf 483381) (lf 483381)) (node (lf 8634112179769926238370) (lf 8781325796003048243212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443)) (node (node (lf 88521223397525) (lf 15435874344) (lf 88521223397525) (lf 88521223397525)) (node (lf 7047028805) (lf 136354743648356) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 828750302432985110) (lf 136904835916005) (lf 136904835916005)) (lf 3539321))) (node (node (node (lf 1237127) (lf 954873081225707592) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 8265105209906579554348) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 1053958869493825620) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8560036937906308562980) (lf 7986798647) (lf 7986798647))) (node (node (lf 139277) (lf 9150485864056349065240) (lf 139277) (lf 139277)) (node (lf 12550824099) (lf 1117018059967332404) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 828743704423596040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293473) (lf 8191246178216592326704) (lf 3293473) (lf 3293473))) (node (node (lf 1253401) (lf 8265042150715703230492) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 126457259802696) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 8560081960708442816524) (lf 61029942616103) (lf 61029942616103)) (lf 3277145)) (node (node (lf 4228112407) (lf 1026937269984591912) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 7896161336625625464904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 8781442895090918227990) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008889888475185176)))) (node (node (node (node (lf 155655) (lf 1138740) (lf 155655) (lf 155655)) (node (lf 123156108083344) (lf 1053968763756265512) (lf 123156108083344) (lf 123156108083344)) (node (lf 1495237412451287052) (lf 1008916276150272072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 7305631313796454940698) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 352267) (lf 8264843990133075312664) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 14630469684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 118211661586583) (lf 1080981566769725526) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040049) (lf 7010555472807673069606) (lf 2040049) (lf 2040049))) (node (node (lf 12013707411) (lf 981868290106933272) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 12214845494) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 8560036922513145774088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 1044946176573243466) (lf 3178801) (lf 3178801))) (node (node (lf 101715631349897) (lf 1035922479140667432) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630279) (lf 128657088397396) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 6494001592850987663380) (lf 135805189808295) (lf 135805189808295)) (lf 3359079))) (node (node (node (lf 1335435) (lf 900822189384204346) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 94566456131628) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 16175194345) (lf 8191246166121964421146) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293049477) (lf 10200973336) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 954875276826345524) (lf 7449468967) (lf 7449468967)) (node (lf 6510272537) (lf 8855491120846208843872) (lf 6510272537) (lf 6510272537)) (node (lf 3244301) (lf 855780690384781354) (lf 3244301) (lf 3244301))) (node (node (lf 83418980840614172431630340) (lf 7822194192156302082076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136351858475160) (lf 117660227125306) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181475939) (lf 999873890375729160) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 1071967769371164740) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 1008906378532012072) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466157489772093574) (lf 131956025983066) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 8781505944386189901844) (lf 62129454227497) (lf 62129454227497)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 15033171979) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7305766425083811184672) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 117656200593460) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449786056728) (lf 9150666053121420951658) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3211543) (lf 891813893100847152) (lf 3211543) (lf 3211543))) (node (node (lf 84022336846697872777953286) (lf 112160655638556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434205) (lf 8265105217603160948794) (lf 434205) (lf 434205)) (node (lf 1603338648727339076) (lf 828750301761896460) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391821)) (node (node (lf 720662262378037388) (lf 1032232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 598025) (lf 136354877866086) (lf 598025) (lf 598025)) (node (lf 136905372803301) (lf 8781370837496880168982) (lf 136905372803301) (lf 136905372803301)) (lf 3359103))) (node (node (node (lf 40134925950981) (lf 1080973869248479239) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727649128457) (lf 8855464070661142249516) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704818709) (lf 8412697199984778100822) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 792723698934480932) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 8855355973274968883224) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 1080992560946430004) (lf 3557187605) (lf 3557187605)) (node (lf 122060489179290) (lf 6493929528659879837704) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 8781695110963702595632) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768329) (lf 8265096193911231774748) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570617411) (lf 13422805064) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 1044936278015803404) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 53328528793625) (lf 1117009263874179112) (lf 53328528793625) (lf 53328528793625)) (node (lf 120410282221763) (lf 9150539933640156676168) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973834978) (lf 999900282413105174) (lf 15973834978) (lf 15973834978)) (lf 10470088732)))) (node (node (node (node (lf 548883) (lf 126452897726516) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1080992560946429992) (lf 2886000675) (lf 2886000675)) (node (lf 13758972044) (lf 1053952272424058952) (lf 13758972044) (lf 13758972044)) (node (lf 131407411994799) (lf 101165404864538) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1663115) (lf 954846689523728408) (lf 1663115) (lf 1663115)) (node (lf 11812577420) (lf 15704342580) (lf 11812577420) (lf 11812577420)) (node (lf 1108007568553951430) (lf 9150593986731289870426) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 1008889887871205400) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 8486457137089800208438) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373646) (lf 8191147077034557440008) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375413) (lf 1071984267011932264) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 116553870114856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217821735768226848774) (lf 119861129461846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 7010555462912068419604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3228009))) (node (node (node (lf 1597603) (lf 102263910547514) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 8412553061706957799468) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 1117004866230616140) (lf 14966972615) (lf 14966972615)) (node (lf 132507124957360) (lf 828759099197227040) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6346382602072256233604) (lf 1008889885857579032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1117004865827602484) (lf 16040468655) (lf 16040468655)) (node (lf 6510256201) (lf 1117015861346893920) (lf 6510256201) (lf 6510256201)) (node (lf 3162383) (lf 104465953177642) (lf 3162383) (lf 3162383))) (node (node (lf 86321931657349) (lf 819740897712701468) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228341803) (lf 126456320278586) (lf 4228341803) (lf 4228341803)) (node (lf 15772459235) (lf 8560289124092278980616) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 8560289158177139441734) (lf 3227973) (lf 3227973))) (node (node (lf 981886983818403978) (lf 1035930175722176552) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4899528773) (lf 126458870415456) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 8781559987581718446100) (lf 66528037642313) (lf 66528037642313)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 8412634126500250615852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 8634103163766457532500) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 999887084515262496) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 136349643374616) (lf 1433735) (lf 1433735)) (node (lf 131953275027600) (lf 1026943867054456884) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 1071957878195994672) (lf 3326231) (lf 3326231))) (node (node (lf 100615582834835) (lf 123155772080156) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216672815) (lf 9150666026733141884986) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474425509) (lf 8781370831999322030092) (lf 128108474425509) (lf 128108474425509)) (lf 3244369)) (node (node (lf 87971467526284) (lf 981896874993221672) (lf 87971467526284) (lf 87971467526284)) (node (lf 13490503816) (lf 15704506474) (lf 13490503816) (lf 13490503816)) (node (lf 1117024664621465828) (lf 792716001010860054) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 1008922871206674443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 963870381587218484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295908500) (lf 8486511197877514797142) (lf 14295908500) (lf 14295908500)) (node (lf 1117028512710705334) (lf 101166076166180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805715085) (lf 8486457120597125791768) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 828747002958528520) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375401) (lf 999903583229689918) (lf 3375401) (lf 3375401))) (node (node (lf 2214797333) (lf 8855392004271011168284) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 123158993305676) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 5903633724897170210836) (lf 128108608643271) (lf 128108608643271)) (lf 3162463)) (node (node (lf 10625756950164884652056) (lf 1035945568885194792) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 129207314800843) (lf 8855401035659521736776) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7305766419586253045782) (lf 1957999) (lf 1957999)) (lf 327687)))) (node (node (node (node (lf 1138821) (lf 12214919222) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 11543150636) (lf 15235063971) (lf 15235063971)) (node (lf 647239) (lf 8412670172889455689804) (lf 647239) (lf 647239)) (node (lf 1080995317645164718) (lf 828759098794573850) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017446539126980612) (lf 94568200896536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 918844280247222324) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553853078) (lf 1117012562812010586) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 85765396955164) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 981884782781349942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 891813890416492552) (lf 794719) (lf 794719)) (node (lf 3506485) (lf 7453376422963449479230) (lf 3506485) (lf 3506485))) (node (node (lf 50031738724379) (lf 125351036878888) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 128657222615126) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 8781442893991406600212) (lf 62129454243941) (lf 62129454243941)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 13690830859) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510190665) (lf 8486466160781729382484) (lf 6510190665) (lf 6510190665)) (node (lf 811091) (lf 8781442900588476366880) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 7822239225953552613400) (lf 253969) (lf 253969)) (node (lf 1071961176731410598) (lf 1026937269984591924) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704851481) (lf 1035953267077333092) (lf 5704851481) (lf 5704851481)) (node (lf 3293455) (lf 127555697705002) (lf 3293455) (lf 3293455))) (node (node (lf 702645114753925252) (lf 1080949679992504348) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12752216242) (lf 12483280954) (lf 12752216242) (lf 12752216242)) (node (lf 15504007363) (lf 6493929530858903093260) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8781695125257353756746) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 14362001448) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528713) (lf 15033417824) (lf 4899528713) (lf 4899528713)) (node (lf 108807751488355205487820872) (lf 828747003898052630) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408249))) (node (node (node (lf 188423) (lf 16107044875) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 8412670155297269645356) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 8634112170965712289876) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 8781650066171335786528) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 7896107267041817853976) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1117015860944044084) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 891809487940780080) (lf 3178785) (lf 3178785))) (node (node (lf 819738705199775878) (lf 131951865233436) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911309487) (lf 117661166649416) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369781412) (lf 101164465340428) (lf 15369781412) (lf 15369781412)) (lf 3490133)) (node (node (lf 6375612447) (lf 1117004865827602472) (lf 6375612447) (lf 6375612447)) (node (lf 15570903176) (lf 7822338331533634011208) (lf 15570903176) (lf 15570903176)) (node (lf 1117024664621449416) (lf 7010555464011580047382) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 900803497418096664))) (node (node (node (lf 110511187435657) (lf 1117010364392734806) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 954865381221548084) (lf 1417261) (lf 1417261)) (node (lf 5839151175) (lf 1008923972731666518) (lf 5839151175) (lf 5839151175)) (node (lf 16712130793) (lf 1044936279626416164) (lf 16712130793) (lf 16712130793))) (node (node (lf 11879587985) (lf 8043744270026546003992) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 117659958689846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 6125057697579801018376) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522857) (lf 122058139484228) (lf 3522857) (lf 3522857))) (node (node (lf 84122774184073) (lf 8855446047466539712540) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505150531) (lf 131955086458956) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 8559964871516177481748) (lf 131407277777063) (lf 131407277777063)) (lf 3342687)) (node (node (lf 88521223381137) (lf 1053965465221333032) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634058124478226456714) (lf 8855419050058031251528) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856897103) (lf 891795194289618966) (lf 62129856897103) (lf 62129856897103)) (lf 123154362794024))))) (node (node (node (node (node (lf 155653) (lf 102263909990452) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 1080989262411497512) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5167996941) (lf 8634085142770878251080) (lf 5167996941) (lf 5167996941)) (node (lf 110621361574202983892762670) (lf 8781695096670051434518) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 900803498022609030) (lf 85772107743256) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 13690830900) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 1035945570495938646) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 8781695104366632828964) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812127763) (lf 963853891597418520) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 128655075131446) (lf 135802505339063) (lf 135802505339063)) (node (lf 105785658228184424664121374) (lf 828753600028393480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 1044943977549987910) (lf 3309867) (lf 3309867))) (node (node (lf 88520954912905) (lf 963864884028997672) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 8191075026037589147668) (lf 127008828350631) (lf 127008828350631)) (lf 3457381))) (node (node (node (lf 1335431) (lf 12482723851) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1035922479140732972) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 8412724216084984234060) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 999900282681540634) (lf 7584210993) (lf 7584210993))) (node (node (lf 95118293082253) (lf 9150359763266782461976) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1080973869248479284) (lf 4228243499) (lf 4228243499)) (node (lf 5839167513) (lf 8634112177562782056544) (lf 5839167513) (lf 5839167513)) (node (lf 3326217) (lf 8781650069469870669862) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 85770363011100) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297241) (lf 109963645616186) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101313184) (lf 8560145008904202862600) (lf 15101313184) (lf 15101313184)) (node (lf 3473719) (lf 1044943972181000260) (lf 3473719) (lf 3473719))) (node (node (lf 85232590957989897410068490) (lf 12214255656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7896134315035445444742) (lf 125358956118106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 1044936278552674324) (lf 66527500754985) (lf 66527500754985)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 14362435670) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 126455380754476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716463577138528272) (lf 981901275455766612) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2023635) (lf 999900283084193824) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 117657945423896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 981902372551442484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120770585) (lf 9150639029324633423974) (lf 8120770585) (lf 8120770585)) (node (lf 3277077) (lf 1044957166320730154) (lf 3277077) (lf 3277077))) (node (node (lf 954848893111279748) (lf 102265050841116) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 483373) (lf 7896161328929044070458) (lf 483373) (lf 483373)) (node (lf 1876069) (lf 693631311247785996) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 88521223397517) (lf 15704342568) (lf 88521223397517) (lf 88521223397517)) (node (lf 4899512329) (lf 15301853284) (lf 4899512329) (lf 4899512329)) (node (lf 128108608659657) (lf 7010483406417541988374) (lf 128108608659657) (lf 128108608659657)) (lf 3187075))) (node (node (node (lf 1368199) (lf 963880280480464968) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 8412724198492798189612) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 9150666041026793046100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 101166075953188) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 900803496814116888) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 125352782102580) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 8559955857719852957704) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 8781541988576371720240) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768341) (lf 8265060165114212745244) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 128656283091016) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 855785093665898508) (lf 57731273252903) (lf 57731273252903)) (lf 3293529)) (node (node (lf 6375596055) (lf 1035944469373550632) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 8265096218100487585864) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545428901930) (lf 855785094336987158) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83572212875288)))) (node (node (node (node (lf 155659) (lf 112159246352436) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 1080990361923141672) (lf 1335331) (lf 1335331)) (node (lf 1679562) (lf 8855464086054305038408) (lf 1679562) (lf 1679562)) (node (lf 132507192058063) (lf 8191075029336124031002) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 614411) (lf 8486204919017992585240) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 15033172020) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 1117010363788755030) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040033) (lf 8560081975002093977638) (lf 2040033) (lf 2040033))) (node (node (lf 14161191059) (lf 8486511163792654336024) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 8265042165009354391606) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099727) (lf 101164196904968) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 1071967774337515594) (lf 3244337) (lf 3244337))) (node (node (lf 6789122479188201341064) (lf 1080958476085461032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687899719) (lf 131955623329876) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 828753600833699860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408231))) (node (node (node (lf 1597579) (lf 918836587893719098) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 8855473095452583051340) (lf 13893198023) (lf 13893198023)) (node (lf 132507192074417) (lf 8781541976481743814682) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112710479093893) (lf 900803493190074392) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 1008918473160097844) (lf 7449600047) (lf 7449600047)) (node (lf 8120885321) (lf 9150639026026098540640) (lf 8120885321) (lf 8120885321)) (node (lf 3260685) (lf 891809487940616234) (lf 3260685) (lf 3260685))) (node (node (lf 86321931657363) (lf 8264916049926136627228) (lf 86321931657363) (lf 86321931657363)) (node (lf 136351858475160) (lf 119859250413626) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778806307) (lf 1044909887320522760) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 1044957166320730180) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1035927976698888232) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 891794094777991188) (lf 66527500738633) (lf 66527500738633)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 15301640199) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 11543756844) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1008926169741606964) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900407449651839000) (lf 1080992561886003306) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3227927) (lf 909828291610361904) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 116558702215196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 368669) (lf 1008908579568877626) (lf 368669) (lf 368669)) (node (lf 1603338648727339044) (lf 7010483400919983849484) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457357)) (node (node (lf 87971467575444) (lf 1026930672914726952) (lf 87971467575444) (lf 87971467575444)) (node (lf 7047028745) (lf 15436071014) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 6493992586751244533782) (lf 132506789388489) (lf 132506789388489)) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 1117002667811340360) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331929636) (lf 1026915281496997932) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1531270608053633044) (lf 8855419057754612645974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 7305703376888051138596) (lf 16577781975) (lf 16577781975))) (node (node (lf 270353) (lf 7896161310237346398232) (lf 270353) (lf 270353)) (node (lf 3557072917) (lf 1117024657037197364) (lf 3557072917) (lf 3557072917)) (node (lf 120410617757850) (lf 828744803935240200) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 104465953226814) (lf 3227943) (lf 3227943))) (node (node (lf 2214797335) (lf 8412670146501176623132) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 116561923440716) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 891789696731480076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987)) (node (node (lf 53328528777241) (lf 116556688949288) (lf 53328528777241) (lf 53328528777241)) (node (lf 129206375243971) (lf 954873080621727816) (lf 129206375243971) (lf 129206375243971)) (node (lf 15973834954) (lf 1044936278686892054) (lf 15973834954) (lf 15973834954)) (lf 10469212171)))) (node (node (node (node (lf 548899) (lf 126453166161972) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 128651317035048) (lf 3422904355) (lf 3422904355)) (node (lf 1679500) (lf 9150666034429723279432) (lf 1679500) (lf 1679500)) (node (lf 1080995317913796814) (lf 891797393312661530) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 1008889885857480728) (lf 1155085) (lf 1155085)) (node (lf 11611177100) (lf 16107044916) (lf 11611177100) (lf 11611177100)) (node (lf 999917328870719638) (lf 1026940570264436826) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 8855464059666025971736) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 954863185017077814) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269340878) (lf 8560081958509419560968) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391797) (lf 891817184522174526) (lf 3391797) (lf 3391797))) (node (node (lf 828750302635278472) (lf 117653515960360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 113812943986883) (lf 123159664394326) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266164902) (lf 7305703368091958116372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 13422362631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 8486340038001930223660) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 8043744303011894837332) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 792721499911225376) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 1035911484024455192) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 112158642372660) (lf 12819226791) (lf 12819226791)) (node (lf 8120967253) (lf 8634112179761805312100) (lf 8120967253) (lf 8120967253)) (node (lf 3211535) (lf 12348588074) (lf 3211535) (lf 3211535))) (node (node (lf 117108525703317) (lf 10469408796) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576115755) (lf 128655343566906) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789635) (lf 8781695088973470040072) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 8781650087062056714310) (lf 3260741) (lf 3260741))) (node (node (lf 981886983751221386) (lf 13422362664) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 40136939708425) (lf 128657893703776) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 8781650059574266019860) (lf 66528037642281) (lf 66528037642281)) (lf 3473779))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 8633995055385167888428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1071944679626932256) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 10201579544) (lf 1695879) (lf 1695879)) (node (lf 131953275011216) (lf 1035951066443415604) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558297154224275530) (lf 5682227753418909384712) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 7305766433879904206896) (lf 3162395) (lf 3162395))) (node (node (lf 118207768879251) (lf 125354795368476) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672799) (lf 1080966173606936634) (lf 69823216672799) (lf 69823216672799)) (node (lf 15571132642) (lf 828752500785184780) (lf 15571132642) (lf 15571132642)) (lf 3260753)) (node (node (lf 2214846491) (lf 1008918473160097832) (lf 2214846491) (lf 2214846491)) (node (lf 127556839325832) (lf 136355548954736) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080992019110461640) (lf 855766396733571094) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506559))) (node (node (node (lf 79791760605869320014209030) (lf 1008923970718318599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 1116992771199516724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295908500) (lf 8634085150467459645526) (lf 14295908500) (lf 14295908500)) (node (lf 2039929) (lf 891813892295540772) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 8855392002071987912728) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 693629113969360904) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408169) (lf 1071961177267748926) (lf 3408169) (lf 3408169))) (node (node (lf 1677893641) (lf 9150539909450900865052) (lf 1677893641) (lf 1677893641)) (node (lf 15235375299) (lf 125358016593996) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 6493929535256949604372) (lf 128108608643239) (lf 128108608643239)) (lf 3244383)) (node (node (lf 10625756950164884652048) (lf 119855223881768) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314768067) (lf 9150548940839411433544) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 7453340372176197894166) (lf 62129856929895) (lf 62129856929895)) (lf 109960223064104)))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 954857684640104492) (lf 12013854883) (lf 12013854883)) (node (lf 778319) (lf 8412679180088710447180) (lf 778319) (lf 778319)) (node (lf 1076488969238724782) (lf 7305703371390492999706) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017453136398098442) (lf 7822194189957278826520) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 954873077803057204) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 8486529217773582450784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 8560145025396877279270) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 10469310492) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 8486511180285328752694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 909828288926007304) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 8191246185913173721150) (lf 3522869) (lf 3522869))) (node (node (lf 85231410240267290920763402) (lf 126450682724392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127007486189767) (lf 131955757547606) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 855785094202769428) (lf 66527500755045) (lf 66527500755045)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 14227767303) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 117659287601196) (lf 125355869642884) (lf 125355869642884)) (node (lf 7583932489) (lf 8855401042256591503444) (lf 7583932489) (lf 7583932489)) (node (lf 811059) (lf 855785095008075808) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1035944469373550644) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 8855491123045232099428) (lf 8120868889) (lf 8120868889)) (node (lf 3326223) (lf 1071961172301299754) (lf 3326223) (lf 3326223))) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104466155454618) (lf 7527172404258653405242) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007331) (lf 828744804203675660) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8781695136252470034526) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 14630469672) (lf 15944730714125) (lf 15944730714125)) (node (lf 598085) (lf 126459138850916) (lf 598085) (lf 598085)) (node (lf 108807456308923179341512744) (lf 7010456384819777716246) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424633))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 9150539918246993887276) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134467) (lf 8855473099850629562452) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 8781695102167609573408) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 8265042148516679974936) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 123153758814260) (lf 12550856883) (lf 12550856883)) (node (lf 12765570287405265141786) (lf 5903624711100845686792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 999895880608284720) (lf 3211553) (lf 3211553))) (node (node (lf 963853893275631750) (lf 136349911810076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819316918) (lf 119860189937736) (lf 12819316918) (lf 12819316918)) (node (lf 15571132580) (lf 1044912086343565324) (lf 15571132580) (lf 15571132580)) (lf 3178841)) (node (node (lf 2080595991) (lf 963886874261880872) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 8043699260418551283784) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 792716002353086486) (lf 1925227) (lf 1925227)) (lf 954846692946640920))) (node (node (node (lf 684626317392527492) (lf 117657073336406) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 963872580610506804) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376054855) (lf 8486529212276024311894) (lf 6376054855) (lf 6376054855)) (node (lf 16712016057) (lf 1071957877390688292) (lf 16712016057) (lf 16712016057))) (node (node (lf 792721505079361672) (lf 8265105198911463276568) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 6493992579054663139336) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162411) (lf 127555697705028) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462613) (lf 9150593952646429409308) (lf 101715094462613) (lf 101715094462613)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 8781325800401094754324) (lf 135805324288199) (lf 135805324288199)) (lf 3514795)) (node (node (lf 123705863938201) (lf 1080987063388209192) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634058123378647646346) (lf 9150566955237920948296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856897071) (lf 999881586957123606) (lf 62129856897071) (lf 62129856897071)) (lf 11543085063))))) (node (node (node (node (node (lf 286725) (lf 1105972) (lf 286725) (lf 286725)) (node (lf 123156108116120) (lf 1117018059967332392) (lf 123156108116120) (lf 123156108116120)) (node (lf 42336231399437) (lf 8855446071655795523656) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 6493974574551758274586) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 106507) (lf 7822122132363240767512) (lf 106507) (lf 106507)) (node (lf 3288703013) (lf 14227767348) (lf 3288703013) (lf 3288703013)) (node (lf 122609976631495) (lf 9150639020528540401750) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 101166210170918) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10134659219) (lf 8265123213309972791320) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195735) (lf 7010510420318724866056) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 1071965575314260038) (lf 3326251) (lf 3326251))) (node (node (lf 101715631349909) (lf 1008900880973791272) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926681115941660810297348) (lf 125358553464916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 8781370836397368541204) (lf 135805726941383) (lf 135805726941383)) (lf 3506533))) (node (node (node (lf 1597575) (lf 12483387450) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 1053936877918650412) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 8486511192379956658252) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 1044936278955327514) (lf 7584161841) (lf 7584161841))) (node (node (lf 112710479126669) (lf 774702707247513624) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1117002666804314164) (lf 7449468971) (lf 7449468971)) (node (lf 6510272585) (lf 8855473106447699329120) (lf 6510272585) (lf 6510272585)) (node (lf 3178765) (lf 8781695105466144456742) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 774704901304713244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416630936) (lf 112162668904506) (lf 12416630936) (lf 12416630936)) (node (lf 1859683) (lf 891787497708224520) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 1071965570347876420) (lf 3277119) (lf 3277119))) (node (node (lf 102814874558611) (lf 954863182198259752) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486430125394151096454) (lf 126458467762266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 1071957876316946452) (lf 66528037642341) (lf 66528037642341)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 14630469639) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 128654404042796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716473472877395984) (lf 8412724220483030745172) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023603) (lf 1044936279357980704) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 119856968712216) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 1008923970718318644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691792315561036808216) (lf 9150666050922397696102) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3326229) (lf 855785096081817648) (lf 3326229) (lf 3326229))) (node (node (lf 1237015) (lf 7822257242551085383708) (lf 1237015) (lf 1237015)) (node (lf 483357) (lf 8265096210403906191418) (lf 483357) (lf 483357)) (node (lf 55531981545509) (lf 7010456379322219577356) (lf 55531981545509) (lf 55531981545509)) (lf 3244363)) (node (node (lf 86322065875085) (lf 16107044904) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 128658296356966) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 720658408315027478) (lf 132506789404873) (lf 132506789404873)) (lf 3219847))) (node (node (node (lf 1630343) (lf 1008916274136809479) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 8486511174787770613804) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 1080980467258097748) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1044925280483098660) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 8265060162915189489688) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 1080990361923141684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122060489244874) (lf 5903633718300100444168) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227941) (lf 8560199074089963962416) (lf 3227941) (lf 3227941))) (node (node (lf 13745439023113) (lf 8855355975473992138780) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 131954818023496) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 101164465553420) (lf 65428391780423) (lf 65428391780423)) (lf 3342681)) (node (node (lf 6375858207) (lf 1053958868151468072) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 8412670170690432434248) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 101165136642070) (lf 131407411962059) (lf 131407411962059)) (lf 85771235524636)))) (node (node (node (node (lf 548875) (lf 119855827861556) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 1117019159478976552) (lf 2617548835) (lf 2617548835)) (node (lf 13758972044) (lf 9150611991234194735176) (lf 13758972044) (lf 13758972044)) (node (lf 132507192058031) (lf 8781370839695903424538) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155211) (lf 8855139800492854706200) (lf 1155211) (lf 1155211)) (node (lf 96768634421388) (lf 15301640244) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976533143) (lf 8412724223781565628506) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974497) (lf 855785095410728998) (lf 1974497) (lf 1974497))) (node (node (lf 10403111059) (lf 8855446045267516456984) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 9150503894947532996662) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708973774) (lf 828759097586614280) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260721) (lf 1044957171689521246) (lf 3260721) (lf 3260721))) (node (node (lf 720660063086346376) (lf 94566456066088) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98530627489893313900199942) (lf 136353669906516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 8560036929110215540756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424615))) (node (node (node (lf 1335443) (lf 963872584167505978) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 8855491109851092566092) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 8560027928508030550048) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552835717) (lf 954846689523826712) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1035940071326974004) (lf 11879702695) (lf 11879702695)) (node (lf 5839069209) (lf 9150666047623862812768) (lf 5839069209) (lf 5839069209)) (node (lf 3293453) (lf 1044931877552914474) (lf 3293453) (lf 3293453))) (node (node (lf 117108257235091) (lf 8412490002516081475612) (lf 117108257235091) (lf 117108257235091)) (node (lf 16644513944) (lf 123157785346106) (lf 16644513944) (lf 16644513944)) (node (lf 7181492323) (lf 8560181037701221892104) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 1071984262045827140) (lf 3178821) (lf 3178821))) (node (node (lf 837755303000948874) (lf 1116992771199516712) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1646665) (lf 14630764634) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 8781541973183208931348) (lf 66527500738601) (lf 66527500738601)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 15301640203) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 7822320301741961707564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 1008922873220038740) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 8560145022098342395936) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 128653061865496) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 1117012562409111604) (lf 131953275027628) (lf 131953275027628)) (node (lf 1794139) (lf 1117021358905032810) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 999900284157935664) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546404981246148614) (lf 117658213859356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 8855473085556978401338) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 7305631306099873546252) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 87971467575436) (lf 1080973869248479272) (lf 87971467575436) (lf 87971467575436)) (node (lf 128106595147913) (lf 131957099724906) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 8560027923010472411158) (lf 136904835899593) (lf 136904835899593)) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 109960223506504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940888539839889416) (lf 12214255668) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1745106) (lf 9150566962934502342742) (lf 1745106) (lf 1745106)) (node (lf 16577781943) (lf 8560081973902582349860) (lf 16577781943) (lf 16577781943))) (node (node (lf 401425) (lf 8043735262827291246616) (lf 401425) (lf 401425)) (node (lf 1387137825643986964) (lf 131949851967540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 8559964864919107715080) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 891817192172601406) (lf 3309863) (lf 3309863))) (node (node (lf 1677910025) (lf 8486457122796149047324) (lf 1677910025) (lf 1677910025)) (node (lf 14161600707) (lf 117661435084876) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 8781541968785162420236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473755)) (node (node (lf 10625473221738958618640) (lf 1008923970718318632) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129207314784459) (lf 8043744296414825070664) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772434634) (lf 1071957876451164182) (lf 15772434634) (lf 15772434634)) (lf 85771236130844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128651921014836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1117024657037197352) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1080973870188331080) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796782) (lf 999883785980166170) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 80999653353768227677749252) (lf 1026904284635398168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 16643981364) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108007568553951382) (lf 1035947769519194202) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 1026904286380720152) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 8265105215404137693238) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610177982670) (lf 855785093397463048) (lf 122610177982670) (lf 122610177982670)) (node (lf 3424565) (lf 1044939574134472766) (lf 3424565) (lf 3424565))) (node (node (lf 828750302635262088) (lf 119852807651368) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 118210990497987) (lf 125358687682646) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 8191147083631627206676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342697))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 8265105231896812109908) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7305703374689027883040) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 1080947480969248792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 963886874261880884) (lf 16040452263) (lf 16040452263)) (node (lf 6510256153) (lf 8855473108646722584676) (lf 6510256153) (lf 6510256153)) (node (lf 3244303) (lf 108863999754282) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235077) (lf 1026906483658752028) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 131953878499386) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8560289160376162697290) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 13690830888) (lf 1286173) (lf 1286173)) (node (lf 598087) (lf 131956428636256) (lf 598087) (lf 598087)) (node (lf 62129453998121) (lf 8781695095570539806740) (lf 62129453998121) (lf 62129453998121)) (lf 3252619))) (node (node (node (lf 738671712145571973) (lf 15436177510) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8486322024707295297670) (lf 7896161321232462676012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 8781541979780278698016) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 7527172385566955733016) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1053965465221333044) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 5903588682303826657288) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 8560145030894435418160) (lf 3195163) (lf 3195163))) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732412989545260630046) (lf 112163608428616) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 127558718603428) (lf 8560027917512914272268) (lf 127558718603428) (lf 127558718603428)) (lf 3342673)) (node (node (lf 2214846487) (lf 1053954470104891432) (lf 2214846487) (lf 2214846487)) (node (lf 127556839325832) (lf 16107159664) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117020816129425608) (lf 1071939182068580374) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 837753102903230488))) (node (node (node (lf 110510650499205) (lf 1008923973335646294) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884532267570048622602) (lf 100064014286900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1745044) (lf 8855446079352376918102) (lf 1745044) (lf 1745044)) (node (lf 8121147497) (lf 909828290805055524) (lf 8121147497) (lf 8121147497))) (node (node (lf 10805715081) (lf 9150539907251877609496) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 112162400469046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701855) (lf 8559982879317617229832) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424553) (lf 108863999754308) (lf 3424553) (lf 3424553))) (node (node (lf 2214797321) (lf 8265105201110486532124) (lf 2214797321) (lf 2214797321)) (node (lf 1017928978064261315) (lf 126457528238156) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805726957799) (lf 828744804740546580) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)) (node (node (lf 10625756950164884619280) (lf 1026943867054456872) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8043708269824413548682) (lf 963880279876485192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 8191210135125922136086) (lf 69826572574827) (lf 69826572574827)) (lf 117656804573224)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 963864884029063212) (lf 15235080355) (lf 15235080355)) (node (lf 909391) (lf 8855401037858544992332) (lf 909391) (lf 909391)) (node (lf 1974385) (lf 855785094605422618) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 7895981166252251250712) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228259887) (lf 963880277192015924) (lf 4228259887) (lf 4228259887)) (node (lf 6510272597) (lf 8855464099248444571744) (lf 6510272597) (lf 6510272597)) (node (lf 3227913) (lf 1071947978161815590) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 954848888546983964) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1035927978309894198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338081) (lf 999900281473581064) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 8781541996272953114686) (lf 3359031) (lf 3359031))) (node (node (lf 85232590831888008332066826) (lf 131948911951912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023060679) (lf 136353804124246) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 101165002424340) (lf 57731273498665) (lf 57731273498665)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 7584096333) (lf 9150548947436481200212) (lf 7584096333) (lf 7584096333)) (node (lf 679987) (lf 101165807730720) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (node (lf 62125695688745) (lf 1080980466318344244) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967241) (lf 1053967665586847844) (lf 8120967241) (lf 8120967241)) (node (lf 3178773) (lf 108856349327402) (lf 3178773) (lf 3178773))) (node (node (lf 954848893111279762) (lf 7822239228152575868956) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12752216218) (lf 8855337977568157040698) (lf 12752216218) (lf 12752216218)) (node (lf 15772442819) (lf 675616914483101708) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 18143888187405) (lf 15033172008) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028805) (lf 128658162139236) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 8781343815899115896854) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3449251))) (node (node (node (lf 581639) (lf 1032203) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 954857687458938924) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 1035944470984310868) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 6494001601647080685604) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 8633977029991542095896) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1035953265466703924) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 6124985639985762959368) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 1044931877553078320) (lf 3244321) (lf 3244321))) (node (node (lf 963870386017198214) (lf 10470015004) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819316910) (lf 123158724870216) (lf 12819316910) (lf 12819316910)) (node (lf 1892455) (lf 828759097855049740) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 4228112411) (lf 981901273039798312) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 8265060189303468556360) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7305703369191469744150) (lf 61030076604459) (lf 61030076604459)) (lf 963853892201398296))) (node (node (node (lf 7379382255801213173892) (lf 1117015860944044039) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 1026922976333217844) (lf 3288703019) (lf 3288703019)) (node (lf 6376054807) (lf 8634103164865969160278) (lf 6376054807) (lf 6376054807)) (node (lf 136905708339384) (lf 1044925280483311652) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1204243) (lf 8412679151501408124952) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418591) (lf 828752500516749320) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 130854232637508) (lf 3195179) (lf 3195179))) (node (node (lf 88520954929289) (lf 11543085096) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042054213) (lf 13691240524) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 7010456383720266088468) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)) (node (node (lf 123705863938193) (lf 123153758814248) (lf 123705863938193) (lf 123705863938193)) (node (lf 8634058124478159274122) (lf 981894678385999944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574767) (lf 1044917583901917206) (lf 69826572574767) (lf 69826572574767)) (lf 11543830572))))))
set_option maxRecDepth 524288 in
private def p32051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a3b0c7b70ec11b9e3db86e68d871edc36146b38f8a1aca00bc7c5002d1d0e3e2879e8e5b1f143a1471d8e5a1c72384c72d0e111bee39686fa8ee31df43b8475b8efa1d6a3cbc7ad0f391e463d687908e9b1eb43a647858f5a1e12349c7cd0d251e2e3e6878a8e571cac3d147958e561e5a3bdc72b0ef51d9e39587668eaf1cac3ab47378e561cda3bcc7790f291dde3d087768ec71e843b146e18f421b82398c7c70e6119063da86408d271ebc32040178d26005a7e8c10500b63f42820c1d52081411e078804b1f913fde0328ff69fdb01847f643f781260fda05bc08f016d093e032824e87f3024c1fc43fd81260ff212bc06504ad094e032825284a30194128425580ca09521d3c067074d057e031815e82c3018c0b0407f80c201fa042c061010902d604780b48167023c05940b9811e02e20aec06302b9020603080809e8f02447a341b1812206c20d7c091035d0ea603383a88757019c1d543a580ce0e927b8c36d1ee13d7e0278f5ea08b018c0258fec82b7018c0c0815a9f83018c0bc8fc0a08705dc0f850418112040c0dc819ca07f14fc01a503d820e40ee031815aa073114c237503780c605fc0ad501f80c605fc80f503580a204ea1d6c067075940ce28985152063116c27647298ef21ca2817c04f1f0901f6026807c8dab1f1436a502d820205940a5502b84523d52814c153023108de10b8236a04f0e7c24c46ff8dfe09e2812c061009e020235cc3451289031635c80c49ec7013c7b15023879e02027eecfdd0135407e80f815aa04305fc031815d203f00747f6407d82f601f2362c7a10d8940763128444a0371ce434d50199ffa07da80bc73b0e8b1f1c3a243fb81260fea80ac2cb01b13f560628fd50299286607a901287ff024c1ff4a13941a284c3008a18a027019415780d8a0230f04221500f9fce07da806c0cd05a5402e01c809aa01301641dc83909faf1d3c22246bd8d7a03127dfc05902d605327adc51f1eb51ec634f87528d671acc06246ef8f921ec4320406f80b2096c01e806e800f05ac072825f053a001a351c51f088d001e02c86a30ef21bbc1218011000e3efa351c0590d461b447eb47278f421c9a382c7790e091cce3db87328e831cac3a04fdd9fba031235ac6b501893f1e19b80c51f8e06727adc0c5088e3d6c3594fbd842e3ef2803c69f0d55401622884f109ad400e2788ca29f5f01947d7500185620d7a139c08b04e52d4637c87c095d72bac1a18b509fff0d0c59a4ffd8d9a1b7a7fdc7570e561ac2357c7050ef21aba7fcc0f5051a0b327f0c08f01ea0a347f04ff7855e093a37cc7ad0df13fd62f985969f5f0abc7d74ff38ca619e27f8c7cf0ed71f243b547bd8f7e1ef235dc6bb01891d663e487589fdf16747aa4fb181e63ec23e5c7cd0f963e82360c6c10f8e1a727f6c0f702fe01f27f5c4370a253fa610b82329f8b09d437fc0c51f8a1bfa37ec7c50df91bb63db86ec9fcf1b7c34fc7b70d3d3dde0268f768d531f1c354470b8e160b1a7f2cf490efd3f8e2a68fb78c823edc3bf4fe180a602ca7edc08b00ba084c7ed82750dd71bac7efc7c70dfd3f7635987c50d4d1ade35b80c48e7b1edc39e4fdb842609127ecc1050e213f5e037800502951c4638880c48d9b1edc3664fd58d9a1edc35b47118d7215f40a546958d2a1c427d8c08f03923ec2364c7c50d913f4e0378fb3818a3ecc34d4fbd856a0194180824e8dd33ef43744fd183ba052a7e7c2b5063d3f362e282389f971f143744fc980c201f236bc7c70dad1ce63e287389f8f1b5c7e2c7c70d693f0e36d81f0836702440d94fc1820e056a7dfc14b00de1b247dec7c50d353eee36e8fb98f8e1b027dbc7cd0f5d3dbe0498f6e8f331f3c11ec7c90f3108d611a801f047906d6048810f03693ed6162870b818a1c2c7d9c7c50d653ec602880b29f5f085c127408380c2020a3d5c065056a085c12846998d321eaa7d6c021006608ca7d5c09103693ea621985169e97194c7a54fa7843a087c3274fa582ae0c7a7d1c0a708293e8632986869f3f1eec38ac7c90e293e7606b85149f373dcc01a4f9980a608da7cbc65f0d0d1c7e3e6871e9f2b114c7c9c13508e13e4616c824105ed1ece3d986408ed31f343b44f8f8ed21f343dc46978d2e1c8c17c47178f7e1c5a7c6c02f0062150a7c5c383002e1cbc3e286929f130fbc2064f8784320d027c2c06101f201f224dc36d09353e0e049842d06da0ffa7c0c68d0d1e176a7bfc2c70dd21f143854f7d819a144a7bdc433091e143a697c3c9076e34ba7bcc067074e19b41d24f7780c203dc0c2807e8d9f1cfc2bec7a10d9d15ce1d385730afa193a7bac0d101aa00d27b9c2190436193a7b8c067085a0e927b7c42f07fd3db607b817f04053dae21b80d89ed3190c32484969ecf199c33f4f6581ee05fc1024f6381ee01840c5807c8ee71f143b94f618bb61754333864e9ebf018407c80809ebb03ec1694f5b8f8a1d3a7acc2b30c35126e049842d07ed125624d864509293d5e1ef85e49eab19e42a68f538f761e063e487809ea30f7c26d4f4f821a045c0e64f4d8ca6164c2cb85990be63d2e33c86850f723d263e687ca9e8f045c0d84f458c9219142c9858d056e093a625cf451896128c63b4f45895212d461e4f4388ae116401a4f419e8212a42568b5e9e832d6c25f8b949e7f2e7c5dc84a716d1) (ReplayFast.packedGroup 6 0x3a441da8e92a2fb3a1c74a85df1d3545ee111854c8f531e0c3d4517984823a628bbc11b05dd45d675d8d6b05023b428b9c5c50aa9356e1448d5aa2e3024c04884eaa2df024c0478412a2db023c014801b012205040e8516b8be61a128b4c08f003600ac11c8294a2cf023c1495165811e02440e850278cda409a8b1c3511e954586295854ca2bf16d433c515d87be17828adc5ab0a9945661ef84d4a2af024c048845509d9455604782949f83006c6c1c02b046515c62b8864e9a9b033c06382d29a8f006c01582389a6f351c69b8d83037a353234bc6970fa1351e6a38e088fcf3f04413834706861f9a8a9c4f309ad40c604980912061454601c8071200e1e8a8a7c08f012207f40e74fc1811e02448a58fc103a145362f985eca297023c04881ce9aff1e4c3e84805869620126a3cd7f037e351a69bc1b9037634da8a4c2af2285451e1718340a28b022c14d86baa287085c1285141820a3f5289fd0fb07fd44f615481e70d6d394e28d85211ca544ee32d8684a27303ec06c43ab886a0eaa89bcd6b008236923e5c7cb0f7144d62958f54a267169c2a88f539ea619e21b8c45d091a0dc43275131872e00d288fc063223d44be22d90d6a25b14ac2a7512b81b244a60488340a24f18a4892c6990f8142ce859838ea2473fc426b512189961d9c352511f80ce125285fc41b077242fc1c9472b89a60f82383c72b0e0d447602a814084af162412b511b8196082a88cc5df07c506760ee81050339445e20c8fd4a09b011c82651158bd63e0a889c2b5049d443e1e2846b221e01c2888c33906b9443e36081289fab016c7ea510d8a76442e337864ea20f02a4149510581ae0334128801f010143c6087816095c710b48784ae1869e0cea4d0c7710faa1dbc3cb85f70bc218d434142d586be0ce484242cf85aa032c167499b95c2266c4d085ab15c5266e2da85a713352b86576899f0b5e2b82881d107220a0d0c8815105a20a441c1a1866915121914238849f150d44262fc85a30c51441e88291090cd22cac3228471093e2ca2882c669220a441c1a58945165604d4594849f22131a34597510794f244161a183470cd224d45448135150e127c881c68d15194406294854ca1ff15b43c5877ea1fb1e042a64fe38a523f8a87dc45b09d1051608481ae827f051400e813ea1f317dc34250f7a1ca11ba87ac45508dd43ce21b861aa1e30db41d350ef8f061e6a3a6c74d0815137627c84dca1db115423a50eb8b9a1552874c6710939439e338831ca1cb19242aa50e388a611c2870c4ef1f41437e3388157063917962fb85e4a1bb14cc2f450db87de139a86cc67102ae125a86bc1ab09d1435627984d8a1a71cc43a850d1827211d2867c5370a6a00d2866c45509cd40561649014a19707fc06c50c98a66155a863c44f09b5431604780f301b1430e00e8232a183015411c50bfa03601ca85ec6c90d4d42ee0df8096a1730a7c1ab43c7807e039c13583c700e542de29c85e8a16b00fc1da83912167406c03850b1809602d2857c4e11e8d41c604b907103e142b63468208a157116c28384e6a153065c81d50a78212070c0d746af8546084c35750a581c60114204809aa07f150481f50a38062042c08683ad0b0f16042c3864ea1430dc41b7864e9f8f022c1528fc68dff022c15283370dfd427e3c9876d09a9427622784d4a1373e1c11c509981f6080a037c20f00de1ba412150978036036284ac4330759424e20e86b2a12300e41e0840900e2401c04c508f8c1217b27e1c6c91f8542362998554a05b0134816502382f2408a845c68f05a5422603180d8a10f0cdc15286d50dfa421c0088278a10f0cdc0ef819ca10b0d7c841c36121030b741a0507f8c36186483ec5390bdd41ee2908442a0f30d941c750778c12036283ac10702c141ce0f8809920e31aa436e506f886e412218ac315061a193a7b5c2b91ed541b629985eea0d7025c09390698d861aaa833c5390b25419621983a4a0c71b540cf50618812026282fc189064d417629081f0a0b715e41d650599ee608e282bc0cb06c141562768516a0a7032c1af50518a4207d27fec51d08fe07c47fe814c9eff3dfc122504f8d663f0a7ebc6b31fad41362358128a0973e1c11950498572186a816c1891f91408e0e4820284773dcc11d50118d3e01ca805c04f1f9140261b283909fbb3cfc2f64fdb8e9e110a7dfc2b901b11abe04b86af04e93d060f086b29e7f0ae41b04d2f81ee1f360c287c9809a3f22393c3cf20490c860ae867106350c6618c864706411c0e381872706ad1f1e0438fdc8ae7019c2b947c581d24042351c41d0d451efe07d82088f6f3d0479f47b583ae40b23d9c06720451ebe0eb8fbe800f075c00347ad883640223d1c08720151e861518fda8f3f0154119479d879634ba039c05900e501c602c807080eb016403a419d81120672121c05d0485026e043809a84eb022c13a419f8112067a0d2c08903490e4602f8390812f021c04b43e3811a0f8a1c7c05f071d0e4e02f8392834302240d0424780ba091a122c05d0489053602d814c829f016c0a7415180b605420a5c05b02950f8604683e087cb02341f24099810e026204ec087013909e6045827884ef022c13b41a38112068a03ec06300f91e4e3df87b28f1f1efc3c747238f7e1c8a37bc7bf0ded1e0e3df87828e971f243a5477d8f6e)) (q (ReplayFast.packedGroup 6 0x12cc24f8a9ea49f04240a1524d896612d424f8bf4a49712cc24f88daa49312a4476494786860d2c4a347eb86961faa4a2c34b068625124acc34b12b1361628d85211ca611ac6c252478ca629de32c8a76a48b12d424f8ac8a48716bc4c85241896612d4553523f926a0d1c53c501181d24042838c0df20e13ff60ed8ffc9f8f077c7e346ff83be1bfa095c047025543fe2cd90fe99e31674678409781d6025a839c0df20e542d632d90b4a38b03a48e2474786ce1d1a8bcc5a522f144f602e913ca087039482150bf81d242fa851c435214548160479204a3b703ec10551cf8206476a8c6c043239d42ee2fb918ca0c3038c8305091808242ea26ec45109b91a8e071909085fb03b4351421d843a0bf28fec41923f9477602091dca47b166c8804257856e095a3dac05b0f691ece07c87b28f4703743d1519d8096467291dc1ab09d548e60d5923789d248d63268340a4670d0c412480186922002918c647067548be3de8678a45b06ac900522b842e093a914c2dd0635456e114915aa44f1e0c2a65225855e0952911c7810de904ae235812aa44300bc00e823885fb0bf4129521f842e094a90ec3f720d9486e3258592a433193418f4fe9809e3fa290bc15f20ea065a8cfc213233d48561a188aaa42701540a152119e163c4c2ef8ebaa41f0e04896520d8cc2195c32e8cc89d473a8c6768ea302da33e22dbc0fb0a4916a62d485b6a4171db43b887830faa153431a8686a41319bc298858ca40f03e416949cd8b6e303c2da89cc8b6f16dc2d98a069f53121c7d447a98f5218a28d4c1172351481603080f11ed542c607890b0a4070134083817b0279480622a84e8a3ff14f401a51fd86ce100c1f051fb8af246c28fcc11709ca3eaa8fbc295059d408e0799022a11710bc2718512924324848458927045224ba845c225044e24da490c919124208ac48d461781f6422c10546158c2a035c30b51f58bf21a143e887230f1e0bdc31e856ca1ff14a488085f921fd47ce1578250a3e30ef4204804501c6106c1b291f1237a1cec39e87310ea60e0c25b8442a3e30ef4204804501c61294255838321a6110a8f7c4a5095612c46265199810a020c0668021074933c632a8529233219e2373ccf10cf1025e0df8096845b1aac373822ca3db071405a51eb838a06c2839c04120e547a6267850ea3cf138c0d851e58466156a8a2c2730e0a45128f1c6450c9a0c8a8f0cf111e12177c75c51df83ca12140a640978512025a8eec1bf01be026288fc671064521ee88f887aa3b701040de8128a3ab04a436186d8a0e706fc83947db8082037c3ed51d18c9211d2003c2f5000d473e144809aa28314c42aa4243841e090a85ac5f90ad541a61db83cb1a353cce1e58f3280df096c0374f3380ce01841db83bd1a4d1f2e3e58ff29a1705b40eb81f69a1306ac8df4cf18d261ee266dc73f0e7a15f435b800d0299335e298855699ab1924321849899a7474468548778c56186a438c5db0bb2214e298855a8b2b3f2c12245918b2a190c2c847db837e1f6a40dc6530d051fee1f785e88fef02c420a47f586d20f823efc1dd22811f763ee8cdd19a606ec66d47dd8fba335c0de8cf08fbb06fc0dc8cd48fb7026483481288f3b00fc03883850e621a7200cc06700c6018400c87fb23aa12543fb84a707a61fd200cc0190cd61e7401287da8f3b19ac069806500c60c942e8c31905aa0c7a012c06700c20f4a00cc06700c2006401283d90b921f72012c06700c2009441b83b7079619f468d402580ce01843ce88368033034c064806700c2006401287df07b2173c2e8823905a619f48e747df8fbe20da3f1c36521691f7e033806500c20edc1e58d088fbb214c120881a8fb71f6c3ef91db10e11f6e3f187df0fb6476c25987dc90cb035403380630a2a3ccc28947df8fbe477443b84c110c9477625584af10d11f7e3f187db094e1f7a8edc06700c6114c24c487190e212ec25b886890e321c42608862a3b31cc41c151d78b9e08e28eac0d500ce018c28a85130cd23cce22d84989d4b05b46764ea39d4605ac0b88d769d4736040b38dc29d433ccc7518ea10ac23a92799d1d51e66158c79a51d58aca15a479e51d39e0615a478851d184b234526ccc1ab039933866cc8ce104c6362a8e7c06500c2341474482651cc1473612f825b1cd1472e2988592a393097c76551c7803e093a8e2c6a10e7e0ee41c7800900e142e60ec90b8a38719243268220a383045408581cca37f0b7419e51bd86ca0ecc1c751bb841e0aac12251b988de0502808c44320221d4a8dbc04b01e201fa8dac021004e00b401991b39e8611ca3a3c41908060f841c187330e8d46c621a83a6a35f15fc8a151ad8c2214e42c651ab819a032c30e51a989c23eaa8d3cfa7049d46961ba864ea34705e40ae51a189c6126a8cfc2a3048d05160e38144a33b03c4040519b839e074c0848faa8bcf10c42f3837507f11e5e3cb876ea3331eec3c0854aa32f114c8cac6710c9d464e0268082a32318f4177518f8a56152a7cfc671092d18e62d386390f0a153431a863d0cf23e7c17746398e321f0417786390cf14636279918d0c7618dc2f087990d05463627989a1230d45ce2989172a31714cc2f551898ce2124a8c3c4f309a946162fa852f0bc1460e0588292a0fb024c83e5181857a18a21daceff1a460ed4783517f9a0a) (ReplayFast.packedGroup 6 0x2ed425a8bd0831b1a2c3479255248a06347c191e507fe10c4931931907ba299c5d6926f1771299e1ee8ae9096a2e8c1a4865314ce2ff43dd8ff30b4a261a5fec52f089e1dac3779313218d2ba65458a8d250a13cc25a877115d21f54611418da48a4c5c9188bb924aa03547c183dd031a0fec1fe8431006600c4931926917fa49be94284f30ee21f545e58c238c02196c3414bfd984610ec5fe5231896a495406a8f83031a0fec1fe80d7006600c41b992690972128c9188bf0a48b491492a926e94970d24525531d86922902937c3dd24de0d2452084b514954c6e1a48a3ea4df2a3c9379243152d4c6654c927586922932922d255262e49140c68f8307ba0fec1fe80d706e64c645dc8bc3175a4a143b6878316fa49d49075319896a128c9188b94a48b4954922818d8fee0632922cf8307f60ff406b837326322b6c9189244a63312d42519231158d4c5e5ec84b517754c56334864ea6270664988c2d7068125760d8895d067d4c3e11289e2931f08a44c7530d803e3fda985c4f50d0524de1a68936a6131e2c3dc4fef8a5219547f7530785b2198c349530589522e02981c22913054c063258340a5ff19bc18f52fd88b6462297dc4e50c9d4be65258349152d4bde1a48a42a5eb19b41cf8492a5e70d2449451a586e64692931c5c124c6164431992091f5d4bc625184b518e14796019802123c94bbe29786010bc14bb61a48a3a925f0d2449752e38692291a970c34b25530d3450d51e586ea4792945c053016949d611489c8a46346242498361246149ce32b8ba0a4ab1a2c92a923924a549a604985cd0aaa15741ba82310069495692a868f247249a2933c5310b821552931c5310b82155a92ac68f255148de1149100a26b08a448e50e98cda1632841c2dd221921a62d7891a8fd70db421683f8831b0634841834f10d21a3c34587eb226a43a4934895d170a2e0c5c88b8f05920ae427986330b321f2a89ac68f0d1644d416e8f3f06c20b2491b51358d160d040d8803107fe10c420a868f226a48de31985cd0f6d43a67c1803121d20ffc883c0d706c10636929908310d21a3c34587eb1f06441c1a0864d0c8e192c16e82e524ca3cfc1b0814301960b2410482930c6617348ce849302c206321dacaf115d20ed45535107a10621a4347868b0fd64b847a381b125c6493c19c8031021e0ffc06b843106c210543479107226b18c47f0855ca20f0a4431985cd0aa646743279241060a49cc56d50838fd60cec19f82e503610636194818d24ea3614945495d8362420a434c68f10d121ee251897690d31fac434833f06820b8c16e836101ae0b241ff9271052121a634587eb1f0606c401882e507fe0cec06b836121d2499a431c1b106811fae04983eb07ce48dc0d687eb0d1e2574030806724c621a443d886290d33ccc434487b81260fac1f39237035a2574345887a92bb4054976822f05211fae92987eb01260f9c91b868f25de06b4272868b07d6405488392ed0522032c10c82232426082419d835b05720ca43198f730b3219444ac92590696495489a895ca5df494c34592a9a5522a32976d015006a4bae0578292a20f405488380d8a5d3024c64352e7826200d2948c60125214b9627c84d4995b03546028c879e8611ba63ac13b08e9304611489b4980b02bc20a48df982231d460284c311bd30466088cad094e321a7c7cf8f09b54b8e10481b1019a00c41ff4c6b89ea31aa970c01d03614b7e5418343164931d625f84ad18e921b6799886c906f3ccc41b487190e2157296ec6750d214b6e1a18b36a5b300c40108140a5af0d0c59752d586862ce2969c34316754b461a18b2ca59f12d45da52cd85b20bba965c1fd0a49035601380d4a59312d45d152c78332431a06ac0d507fd4b161ba83fea5871dc43ea8682a58319b424946e78a5e195437352bf89722ffa3c3c75b0f0d4af61ba8554a5774ab454b52b98b424a7c95bd25f0fa14ad622f8034a567055c24a4c07896a12e460352b1821e06c2957c4b515194ab61a5895ca557169c3145293a5262a52917d22f0f354aa625a8a96a54f4a3c54c52a5869e066419e52a38b864502950c199069e1e4c16b833ca52313e4948529f8cb617e4341529d8a56456a630d23d0c5209642b64c5b98b6318294dc66909254a66333858ca52f2f3c2fc8bc692b32564549529586962542949c34b12b54a461c68f3498b717e462d43b58c020ed2947c34b12bd4a3612082faa51722cc56384a51571329e2fb8601194d31762fb860118b9492e25b924aa51317dc3008ae6a50f12a425f8be2a50b113c8c3526f95162a1c5468a971532113c8c3865324dd494692884a1158d4a0e22f864ea50312fc54e50e988be0564874527f89e61f2a93ec34b1279499e933925906962574254894ea4f713e4779527981de3f5a92ac955024a495293bc52b205716bc815527595722b042548ab6a4e706346c284bd116549c60108238a4df3e3c33c5217a42e0652936ca8706862ca2935c5f518bd49a61a5895d096a254a933d253151a127c54452658462156a931c5cd07a949866ce8da70d02368a92fc7bd1fe549762fc913aa4b72a3492cc34b12a543be877854c981f12cc25a8c0ea267194c899487b896a127c43d52578ca63d5291fc945247d49566c0851f1b45218e7998862a4a72a1c403c34b12991fae3f58806a4a3))) (q (q (ReplayFast.packedGroup 6 0x4ddc5f184ab11b11ffe24290be80331ffc00c8a8ca6034de45f884a511b9292e0668514803300640d587ff14964c042e79372a71713045f5538987ba46129c3c4370a1d4cc622e839706ed006600c87ff1525006600c87ff1515493616089bc81ab18a49ba87a4803300643ff8a8c80330354998932b1496173c980855501220064926533194961ffc998868b15294e1621783faa7070b04314538188ba193a9bfc5f726694b1e1ee92c6a6fb0f74206537b9f721cea9bacf4914c103563ff80d526e94de625084bb11f94dde25384c111d94dd65468a8726e712cc541536f835648d2401c43f08762fa23ffd36f0ffe06ac98047ffa6de4c74525834924ea4b8c51f87ff14720f7c85d868b14911ffe3ff8803265649342aa5371864a19fa9b7d31d1496172c2e783491492110451b536d87be46129b5c5f519514da69b28a40a6cf085c2c95365858226fa9b1c7a51e922b8434453618bee197c341535f86c20cfa9adc42f07f1292e525935b152d4d762989286a6b7292c06a9355951a4d4625a8a86a6632a649978a84a50319b494052eda1d20adc1275291873e0f62943c39f21d14a061cf8592955b06640e54a4b955a292a937c1cd03a203cc05b511f82ae447a920c44f1ea11226244864ea21714c48854aad955a49028a9c44f22a5493629b853526a1490606a92ec963f2c7c45851f5896a12e425e88dc9e730354604d2ed150d2c7e25b84bb18112b6e62784bf17d92b5e62784c311f12b56160933495a30b8c19d4ac58cbe47d2560c5f71e952ab625a931c954f49bc5c24a9f8c9e21949a549a193422a9c56d84b3158126864d092412501268655084b91571237e2d28a909163244447184b311ed20662178514902f20649269287102d22b69a5833a903322c44568818916330dc62684ad17c922b625184b917e1206660484a118f1205e61f84a717d5204e32986590caa2c7a407c15d06310ed621f84411535035687a83b526624ab481c868b01aa203c23786491026173c2aa4813902622b42558a9e9027130425388b09023204456884f11595204627a84f315890ed681c83b4901f2b345638aad15ae2b7456c83df1341203640688b309622b1a406c4c3095222c21dac6910a2203549339359076a17342aa86490c9614dc29a847506820ff40988139012200d47ba80d3101e206440688171022204c30e84f30c020f7c79c43b5a4ce0354956846f08ee192422b8555075218ac56a9193065e237c9aa83b495ab14445668ac715aa2b5c56e929115414d66611840ca6af024419f5355898612a425f88daa6a7031c105914aa6a34d2c01a934f834e0d029a6c51b0a4239329a5c2e305ca00d29a4c1fb03a603c40c753478a6e08829a2cb07160a46145815343839a0744079820aa68304a47dd81f081ab43d406a533b8bee206a999c2e30a6e193a997c3df2175035606a92749fb3016c7ec4bfb887e10ec5fd4a618c022b8489d40d5a636298498e80d526760d24971932f26654cfe2e1867ea65f104c237932f08ed4cee3458a4a94c3035498e933b267e4d041a484a9207229829a0c34925c64cce51c83df26654cfe06a840ca677103493392e326764c6a99ec4f517254cee2798349147229141ef9230a5cf4b9c23a5301a602155299cc44b08dd4cde2cc9140a66b449c7f952e98b26163c21a83a481ab0354916c42f0a25035691680d526620ff4019802125d14cce85d8a48a66311bc23b8415265f071c91a49a188a213e44d084d4a65b3dcc11952e58332136a954c45125c931ae02880b2984731ac9548c2298d706345498c6b0fee063497152ad826a11da635c959031b1a2c0c64bfd89e631aa4c3c22b0452261a0c6d2a91846063454b8bfd0fee06345254cad8cde14f43274bfd831a4ab24a8c4f909e631e20c6c18d255225441fe837308dd25469548cad005e00cc1ff80d712a21fdc4ae4951a55232b40c6895117fa0b8c54c803307fe10c406b8f83082a4cb4998932f15214cc623a81c7228d4cbe9949244a65b0f74934834f08ee071c19f53298c9219149944cad831a4aa4996809319594cb60c692a901aa2ff4974932b815a10525fec95117f948be114898a92a34aa44a88c2387fa008401980d525d206324a8c95125520d2c61187f70d1e48ba92fc5ad136948be92f8f8307ba49d4917932b25e6171c1e8532b897e4c5e1a48a36a5e70d24522525f8a562eec3299316984714ac979895e92a31a3c1a592a912a21fdc97b83dd24ce49d498d931d09e60d249188a4492a325444aa895f12a613cc9338957184624743e885a524bd4ca6125859698e313e46385327a4422572992c64b06754c8e11389a2a64319b4327531f844a27da98bd02b137d4bce32992f2a60b0b741ad833aa5e740ac48e52a9a1ea0632952c05508e94a16279876d0fa24354533d2a51f4106360c68a67171549a630092ef0f3244ea533c68b14cd495616e866b0c9d299e3478a66a48b0d8419d522f8ca6167491792ee94cf0634922925524d2299a937c4bf16b149a60c6925306921fdc51d50839ea6463a533cf8307ba0fec1fe80d7086200cc1b9837517062e445c78b8509e648c45c4908314ce19b49825245831a2a1a918d2ef0f32308a574cae917f94796115822912fd2ff6954893495d30d2c979492f869624ba533c24f0b2d0636345868f031a) (ReplayFast.packedGroup 6 0x12cc47644af832e12ba477c1971d46241c6c288ee91f714cc2f585ef086203241fb83730aaa44342ad8223004e23ec04983dd0be61a343158b1b05ae27d414682b305a6432c0e981cf023606645d685b709de2f6426c876d0ee21c5c3ea82ef0d06197c53a49f5819223ec29985ef0bd610c41fb83730aaa44343468b1b0c8e009c24d809307ba0a4c05285f313ea0cfc0cc8bad17b2448c584865f173e124c27786831fe21362064c5330bde024c2f580b124ca460c1f68295056618bc11782d3019203ec01a81a7039d23ee29985eb0bde10c404983dd0be60fdc01383730ab615541118599221a4f843478b1b05ae23ec14682b31eb20b4c86585c503a6073c08d819908de16dc2778c97188a13643b687170f7a0bbc53b8678992f4adc40d4c45a57e311247dc5330bd617bc21883f706e6155488693e10cea0ca401880270936024c1ee8293014a11bc47d4b1b9e7e0cea47dc59911f627d419f8199038a036430988130cf21eec3b5852509de13624fac2b91ed6432c29248fb8d1e166447d861301b123ee2f98813209219e419d833f0f720b5c32381c5038e3d2438f88fb0322051c878849309de206c58d89f5251a325a47dd3d911f5443601382dd221a0cec1ad9049225618b40528292a7c314cc2f585550c564b72257c4af27c612ec2508904895f310447c84af17d92fd69f08b8e97d72fd42518bf5097a231247dcbeb094612f447d53e397ee12944724c3580321a3c61a53df89f24d429e1cae121f130d69c793c327be14ac5268a1b0ca640ac4bf4bf5970212c44614beb91de12c461a48e397d6238c25d84a517e94f865cf84a511a54f7e98c827f06922a5252bc5af1319294625c84c511d9293e52784b909462942527ca57095a293a9eecb59095a2e029ead0f527a94f6e336858e97d730fc47b84af17d5238e47184a112054f6681d8498831b4e140c653d78ca6195c64553d588de11dc22b8415081a07247b78524a7a706ac27653d18c8a11ba896d12d1ea1273e29585e08b5b16b42d785a7139d4f3e1588360a79b1a3c00c53cb8cde163a9e4c5af138d4f1e2919372a60708ac98153c58a0e44ba9e1d3bf25f12c6632e865f16310276354809ca7831d143a853bf8d1a0062891c65d09f211448918682a77b033428b47978f2e3d4261cc4a918714eee326846ea77319b432791ff8a7647fa9dbc4a318f54ed60d5833c912b12f444a53b389f2299a9cac4b11225006600c8a2aa6a3169c95b933a803300642549351272a0d2481c8a3ca7630d244bf427f8bee09fa9d7c44f14cf1eec3dc876b1e92299c26b53518032130c9a893ad1f2a22aa9d6c4a915114d469a88018a75706ac1a053a987be4a12988c5c72621297e52f834915851e4e16c865f0f254e9e1cf83d0a74b117429d9320a7471174886526f89e6454c7f88f9685073fec221427f8b4e09fc3d38781047a4584141926ea28b0a6c8a253a18b3a16bc4fc53959456302425a801980324be29b5c4bd094623f2896d38d22594d8e4788c37095e2f92991ca6506922b4a989c0c50eee140a988c39f0b214b8e16e833aa1df197422884f922461a1a056c0ad03a528ae98e8a8c8033006498e8a2a994f329c9b58cb0945700645464a278bee16ac341898f9fca4582344c68906924c8a344c98f1455006600c92f70d161a2499e4865a5c6289a344d31900321a2c344866910ca43bc7ca931b2622291c50d93a1147617dc227931326c619fc2e4823523ca185473e53638a560c948f28a2d22c2197c16c8fb6a62716ac4bf5311a00a13cc2fb8349262209fc3d293631e920b749b08a6ea62316ac4c850ef8d1243bc44d9039096e28ea877d00510ca1a2498c931109e60a1c29585f721de0d2453782dd26c609fc2d58349132143be22784f30cbe4d843e7876b0dde4c4c8a9500586922a4a143d039181109fe295862904fe0a1c877926e8d131a240cc868b10ca4c64802933da7462a52802d33d272a28f451f9005148d4e5699e931106922a2454990058cba40142fb92c2a6230d245454c6d89e613d46364a738d6a1d148fe4689a72a4204432931914e61a2c344834f067a0b5c99e8349145a28f45248a3f148e197c9d2468990ca4c64539868b27464b8c99e852b0bee1a243e8834105ae0d245168a3d147e197c228879294e74204408868b26220d3c19e82d714e62a2c5498a6f152a2a249d2c52b26c211446bf531190224c445494a738cba197c53953118a562a2c5378a890cbe3e5c22887cf26221bba9afc4f309ea23ea99ec4f3267949be29585e290cb06ac43293a50cd244bc22d850d09da0d043f583f905ba0b94010935f24de40e40658141016e073c0bc8498a74b06ac91a936f8356435c54fc81909d921960d58a9f274a4dbc3349031225e116c43284ed06820fac9a553a5826602b40e8536f835648d49d24a9f83564d4c9b784ed21ae4e941a083eb0cd2192c9a18a9f00a210529d2c1ab09da435c1f38514a7470d2452453a1947612cc51b539f8a5e198c2fa939d848215b20bec17d030207329cdc01f005e05029ccd0c7272f1e5c2f0539580324bde97b8a8ea7274c5c541539181ee021298dd31b15154e3e9718a92a71b1da43bf5379a1420eb29bbc7870aa11dbe24b84990866144a3a6c74d0edd4dce0e681cf00a2050279cc2b7234d006600c8f38a17f)) (q (ReplayFast.packedGroup 6 0x79423f9362a87f109c8de543d883612048de543b88420da41c754398a3a076c8215437821e479a887c03b221d50d61b283b3217b11ac1c147b5a3ba42f43da54338cea0cbaa18c733070950be29c85eaa85b3bd42b48eee8bd30f742f4542b81ca07bc7f38070a85313cc9d751258b4e4aac8928678a84f34142b48d1aa84b088c1484c618a521f3c3e887d30f021e3c34c8c60a3a347442ad5423a64a17aa8a2c5f90caa461429785e3266a108c2b6821322892b562da8ad4a28b03bc8a254218c5e0a5aa0fc5891fe143fe32d90fe812f010404b51c588364712859c16521654636070918ca123037c84851a3820e468a388c05b0e21336e02d8cdaa83b11ac1c350b383ae4d8a3d7c3c1007e01c21dcc16b238a0ee42be87af0026001485947df81121f7aa0dc04f1f3550663c08550a82f0acc89c541589e63e5aa09c091012613b2a08c1590932494424b540f82b20c7a76bce9d1dad50360a9831ea8170244067908526ad4fe69a58035025a069c22f93f8a81303c405b54078c96190c18e54058cde164aa01d165026a4d4a649c537045e155a58fc2e11f5525464a88b1f1925470681891c0a8033a3c12d8d16a7ff19c49fec15709314fee01a81a7067d4fe60aa8118a7030b74799520d8ce24e02477d20d11dd4fde34787b6a7bb4f7425184b916b54fd628390faa7e739ec6b582851d751ede60c846f08a61eda5a1c34316854fc630385eaa7df1a0473852838cda4a0a9f6c13300ad356e7548d5b1cc94fae7768efb0d023bfa9f4ce9d23294f9e1a18b2aa7cb14d42aa486d835221b28cac45b23294f8e81984ea859b035c16653e1856617aa166c0cd059941860229060a78f192c2aa538b821e40ea861c02f21854dc64f0824118914d8e080814ca6bf177c13a530186e60fda973c15d063d4b56324855a804714cc01152d382ae3ccc87392bf856a094295bc1c5038e065a946c2b90c39494621983a6a49712143ef51cd87d61032190c3210631470601a912b88c606a4895935b09d944ae27384e907f206a47ba51238cde3a74327510d807601c27e3c1031f8d26c64d889a496372c6c67f91cd1cc142fe18f8fa58226193a76bc67125053a7616f8e9c96373e9458d4023804617aa74ec2e10069349676b8d2504be3a724d8c35113613fc615b825098df31bc46c84c317c931be25e84b511b92ce659c8351161131362908e3c963f13d463748b1963e22c49c58c4c800f37ac74b8ecf1a3e3bcc0038e449f4b099412c8d0497eb2fac5fa4f4d9a423b4412f8e98982f19c422f82e10c9d2f767a192e68ce719cc4c84adb982e2f7456d4f338ce23e92751c0b1082136160ab8318988b193418d4c19954e2da45c784b317712a9e55384b9096a2d7a60bcc1918d212cc6594bdd897212d46054b53a6024d8a483d35f120e13e447e4b4da49642fa485c90b09e2241258dce89239a343a58cd2d5152d2b660fe869095632ca41a88af8954b2eb42798bb894ef305c21d8c3090ef4b4c54c47238e461f42414c10b021a193a410c65316310e36066820a85cf0b8418d40d383f60362033c0671d12098c68740278cd64dc2011c5330aaa008c148862d1041008e01180272546499c34840278a6617bc2188877046208bc01185330bde10c404980d30c160acc15b82b9004e0fd401a86910352118c2e7867b09d247ec327851502221262013d1830a6617bc06483f70a2600c41b98fab004e14cc2f79183093603242ee86910b9e0b9c33e918908de20a41c68a7718da13cc2574a779de63c0c74b8e251d723b3c02f841b01de084c37f438d96be2e8c5d98b9509f20e347814829905229d65b584b3172120a61a18b4c85cf462423782e7076a2ae49288aa085cf2b6455284b3157d009e11782e70c9e19ec34840238a66155429985ef08621a3c41080c9105208c411780230c3645cc049802707ea20dc865803501b206a405281ce804f024c1fb802710df432c06c80a5233521b623184e8804714cc2f784310d1e20840648829004608c4117868d01a6032c30982b705721764437886c93eb2a2c27c8a8891f70cbc40748ef8caa3212437c09307ea00d40d4846309d2141c29183ad039a0f4c0968fc890db126c1fb803106e63eac237886d06320cbc0fe81cd205a0f4a436c86d02ae4f1c8c4486d8a2e4b2c0ae48298162460c1f782b305a607fc8cd4821852a0a4405282b305a5008e064868d0a6617bc117823100461552389c34316a519ce1a189b080cf09841358d0480cb29bc1a88a7880471a3c21880930a661c4c1fa80230c8a118c01a806500ce034c799861b0b8a21b4437882110520d447a6402387ea10c404985330ce6184c2bb864f05ce470401190ca8ce71a3c21880930c36034c01a81a909d2141c29186732382193a389c59904461a3c21885f30a66126c1fb803106e60b9c32786510aee186c2ec80cb1f560f4c7e481fd0a4a0734277811b11de1c4c1a182ef05b22bca389c7130e3a3d243e186830cf22f62477ca97192e2a62064c5330bd603240d5833f05724212064c5330bd6155431580c891db2ac421d8aa4895f11045fd8bdc819323ec29985eb0bde10c406483f706e615548868021093617cc58d86910c8e4a8c2e7867d0c363d64824846f01960a4c19f80810a2606640e281c70926065c87888ef095e448c75188db11fa) (q (ReplayFast.packedGroup 6 0x34f66dd81bb1a79399e7338eaf050a39ba733c2890502399a849c0ed212544661b39118aa07185430d84310bdd54061f490b6a9ff063c19354fd8196093aa7dc4a9096a2e02a7ccfaf052953067d38250a20b020488294c0a9eb106c0eb816d076e1204a7a800f1a4153d60b683b729e953de21882b329b553d60eb848119b5402620d83b1201153ce299855aa63f10bc98f54f18b0a162c32754ef83b63d6aa76c2df265232b2a75c41f055a1adaa74c0e502ee01c29afc2a726bd336e66d838ea9cf013c11c853128b553963678150a9c712141c954e1886a0eb2a6fc0fb211149e620c836707c53e9631292788dd304447d240738dd201ca7adc41d1eb553761e7857f220a0e9aa6dc06101f20362a6cc1d9053e1acaa6bc08b054a1ada30bc2b10c2d52063b384caa61b03bc3138446a38f471c0404707a61a0202301c2a704ea1c1c30151f5885e52022bbc4e31f0515c62bb857098df02940e948b1916231bc8fa84c5097e23c2a6ac4bd0986311aa69cbb1096a2e1aa68d4cb068a29e2a67cb0106a22cc2a66c487091a3e9a59cccf902de370a52ccb3917b1249e57f8351165d22960b7817502ee35ca44eca591149226674e90e69103220444c892b0246249a44cc11f02422872440c89d1102049444c539788a24e5aa65c349068628ba45ed215117953260b58150a98f10d4a0f858900660eb2a62c1d709020542a61c41b0a420edc22354c180420e9aa59c08b296552fe00f80b4a97b0724a55515181ba4542a55c0510285513e2018fd50bbe1d443a283e29fab100ca2749b3933a0d0c4d94c8381d20f2c22387b100e127ce64185af13e53d367fd84449b1f452414a4d8b865e439a690cfd519b633ee009838e99cb339473d8e9904b63482672cce504c6097467f4ce59cc209a4682488d911a25bc091893899c3019c7a64cd399c2334c672825f1b1d337e08a81ae99a7362c1308cde84cf334c13394ab19f6334c13394ab19f952ee23583b311b1340e4c891e51381099e669826704d209746814cfb84c233ea413d4b92816209aa5cc343101552de06780c7011e0b4c14954b5a8b60f6a9cbc3df272e13529f1c0d1012602449f154b3854a1c426c5c26304d6362aa58c093216d52be323864b0b1952b683f85eca957098c13582691cbd52a61498232a437191c90d54a781a2024c048868d27c552960489080a9470d849ab54a1812617baa4fc1bb03e152762fb8ad4a9370ac406c54998a6600c417285eb20da0d0421881ad07ed525e049906ca92b0a4414a949381ea02d2a48c537045e156a45dc381231d22a62189048910722a445d81251105523e1cd8498a63f138c2874ad3a026163a532c101029d26664cc8ad3044e28824c3c987263e2992a46c6df20b9522e39c875ca037406ca1d54898e5e0e1a7dbcfb70a95091614e8244a90f1aa48ee54858e721cba9b1c1e326c51ebe07487ae99434ac41a04c0f98ae303c6504c01897252125f3cc01181e2f9aa42c4bf188d2fa65f385a717d150d662484c311e5243625a84bd1219242e0239434920f241c4858912931f263c87c539d8cc64e72a41c10923cd509615e9424a9030dcc26f83fea8ff20a401a547d863e42fc8cb815ca82f03dc1024ed79dae00d291dc437282d398e1f7923a9a03116c9804cd39cc6334c6804e639cc6097c12d8e6e9cc7398c1328e8ca8f7106c20f8ee483eb147c0fa40c580b2039c14d80c4a8f313cc40d53418202075c9a054098096502252ac407050a29528acc45122b151de19281570325178e2fb85e2a5f74bec1a05475867e0cec325811523ce17baa39c43728dd4fc629c93f08e1b1bb438682c4a8e3181c85b532d9dde15947474c458c8a3112889cbcd16660d445815067842e0c448894cb981ba01ca507ca0f1cf63b4412c8e98941f283c133825d1d11283e73482611cc1283630c90670c35281e1d9846b12c128065008cb9140e285c2cd8a0e94034cb45068a050b422802506c59d0b4e2832996c5a50b5e16d465b4cc1809e4cb265cd4711982168c65c54718b3e16ac663422d8b623302021c043051208b48c6546f85721862387c6e10e1d3a960bb8ea4a8db0c247d3546b820a0532a34cf732181519e082819ea8cb133c0d84dbd83b236f2a31c481098d518601c80708227044c0b04d45811602246a2545f83ae40640a5545d8e6e1ac2a2dc04f0aaa08e282ec0ed20b948ae915804f01963f22a2cc0f9055e0b4aa2bc10f02b946ee026814098a303dc1054795993a314425a8cb88de310b41b683ac8b7b158c8dd86f10f2a16f2a2ac4f5118a07b44a7507b856640347ac4605876e41ea215c42b0c09514e1f784eca8a3055c0ca544f88321112a26c6690cfd512e32484e909da0dd49ad4d7f9afe1a1a534c42f07ed29763268647092d296652c88a3096a2272452ca5d14d212dc4524a59898612f452c51458bee420c20189ce9fcb19bc29c858e8e070fd4273433588be1262199d25d1fca48f2139c5f70ca614bc7f98f4b192e2b543dd87c103ce08f43c885e30ad6017c1999144842b0cd410a870304e53ed6077841d1f6950962958785284a1532031c063067e043c01a544989a63842a23c5690ac63c1280ec7810eb21544176846c8d2f197c34b8f968e9303bc80e47058e0a1d22a22c1c70361510e10e83ad26f200cc1848252a883) (ReplayFast.packedGroup 6 0x12046ec4f318836107c20c8f30ab1753d47725055a0aa1492ac4cb9d09462e32ac3c9b9094626ea9e4cbc127922f52ac2c41f0c4a111aa59c1e32965560e0bd9581820e0572abfc04f047155f610b804f00c24d5c45693e5047155ee2e7908caaf304349095545a426156a704c5ef086217aa657c05304713226aa28a849897312c6578c89093e31926e2c213054609d26dec5410bd536e66dc81dd03ae078c7044db99b7207540ef8dc49b7336f46dc4dbfaaf2372c0ea8dbeaaf307740eb8e0eaaef173ca264cab994e32aaabac5c5241153760d693db88c60462882c3cf29ba15fc0199105019609427a0cf6927b5337e0448f40994711fca354add8672337a563cadd09f22b1a638cc711945556e27984f117ed3aee61190cc94ab3c2c6b58ebb1dfa39ec9088a54a9fb556c7b4547fa9fa0202a23c061009a51fa565c45b092d2b0e78994471d3122de56584a31585223e49d888f024a22da7d2c41f1f4941ae08181bd20d555ce367946a9993022c14d86b6935f26ac4d784b5134d33166628cc8a02f1fd480b943aaae31734aac556f88fa11fc6f9556d8c8e192c2c7556b88b204ea96ad2d508dd40a61709028a8a3150411052d382ae0644a28802f08be042c81392d2aad303dc81255678b4a26e2ab2c3290321558e08d90e299b305b466c5559aab21552ab0c0310042050aaafc64b0c9255760ac81189f9f19c47e7545182ae0644a28804d0285497e92f85af0b722d8292fd25f1381556e9288cd4aab3433caabc2310ab95206a4086d29f9f126444cd513056a4862387c0cf1d3a2262162c1d901d60b1438781f6913319c47e78898aaab04648ff555381be026aaa8c2d3051d553e7a4913aaa9b192c18e554b9d8e189477a554985fe1262aa3cb890c022e2aaa2c34b1295550e0aa8cd4aa830aa41528e86aa7f0cbc18e553d8c8e1262a67d4cf178954ee08881608ccb20843328b229937254464d5539825e04dc01a549f83aa527a5a9c65b16a53f9e01f8fe6a9c7109ca7154f581da53d2a62c16d298953260eb94c8a98703b4a61530b8cba4c2a062c08b01891d2620f874891df00bc47747f588421fd293cc40324f146f620d91bc8e0f03e438354f7812653daa68c27b29a128660478a18a8c30374a30553782f640f265cc039197151060bf8c50a87f05a4a20541b88fa50fa471c67511c5488e0e49222a497070c9244d45810e3512895c061283542fe213924a995b0b8485f48ef803a44aa471c65311dd236e46d88e297ff0b7c6564bef97de2ffc27a8bf8aa6b08d411051ed81e647b27cdc0551f35527e06f949ea8d70774a35553384a6094417882990e2154c621184030a3e47f49e087c4aa5f138c7b74ffd82da3ff290cc645243154b6306839d24c5349e1db83bd0796349a5fdc6430c962feaa95c139026247faa94c2b504a9549e6ab8296a5d74bac9a542478556091aa92c0a501f9548e16e864e83d707ac3e3552184960882893c5f918c24a7a668c1fd0399333e8938678999714a49ce4cc78b923d9a662ccc5198e18046654cc58bee17e46624cc9999233442fa8cce8e1b0b7466f40e184b20a24070870caa3f19b424c4be3831602125a9c52f0c0215b2528c53321d64fda46dc8db095a294246dc8db096212f45f148db91b2128c46d4b4d969a2d4a7e2c08b1f894c862989320a73f126408393d88f2f168c9cf431d863a0c7c15a94c082d738c46e8816b1a0917861ef87970bc15476235915ea8df116c86d516b87161262740c0450706517404c4dcf8a4e18d48b585ea9aaf0a4c11a4b55a07e17ba576cd891c5e355c6e78e81080a1ed2389c71315d92bbe577834316a94b6615c81cf06be06ac7f592d90d1e41ba96cc2b9039e0d7c0d58f3f086e145c0e982dd28de14e48cb85ef082a4b621dcc41b07714ff60eb81f0a5b319c498091a107ee4ff496c546f8572073c1af81ab1fd610dc347946ea26305cc82e511982e64132494cf9f2312056489846b98d7224a2212c42522312af604a82811ab523ce85083a4916b2a6c1c08a9c911b22344798121024a22d2479c8f3023e2af205ec4c70eba1d8439c86df071e030405e81f0a917109c28e847d071e522c2634fe7878a50e47f394e89f7705cc82e8fbb2099546e081910e8e57108c3955519839e01440e6551780aa014c0e855158a161492a1ad4990192218a9b5d28d0675492608481b0a44703cc610c05101692fee85083a8895f12bc5fd8c209967254465951ef8b4e3d2a8e5c04f010546469f88f82a2bf1e0438a91910a992d462da915f16a209ba83bc60b20ed399e1c0854a9ac714c42e285589abb194c5d74c99a4464582648c055009e064a61bc39f239508061008524957f00c4010813a92772afc090812312752afe4b9811f157d24468f78911097a130c61b490d921a50d2645c093085e036261fce671ac6355c13e8d5c922347bc63c91ef096e30fa481c4f1191523de6488c6d193123c6478891111ee127c4814b1f85ba2c7a671cce31aee05d46764ce382de05a467148f1a4924dac4785249896a4922a89c6450c9a0c72752cff10bd52ce67528b38a76711449d9551185f211fc7cb52c78c86191c2f792c70681543e1ee8ea2aa1b16bc4f7550ba85e0a442f99180aa130c141b0550787de17baa82c64b0c860c6aa22c41d03ce1aca6ddc1092889))))) (q (q (q (ReplayFast.packedGroup 6 0x85caba921f257e35da184ccc51956329c5a78ca4858f0d1c41942c58e82506a10ec4290725001610b8b511fe2487c027825101963f2411c918b0a8a058c17892bf23e60c5c1d782c70612120421486d10b9e1734662821d06ca41e439d873f0e7a1cc42be87531be6053c0a880050176078c1c38d93096a561210ecb51009e085c12880cb1f9208e436885cd0b9e16641638309062e0b147f8918b02c647cc1d78069198a238c240838b243e0bc410b8ff1257e051c02d8223043a544c23986231d92367c0f1867714c90c2616382c516a2487c027821704a2032c7e4816305e24afc8f983170d2a0c248828edb1e2a36b475f841f01de0404a594695858e0b145a8921f009e085c12880cb1f9208e40b182f1062e051c03486951fa21b442cc91050b9e173410b8ff1243e08e48c58cc511c6094406592bf044608fc10e81911af607f47118aeb0e1a0cea10ec23f043a19e43e086f91b822d3c19d89b28da30b1418446958da61d5c3658731058e0b1410b8b511fe2013c12880cb1f9208e48c5854502c6035c95f91f3062e0ebc18491050d2a3b546d480ef0c4a1d246f98fd508020d8c1fc8f1a86132d4490f821704a2035c95f8317028e35dc1e8821d06124de234ac545075e44142e785cd198a078c3658fb90e621b3402d841f0cee3654756810108d6011ca6b904d0712038c0db84012162358233bc6d30eae1b3407786252b0a53ac2548878858f085c5a88ff1243e013c12880cb1f9208e48c5854502c60a6406b82f1257e47cc18b83af058e441433b8ee51b5e3c7c7618f2701de0404235804703c652cc0a58f310d961cc46f9838906c610041fc467789021a5433b8f191dc23b040f180ef0116106c690469594ca05440f18daa8cef1b4c3a0943c858f0b1410b8b511fe2487c027825101963f2411c918b0a8a058c06b80cf05e24afc8f98317028e0ebc030957d004e35dc7b1821d28b619248678473288603fc08c82c71b363b84772846b09022d141a18ab6858f0b1c6d78f271cae11ac0758677171d0b1e240814f0d961b4c398874128760b1c72a80eb173e19dea7d945e858f0d94a0d8df31b6636d427192c4858b085c5a88ff1243e013c12880cb1f9208e48c581630532033c17892bf23e60c5c0a38223047e01a40308479046609ec6e1838b0e4e55f40138d7728b655643e18f630a4e557c7b480ff0aee053c36586d10e8a1a5433b82c5058e3b6471d8eb11dd2078c076808b083254ca163c0ef0c4e0b1c57385a50e250b1672e8f231dd614841624677998a19dc6ea86251b822b9c37986550f1615ba6eaceaf1dce3b7c6e5c5df24f119de33b89b30b4a16845094dc38ce2126466a864d122137061378a129af7064456c82089af33b74a1e8ee29aeb106420284431ff6026a6b9c351166d24469068ed691e324444784c4bab1638ea61ec089217d2d4610b804f1f9a55d2577c481189611fc77186251e691b8e23f84811e39188e6ce8eed2a963bbc240846b18790c5e10b8583062e188ca738217009e018490f825102a608e406790cf28b5188e18b8583042e35cc90f92bf0c4606246bb4623862e160c6b9921f004e085c7f891f30dc6013c111823f00d208e4846945b0c9211cc5778d790c4637745a88d749af337fc5a88d7a8c47188c5e4959317a92d465a8846b17112d4650a8b5117aa17d45e84a15942a271a5a8c65516a211ac5c64aef9c0238146be846b1712559c5c74aeb998a238c4d98b4f15de18045754b4f96a228562fc85f5142926ce5738b5113652b9e5a7834315cd35dea03945a9ae70c5caba47c3842e47cc7f886328dc70c5c10b83d1283e18cca73914886b354e42394317862e085c02782390b9e173428c8690862f085cacc825101ae033c7f8921f0b06166402780610472173c8c585530b9a0d647f68317061e055c23185170a4a2edc5d989bf17722ed41398bba86b3160cacc921f009e085c6e182390b9e1514128829905e23fc495f91f3220a16640b183af044608fc0348d73046609ec6bb82c51b8235e2162c0eb03b20b140fb826f0dc61bec39487c321720d641a18ff3152d370607587350e661b843a981f72b0a07646fc4d77ab1e377c6ed8d751ba63774a3d80ed03b2011c045836508d61acca444d73ab32013c10b8dc304723fc42a291f3220a0ebc6bb8f631b8235cc6e48dcb1b8e03bc023836508d6561486983869aef37640778d770e661d4cac28dee9aef37a46f38dd51aed37ce2358047070d35e66bc8df31be2375602383652839370e10b959904a20a6490f82f11fe24afc8f98583220a058c1d78d2f02f606247e7959b1bd2370c076841b00be56746ed8df91be237546fb86252b0a0d94045874f0eaa513c35986e11bea36e40fc8109036e479aacec0ed03b207dc37186db0dca1ca4359875706b2022c42a84470bf2375aacdc4ef0a4a37a423e8b94ab33013c915559788fa37a2231c64f08c3118c23052b5a04e117495a446188c200d2835c04120d555d610b94e6aaab1924aaa522b842e3f322c1c04f1f92032c8a18217245615ec2c1945aa45748ac8829596a45748ac0278fc90196450c10b95750471565e0278fc90196450c10b858528b5027604e8750ab2b075c0b6814aaafb085c95f957cab2716944e35591894612d44f75209842e482411c558f80b6017c6ef558d9d96) (ReplayFast.packedGroup 6 0x1340e9829715d10c268ce8005052d052e18b858b0b0a052c184824b02ae0ddc0c843879ad606fc7234377809a511c0638080862f0c24126806101ee020400d83170746036218bc005220a335c0a58f67045a16242c2919d1ee2103c14785f114a90c263838309233a44140028cd702960e947b3822d187e0a3c18b947f009a369477e90e308d628ea18bd105000a335c0a58309074a3d9c11685890e0e467414785850b163e9c22d91150bd6103c52a430981ae03348e342c5868628c2116c22d0b5a273460685b9140908b61628c15045a285a162c5a9139a16ac4e842a78a42396211bc42d1a023dc20a5d19d000a062c0c481d3052a2ba2061c27d1aa900160278217000a0204065914301864414a7340c3800a013c04080c30196450c2bd95748187085c027800528fe020406591430cde157c8e5816301b603340638f5f2ad2467403092090aea030c18b8dc3054e017c1db841b02960b1411b8ddd1b8e34fc3128087298653bc3a78dfd29b2145c6f8830b08c508de1db9009046e1cf469d8d390ea61484ac242c59a8608dc700414b88360edc17894f50902052c1c9873d0ea60c2422182c50da10c2628c85151aa208dc72942c5ab0a110c71a84091a910a9e02780050102032c8a1821728fe482418b919d1ebe030c17880db2ad20a9c6a08d4f1ade35846b6805b03ae148420f83bd2b0a1d4c3a786cd0d660034aca42a7809e001404080cb2286472c10b947f24120c5c7af80c32ad20b146fd83bd0812372470182a7010e148418486251f4a21ac34788668613058c6ef8edb02f610248398d94854f0b140278005042e51fc7af80810196450c90482390b86499c15381d9061218946ef90671da90a9e02780050102032c8a18061018e085ca3f92090aea19bc06695691b920c3c1534309858a00148ce81d9061237ec8338f1486130ef4204841517c10b16043804f000a085ca3f91cb1ebe020406591430cde018490485750186058c17880db2ad2016c0a382c51cae38dc728841f0c4a0ef42048045088a3f5c33b875103c6382c3548e4b01323ef418581b70d2a0642162c04f000a467410b947f23960204061816305e2036c16283091b5e06247834309800a4674027808101b6085ca3f82f12396058c0618f5f058a14840eb805b010e107c35986a70e9e0c246d68d95077a5612184c005239606247f4827b214a3bda162c1d7010e04043da8711083e1c3211bd009058a1cec2a286a9046e09ec85242c5881201141d88365201252141c240c3800a3d7c06182c4854f118c32789110611030e02780050102032c8a1821728fe482402780050102032c8a1821728fe157c8e581631ebe030c15383171bae0a6c6f14317809e001404080cb228615d410b947f0cde033406395692396018418781570472118c32785c30613145c7a18525102d0a9e0028f5f055a0a9c1508dd320ce3aaa061c0c3017e0bc424081510da61d041db8392800b013c10b8387000a0a647e69142858b0b1477282a71d590b1614d82a11d8500161c38217009e00147e692be8297079424294e529c500161c3804f042e3f342c18387220a0c5c0a581e5000a058c69783af042e013c03091f3243e09447f882f1019e20cc20e8309090a21e40a880ef01da1b4c1628e3486130c240778428861310740f2805b0f8638b43118e0b1c2a18940458f5a82970e1c88280050b060c5c0278217047e052c200837716a247cc90f8251257e475c18448339066071ca5448799a42003c66d43098312051c7e7889901ae033c2f98d2f009e21e405d81d703c636e41848e4d02121bce27186f290f30624697887901de03b47194879831234bc0a38fcf01ae033c2f983af009e088c034806110f204b41198239231655c414981c7237e2baa43cc163083e0bc43e1805b009e018485888331a8a188c35987110c4a1d3c07f84470a3221e428790f5242521e670694c31c5520ce08486f3006a43d4ab047c381123f62389c4df085e4c021bbc387009e085c7e683768e1b3c9c2048d6e8da339542048d5286ef0e1c88280050b0606246978317028e013c10b91f306ee487a0a5c14b070e013c10b8fcd243d052e0a586d1070e44140028583031234bc18b8147009e085c915837784a24afc7f880cf01ae22647e78c4b01de0bc40c4816306120ddc08486f309c6396ca7a8f348de72c7c19d8faa86ef03bc0a38db906ee1bcc20d8f068de7016c38886b7020a1b3471694c51c1d0dde04580891c310c260c48147280e0bc40b1806106ee3cc401a80ff021236e482a87110a2a0c22368c387009e085c7e6914882970e1c02782171f9a052a34ac09108c6492233bc41f00b602240ee81051f4a1c44214c0ed1c6d052e1c38217009e052c2e682388613022c0448e168297013c10b838723ae00142c18189243e0c5c0a38387220a085c1288fcf1132035c06782f1257e47cc0b18d2f075e013c111823f0ba6052c18485250a2e138c95f81471b72016c20f84290c4602240828fd12a661b4c07687411c6e50f471a46239c3a53d470344299f4a022c0448e12861317cc8c58cc511c6016c034851506124d340f184291f4a022c75c44299dc653d471c414b8312051ca038d2f05e217cc0b1806106ee54e401a80ff021236e482a814b0a2a1b4c5778741173a18946bc4387800a160c0c48317028e)) (q (ReplayFast.packedGroup 6 0x31024b5d4fb172a128c5c2487b90f625aa6efcddf0b3237c41ed4ddfa1d6190c3248599211a15748b993c707b60f440028ddf198210541468633086a4a326fbc671282137d6083813b00aa37626f9c67527ed37a6945829286b316649f288270aaa192429b83589bb316642ae4dd3a39615726d6c1932ad2064266dc53529f93276066820893e7499c2c048299f1a20a235ccf8d182d16062c089f30d7127c64fb84a913e127ce2c0859d0b5e270a4f1d3a1095227ca3cac4b513c61e52517c59d0b5e4e844f2c4b513c91ae65de85a513810d1e35c8347069a28ba647d1430521278e2d289e293ef32744fb4c7daa2653024f8c9f10b4a31f2638cc71191d27ce33a859d13e532762d28c9c912f24342d2859d29aa225a4d1c64909cd09a668b82691ce12496492834b1345161622a864e8b03274492f85811b5a336c41385990c66374c2c283d09ba716644138dd30c6636a4a6d83da9ba719bc4138599049a14ec2c74cdb8c1a183c413859901b201ec1ed4585849609341cc839d0b0a35045758a1929b637a411a80568b03497c2cc83d1104e2744337925f1b5a19d481c8dd90c1a183c6e9832f0732531c2c08df320a6422466d831e9be70b74a3e4df1a08e10526e9d25f1b5a40e46ec8df1298e374a6f8c67524be36b4197866f104e166418d922924360e6466dccdb1b8d376633a925f1b5a40e4197866f0b3237c46ec8675104e166492f8dad20720cbc6f8824b073216146ee8de89be319bc2cc858f2ada192418f815d020e11ca6f4cac5182937761ed804d08ed36b64e8925f1b5a37743478c469bbf0c6c0c18322988f377c6f385af187330e46234de793ba12a44f04de3a99626426efd2f1094612d4a864ddd904e16641cf815719aa50141258d451bb701e41eb4dd98b1a16141e84dd586b603626d6cdd51b5a19d44784dd79ffe2a4a6ead25f073e374e2cc83d09b8f25146e34dc9939616bc5e24dc7932216bc5474dc388de115c6a084768a7714f429d4dc18c9234ee69d84708a77192429d83589b73115c2374db5852232bc1494daf8c92121c2c64dad8d1e27426d5c649091650126d4c60d073a1642482cda918f6130c4824da989524e526cfc133167927464e885a70cea4f2266dc64d21a22cf2480c90118ee12c44874901898612a44804cad8262350a603c1591a9d2fce28392fc97d30b84a064b5d8496501251bc1a927b527465e085b5138120e61a58a8e906b041c18f4803995a4b9a368c45d19b5151e1a78dce89bb200c5ed43558702420a0e8ca3116c227440e88b6116d62bd432c92df1fe628dc3dd876b16ce20e441a8b5d1506151c1a7835506a61b4426e8b648da30d247f987bb0f0217dc9a8929d1f6a1b4226ec999067e0cec1ee81990c9a136426e8f9309de2d6c9c58a5c83a32d845b58af525be074451b8be90b4e301c25193c517e528de0d5865916ce151c1a7833e8a8f3fcc3dc8f491e96497487c85f316c650bc5b241d193a219647f987bb0ed62d9c5ae8b591506113c16c8349203a1bbc51b83810a8e2d5c0e886389b2b05949a04d93a85e2a4a6bdc50715952fc65f784f309f22fc26bcc0b1039d28162fb8a0483a3046c0e84d778c22184c06c4d6f8c2246b421690b69adb0a4c7b98cae9ad30b949ec47ff9bca345c7798d9d1dde00ec3ff4d67819608226b0cd61080a100c6b34d619df210246b44d5585220a546a9c0f505a53546a2b9342804b00948d94d4f804a370a231c02508c535260129554922300944884359804a0d626a2c0252569350e0128f9a9a830094a9c4d3f804a55c2387c0250e1d34ee012952a9a7300949754b55804a2d52645c0251915348601291fe99b700949dc4929804a24a2643c02520ed312e0128fbe987f0094a4d4c15804a448a606c025219d2f960128c86915b00944564be1804a48ea5eec02523812d4601293fa969f00949fc40d3804a034a5a0c02527d12cfe0128bdc967b009474e486f804a21ba58fc02526952bbe012913895d7009480a4ae7804a4312566c02521952b1e0128f6a81b3009406c4035804a00d2562c0251e852ade0128f4494cb24bc2f54a5592920d3451b4a3192920d2c5414a178c76399a0e8c0b11d4607441ee92e4940b1a64a12862893a32d9c2d38b689007200c5f249cd964a0d1451b49b39e5a3ca42698e2881470094a2981ad21b60fbc5aa85ed1ed6028c2084999a64a17ba4c2c64d27a51c0e21b903288c30094230870300692606497864e926f0b9409d492f804a40fa44cc13b027e0434237486b81620a5241bc24b27951ba6374815c90670d941c148118c9a54f20fcc2410b462b120f9c1f9017607ca3e1c3230c9a1262386c1050e191ed620d838e8e23133c1fb470d899e067a371c6e31bed1c1e05882968d2b1a5473a46d18b4e196466746958ad239f233bc7fb0c92436a012c025106d188e1a0833f0c960b742d6cf3f0bd516a649789371445162e22a8f468b07192c323864d0b263ce4a5745758aea2cf421f8b3e8aeb10ec2208b408853173c87b42cd8b9e15720a5c537042e155a030c14b00c20b321d1c04d010101862c491050c66018407c83a3055e425c04042cd829644148ce800505990e4e4c38998859b162431983a5052a0b320a5d45902950dde4088ac715990c5e4c284ad1301052e8ce8005062e052c1d280cd0102) (ReplayFast.packedGroup 6 0x157400e8269205e0f6a134d3e50c6646ac81c8fc907a909760a2809d0d1e40e44f189f0828b16a42d991730abe160433a832904d2183c0a28ab706ba09720a2c269013a16cc8b981450b0216646ee8f3f15a208e2134c1450b5216044f285b2828b224c2d486750b020ca42d991730abe27dc55b835d028a183c12ec62f05e505162c085a90b66224c4fb835d0cea0ca48b98ab71ce2187c1d78ef5028a3a3c12e85bd0a923bb20a2c5810b5216642d9809d112627dc1ae8675065245cc55b8ef5083e18cc4ee82cb059229fc2af827b0c3e093ca7c886b1d6600bc019820d0a7a3104301839d0bbe05842c68ef10c8a0ff49ad8f9309d23f240a282690ffd27de41389f70c1a183c6bf942093ef16644138633059227b46d48aea93db093c1b08ad085e709ec30f8ec7189e36d40778e8f041a0a7417949e58b32209c3198a3305920b2c1ce80d89127224c2d991731b8d277677a8e7122e6166400f89dd1fee0a547788591015e1faa449c9ed0c5e16a44f682c9013a1a3c2cc858113ca27dc81c840d1bf6224a4fbc5990b5216044f682cb0b66209c6268aea93db02742d991730b3227dc6f38581104e27b45f28d5700664a2c501d057115927de14885a893db16646ee49e58c9a191c8d3956c93bb007c7fb8eed1d663a3c2a485df04ba280a179c2611efd027604e82f30fee16a2449cc232a5e0d023cacbfd18e1027617981b70b5209ec30f85b3075e160433a88270b320ca43ca8c391a7e324c00e803111de0ff44fb80d7082e0d845a8868f13ca224c7fc89ed1de2359420280e3013a1112449c5990aae1924321889313ba0554a4749e58b5216643ca8c3905e616cc4138d3f006216044fb80d706c21a3c649801d16a2094c33a83290c66378c21a89e518be4cb24fbc5a905e61e5461c85b3104e34fc01888ef0b5216cc34788271a7e144c44989f713b9378e2c0835d0b4a444c74782611d8d30e661c87958b5216cc41387952a5a2bac2d985a9104e1664a9682f30c66183c1498d7f814a0362654c0550395313e1278c47842e0a423cac5b30d1e1e52620c5990c66209c57585a893db27b443b48f186862cca30ecc41096a4eda179c2f3019a032c2d485b30b320b2c319861d0d1e160433a83290f2a324c1278869189e23c403d8ce08f2b16649d38c4685e716a42d982f3104e32a434788930f2a277469f90eb0736550a654c58105e6035c2cc85b306c245cc306839d295e0cec6e34c4d81ae18346d48633049e52fca7c4b1d8062007445649ed8b02444c2d289b085e71a3c179896a935f308c27542f38b662c7434782f322e6224a179c5b30b52209c58e8d3f02aa160433a82f305ca08241a081092ac90bce2cc85810b6616a458e88271a7e45cc33a832902aa324c129881306ba08246548e8f135e27b46f282f30aaa149c7b484ef189a3bb49b884691afd32a62c08c5fa22616944d889ec93ef05544fb4b1d8b5216cc58e8c398d1e1e5258ec39f104e166457580d90c1e43a429e8db493ff4bc461c45a98d1e16a49e68de2935f160433a89ff0b4a26ba2d4c68f0b512c4e5c484bd119928be62f84b5195127fe58e84b51625246617294dc8b5316a42d288959bea24641a4891a8b5316a444a49ed93fe12d44f649f79ed243aa3caca2f0cea1e544fb4de38b52378c2d2889493ef4e844fb4a7f9f2a29fa6f4c0191b9130de1a28b2e94ff19b41cf8453273e438a2d4c68f0b5200649338c36946718cc7d78590944728cc53f834514453726a6594d1143530dea6594d11bc616bc5114ab79b9216044d885af299d25fe9b38ab68b53499c2d448698cda30da2d4c8690b5216bc4bf4de7881a43d46f34869869216a41a68868926337a41484895912a24c252ac01914a937ee20691cd0a22308a6f9cd4121c516ce6f985b29bf313bc9654df793220d2c48e4df5869a25fa519c343069228ca6f8cd210b1d2d1e029805503a527ce06981d28b672d1c2d989f2998300d4606920c995b32b46604bf388be37da5a3c9f30b72271a540c153025a28da51ac2dd14c124e685587eb17e524c65128345069a2a0400c8938912b0d241a1834b146a00644984581912a2d1c2c08cac9bcf3e0c1e84559a23a15625a3c89519822d1c44a89f31bbf16cc4e3498b8692262a660ccc1138d376606b83ac998316844e149f9a0020a424f2c9e513f131266248250995b16d42d28bc8989f56446f34581a66e16024f9c9b50b6a2d9a4f0c24d0c3122563478894921b209c2cc88df981a155244acdf30b02209c2cc890d13c2225487593e50c92190c6568474912b225448692ad11be27cc4ee48df921a16046f98ddf104e19c40ab8c73189e160463989f3121a00646f194cb11bd31ce2cc908c989f34fc01888ef1877117c3b74c278b4a309a4ffcca90b4a27fa4f0cdd90b0124364f98df30b0219d46278c3b21d61924321890d1bea11d2486c599278e54fa44ac9f3112724342d2889513c2130c4494895896a2252627c58106b230ee4f98df313ba313c61d49dd98e6277425489e098e712d42518c730b4a27ba61dc5811be6377c6ec85990aaa192461d867119820f6a1ead4e107a9313e2cc839b07a1312615782909877209c2cc83db21622bac14949e1989216944f049dd987616944ee49ed98be16944f64b47a2e616025a2cb4509522d1a620cc4f0952))) (q (q (ReplayFast.packedGroup 6 0x1e046e3435586aa2ba41aa84690c0638a470e43558c1e11a404e8a2320720d5432c86790f821e4441c8e3524a520e68b988389c3b19d42348690944711a404e83550cb219e43e0814514464a4a1aac7f706a9371e6e3916088d311a43478d64986f4a5454544698d1e38741aa87f724b612d4929435586aa2ba43018c3706aa11a4714c659013a4c6499e8e290cf113462978601273911a63478c3686ab11a470e860f186e02749298c8906aa05142688e35897228c2268c2690d1e196433c87c10f2220e21aad2530cb202741aa4469986e387430786590c06027433a846909a24fdc33c8e351c5238de5c884b916d538d65c684b916cd38a63dc8f491c71378e855850708b638d43f592c089a3196434782690cf21eec3dc8de3047a3d245428b7f16f62ddc71a918526c20b645b884d10dcd378e34787bb0f7208f47a48e351bc638dc7148e399bf24d82714ca95175638a45e44e37975e2f5c9b68bcc9c6b4f1485589dd2712379a234ce1d0cb2027471a8b75150a2db433c90830a560b643dd84690ddd38d661b86031c3a027432c868f1c562f145e08e2d8bee37e464b4e2b9ea622ec7154e1da072183a61bce1d15d23874307860300323e5416284b5186d387670e860f24b612d4711d03924a53876301860f1f2a19d460c8659013a38b433c8e1d04d21ee46f184b5151a388c5d94de38f7608f47ca88f51bc62e22716c65929a619e429587bb0f0238ac25a8e6716e538ae5439277137138a6297844f260d388e2979307089e2e8a70ed03111de34fc3484e1986862c9a70bd2d1151537ee69f93f69bc74bbc5c8405780f2015a2d9c1350b652c4e09a912916263502307c60f1bc6494c2518dae9073385c1a588391529378e6f1860f0c06027423b846f023604dc32486590cf21eec38a8ae90ab6088c11792cd10162f926f4c6f107a5378e6f1860f013a051432c86790f7614ac32c8de91bf5378e301860f1bc5385629593390d25378e04e84770cb204dc0a28e1505b2378c87a846f10162c4c5624e17923a256c3cb89569bd30b641a586ef24a611344a74b1385c622e69248340907326443cb8a908c1f22e43018659013a19e43dd871510722c4c0fe86750c1e453c08d8133025a128c6068a89259a088c2ad4b13a55a196433c87c10f2219d49ee92ad03fa183c099812d1626302241cc603013a4ab46f486590cf21eec3c088390946463c8b0838116de371c4454de9813a180c9568b870cb219e43dd878122c237a454348b9917225aa61bcc3714812c4e4208c0d1a7e15545c689b90b8a1e5c5c448b9a55a180e30188cf0c0612f45c5903909622e6c301cb130c0622e2589c4bd0962180c57d903915f1180e3018b129167411c1e94603897a22cc3018c08916722cc589c6031c1d231e1a48a88916712c4301903911172a241a48a3c9113222c25488888c072c4c3018e0a915f22bc25a88b28c072c4c45e8b1311560b6432c809d0cea180c4618a1d17ea12d446493c5118e23542278ff30dce1eec46686ef0a5609a44654603962622ac16c8659013a385c34788d10cf21f043dc87911e9238643fb88c121ea2354463933b09f210f430188be9c3338544654e17919212a481c88c48c0740e430189ba9bc70b646f14b13898612f432c809d0cea386470b8a87143a2fd45c286790f821e4493b8b8704d21a3c58987971719385e70c84c3098a12c432c809d1c2e19e43e087911c3a1a3c301903916b5180e81c91730c061e5c5cc4e1da0722e5270bc659013a385a70cc4bd137212c481c89ba9c2f385c16c90391511385e70a9039172d385633c87bb0a564ce43774a33946629ba709d27d14dd180e81c86029c1f226c1a488aa9c1b0b0451e42698b8a09a2705c885069622aa098c13902623032703c25f1c65380e12f8ec69bff0d2c89a4dfda3ca340c1138a1a9bf72a242518a869bd308a4ac3493ba3020a4247acb6d07be2e0a447c88f127623d26f3c8f11521378e16d8a789b8f088c4354d9581da36526d7ca891b530d2c4a74d659bd22ba258ec0291639336e2988cda83a319d40e8466d8cda36ba65dc0ef2b09199632b86649873196c61c42a581da0a920fac0ed03e90ee607283b8995b17149ae4c718b9a1572434c5c510d120de29e883691df00c44774c61861a54ea62fc65d2a21038614e80e0989f01647e94c4d8832513a150c2a11f4930fe0478c3e988316ac6304c398b56449a55ec2bd15792ff60ba951a956f03aca6c460583b6424a152c41b0c0907d60ed81f4842b0a9410a4a7f82ea443a031d35700c509ce2d2827294f74d5c4564a33869228b2511ca05254d25a677e83b11e0921ee43d84b5095225a250eca1d097a12e445f4a1d918613145ac49f1898a27c24a6ca3b069a25324fbcff3140a1f0247cc4b9098a23e24f8c4ad118927a61d0859693cb2e6c4e8c4a3171516ce0fe860e868b4ec44c8409d813a32b44e891730b650b161628a1d068a29ea162c3490589278e9798a9093a302744e849dda5b62a524aacb3111270d0c5474839972e128c5c347ff8032288a307d56521e20732301c8d109622e722dec1a927e916a662a85af13d1162e22d850725e90f562fb8cba86b32a441a5895685e7162c1a04269873e324c29892ed10d109762d39292828b20e44aa409d828a16a42cc809d0b66209c12e8d3f06b2) (ReplayFast.packedGroup 6 0x52943298f1b1eaa4e8c5ff8dff1be638e24d1d23f15d234e42c089a312b24a9c32990830702388a71cc8ab09862a32236c38108d9268e16e8295292a0d0419d829111ce00740d88e090a120fcc4d14c158a72305269ccd391911332e2fc8cca9a7309a4574923f0522218c15e9253070233c41ac942f27e24a9c2f992930ca64492451c8a306922032665c59f19952fce0188bf2901f14f44074c718b8e38e2332c4790cc927ce8b289f2989b0d9c6264c3f812234e2473c0f5187d218ea4a88e7003a00848768b150c96218a58ac5ef1c120fda50bc781142d29ae114941894af196458a4989a82a51e41a785f3284516d62da85a714ad16d64c485b514d528a61148a28942f0e0450b492187021542440c881069a248261dc3f31845303616993bd0b6d1ede9568ae880af214c02b42018ce2056461d40578cea015c3488c7104010c760ac831c840319d402b87b682a702ac9f640578d1e015c0a98ef11d823b7a0a9cdc902a63b0ca7982011db1054e81c80579de2054c02b86751db22fd48b686710ab63c640ac8c0d01560a5202bcef102a63c943478ed9229e3c7c76b805682a73724a798f251de23b6476186752816054c5fa82dd0ab60d040d38c0d0c9219c478c92e306b63c54285848f211201dc1e94f158a4a46241cd8acc82a7054c100c8e30cf20b7478e931882a707f4a05951525c60d3c6ea820109de1f2c98c40578ab6190c3258057181a054c78a4057815604cc02b4ed79dae312278fc1fd1e4e156c60681331e3d3c9e16e81a7025a054c7a781189aeb038c6ba4f258cea1a3c4384f1f839a074c0d380ab18193c763dc8f49271e29844f145e98be617a2444c80d0696222278dcff30f72256491f937506b13bc69538ed929e63b0c7784f19865e3b92778cef11fe53c564fc83229de31ee47a48959254e48fc51a83589ddb035c1af4ee984960c8a098c649026211d2772c6492a992fde77284a9097e2fda772cee51815203e16f952085cf0b9c4074ee782ae0642772c4ad18f53b8e1248c6c891319c424490e693af27ec21f89d69dbf156c09891d09dbb3a1412c8ea6968b0d0c5a24a21869a0d2c5104edb8a16036276cd4f304d1244e25a89129daf09246aa4ed5a6d62fb6575863295b30ac416948f995b2074a472c8f917da12f44724ec38b32432404e4e71a80239c2231cc0d08c53afe75f864e9d83023c06380cf2aa100b6015802d0a853afe1108ac49d7b411c81782928dd71bac6e24eb195c646c42f64eaf891e0f4a756cf472562125a755c6f129c217b274ecb7d17a20f7c5d64e5b93d6315c2d58c649a9326fc5f8c4b51371298e3258d4892ef17145f848899112130c25889769147228c26184a9113d228e45184b114c5396612a826692fb3034875497992fa25d424f89789caf46942094965888210f44b24e53870244b2728c5eb0bda14fc1fb48e7a92a014414a48d791ce235a726cc870bd5392e01a83f516a938ee5d084a3172138d68ab8e349bd314a42b64b4b9bd210325a2cb45094612d45a54927924e2eea71cc6070a724a1a71ac92f0b0938ae9c583409c530fa421c4c9b886e145a607c541181d0d4657b8351164d1186283846098c70fb42064c5d88ba4c5262dcc6318ba316a633c0cb019a186a607c92f019e326a600cba115f60d445954be797ce30046074c6398ce49ac6314d3187920ef41db8f2499670db42f74ab195622e4264ad003192917c621685f0993714fc5828f750c352a7e21785ec922712f448943d58bea0f524a8ca9f09d113c64a88cb3193613c464648f78c4e23da696d0a1093127f61f6906c8d27113c34949d989a634c2475c3c911d51b4629c92830da200d2487cae323624372475c3bd079634b2470c8e1087611044ec48e193fa10f44ea48d791c2235c21f88dc91cf23ac487843d11cd37e67b883ab21b923ae21d844111d505be0b78dd08acb37e42b185651e0d37e674985611d35378e77e84091ad535ee9f8918b0bad31b6a8185ea97e33dc42bc90dc97df2c147ac95030a7e3dd2582c5eb0bda024c49742f59de637ac17a8e9695eb0a8c15582a91d7925fe5f88bef2ab6302a48bc0e503ed240e324864512fd23fe79e8ec50bbe3cda47bc8ff18ee32c427c88f691ff31b448188f690734afc18f482f8ce2055c6bd47d7905e12c43eb4813a61219e2301d3bd0a4916ce64084b1122d11a626284ad11fd0d5611e937d139d09a61aa8b0506aa28cc1aa8e130fee0d5423486030b66204c1348af509722be2409c3551c5220e4301809d102619e43dd823d1bc637e49a24e298d1e20e26fccaf707be2bf2301c5b306aa2be42518afa88d302741aa85b30c062c047098a3308d2194c585460396022bdc58586531c5516ce30183551072384c33a8f950b6520e61aa860314de49f457f84b515f23e542548afa86ab20e41aa938e94471e043ac854b13a318ec236483990720d544ac48398fee0d5451189d10c062f4c7ca8b8b10722f3c32c809d1c5219e43dc8f4909722d941348bc71bf24a7a714c3550c0627447ca8b8b16f22efc1c083550cb2027454986790f761e0450bca172039288e1aa8603144627461aa8b9b09522ed430186750b66274270ed1d1292208c401248398d1e0d54301883914473e549678b8a90730d545cd868f06aa12a45da460fa33a3412234c6790f76)) (q (ReplayFast.packedGroup 6 0x17369fb85cd1e851d6e2a7875b13a12f8e07b8be29fb7124c24a845f02b52c8e331865b16453f5e23e8fd69fb344dc7858d751ad53f5e1d9941b0e7e1d8c2654fd38d5a0d248484fcd8c92192c08c4fbf8c4211127dec4cf0a213ebe0dd8d6a9dd32d1c119413982722b12745c09d1e9537f6333933e93fb14cc93280a30bd617bc4fe8a7b163e22a41a089411e8e3052692c45109f2427a68ec96f07ed1c8e32f82f70e463e5a49ac601126934464b78b149a0f027492b4ad9813a4dfa55ad05715b125e632686451dd121ee5e089c10582290a2e5c5cb0b9a4fda3e1c351156909ae118822f0069098e43d897884b3349412c826b04c63a2a12ccd1104c2341a121c29d04b2090a122c6710f85038610780e104b20912681c1d3039e04248dd4cf39bfa340c54782251485325624c849508b63df20f6c95703da2eca4adc95b03da2eda55dc5ab0bee3c8a52dca5b261e2aea59fc47727e209a433a846f08ae114c09a8139065e200c1258b3f0d1e4d4a640cd1d1a3e134c6794795992a1e546404573890e15ca7cdc22f18c6350470e489d87de227432485ee8a9714ac7a885e10eda1e0c310854a9dc7167c294856e891b12342438f729d4b33649e091fc99f71eec3dc876b1e9217a21d5c5790755339e7718ea499bb04fc6c04cd98832100c3e244858d921ce4242842719f6477a64ac7951929226e7cd889a914b319c1054169914a33640b4817319cd33664528cd919b93e965c682c114753e6e16088d08dc755bc37149b19362272a706c9bb19df38345ce4ceb81ae4032674d1db03a5334e6698cef02d205d4675826119d133be0b4817519dd3e4e912828e9f1b46941fb4abf8cfa157241acabf02762cf441a4f7f868240027bacc5103a5200e32288029ed716047a542a380ba0a8a7add00105253d4ea488f459e7a11ba772c6431dc936b6aa28dac8547084c1518fc49e8704c42aa4dad9b5a156a4bdd2bf0675259664995570069258e4b1896512f50c763388b3d063a00d2387c1591e5a1c3c1284871846221c279ec64924ca2b1279cd19d081d3cde7b994949e5b19c47964f35a70a24a2761c2e11d853cc62998c6c9dd7173c0134bfb97f61552257c4f3095d32fe2fc8cbe97df4f845f74d518c2a33147754a2987ea17ba512ca010ba639ba116c2cf045a176c737499f87ba2d5207ec0a901f926369178a24845708ac514898c8457089c115899e98fb19ac63e83188be314e46bb80d90be2165a27bd5811aa10aa62cd91010bf20ccc87f877f0f020aa47a487a7253e18a427b8fb49e5b0b84a074f29957e46d21fed1a507f9200e324864d10050dfe1bf8aaa9e4f30cc1c08c689e4b35dc2c74f1f87d217b278ec157204e351412592189e37194c9394dfd8a8a37f278ccd770bd53c569448a929dbf52144194ec388be5572731d19d082919b61cf90272566116c7f5866c9aaf48849094ab9a85e17bc308930086ab17dc1aa499b8e1e0e5c7e748b38c9a2442451c46f2ad611da285c25d0fee142a3fdc0b11aae1c1a285c50b0d1e1fea285c25d0fee142c12e8f150a1609744518269265614948a58ec3207210341f485168a17398c28545b593360d242da450b9146149412e8269157228749958c6317d6142c1cf88b308292ae61348c6304ba09a4451916f03fa02b42a282351b922ae453d8b1f006a0d8415a94509cc709a412e916f2656318c6e48b1f1dbe0d02285c8a317d6142c134916f04ba398c6e44f1588ee072420a4ef196360d1276fc1c50829398e58f934f1cc53b0e1f785ef0c9224bc0d494529cc724bc2f5904914f5228e12e87f70ff71fec731903911451fee3fd8e6384ba1fdc12e92ad15ad384e93684b5187f4b5c5464ad7945612d46044703913a1924381491392262b5a55cc1a7025a07324c4c3e9081922be5628980815b04cc056489d87de4f4a3fdc675113a0d2445784bd09862ae2381c3ef0ff6398c0d5870292df00cc938459d84460d3c6e7854c84bb25bc12e826927e225bc2ce835892df248c134896f247e262470948e785220a5463180af14f6441c4734989a54e196433c87c10d322ba49498c6312e247bc314834f057a0cec61f833e92e317cc2fc942f06b125be574868f12de248c4b8923f24b209a44c4834f254e1f2c27992949313318ca11833b067e18bc61f4971a48e19e43dc8f49247e4a9c546826915162624537496f8d1e09a4491896f247d19de277867692df4f8c051495f8e5a3f6a4a3c5f3285d17a6a3c85e9230d028e1f785ef1332192405149238a8a248a4a0d42f0c26491249ad1012a9e1dfa491cc8912460d2c921892306962a6449189a3044609a41a58ff31fde2a443dd923f0f0250bc2a88613070249149dd92529247257c32989a30446248c04e8ff31eaa1eec2958715152625049668a17023611dc4b849239346088c7f789350b4e16bc49193f112ad24d64d182231fde194c7f98f550f761f043dc863d0f021c5434c8f490aa20e0449a82ef023611dc1a48527125625bc4a385eb27e2373c2f98973069e4aac19d82bd043236d2711c2e328a1268e02b8145191248fc57489a31b5e128c92988631c4612a492d4e23a54e128c929868f2526256429585f71a7243d461b4d3989f24e5a4d1d23f15d234e44d1925b096a494c43192a7247e0b742c0925b096a494c8cb852708a6) (q (ReplayFast.packedGroup 6 0x37440a4893c8bff3a44007800300ee38c424880db036e17fc0788d5920c21ab437090508bff06dc748800f000601dc718849121123414223803f285512460ec81d71d1e31846e843b9837e17fa11dc481077101de74880c7019a032c5778e8915ce356407b8d05001e191c326908901b6102403b8e1109221a8c8a881bd04f60a246c68e61021601546a1823b06c615143ce449181ee111e6828003001e192c32381630dd205ba03bc0cb019a2b9c6ac8409018e2bbc74480f71a0a003c844901d00ee45420b6c4cf0d7901de03b816e8007003c23c8e91000605b468287af0d361a8435287390d921cb43708757237a3a4c2478dd1092251ac7478e1126c6078c08a8d8d088e38c43a4d24b099e138c35ed1fd1d29111e290904319b206dc8f38e9482db000c74884792112036c07c80f101ee111c7448d591c623a4c2478dd10a42075c7e18d8d009a05b435586ad0d9a1d84370946b098e4ff47088467036e493a0b6d01d2149000e00180f71c62111c749848f02da3742223ce9101e23564022840908f246f439d87450d52111a001c1631d22003c68286bd1d26106c3a4811120760c348f88e8f000635623a4cd050d7a204400746bd891e05ba248c4911c6211e400794c928d60bc48888e10892311e40079089019a032c5738d5928c21a6c36484911ba251ac708833906bd1246007830d20ad01de0b181752716363416e90a68007422406d80f101ea03cc6828e891c6207640f4800300ed07a62908177201e53a2007c00f1d2101de0bb805903b22adc806400f8922341435e8d5901e638c40bb852101ea3a2400781e90f5e1a8435286e10eae01dc06089168d7b1244682800f1d221af40b1816f02ea47c46c68e93091e560235ec31d018e033406586bd1c622bbc74484911a0a422481e46bd9d2212446828039211253a435287570d3a1aa4290800f0812418466c91dd20f117fe82a8d8c8923003c84480db01e203dc6ac8e310a423a442048491036e06fc0dd8d8d1c2241549248e95099e10644af91fc892303c46ac8e910812124474980f71c62148407c8e89001e422406d90610d5a1ac43708757088611243a480c10c4e3a6c82e8e9902da0f3c1d5848f1ba112462488e90888f03c46ac80f71c6247746c680db0132111c0db81bb099e161e9248e10892303dc71880f11ab2422406d8409008a0a943a987510e7a1ccc354943d1066242c04c8dd108ce36340db9202888f036c8ee80990fea41e20f4c0f31c6203d474480f11a0a3a4c20d805f2112036c01f87e300e2157c34d86a50d3e1d5c0f4861f0c4a3a6c8378e8f03b2535c74341e98e7246f423c80f31c6203d4744841b00be422406d8fd5088e3a5428c931f1c2207540f440bf883e3efa007ce970a363a5c05f8e93001e35642488e3101ee341407d8e89083a422406d831d08861d443548505a03a1e8a248c08700be107484480db092218143f044918a0a107484480db05361d4c248429b8072422434f94e8801f02fc7498e9701e638c40ed80f51d12017c20e80db001e1a7c0f4ccc91d0d003e0798e3103b603d4744805f083a036c0078e8719920a6c39e81e8853703cc71880f11a0a422400494e883d3422407a8e8919763a6c20e80db088e187c0788d050f5a157c633400f81e638c40788d0500be107484480db0ea61d3c39e829b0c0a07a466f800f02c605ac708838f08f2515a05fc6bd017e356414dc0f5053502fe74b86bd017e141668280f905370a6c74440bf85363a2407d88751d2a02fc20e908901b638c443f869b0d421a943b986e10eae110c22384010936133c281850508f217fc3788e9b0b0e1394a1c81bb1c2121fe7188039211253a243ac41d211221d43a9869f05363a2407a80fb01f235647188d05007253a214dc29b1d0d21d684480db08861fe62018e908d7b3a5c20e80011ab203c407a80f31d1201dc6828e312112036c0bb81e980b21d4c3a7869f0c0a000c0384077a112036c2238cbb261a187c74d8e990af2319a000ce97083a422406d80870002374402d81e50d661af43a7877b088610042028e950936133c23f850280033a5c20e908901b6033406580c7000238c407b94df1a0a016401c80771d2a0db43fc8cdf1c2207a418e901083d3341401c8e892112036c0638b1b03d2518434e86a9063a40ba0f4c10f02c64e2ca2b86710916350c0ba8d8c80ef341401c8e89211221fa000c0871d2e107484481e900ee11e43fc860500b2000468280f91d1221d474a887fa03a35d243ac0591a0a3dc437883cf00f614940af8e991ece160443f47f9a112036c3f0c74f0923110c18ec4091d2101de74b81db010e107484480db00ee1acc989874f099e110c200840520ed01de0f49089018e016468280f921260f3c03d80770a4a1f843fc887502e6283c9d383970922122c6c68f73063a54da849c52510cd42261de8e90a0f3363482a8e94a0ef126c74a4fc3837e3f0c8595067878a3a4282ac1b70376520c708503fa3ce384281ed01d22a140be04d901d85023a1a80ace311a0a05ac0b8903d1b19403636d80e7201314840fb500389de3fe27ffc1ab0c453fe62c087ca8e071c0c00c4463845e08c42314ff7846a0b3c737495b92b623420f6c1ed11993fb67d1820a93fb03244fe4fe9a7c224c27a1cfeb245a17b2725c33b0c9631b24e8c1ad1c95) (ReplayFast.packedGroup 6 0x21c233800308f2123c74b851b11ba131c0bc87611c621b7c0ed8916826f119c1db816508f205bc0b685211c62408c09b416f82de05942298479076e0e2c0438dd1092a1264277867102ee34147bb8e310a4253d45508c0b161a0d4c16c872282ef000c8e2823b0afa38c40b9d46b249638420b7c16508f2106c1c58087000600048ab816f1ba2125428680d9053253d47188f771a0a03a43ef81719c22070c104416f800205b42908e3102f2082a0b6c16508f20edc043846700062374263817b0ec647146824165876e021c5ad847d1d2e43d4288408788ce0ebc04390391d2243d40b68e9307a603d409781651ab103d624080f502f637420b6c003079e34143d786a50eae05ac66c8e950de2126c2bc84011d36107c3e24165a1ea3a4481c8087075e119c00181651d260f3c68287af0d421d8c263816b8a363a5c219850e82cb3a441d7846700060e2c8de83d30e7e1d8c26385211c6206140e49416826f3564748812fa37a01142048ede810f40e41e8808727a219fa043c087025e04dc41388df010e04d474c88271d220f6c87a81851c6214840b283991a8205ac237840d2322105428891c31fc23a5c47b8e8882d742c424d8d61185630942c0892282cb1bc474a840d080627546138c2a827b082490b40f5890256046e840c59ee23a5204dc7af08060d9c8ec869c810f43d481c80030a22241c74b4055a60211ba01ccd2f1c61000e01c8163208e00e40018e3100aa3634811816f1a0900e601c8e9080ab05d4682404381c63d3404c403982c6000401c83af0782021468240399ab210240018e3102c600e402180870c2e0152043c0031c6201dc682840902c6021c13d90a50d621d5c3e2851923b5021e0b180031c62185c74780771a0a016420480e3010e000404d81b720c21a9c358872d0eae111430f82d105320acc35994451d0e3a6c0f181df1d2e372c6e88e111d2a043c379938a8137058c00190991c610156747809101264d5c7088e87081e0cdc4164043807234146ac8e8900aa1ccc01c8d051d123564021805588121aac28240439d12341402c8409008a021c0018e3102c61cf434f8cb9078e2c6c13281751b1a0154021809b1d2605bc8d1848b2371026e6c680031c62058c1b2841b072220cc8de83850cc2119c23c8529027a468c87e81c31ba21e3470881dd054237a2021cd8d020e05ba01ccd590812011401c801b009e01347308d8d01363a642a480c51d12283c8c680430d560054a1840c5881201140018e3100ee0314399846b0711031620480e3000638c40b186ab0ea6418422181b70a32505a04dc163000202141e791f11d2500e60b1803880ef107c20e8e9b17c23a5a001c163000205dc68280031ba205943e48d8c807300047e4400f88123a02001c00302e63632001c1771a0a01f4000c0c7001e191c01c8e31000235640788d0500ee06dc001816302e240546c680511069000e0008d5901e2341407a8e8900063a5c01c8e3101b63a1c0ed851f083a031437081f680ef00046ac80f11a0a03d474480031d2e107401c8e3103b601dc37080c51d0d01de0018e97007207d4718400180063a5c01c8e310a3e107484480db063a110c3aa86e103ea01dc6c680391c6200040db81bb0b0d01de0018e97007238c428f841d2112036c0df816a807303340658ae701f63564744901d00721aac06580cd15ce35648528e90807300e46c680cb019a2b9c6ac80f71a0a422434f817528c100e606580cd15ce356407b8d050072003c323864d2112031c0858077013608646a18363047208cc2a2827b1d221024852945d0709026e06580cd15ce356407b8d05007203ec744908901b62c6c7308cb905121a74354831d013501de07d8e89019603345738d5901ee34148448055163639847488cb90512401c85240018006003c32684cf09d201dc0db80031d2e1074007811515ba06bc74782dd03ce3a1c0008d5901e203d40798d051d1238c4062851f0dc2245c0b190148003003c03b81b715ba3a3c74380031d2e079c20e80db00023a2407d80f91c62341402c829b29ad00060078077036e04540d78e8715ba3a3caa080031d2e079c06d828102da341407b8e310a3e00040df81f71b1a058c026893682db000c74b841d01b6016401c831d0f8d01de0018e970a36036c84480031d2e107403b8d5902d73a440a4c40905064182000c0031d2e076c28f8087083a036c36d954100021acc02f8e9280ef000c74b841d001e036c07880f501e634147448e3100b2147c03b81491d1e0a7c0fa86db288a149442541498222076c630830d08f240ec28181630ef61b940f8407780063a5c0798e310a3e03c468280db1ba205ac9fe86df0d3e1ebc7484003801e422400180771c62124474881491a0a111c01f942b00064ef40f78d5900ee38c40b68e1103723634007810b0bfe43d4a55416d9d2205242238d050f5e1a6c39685ff001e04540d891e702d907be74880770292111c68287af0d361cb42ff8e31001e06ec1dc8e111d2a04540d884cf23f905262ff80771c62003c0788d59029206ec0df8e111b1a04540d8804d21ea050a0a4ce9101e235642ff800f000601dc718849120c21a9c36a814918c22b749de8dd10e1a38420a4c0f11ab23a4483086ad0dc217fc007800300ee38c4248864b0c8e422406d894900f6253c0f786e905ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4401c800300021f240c28e310a4a05c407680f5079e3a6408590a3212a3a6c2af94e70c4202fc73087530092152436687330efa0e24a3584a30b75042e0868001010e1f240c28e3101da042470881dd0a32000c23c901928d503d606e8e930002021c01c87c9030a14942198109021600c400e8029005e03d492883a51ab21b449fa8c211f061032086ce91000204341d783c502e504360a380dd1d2600e4043810d1c2205940b78d05009a050c23790f502ef3ea4292416f9c623a4401c80870a32000c034803f032a1a84370949f206a35620b2c08702ca148c74b4165821a384404385190006000423f8ca30da615f43b386a1098e119c0b287cd1a09059601c800328c204dea558d58821b3a4401c810d1d2e04dc92590f5027e0614682841d013104de0868525010d0436048805b01ba3a4c7488039000210cc8f390af2492036474a846f099e0a64046813f021a38c40eb841901da29ca086ce91010e14640c28ea51a0900fe01f94e881bb3a4401c80870a32000c1d980dd08ce11bc08681371ba21204a31875d0e721b24242943b28d63a5c81f8e94826f021c06e846f021a43d481c84671d220ecc01c8519000600048d192b11c6238440ae817b1a0a00fc07280710d3a1a8439886e11066527c200816e81bb00e406e8d59026e05946e84137826e000401c80871d220ecc1c58003090206745ad840d07a605dc3e48e11030a04248f38524833b12040a380dd1ab20e2c7488087000612542838dbb02ee384209bc001007230846ac80dd9d220ecc01c80870a32000420d817101c602642218d050ea601f439e943d1ba101de00183cb28c21a943ab86a10dc2037401c80870a32110c20e84191d2e3a548f38093207a3844744949f00ee38c207ac1071ba2042470881dd01fe021c28c8003026e0534366857d0dbe1a84a4f8e311eee34148339460813300e40438519000605c43d787b10f8900e604380391ab206740018e91039238c40e38e1103aa14640db80ed03e21b7c34f87af1a0a1b943ab873d0db60ef4292809903423a4c8de847901e906860d0849b0886100c74a409980063a4401c8d59039238c40e38e1103aa021c28c81b701da07c436f869f0f5e341436e86d70002133ca3380988343107c20c8e9b1d2a48143f58e8f1d0e1774843419d80063a4401c8d59039238c40e38e1103aa021c28c81b701da07c436f869f0f5e341437287570dba1b5c36d84010a4a10341de82a508863a4c20f8e9b240a3a3c7439087066e17740d084cf1f0500e601c8e90813301f46e840398132037406f80391a0902660db8001013237440ce80030d4506ee24d8492833b01f46824099808a06dc0438519000606ec240847f1d263a5c0ce81c31c624ff436e86a90132100420391a11d2906767088087008a06dc28c80030812026435386ad0daa1b840ce93fd1c6207f490a41bb836e06ec3569060837706dc0438519000615f4370946b27fa38440e18e3082db1b6c0fb4165820e52aa09ec29901b1021e0438e90820b1ce4364838f00260532043c165075e000c000813d1d2e146c20e80871c6204146e8807d1a0a1ebc7f386a5036e1d5c0b887c4820b076c076841d0a36000c23f816d0a06133c0dd8e11020a328c7fe86d3036e1d5c0b88442837704240d881b7038e05246ac416d81da000c3bb877b0eaa1b9422181bb27f9021e09e8e97083a146c001800102da374423f808703ca38440e1924b099e081428181850eea34140bcc69f0f5d021e09e8e9702da374423f841d0a3605941d780870006078465181770da615f474987670ef61a8426585030f5e133c2698d051d2a06141e78f8311fa3a649d3908d112d05b6000817900fa08140b68d04827b07a47188d2f000205940f48e31047637440018d0502da1ebc102869b0d921cb43a48e1128d63f4423c82f1027908ee8d1807d1d5d07a60b2800103d2374403e83d303eb10cc247851483d307a429080ed1a1507be219851483d307bc0b8816503d2341429080ed075e1b7c372873d0eae50f422184491d26107c20c83cf1d363a5474c862729ee3a220f7c1d7000606dc82e86df0dba1cf436686d70d5250f48308e931ab210cc0e38e1128d6519c23c91e883d3075c0768165075e00fc0f441bb836e05c20bbd573237905c60008401081205be6108d5882db000c0db81c90d4635620b2c08718323a44000816502da0e8c28884cf000634143d7869b0e5a47f440c8e9482db059433a8e910006000423c83bd02da34143d7869b0d421ce43648763237a132c7498521091e38c46e8946b02e1059633a80011d2e0594334816f02e70e8c682416f9d2e146c0018e9708f23a4401f83c502de38c446e84cb02f21d746e88acb0d9205ca0b7c51d224253a20b2c6751d2205bc0b28e3082df3ddc8d18d051ba20f1423f8b5a82cb3a44001851d1fae3a4c7b88e9502ca34141e2897f099e54c20b2c087169a3a440bd8dd108fe0ef45ad413788f211fc1d284331d2d021e0b78d05010e04dc74981651ba2422423380031d2243d43d7869b0d920314290816b1c6211e40b940c580061ebc35287570d421d8c2638cd908f203120b7c08702db00041d14165a112021c09b8e9302de3a5c28d800311ba04d40bd816d1a0a05947b8416fa1ea3dea0b6ce951d2e43345fc92b1289105961e581371d26) (ReplayFast.packedGroup 6 0x2e42008e91017602c400a8d050f5e03a434e8a7f0e6206e44858e311d26322c1018193091e01dc6b340158172042c6ac8e91080200e46c680151d26242c39787330e721d4ca1e82a50183374405ed0451c61005605c810b1ab202ec05780b100723634748846b008e0ef423b8401002a0034708810300060db405e8e61018241344b086c7079e1cdc74c85490711030674883bd0802022401c8d8d000206e4718820302fe374402d81dd01820f3c3d991fb1d120a8474d40c1807236340dc8e311cc23a44235847700023a642ae90ad0a92315c5a4809d03363e2462140bd8172042c6ac80bb016200e46c6800d1c2200047f08727017a06e47188c8b0a46359a05ece890216356405c8e990c4e02ec05880391b1a3a442358477000203044b98e310d1e359c64540bb807211dc7488d8d08d6005416240b9885e00e46c6800d1c22040c0858d590006000474880bd017202dca0481b7004234148268bfd07ee1afc05d84cf20c502f6748810b1ab2000c000827b017a0084025805326b6341473085dd19160a64743821104ea05e438040bd9d221c4c00a842f007236340068e110206042c6ac8003000202d40db904d0d7e1b540608e31017a0fec477944b099e067c05d81dd03be29fc6e88e8f1a0a0c5481b40c1807236340068e11020607547dd40bd8bba06dc389842f1c22024c01c8001039a148c74390871d1e2b1c2f58b051ca22544aaf835c802b00e46c680bd002a11ac74840bd807236340238e90802b0cc401c8d8d001a384400180bd1c62030436c869f0d863a4400a80391b1a0034708810302163564001904d036e049c3d78d04824f024c02590b107d6045658f8340818300046458015099e0cc401c8d8d001a38440818093000606940d180c103ba077c0db8dd11d1e2b1c1588e9b1d123db41048d050a3218946414015866210bc0068e110072363400180011d22011c23580bd1c62322c00a8f6f1f060fec0188e930802242c39787370e721a94a1e91bd0f5e374423c8d0502fe057205ec1030372475482040158bba00e46c6810b1ab23a4423580470662003470881030126000c00082991d0e005409486bf0dfa421c09382771d1e0834108827b158e39848c58f98802b042c6ac8001036e005405a802114d1005601c8d8d001a042c6ac8e871d2211ac049847707da0d043258b1f27c2012c05780531d12398458d827d130500360858d59012600040068e97085e138c06c8015036e479c0d9802f003a00c408a80b32a5e0cec56382b1231636d200ac10b1ab2003474b842f09c63a441de80391b1a11ac02380010126036400180bd1ba2040482686bf0d8e1bf439c8737287a3a4c24d857708020e0c00a81270366071471885211b29049e2ee8299066209e474340bd801a3a5c271842f021635640498039000250dc08781b5038a02f485492b705ba375419040bd821635640068e97286e071471884e3036a043c74880010126012c05e8401024e54bc53d8ac71609049e1de80391b1a11ac023836306da0e0c74980f58e661d4c15240bd82163564025800d1d2e50dc0e28e310a42138c087842f1d220ef401c8d8d08d6024c0018a6923420fec1b18e9314ca02f423c8c9a801b042c6ac812b024e07147188e9101da146c00181db03e21b943ab86df0ec21b0c36d809307ba00e46c68001077a446417e800b001a03d409e8604825706dc093ce9100723634235847724a5031668280e90189045e1b6842d1ee23de408b91e7159606c208bc36d085a3de45718f71012600bc00e8117022a125c368857680ff00e46c68003000205fc03f801d02ba3a4487194ba821b50fc367941a821700e46c681c10025041e01c8d8d037e004a062ce95012600e46c68d050076016400180010796146c20e807119061a6c35086a50e721d0c3b187570886100407a8e9108d6506c2638e9308f21fac24d80c50de2177487683db0abe15e474d80d9053210ac27f804910e61aca07ac7730e72107428d8e95000610b42188e931d3611f4310821d0ace17e43da84cb0bfa19e4280836b19be3e3a06ed01b00e1004e74883bd1d22000c01c8d8d001f418435586c301c611ac8268013001d010e20d84090762010a05fc48f1ee1010601c8d8d020206fc020800321661b2c2be8fb91fa6049a04cce9128364dec82640878f5e1ec466c4049807236340248dd102023a4400180871a0a1ebc074869d14fe3ee41a5812a810f0264413808681333a441de80391b1a11ac7b88e95080610345ed40879d2200e46c6846b079e3a643468087013a2e3a043ce99211a1a3c0008e5b0b5228043108d771d350126024902100ef3a441de80391b1a11ac28c80031a0a1ebc06286a507b61d5c66c8e9506da10b437885791d36107c3e28401285e0fe2024ce91077a00e46c6846b008e14942198049039a145c26784e30e8e3a52024c5251c623a441de80391b1a11ac024819700ee25841e78e990d1a247c4ba85af013a42344b640778072363400081bf03723564708804b016a50dc2064049807236340019457110e06e47084039810e00e474880dd1d2601246e8810702e202649018d0500ee04da04cd03908de43d48d1817680930124682810d0212384406e8e931d22000c04c87af083e1a6c74d86c9214611e4a354049821a42240848e11010e00c401780dd1d26)) (q (ReplayFast.packedGroup 6 0x4642918577041210345ee8512802700340028869007e3cb48468269179601240aa8031005e00a46f9816301fe11e41d78615198a3c4c77f8def002611ac6d38185021239246df852100ff52040a640778bf217dc5054049800a00fc796908d006221a4027800d208e3f24066841507f2411c1348bcb002235844ed8241161d00fe7b1908d08be03fc0188029005e0014434804f001a11e41e8839b009219c40ac8b3d12520c8c277834f00820cbc0b18df300f6062481480d91baa54bc8618299056209ec319803f00b33fe443b4049801a0ca201fc6151796331402c803f1b3635f46c380491b65016666286151aa23cec7028e5d009303ac04681d7222d00fe009846b1c023a7c7708f2b1caa016c0eb80eb04c21064313808d0e15004e63285a313d50036a268669001a004c19a8159007d004e006801319aa1552009d44d0026060c2ae804f1f92031c46f4039809a06240a0401387ae0036a268669072e00340098acb21f6529c22d810f0072056c2ae810f04d63dcc7748ae8807300340098669159643ec08794a7072e1a34a2682ff232a14cc4b28d64802700e4009403f82aa0c9a01cd08d001a0e5ca26868d00920b74a52803902b20c0c19e81b1007e2afa024d44d064e42340068397289a1a3455f85550c963da48948ca102aa00fe135801880733da42aa400b872e122c3f38155006a3dcc0054013a47e1574006868d0026009c9a985550c923da429b8929036a545a009c00d289a0c9c2aa8f69036a05f2006c39b0d1a144c2438669289a0034192855d091a123c1cb941307b6417c895945b1f9a24640d4923e801b1574346908d001a08c46b2400da89a157484684290d1a00340098899223a1fdc4778f7d205a0f6a009c55d001a19a424385550c96123c346876f2826118c51b8919247d00362ae848d0465002e29b855a8007032c1598ad280033a4400083af007236340088d050076003474a800308d6026a000c0111a0a3a441e28e91001a3a542018013000600e48718d8d1d2211ac46c8011032605540068e9500023a5c21183671a0a00ec0058e3107061cbc39b872d0d4a0f843959461099e38448f58d588003004c74880111a0a000401c8d8d0006123c243819308e611ac1e288d88027003474a8e910022341400183c10f5e021c34d869d0a321cb402491fd2ab63a5a008c001001a3a5401c8d8d00063a440238367077a100c23583830e8e1cbc39a84cf0e5a1d8c93c85dd00220f3c74c809d099a132428c847902d5004601c8d8d1d22003474a840308d60ef40088f3917b5004601c8476800300040058e3100223a4c1d7807f22fd000601f800b1c6206dc0098d590022000407480588003003474a80011d2650ec3a086a5007e002c71881b70026356400880391b1a000c8868059a08a341201fc00100223a4c0058e31001a3a5401c8d8d000601647b28d0522fe00ec07480dc8003002c7188001007e082401f8059801638c4008851900ee34140bf805880ef003474a8003013101660058e310002080a01fce9308fa3a5c02c8d0508f2002c7188011007201dc01f81fd02be200c346847111b500fe74983bb1d2600fc748407787a6016623c800b1c624084008ce931ba212040084041886e4a32008ce93001a3a546e8801100820edca1d404180723634080800d1d2a0da4210800300021cec39f87450afa0f8c8ef946b26c63a5c7088e8f01222b1c8be403f801a3a5421080030f5e03a434d86a50fc61cb43ab927923fa3f542fa84cf270e3a6a008c00d0ff23a52005ce910022041c6ac800b0a3e003474a8003010e183a008c00b0a3e03b40068e95084600e46c683af1d22011c1b3840308861d4c39990bc8017003474a84191d22004474d800b20ce34141d78e9707660f0c7498e9900b20eac6ac8479091e01046e8400b80ee3a3c076800b2a8200fa005c00d1d2a00e46c6805b00163744748846b017500fe03b8e8f03b2003474a808d00061acc36d900880233a4403b8e8f055a07640068e95011a00e46c6800308d600fc682801100b6002c6e880b91ab2016405dc403001a3a541b380391b1a011c00183830e5e1cd439686c507c204a426781b703724ac470840b9880e1f6a008c00d1d2a023403b8e8f03b20ab401f8d050072363400880591ab2037c20394870d6901661d7919c802301dc74780ed001a3a5404681d9055a00fc682836700723634235804700061adc35a86c30e663f7c1c18401080e35648589409036e09ec826801126be3a1a01fc059078a03947d9803e8133021c7484077820e35640768e97001a3a5401c8d8d211201dc7498e91080603d4201890a80ef00040478ac71d36003474a843301b20ac47438e890c4a313474840498e8a3ef48fe4015899e0ffa006ce91009206dc03b800d1c22005474b81e100723634081810b1ab2000c82686bf0d9250fc6e88fbb0179012604c810b1ab201dc00a8e97001a384401c8d8d000611dc74883bd0a3611ac05c84c7099a11e423f8675009237441318f65037238c205cc0391b1a040c001875f0eba3ee4364904d287e06e406040998216356403b804b002a3a5c01c8d8d00023a4c23e8099016a100474891bd290a242a04cc0151d2e3a4c01c8d8d001a38440818003036e026203bc0151d2e0f740624015807236340068e110206042c6ac80030002) (ReplayFast.packedGroup 6 0x142c5b9903906c5037e7ff8b7109e6037c32593ae86c712d45b64353a0722e121a6c34d06a60d8c7ca83491c710dae2d785a7138d0d8e1a493ad15190d4e13d8ad6869b09ec57443378126033c06894ac86430c0c11c431d8f860d445a1431584d22c62189cd6d05210c3612e8144860700cc2a08b1485ff2f445ec8e9d24610b86952823882e70564170802f0ce205cc6c54137826e026217ec7f7247d0bee02783d285cf19346b442d19042199464642c5842e32ba158c16911790ab69128290827f04fc8238d2f1a050a9e733863b08d90896114822514a5040e4418103127e048c49942a588b63d1a14dc22907020bbc38c871b0f0a1d6a14bc2d90cc61c7c3c5930705f615bc225814722d5059e12082d90cc614a4114915b0efe1e2438f878b0df61c7417b82fb0ada3b8c136826f259a078c15685fb0586059c43c428ba08e402c14b427f87024ddc23642158bb6175c3038d7a82e305c414587b70516085414d868f25aa08bc118827e853705c414592ad028a256410a809d254e27dc347929285170a2c14d8da915120a6e2519253051708543478171013a2794ac48e2d1c7508564b5821504d10a0e22c845704d64b5210ac171013a11dc09a8959042a4a4c91f82dd067622e41a792a720063aea10ac135247e0b7419d834f15824a9a0b8cbeb050602740b882151ea6502ca5c87d6842b11bc32682150962222a10ac8ab0692229c44f88a1117a4ecc7f94171842a16cc1418269034a2e5c4aa84b102e109fea5b8be4842b085446784b11735085613f827b17d60a6c295826905e2027414586531fe617dc9a887bb0f723a2c11e8e1503ce08542f1427f85360a9413f828a854b02741418beb05360a9450f84b111424f7c45342a5869228f425886571142229c45e867905434eec9d9429b8a562fac04e829b12020a8459f890511c63fcc68387b91c2a0ba440642a191120a6e2958beb013a1a3c9eb86791eaa1ee470a82e915290a2e46a84b117410a0e87a8bea850314cc2f58f3118ce3fa208fc1ab023d09e6549809d22c109de6538ca484cb15fc90f4263a7ca25ba130c1a718c624bc2d68a7a848f160433c423b8f163b8a116cb8d137216ac7f987bb0f721e043b58f49150e49b4929915b1ffe149c31d85e9170508762998df918ba243a108c34b132103d6a4b80f4841b1a3449340eb913a03aa097c3b1025d004e00e8012840b177456c4203864a3b9a0fbd21f1f2507c62178c3a83d3528472641e585e2142a0efc53d16b907768b78e1c83b31844a8041d58a7a08820e0c45d1a5906fe8188460837714fc65941b98a72303a021c045008506ce29483811f6d06962c08ff283470b8c6da41a18a5e45720cfcdd525c506766a190e283370b2414940f581ea53ca0cbd03908de105422a8c6b1f62180a0c2c2c1139505f68db841482f30bec38f877e82ef17e42d0933482e70cbc41c414981c605220b2cacf15920594559417185ba4ecc484400d8b9e00320b7c5c5211905ae9f08d5282cb4564549415d9c4e3ebc723415b9a1a3aa41328e6482ab4fbc73c414f9da639f41328d22829b3eb490e413d9c06345a095c671025504ee2b28ac282431a3c090870315d104de12d869482631a245048a6d044a2b92095c31b223e0cba090c1210819049e18994c082430f9c0498aeb024e0fac09084e301260a447c38c050069049e09084e305ca0d02090d17101464d6208fc98506810466286912e821735dca174109962210fc59041078aaa45bc09841038242047c53840ff89ca3d1a07ac5330bde08bc118949907ea00d2075c26901cb0b749d540df889e33ea06eca93013a420a063c7f7267901460288109038e04ea062c2410001030632a88130ad902f668081ba80ef01dc50940b981560a4a04dcd2304be3b4a04cd4271a4501261678235267a33cc05c8349017639a419782cf046a33cc99e80b925f2012497b8349017608b45128e6b02c60d2405d80990a5a15343c486fb0e120d14136827104260a2c1a686a28133058c734832905e239bc04d86350cae15343c487810df61e9c95585f3013233f413883cf00f2060c3f880bc8137058c734832905e239bc33c8f55199e1f0429585f30136026437c8a93296233f413883cf00f2060c05ec99529da353a05dc2c1132102e6679933d25ee4be450d80b9181218e42359133149902e611a92f9267a4bdc67983450f6e0b3c1978e691136286c25886392ac633ba04dc6790f761e040b18e691cde15447aa83290a5a0bc404c8cfd079e060c73684811b9902662af841f01d21f8c3d78e6d0d3615fc7e582471cbd01262da92f8807f0f6c005c00b0ab9004628d82a6801700fc008804f12fa00fc347804f0122024c06380d122de525c7e4804921d6192432586432252512c819876f21b2002a024c68f01a2033c04980912066125495994a30fcd00fe024803e80ff10d41e84049809e52dc6c1403f8022013c46f40298caa2c8a009c029005e301a008c45f000a21a4027800d0a8a0ebc846803f1e5a01240b1815500f609a45e5801321d6192c3218cd51ed2523c04c8191021204b430f80051e5a03fc23c801100fe158c04d8e491e7e2c7452c8e3c813703b429084cb0eca1d743b087790d921d4c2df8449048210044a1814f251634f203fcded1c8e14840eb807e8133117c018802f1a5e))) (q (q (ReplayFast.packedGroup 6 0x193a142c82b105a10f4418424f8c9a0b5c8bb8474848f45cc54484ad150507ce17e8dc881d72ba40758dc882a7054c78d824682a740e40a941eb8cea01220eac4bf1709054e12386550b023fcc5e685811fe638dc2c08ff3073e0a6425e815308ba4ffc46a41538b023fcc14c84bd049e07ac46a9155073e091c328815710220cd40a98035049607520a9c07902a630144d141eb8b020a6425e8ff3051207aca5282c70fca453c3f741eb844616047f98289050a2ebc14c84bd048e18dc31a82a903d615343bf876911560e7c95984ef10ee135c0cc82fb022907ae15482230b023fcc0f58bd70b020a6425e839f0512093c0f58ff30cea18e443b92a70236235447c92b303e6029476d42a9a2e616047f98bc4853752dc13542998b023fcc5c842898b023fcc1b142858b023fcc417858b11c9093e2c08ff32631083e394815c83e70b741ad824d223d07ae347858103d605c412386550cae3fcc5fb861d120a21f464285c70c0e20dc6e141eba072160412386551fe619d456d8913145e055c2e3866c8113022415441bd81123e2a0c2c089209d05fe0448c4e82f702247da416d811244f20aec0890d7505262ba8b2e822f2f5c0c28a4c821b19bca0289e10b1904161da88ec81c30e04114829b0c7a18fc2a7878708d9036e90f82ac817f10dc28a40979ae62f5a039d1070a29016e940839f2a863482026c8b506fa0dfa022c5cf0aaa190c33f404395a22d4201bd24d147d006e6ad8abd050a39a200bc36d06ea165a007c3af00e500268ce800f01b603e407b80170036058c01b817b22ea391c6f685211ad6010c0db815d2492045c2678f0b0832101400486dd1a1500263a286a907c20024aa9404383ae41c40228efc806f003c00d801701ee391c07c919d1b4a45d41c381911ad6369484886ad0dc2148489881db1e1e02fc77e83bd1fb1006e00b800f01ee391c07c8ed1019a032c8ce8d6b0106472c8c99199003e008473d8da508f20e9c04b855f0d56038436680012166093c6f6830f091653c200bc00f01ee391c07c8ed101b646746b58f0500be106c00b80832396464c01b8e7b1b4a3bf46f1896905120e1c02188bf136a052415f81ea802f003c20d80f71c8e03e406d919d02c614841db801702f637b424081d7020a05b200bce470a4235ac6d29175070e424435686e103e5003e0428081009a3bf46d2800f1e1e005c782836502c611ac1d9810d291637b40bf8e46802f003c7878081009a0074042919d003606dc00b401b9dfa369423581631ad6006c0bf8ded287e1b2c3a28fb9239e389c0d88117099e3c2c203836708460f8200dcda51ad6391c0ed851d1bc641ca00bc00f0102409401b8021003602148ce83b1074e0e940308e7b1ad6157c00080e11da23c3c0b180171c8e076c28e93f320e1005e069817f05663d02007c081009a369477e90251cf6008400e801b003e02140b1919d00b6003c00b81bd1e0a41942479251289a37cc6f681910abe335c030810101a607f4000904d053226845f3820f0d7e08a42ca41bda04a02040268da51dfa39ec23583b308ee26d454e82290aba2d8202dcda51dfa35ac0db8387037a05fc7138ded0362479c2678f0b080e016c78283b30902405a02dd0652156082200bc089010201346d28efd204a39ec01b80210036007c0428163001e0f8c78283a5091e49446f98ded19ae018402d810108d641344b6800112c21afc1078379002d0f8e0428081003e006c77e804d1b4a370c503400f8866003a1d8c1b7233a0f8c007cf051dfa02040268da5010a058c8ce8d6b0762003a1f1c4171dfa35ac21684351e16378c1b390610d4e1cb490883e2860f1a2c183844317190c1e345845b0cd6111c1cf85c925ea3d9c28683070b222834982926c888f1a2c5c6845b001a0e142158b2909de435c929444388b600348138f9f09de10ae5c38b9118722e220bcd23d048205e2210c1a71d850ffe4e8834087cf0e043a692408783167c91b40d58b460352140c4d10f221f4c53041a581ea50d2046c0131f55022e4fe828081130224210885b0782023404581a50f761ee411e8f4910be179442c83e725c60d3c7b5925d07fd06961e08089034a217a044c80910020f041348089109e10ac1a587ec8857032491940898782207432c82690842216c044808d04ba169c33c87bb0ed60f9c7ff8849218e136c41f84512072210a210c68f109610843f68443078210ac3ec84b502e23e5441f4443909610843f683c10886213c1c488090686209416e8fff0676217c424834f09e63fe2221c80908421fb41a1882501922002215c4c307830f043f68421869620221ffc94710a90f0642e868d07810fe60918b8487830f04400880887831fdc34583c087ef0a54149911d19d10fae0d481b914510f9e412834310110f5e05583c7837217ba1e1c0a5015602c47ff81a70522042c18181b917dd0f06425883b087e216a1ddc57b1fe10e26134850b07120ee61cc846e87473f744cc43998c9211541c7c45716290e265538383845a0e0c4b5438586862a1a1c1c38304ba12a425892ad11910e0e116896b045a097495688c509862e52116d039045a0d8e5dd84b5172108b61348363170a08b41b1865304d231c45c48529150e40ac6a4436386c609a41c08cf1070612d45d98c71176d0e0e2d384b51fe61eec50b8a8c86c7) (ReplayFast.packedGroup 6 0x1ee47a48b650d1e2d9c4da8057045e08c4a5b8b6b25be194c87c827305ba0d3c5b18b51274a091a1b6c5d9020d0d9e3e893c280ff172c846807e86cb2d84347838886c71034a044317859e39a218ac5d90aa9075625c81d4853312d493642839c322a120f7d14f22d9030e47089b48037356c00d80c31abd056629a896480ff010418a4063a47e010634585cb0d1e018c0209039007e22c2031c0410d1e172c03f815900c60a6428a84370d160cbc09d817117950566141807e808301fc0ac81ef00810a0e141864b062d0a0e2e58c930d1e1454219843724c625ea0f7c5cb192607bc325853112f507be649855722820944982921e82b3502c2e581590d161a3c0f7851308664fdc00583d883df05642e5868f0a1a0a0c57582090c6645048d541598d1e292c288815904121a2c141415981a21452020c07f0082056406881ee853302fc2c841ef80fe1a3c02085110b9643940ac81f109da06b40f7864b0c86118c2ae41ef835a172c2ab93e504d50566347851480c71a3c0f740418b960104005919d05320a4a020c1590b961a2c03f8c9300820ca46728ce1032a08c416493e500c501062e5804082b3172c345807f02b20ca4020d4a505ba19c488f8555228201040ab86490b96336ca478bec82b34e0413489c880ff172c03f8363294a1554324853506ca09ac0ac8f9e86cb172c2ae43638b960d8c2ae406386c2018a1b1c5cb06ca45041b180d727ca459c11885cb163e4dac31943638b960d8a1b2c5cb05920d8e9e3924480ff172c03f8554862f172c2aa407fa64a0c5c345836327ee172c03f436398461a2c18b91070c9644a429885cb08722fec69f86331efe069c95d82c702a50c5e32591290a62172c76a43079c0e33e216dc121245a308a163c7b91e920d649538a6112b10aa63ac844f15be11b408d876b102a1a345e584bd1156278c1ac8de719a207f40d3819903a6431c92080ab07ba2d5454942838fee23bc6fd423b8dd6467a107c24f0a620b74a52824724ca24420bcca8705522e340bc820f171e1604178883d06862e4411d93351ed6325c14f80ef083a079c0b6423b82ce2e241548b8d0be617dc163420fa4a630243fb81671712083c2e48179004e230c4dc868d170a0aa45c68b6d172212ac5c08307070a2e0c594932f05ba2e2c9d285391629083e34682a9171a2d642208b8482cf30241548b8d041e17d45c58167066a2e1a107d26d181205e416e820f171e19ac5c882a902ce2e1c5c68841047644ec3e8878f05062e2c18b82da850714cc1414317857a059c5c3820f171e2e4432d82a90abe05e45c685dd0a5e185414889b90b462d4c2b5825f062e0edc5ac43179dd6173c75e8d3485b703544dc423b82f20b74570415d81de10740ae420f972205e47b5834f25c649b20b6c20f06ad059e5c882a9171a15142af816d02ce10ac4dc416d85522e3432d85f9227631044dc416785522e342fc859b02ce18a43d38781150e0f044dc4167883a079c0bc82f1107a0a7c077815d0e520e141ab40c18bf2166c29482f102a6030495c81771fde3dac3e082430f221bb485a841b01de05b2069c0d302ce2e1a069c0d316b20aa416d8b8c82f30aa45c6823b170e034c5ac8179171e0b6e285843d16d908ee0bc8167171d05e63468b8501a62d6415484411719034e1548b8d01a62e440bc85f30bee462c5c5417982f22e3c069800d17022e443468b8513722be498587d10f1e08ec8b98b8884770aa45c687972af62e2a0bcc0d302cf09a4543834316520c5c60440d3970e034c5c782691722059c5c4853905522e342d38af90cb219e43e0869904ba142c543834914760d0c5948fff162a25bca85416785522e342d38af90cb219e43e08791199626e2069caf91722197c5c382a9171a26e42d5816717121a345c285c90cce05e4543838504522ca4604925301a60e7c2c193ab12822e0c5c587f711ea42ea069cb9105522e342d58b8510822e0427a8a27171614e46b785eb1ffe184c0698511002105e63468b85118605e42558b8082f317247b38b910d1a2e143338af9073e05e411d8b2906ba0b6c1b184ef0d2e1c8c0a3823f19aa4a021b1cfdb1e420b9e28e8e4e8477199c1738e2b2a3e335424a845b1fd64a620bcc667069e2ac4173833a82cf2e1c1d78af905522e3454389b905b2166c331824102ce08a41e08fe302f21dfc241823a858f50bc5c542a98d1e2e445c282a909de13cc5c18a8706862ca491c880685531a2c5c78b9105522e244dc85a5192e1f2c2f99547069e508c93642ad855a0b1a19ad26d062f032492942c7858e1a2c5c742c785523fbc5c442ad84522a1a154c2a927e22e2a154c5dd17222a1c9338b870a561a2c1548d07171d0aa611489b885333d7c2ae42898d1e0122142cf3d049f08bc4074247849e0b748b985310cde19d40b89497050a091c40b8a4f0d1e0a0e70485ef13fa4bec7c64247850a05c4a4b824f0a6219bc16e864f22e60a0c18b917302e2525c12785310cde0b743278283048e499c2ad822302a61f0437c8581262e12b470683cb04e10a161a48246849f091c1279173068649b459584a11649093e1428347048e0d0c142824f100a1fa2127c5310ab608bc111824702a61eec38a824e850b19d48b98dc927ee1fdc298855b045e091c0a987bb0e2a088c1a18285049f3cf4298866f049e)) (q (ReplayFast.packedGroup 6 0x156c875800523c60d3c7fc829b263101660b893ff08b600dc95991f508ba112c27780130316062423b807b030601e40a987bb0ed60244015805909ae066408a8e1280b300aca8a80d9049201648f14091847200d4048808f039610344d1408d8122023ca4b8d470396268a016c02d048a03047b194330312077423b808c83bb525c6a3408d950e128c544882f2a2a01ec02781dd039a067c0e9808d1b9202c424d906d064107760a981dd0a4a13bc1548037247e4a9c92982dd275d07760ee882f1512128c92941dd95d248fc19082dd03490306a19802d29e609140ee8079031606240c1807b08ee030429282a90cea0124760832b01ae4c1428b8c6305222cf4800945902550cae33a804905a60a42154c4ef02a61ee47a4882f07de22dc8a6881a818353cc33a80491d8211dc54a89a319a2074c1e180c107d606a41eb8b3d006a47e4a36945081830664a7981530f761dac01b830312aa0a0c936887701820aa42278d4513ea135a122d2dd03bb077445581890d1e11dc9aa41dd89861a3c546402da86605c401681dd0b02062c1e884870a4a0044546402d83ba05c4005867128664ffc0ab807900f64364813948f072e13bc122864f0a8600b410f911f00b30d3c6ea8058848b202c59e41dd82e20f3c0ee864927fe50ca0eec3cf02e2054c3dd876b03b6112c22d845d2866055c0c58189092a13bc7b781dd0656023c0a987bb0ed605c41e781db0896116ca19818b0312055c24a84ef08ba3dbc0ee832b0ab601e433a8d4f048a092c12485d306c618c4647432b806e103c4d18aad09ad09161e78d4f09de470c0eec005048a0d3c7fc8a9883b719c4aa4864e818b487c062419d943a041e0ce842b020e013c09a8269292e3d14119419d84d204d429b8033020e462c0ce8e6316290676083842b009a076c1b682190cea115420385710bb1041e09a8107068e10ac0ce8269292e2ba491f8231045e3cf4a4c8c74833b0d1c083842b03b604d433a8269211a17640ce8871113207720cec1d9211a3ca4861819d06550d1e083842b026a111c134834708ee45bc7cd83d50f3d0d1e2158107026a45bc7cd8346889327541ef89fa888f11bc1dcd0f50c92115c58a826886db16e46ef410784d20ee409a81db0cea0db47318329026a10ac1348989020e1fdc02690c31f5a41a40ced16f12ee3de4229819c88873fcc52b867888573b6409a41db83b6013434781d483b704d40ed82690a66156c7d6842b21ea2c52215c13504d210ac2e081db0a66156c7d6890f009a398c693432b809a0cac834442b826a423413441db826a19d403f418583b60612211c6530cb22c2a09ac04d026a106625c8178826b106412e8423026a013481c89f08847106412e92ad009a438c4f84419828a106481c804d255a11a220cc04d09722e1a203c329001103d6a4b80a301e9100625d804c87c712cc0264037a63630dc3fb80370d162eac1f18ba3087e2dc21f8d2e306ea167414a43e38d1a00da15cc33b248a441c15c8e50877b0dd414a41778982013201bc177175a00dc81c8b930d1e12a45d14177975a00dc34792c902f104760648040806f00dc5d48baf17562eb401b826902a61ee47a482f1013a194c9bf933b21f22a2c1a1829f03ce211c1ab872902b900de1f88bab174a05dc01b94b7175a047428585a71aba19e45d787c10f222bf44de8ccb07c6100429c85f31e96458c1a78b2d1a220ef20bbcbad174a169c5d68d5d199e17cc5d78177080350bc5d3411d823a2e941f8cc372636032470b411d8a8a012408e8c370fee0fc461b87f707710fc65d681530f7616041f8822915150fc64cb89d3142e277a08eca8b175a054c3dc8f490f761e042c092d10a9a4b8c2a38bae808f011c08d83af255a11d445e8399080204720a6c53320da2c541f8814d29e5101621e804c87c72bf46658ba6806f00dc5d54197832e11da1f0c5a305010f562a0802f228e541c0d843bd84d20cfc47382950786268a1dac3bd009906f621a905a823b048c08e81bc84af162412b8033074d0ece834804c876332641364385870a18042fa8cc2870f32d41ea8cb6870b32fc65e437fa7c20a4a026c04d146107461a18148809b0dfc026868d03a10d96227879283a30d940e88b6686ff1fdc9c9408b866e0324045437d866e022a1b2c68b009907465ab843f16bd05560aa8e7c809b2da40e881530f723d243dd878127262dac518804d16d24b7ca0580c916c207449718375069e0a546e782230b0215320e8ca31009a4e4c96f80c916d20d940e84375814a02ac97182dd1baa0d0470481a7125d01361ba804d14610dd65b4837504d2054c3dd8781013a2aa46098c1122c101365b4837504d2054c3dd8781013a2d948b0822325be01344358c34809b0dfc5b492df06ea09a40a987b91e921eec11e8b6505ba29845518781013a463c3298a9b009a45141be437f86ea2da45b2852b0ca640ac4da437d967e2d9a1bacb6514620dd496f437982920d0c082437586f22da41ba817120722b6a1bccb6906ea0de45b0804116ce1fdc02b8231045e088c4da81b7013a3fcc9bf85f704e61eec15e82c31d16325c38a876b047a459c1a784ef16a248e420e897f2072137408284af10ce2f7c6018bf9274a3d5c92082d71f8e0bba082c10515190de652a89cc86eb2a0c5b08b69262e09a45188b6902a6) (q (ReplayFast.packedGroup 6 0x13cc929933914cd06c628581530f761e0413c8223152602f443581b10d1e2a520d8c355254d028e54a81530f821a643dd87810b0202f416e93050682028c631895d1e8e007460a8c6d0a4e15341118291057a4aac4b892a6831f054c3dc8f490b023dac7d0927f0be60cba0a8c4e7006d03069008036817b02f42a28675051102f656b80c10f6e02f444584b11c1d02f65748dc9278a02f401b40c1a072222c2548a2a817b372498c940b0182054405e8ff282a3169c08cc68f267903065748dc9071228ac00c858102a60b7493f84f327660d3c533888b067a112c33881a721a2260205ecdc920720a8444540478a8a011c178838904d21a3c1a18a950cb216bc33c87c10f222a648b18ccb0be650bc548404785e20e243478b370cb216bc178825d04d219e43dd8781026a0794593882314f229ac8ad8a1704520dec296926d008e18e202cc4230cf100b6016804d00b240e40ea4069968e4162016c0bd00b2055c33a8049207200b40c78069026603047608119073e409c6a284952652116c7f541198cea00b42e983da818340e408d81530f761e042c0822312de351c860821b167a465418194d322be09e2034cd57134500b633a80bd0b0240e4016804902ae0bc423c81631dce4b4c0ca81b70266266c90391671e3a174c6f68e4703ae0544366948c80b319d4024903902ae02f4a8a882f0ce252dc08c805905ba03040e080d9014a31bc0998b4f052609bca6d85b7091a067202cc0bd0ce2055c4178675207252dc08c9515233621bc055805920b227e4034824d1dad01a66c2812b00d201347c0919d11d50166a5b858108963d3c02c8fab049207348e1811b04462554936827f050504664d1922112de06c4909818f000a013c89590b123c604547ad40c18196030205ec0bd0232055c116882f006e19c40a9923f254e40e416e9253275e13bc7568a5d068248fa116c119017a08b464e830d018203cc07d8292861b02f491f422da07202f41a6822d144212d44a6422d925612d44964119861a02f608c813503fa08b405e87f725ed0cbe33b8036817b046409a81fd045a09a405e864b12aa3ffc15c40bd823204d413481fd045a0cbc4aa8fff0bde0ae4289864701790cbe08c8e0904d1046608c84b51f2a05e208ccf9503fa2e141a3832f02320e6c25c804c82330d1c0fe8f95170a055c08c8037089e0d8c277849486c70b740a98a6717750d1e0fe81fb018230fa197c1fd187d0cae8978036860b128402643019b3200da16dc2db1d450aa60d383c70bde17b405c853920f50a6e04e8c96850b2e341008245294a3d12137d3051aa9091616e822f1dae4d1a100d4a505ba0a1488541db9df63be42698e20837b33d42698d28833b349c1e9804c832f0314345819d16de2e740cb843f172906765448349069628f43fb894e832f1a34062ca891b522e7c0cb80c5255a23120cbc197009a10645cf4197973e03144628daf255a36bc5cf8197172e0804544884502f22e841a48ff3147a1eec3dc8781142e3d245b7850b1b8e09bc5cd4197974226ec4638a3d15122e7c1a1834b1656253c08e80c9173a2e6c1348273048e2e62062c1630cea2fd40628197172d03160628a891b5e0d0c595824717322a240a987b91e920d2451e80c9048a2e6a062c19d018a2e5a0cec1630cea2fd40cbc675032d03160b1819d04d219d4a7989bb02c60cb457d9173018a2e620cbca89173e36bc0b1884503b60d341c48a3d02a616043dd81bd1736065c8af834302362cac1ba8ce9052506f65cf81db0712054c3dd87810b0206f48b04245946a2e820edcb9f03b609a404e8b9b02a61eec3c0819722c1076e12281da84df0fc49f342459b5e0d2451e861f08de19241cc845501620a4c1bf8c0c840316042d3838303b71a3c5ce41bd9512065e11489ba8313112c26b418389aa0f74209408d811a105405787f70122228a046c183011a35920c1c46f081a0fb40488415208e40e432485eb07a606f41ed40919b7243d423b846f0c9a2c4c956923e811b4f540cb402d8cea00b419740698c962cf41cb81da80b31924459402d805a062c0c4818300f60164046806901220776a5292e3033e2b1c54f409188ee1254292896a80d311dc0348495068605e42518b2a80d311dc03c84ef00d21a3c0a987bb0ed62d149ff801319aa20448ca94a1089600dc4cf84d480d313bc03481530f723d244ee834316622cec8b9929f166501a633a854509de01a41e885d30a7219cc33781530f821be42c0822904de21dc11f8ff5192d023602c802d0316062423b807b00f201a40a987c10df216041e7808d0a4a1a3c277843303760cdc59e819f0ce60244114826f047e21dc64b8ff90be60d3c7f2911f075902468468954811b42342c0808d046a02444c384b52606296a048ce7f1b1238bc23585211709023604694a505ba4b8c1ad83050602375485085f107363aaa046d08d0b022d143388397011a45a459e82011302121c0ee408d9f1202341cb8b41167a150449782391502525202cc18b031211dc03d818302e201641cd8091105e0304709409182e20f3c005807b00f216041788f83012208d41b18cf315d902467c1817107360e7c1cb8671018209142438513081a1ae40488fab19a23cda122c5810a4a07760088c3e818352940cf405982e2060c95993ff00263354277845d00b2) (ReplayFast.packedGroup 6 0x462c2bc819c813b45cc083804d24ce028c2dc84b908861f0437c809d04460f2c1388fa5020e013425c8335001502766b1842a80af00bc00e80310e1d002e02b8675001602a404e8d65008230fc14c80dfa806173204ec057001602a40318d6480af4b74005c09d00ae002c063c7f7254d015e00580a904d2027402b820f10ed015e02b826900161a3c0a987bb047a2f4c5eb8bcd230a4a9c43b83dd023d015e13480a900161a3c02b824716fe00dc0a987bb047a2f5c5e6936d17a5015e0548057013a08c4117800b254e002c05490390cea07bc43b82dd041e33040b9812d084102760059318807f23ac026400b807e002c574403f801648fc13480a9001602747f982dd041e0b1a005c0a90d1e028c063800b04d200fc02680df13ba12e414240df84d2037c139843d16ee2a141078e1881bf10f45bc403f801602a413480c700ae05c434794b7046208bc06f803f0aa6305c135933108ba3cd2005c0a90d1e028c08c80eb00162b542f9826901ea32b412340f5a93a4a5c56a400b948e03ac08c80a9014609cc1348a45048e1714005929081d7031c08c80a3009a03d421e8a38818f028c06380eb01eb527480240eb818e1fdc07580a3013a3fcc3dc8f4901ea4cec9c740f581ea09a4178803709fa13ec43282050ffa286c16182bf068605b207ac09d1fe61ee47a4865321f22192063c68f018d02a6071802d178a194c054826902a61ee47a482f1005a028c5df884d1782081487c933b057e079c0ae872906ae00b444940a98d1e02a2072c02d25ed02a613480f50152039416d815305ba1ee47a4817b02de00dc68481ab069e43844d7417b805a2f120b7c7bd005a13cc9d99285275e05bc81c8c1d07be31fa0b7cc5307be306a07ac02d0ffd03960168bb081c700b40a240a9805a2552051c345015219cc05180c901c62492054c1c117e202a2071c0a90a3619cc05180e302de03d404e8ff30f723d2402089c701ca0a6c99d807713ce45cc100810682df028c0718673015200dc279816f00820a6c03b84bf22e601320b7c03709e6462c2f98c73192d039625a80a881c702a425a80a300ae37d433980a90a3219d47e080e51236264c00c816b0b9a00dc4e384f301c64ae4026816f1339039605180570ce602a428c867501ca225400c816b14a200dc4e3908d09e6171495c898a82d706ac06e40e5809a038e25f80a8817b51bc01b40a98422247401689c1137e1a3c4e380a9068a09ec33980c902a61ee47a487f31396271432980bc81bf08c411787f70b7a06fc49c40ddaa2e412a05ed33b21f208140f3829f02f502a613480a3068a2644339834b01922472051c9c1005b028c01680a90c92115c22a8b1501ba16040a987bb0f02028c05e89a3044606c205ec0bd01be088c8aa80a9017a00b432280a308aa19341cc83fd01ba1604229864905220a5406f80ab158a3afc4078ed70d1e18c4317851101c62a4c1bb88fe81c703740548581089608a417489c30dce271206fc0a9005a028c1cc80dd02a61eec3c0858104f2457c08d847681bb00b405480a30771034e148816b052902a6237802c80b334ec327404788aa4dba016c02d07121a3c1b580e500b200b412e826901462dfc7f987bb0ed6011c7ff83a3006e126c15c83dd258e427427c864d09de124c5b7404780b2028c0168af7008e26da02cc02d01a600b41c4868f06d600b412e8269017a02a47ff8037089e0e041d183dd04f612f402c87bb0e961dac50b8a230816136c071906a815300b412e83890a8a04d433a80dd01ca0e042518cf101be12f41a180c5084619e43dd8a230236379c455858b03fa02a466840e5805a034a06ec02d01ba034a06fc3890d1e0daa06ec02d04ba0e241c08cf109461a3c2a281350cea21dc4ee8de70ca6169c33c84bd0f7622f450b8a2303fa29f408d81cd0b1602a60da9564805b028c05e85450b02054c3dd87810eb202a40bc80df01ba0cdc07282a70946248425e82ed0446268c1de88bd005a29f2072c0dd02f203940ea80a3050507560a987b91e921eec3b587810b02028c16e92e306820d3c0cc8f6b1b9e17cc2f683dd218e00dc7ff917b1345037605180a902a605e406e87bd05060b745bc8b7b01ca194c1b340dd82a61eec3c085811cce18d406e40e5815205e40518545097a38ec01688d481bf02a433a81790146151425184bd018a00b490a40dd82a61eec2c08381142e0372054c68f0b02054c3dd87810152088c0518179124216040a987bb0f0245843dc8f49017a15147098c8903aa45a41f88b7881531a3c05e80a3134645540a987bd1c260cc416e83bd03aa02a45468a9301be03949d4803681bf2aaca1493ab006d02a6329815302f23524054902b0a56037a0eac17901522dfa06fc2ad16e62de406f8b268153054c3dd8581142e4aba051c0a9014602f420a80af03aa142c2a281d707aa08e413741d783aa48fa054c0a3017a10540ea850b0152023c91f819f07d2423a051c0a303aa142c0a987bb0f0216040d8d16112b1028e0ea8dff0145063e6a38ec08147142c0ea80a303622a34953818f069e4b8c91f40a38d1e07540d8850b017a15148b480a3247d07563fb80bc8363142c54980bd0b0206c454a89f71531070681c8170836306c428581530f761e0413c8223017a21ac0e08121247d07065468153006e48fc16e92a72852))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8493440478d1e011a031c4ef09e60caa02cc3d11a62013202ac3db007d010602080550d1e016202ac04120721a3c05193f103620154a5282dd068206940cc800b0a52018c149829505962bac8a4822303ba07a4643853f0bda3aac1ee83f3006e05c426c8ea10eda166491340638082028c02a82dd06820d6ca52837510c642c4146805300c606b41ff8e35160a085ca84862b19c2027a031c04101460154a52837510c60b740d2835b264d015634780410146441c82b807300c601fc7ff8055074501fe945886280c7010488380a303360a54922864b067217bc900807f1a3901060ae804100c60a448aa83bd279d01060318291052a025416482cb22aa028c08380410016047c01b9085033205ec09583df07cd047e9e78dd502ba07c408f40f588760132031c0a30d1e0d3c03180f501c64fc40d8800b0a52088c32d812b02ce0e042a7815d0efe3ffc7a4816d0d0d018e020815d00c606ac7c395170471018e0518223020e0104005803700c606640bd812b018b113c729406382ba018c1a080c5015632a206fc2e5269d031602082e30471028e3fb815c80c7018c9e7811900c60b24165819f294a036415e834f0d1e1efc08e800b01be011c0518599029a027c0bc849f0b62167c062804d274e06c206fc2dd294a321c1a08e09077a17b40d3892f009e10b40ce40a3823a002c083804701c6053404f8179093e08a41d880c5126a08fc0d88c190c1a4c42031c19f02ba028c1ad819b052202e403f806281470474a9381c52109018e0e2909a80b30574023d039008e067c090851118463a8a024c1a9006d011e0cf9039009206dc0838063001614ac071811901ca065c16c8047006e05cc6924047a072011a024d03900b2067c0238171025605340da843b009206c202cc19f00c6041c005852b01be45a481c82dd008e00dc0c681710a22114405180e3025605cc0da865d1a72427c0d885f305d619bc41b8db102720162051c16501461dc432e87d515c21a1a06fd0390189018e06f80628017002c5e141b98016234a0dbc00b05a106d600582fe82cb002c0b241b180162f2a0cfc00b1631060e0058f2682f7002c5c7417380163a720b8c00b09e105be0058cc482db002c552416b80164be20aec00b2575054e0058c78829b002c5dc413580162f52095c00b16f904660058a96820f002c5e840e580162c22071c00b17b103760058c3281a7002c63440a380162bc204fc00b139102760058c648093171c026402d90da00da011c385070d002e005809d005a008c069402d805a01244aa409d9b920126069800b009253cc064816b029a032406e949713123e8c0cf932b04c101b6129952915a10126072806d0092034c005809d013e0b249228fff0fee192c2f785eb093618b41e8409fa3060a4405c8fff0641027633a809d005a174c03680db01460ca45de9179160101b6069809d00160b74a52806d0d1e027c7ff837506824c1414981a7020d027e33a828900db002c016809d01a6054c3dd876b01ca529416e8fff06ea0d0401b9305052606640d3810715d618247048a650bda192486883dd218e136462c806b89e62e12024c0d3036e027400580a3005a19d402685b901c6175c09a8153294a1f0437c804904f63ffc1de8375260a088c910896f05263ac415e826d04e201b403581070d1e1fdc7a1809f162a19248c4410798da41ec67581b92656394204fc5dd1e861e5476286af1ae10126083800b013e14fc32480d301c604d433a80490d1e054c3dd876b05ba027401685ed1d620d041ee81990356422c8c480370f2a1362083c0e3026a0b742f9833b069e041a04fc0d30016038c09a86750092529416e809d0232007c00e897b02ba17cc3058609020e067c1a7809f025623ec09989f282bb17ac0054119801617ac069800b01c604d433a80490d1e08d4a5282dd013a175c051804d0b7200b42f98609033e041c1a793b514f63df49068795192e04c47414107805a3dac5e240e3813a002c33a853327ee0c52069c0e30016034c07ac5cb2119034e0058ae9013a0df491f40a9948a0b045e4409d801602a404e867527e20122054c00b0a7202a483e815d01a603d42f740d38016057429c93f101a600b404e896f162a3ffc0a240d381a6002a07ac3ed180a2c7c4a040af8a724f8430982ba815302a416e815c8153027405781eb01520274005868f0cde14e4327947107ba112c0a987bb0ed600b40838585023200da057c09d001602bc0b680eb01e905b600585390cde05743278e090bde05b4980415d805a02744aa40af801602a404e802d015e05744ff416da5f617ba0aec5390cde193c2c2838e82331e5426a40af801641f405485390cde193c22581530f761dac04e867503b2041c22c808d0b0a23cc01b8119115e0574057818282bb02740168794823308540ef4107805a27fa054c00b01d602a4005867527e21a42075c5392942032c78c40a9801602a4075809d01eb076429c94a1005a25540a2942f25c60dd456692d90a4903ae0058539013a4654337864f089619d40758289005a4c8a075c00b0a7200dc0a9809d005a33ec5e240a9801614e48ca866f1572193a04ec00b0a72027412380a901d648348ca8b1481d70274123800b292e45cc29c864d05ba03ac59e83a127fe013426288bc81d70b749328dc88153002c8b9908d1cc6) (ReplayFast.packedGroup 6 0x372212cc20d04b10afe4e381d5137d083610683e315610aee14982351c4630fc1f18178857300cc06682ad074e04ac07980f701f60ae42bf8247057507fe0ff8bba8577042c1168415052608d458d80c2857300cc06682ad074a3de41d380f7005e00ac00f8df1106e3e9ca66905714f650bc0b281ab227e06e2156c0f703390aa64e58077039a348a0bdc35d124e1b8c0bd42a7a07236e41d642a18256354a005d3bf00150116022800a843b0874005420d841a002a006c00d0015080e101800a853f37f4005429b98fa002a14cceeb00150a3e214800a851355dc0054285859a002a13fccc70015009e013800a84f351dc0054273a89a002a137d29b001509ae881800a84d33d9c0054261864a002a12ec67b0015095e335800a849f19a4005424d8cce002a123c5c3001509162e4800a8487173c005403d8cfe002a007c25f01ce00f40078242847f06648a98166847b12dc0bc423b82ce0cfa117d26f02cd08b633e800a842f042c546421584522f12108c46b02f1083e76b80da840310d430d4177880205dc5c241ff83aa29da0f8c033115907a60058b1f24aa49120f2c00b0d16045c18b41db8016003419281571bfa2fcc7728dac8363223c0d841d78cb619745cc41a582ce0cf432681a4838306ac22f810f0939040e4468241020506f61fc8a8c837306e40e081e903ae06f20e0c1e903ae34aa0dcc20103ca26ca0dbd357052a508c148833f0c5e0f0a0d9c00b06862cbc4df8669289a00342e48bb1176608a419990ff069e08fc120922915fd06c6103895b19b906b6951800a834f05e40cb849f137d067e6f7847f1e21060e00091d308fe565a0bdcb99162e31dc63d81f913dd05ce17a8eb923a608ea0b8cc39160d05be3408ece82d733b468d809902bb12045cc415385822c1a0a6c077142a284209ac1c3040d04ae345800a823f343c0f28ec8823b18540dd94e0823303d40ea8b7a82171a3400541078c9a0bca072cb1f1301038e7ce8c8a81bb439402392bd0349002e005815c817b13bc27980bc81b311340d940d3988e36d2023c047034902e60b2932081430cdc050833b05ca508c4cc8431067e042ca328f59034224c2050c33b05ca0cfc4cc80a128ca05cc58f409d839a33fa049c02f28ca3e1a047c1cd0fb9002e005819e808f4d6c01b4041805e00cc2a08b05005317bc21887108017002c0b54017811e35fa005c0290d1e502c02081a7008e002c08380d9002e0d6c08f82931eba0b4c5a38a6525b216da00bd40b279e3cfc05c400b8082011c1a781670332005c0058093279e460c04e80d3207206dc09583df01c617dc87c8799139d034e29580d2813b00a43478134812717740208047067200a40b3868f01ba40e4338811901ca0274227809282331a3c05891831cae1044675801481cb037481c8017001614ac02081670332034e06985f702560f7c9cc817a81bb065c023834f0082059c0cc90ef01c5011e02393bb0675011e023833a8127005c005852b0082059c0cc80290d1e05ec0b885e12732543c09540478082059c04980290082059c0cc868f008e1db406e810705520f74863817881bb1db47a8812b2a1e136a023c01702320b7400580dd020e14ac02340dd8f061c5c014801702320b5c020868f0016036411182ef023605ec09a8123247a06e40d881fd18de042a06cd40b07860a52023c0e30f260392020c33f0052011c02085231af1010602080ab2a2e03741a0404180521a3c023862328e60104a05811521020d0488383610c8e192c0e082b513d203640834047a46a11bc02340dd85ba4f3c14740478fee011c0bd801700160e040954047a10200a402381fd03fe0104a058341220e0cb43258c4b0bd606b40ed40478a4a00a2020c33f0fee188c071834f020e059c1a0864d0c8e192c16e81a507ba1fac0168f3f24d20ad42cb81b0805300a40b38040805300a4020c04700820cfa023c1350c3e1a42014c69103321fdc095804101c6005c005814d0052041c29580dd0eda0cec08c804705ba05ec1b280e4805313cc02093f11332508c97181b107ba17cc01492c321a903761ef90d5255249041a9815281a70374069818303e102e605c8a64802f04743fb816f002d05c609a85f701c505be095813522e6101200bc017023a032408387f701b306c40b7812b0a5e038c69c8073041d00b61a082d5067d005e08e940b0192041c0b3802d09de1a440b885232a32073c05280d906820cfc08a864d0c8e51cc15a81a507ba005c0d8923101c501ae1ef807300d648c2107c179035340e40cb4093889e05ea016c167035200b401b80930c920dcc135855a8353059c0d44205881242947fd87c4840334cc4ec8cf683e3113c2a541ef875e1112038c3af00e101d61d7807483d70ebc1c8404d876e01320f4c3cd009907961e2804c83b30f2402641d7877e01320eac441009907361e5804c8383133c28b41bf899e11920dac4cf0a2506b626783fa8357133c7d5403789d200da0d4c4eb006d0696276803683430fbc01b419b89ca00da0c6c4df006d05ce1fa803682e3142401b416d89c200da0b3c1ab006d059622d803682730dc42b94127849e0912090c6631f21047e0478374821741f4085409f813e54a2051c43504ad000e0678002813f0ad40934095894e013203fd0f5006d01ce297865b03420f7c227879b2732)) (q (ReplayFast.packedGroup 6 0x38c687811f048625bc764841f010e02fc13d8050810f272c0008241075a093c0858bbb0a42146c7198ecf15ce123c20a85d102110146219842d1d9e3b3428d8ea5010e0814269816302ea357c70d80511b21038e00089cb04be2c2c08582570c4a32c428d8d1f03ea174204cc001013602642b491c8817f08d409881e481732e6413b849f18b5017e1ee85f30bda0004004827f0256017c05b86251d523b242ef8dc50e0a109205bcc2f18621804616405f88063b2475a86250bbe2f3a019c5f307ba002413f812b1d9e18948f085ed252e333200fc009025609fc0408095016e03bc20d80b9003e00cc02088191e1900ce7888f090bce540a00fc009025609fc05b801f00020a7402f8f9d1e223c2430a88a90bba3ae477982130dfe389401990f11bd60bd40f184811352054c7e2403384ae48a418d803d05be090c6da8dc8803f007c7ce82b71e21007e13f812b04a2095400f802f0066095c01e808f160a3c349ad8f108173020404a80b7001209fc0958625173a12045e4800904fe02e405f86250be604ac2b08569000203cc07b8a4b1f3a038c1058255228639dc2f6829904560e1207bcf0f048608d443d822b1cf103ce004827f191e3e746f59441033902fe72288191c8502e609586250a422eda05bcecd10323b3a04ac08108fa065a040cecb001204ac07780810c4e18947828f07048a023c02080011e06107428d8b7326ca025430a85dd11523adc77781e70545020676580ef001204ac040851b1e06292c7de8515017e038c20b8f071e0209fc04a81ef185a1d443a283e50c0230c204acf0108063bda040c12b176d0026013812b016e0764004804d076a467477b8ec91ee20eac6b080810c4a307c04a8c28816f009c8ce80b9009a02da05ccf71081d02de1da8ef6816711f470640a7845621ea04ecf5f233a47da047c3bb056e087ca81408384a609540198dd881030ed477f40618a423912020cf9d21e500ae28d8bba804f0ed40e68d18802f3bd40cf8c00802b009c00b803300560e9c06b836115a200ac00b8ae3002a524400f812b081a02dc030402b804e005400f80810a6e00bc015812b049a091c0858c93059e052c2ab8df104323cfc19d8259057d009e00b8015003e020429b8033005e00ac12b8b3d0082009c2ac810b0296193c041883725d236ac21a83230416375415840838082052c00f803300562cf400b85370752020c04e4041803e00cc0158b3d04ae005c00a80810a6e00bc0958247074e08741d480d719d6042c041809d0c9e46bc568848b008209840a0820b0561020e0958017003e00cc0158b3d074e0ea4085821d04ae00540178eed2666049c041848b054a076c05980810282082c0b4808f1109027612b83230916193a041c12b024e0062020c61502160aa404e8291029e056c62d811f04fa0f8c520403980ca2a6200bc015003e02040ce40158256005407c8017003e00e405380f1052600cc0158b3d0082033404180b9220a3ccc1d240b9821603e407980b9009a3b2a05cc0b91c1903ce12b81571929029e1308082802f005c05340b9860a02545c240a7802a03c407c82c08147271c4d8954a80c3042c0534039819a00cc07d80f301ee005400f808304c2415c0178041007203c405c80cd019600cc015824d1a42042c0e981af00b201846f88619041a34dc61f934d0bde06d40d080a281e703dc00a801f005e010401c80f1017200cc0158b1f01fa0934690864f03a603cc1a040fd8066033407dc3a700b103de066803304e60e9402c4041808201fa051c96301ea07544b34041802a042c078846f082a04140e880f901e20a4c00f80410016041a00bc033003e00ac5014015819a00cc00a83a70339005601980cd002a0e940ce4015802e092c00f803300562cf400a802f1a4204ac05c80cd2072067407d82610282028c07b81690272149446b40a3802e3e8c05140fb848e04ac7b0848b25fd028e0ce80a301ef122c5ff40a3817200bc81c801f028605a413c8e0a802f00540518247002e06742bf864d005600bc00f8d212a69028e01980cd033a0e9405c8017090e1494095801520ae122c065802b003e07c40518d53014f10541bc40a381fa08b459c819511ad005e019801f005600bc690824d0c9e2c7c91f8033003e00ac0178d21049a193c58f8f731b920334065801705290056095824d021600547d38f73019635541678267057d005609580cd0066029c079801503be0e942458979228e414a00ac24d01ee40e432680a704d200ac017801f1a4202e400a85930442122c90994fe802b033408580f702ca06d409580a701e600cc0ce80a3285e00540dc40f78256029c06680cb00660e944818d5515d103ce015802f003e348412680cd019600cc15280ff074a41fc2c640a78c9a0934015802f003e348409580b9019a032c01980a701e60e942c681df20fe49148fc40f3806602e40538165005e06ac085812b003e03cc7d1804081e7093406680cb005e00ac00f8619003237c441b801729f25492053c0cd039e029c0ce83a5090e08dc0dc8164817303cc07d80cd055a00cc15c91fb05260e9481c810b074e032c09586190b1200ac017801f1a423de407b82bb0aae4f1c83682231ee602e41ee844b09160b0c82580930332070c0fd84db0eda1bdc1a28cd3113607640e68270858703cc07d82c18526) (ReplayFast.packedGroup 6 0xf414a8293000a0abc8a491af048a0eca00ac1f7053e53e4069401382560064009801501b60a7c00dc0d319d62864a7c40158032004c139810b025640e4167804d050e0f8c02b801500fa006c52040158afe175400a825280fb46741d94057800a09941d9404d8026006413f82532a522b446e44013803204ac085903904e6093c0158057002601f4042804d04fe0a2404794c122860944324864d02ca339c04492e3187e437c24481c109e64e6c0aa93431102368a026c085013e0a7c11a804c813f01f400c8273025640e412880150ba901360428057003209cc095857b053e0b3c0268f071d9639d431280a6810b01f400c82730256027c1228085240e0c2204fd143041d021602b83b280fb006413982af00fa030c04f407d8216015c7e781572236032c095903901f601f40718084813f4c146e440578032042c139824f0afe015c1888157091e0c3c245833b2982446c61f80618a36018202bc273003215fc02b910502563b94673808905360abc04f80c381a6090c013409f803209cc2bf812b1dca339c0674089856a027c18587ab06be059410783410016519203dc9b11de9018e59c819511210066139812b0216093c061827f01120f3c07a800100325104408831f01f9006604480c3207204ac08580f501f6000413f801925a603f200cd0390256042c04480f501f6000413980c3079e09fc031801900f6080c07ec0fd138d01ee0618089207204ac08580f501f601ec13983cf00fa071c408834113b9006603d824f03a610540e7807d092a335424c871323520a4c2f7801881f731448238d03036103d613980c301120f3c085903901ea314409f80e3a08e11e407d852101c503ee71f8d811c82352c235812e81eb030c1398089079e03d4799864d27fd03d607a80c3011201ec13f80630256042c015800101ee03ec071843f0a36148461c80ff052202a207fce691c66089c4c68229041221ac55740fb84fe0a2408240f7821626fc1a2843f136e1fdc6fb40f58112030c03c828900c6351c4b7823901ee086407a824f051248846a3896f2256059413983cf021626fc085802b087e13cc07d84950a42510472240fb821600ac0da80d7086e441c21792452a9610341a840f581860a2411a827f01fe0002044c0c3051209fc031812b01ea52dc0448b1b000225bc07d80f701fa03fe07f8105977a090458040ff84fe00ac071851b18720d643fb843f16ed03f65838241179103ee061828900c6022458d922101ea042c0959039223a03ec07e81b101623fb40e940fd81860a2407e88cb0512042c5d88289207212dc5c340fd80c6022458d903901860a24910911d04fe00ac071851b187203f481d8ce3119903ee0318089163640e406182892442447413f812b021600ac08280fb01fe038c81d851b19c630e44664105820a327c62a84b7122904165c688d1096e06f454680e1185103fe04480c3005603ec071851b187203f60318089163640e406182892442447411180f504fe09cc2cc810b049e00ac1ac8de7268648a40b38199069e482c0c4831281c7042c071802a81f70a240859039170e2ec414484b7087e23a207bcf3302ae324459e4089818609fc4e1812b138e03d413d80c30512018c085802b138203dc4df822321fe017404440f79bee1c1c4df843f136d03d6061828900c603d2061c0c3004d03d611a8ef08187018c8ce82932072030c11a804f002a08ca061c12b021603d48ce8415020a033ca7980c281eb03d4077c405176d030e0618225076a39ca067c10b1ac9018e0958063017f0274013406381ee03bc03180cf00020904144827f0256042c81c802b17822c1c0bc8a950782015c05f877f23b606c49b989dd0ed208fa07bc0ef025603ce0858bb681df018c06782bd021600ac88487a51e924a7c28d80e383662a32031c0cf057a09cc2cc812b021600ac4e385f90c521e947a486731bee26fc031929e819f09fc4e1828904fe2ef4095827f179209fc548827f021600ac1148de7036640e40bc812b20f600ac25b88cd017e4f3c58194230cbe2f1c028c51b144d00ae4e5802b01c604ac13f8ceb059e01440678001179a042c81c8bbb04822c2c05f88d5096e2e42067ca191b1d02fe6c29381200101460958bd701c6042c077402b805609a4122810b001240e453a8bba80572f34015803d0c861554015803d04ae272c05f80db00020904585402b81ee038c12180bf025603cc02880cb01f60a2c03c8291139600041208b0b04ae2fa408580d7019e25bc8958b3d188a3ccc82485150056474a07dc19d01ef038c12180bf0256272c07980010482014406b80cf079e2c6c4b783ad02162eec29083072236359c3fb81091e66367c13c40e381c6009a079c12b00a20adc07d80f7021603ca07dc05101f6487c148811681f70adc085824901ee03cc08b8027000a312207bc24301a602fa079ced30baa00245dd918b01e501460288c8f04a209548a1821f04ae042c01e812b011e339c08b8ed31cd204c41218009177603ce81c83e318b501464e580010482014401e825716150146028812b01c6042c5dd8bd7087e090c05f80c716fd03be0cb8bbb093e10fc0bc808d16fd038e8ce812b021610540ff408782160022028c9cb19c22c6c028812b0c2a08041d982fb048608e410d8c6c80a3272c58d8ce10002090404d80990256))) (q (q (ReplayFast.packedGroup 6 0x5474535402f800e095c095800919d6105c066803d002a090c13f85990026042c00280010056007c04083690ad200cc0f58fbd03ba1cec03b80231e2a1d148fe8a6a8043001c12b812b001233ac01e801504860014010402587ba0fa400f400980120094013802c804b005413f812b20f60092016c007002a095c01e83cf04fe004c0858005000200b477292192a4600bc8e98f0302ba37aa017c51b187d00b6003801504ae00f41e7827f000a000402e801302165104ac1847700c22a345c2802d08d6048c0928ef71dfe38fc77d8427055603b40c2402d9b46369c6d0847d0ad22e62013c10b00261452012c00704ae00f400a824304fe04ac002904900433114189401785f608e2004c009002e067200ec01504fe04ac009810b000a000404d8099017100664e389c1131e275a00bc01504fe04ac0858005002600ac378811d075a0dbc01681bb0a2a26fc03b815109e63c42004c00704ae00f400a824304fe04ac002800102160bc4009802b20f614540ce86f1075a4de4206803100420dbc4b782dd02a20a5480081ab29260c640aa8c8115ea13dc074816300dd001e0028013000200540958019000e43c400b8009082e33ac0af907502c2058c088833d003a26c468b8e1f1d8e367414e80e7007605fc0f08ef3086e028a00ecb1b19c2090c91040098026001c0af8017000e006409580050002002413d8013004a009c83d816100620eb400e802f1362015c759942d0bba1e82017c0011ce204dc889401d8026002400380150256009c0b08031075a00740178019242e3d74089907b004a005c87880050472017c1218036804f00940b18017000e006400a80050002002413d8013004e2c6c670824324420582013c12b1362345c7638eb3053a039c10980750d361bf413a85dd0c2a015a012c0170026001c878953b0679005e009800721e231841a0835c800f006400a812b00120014003910720ae412455a801700c600940c9802704120724149402783fa37da012c0630216082a00bc001002600b41d6809902d62e6412f958c800f0064095800500020024009801720f6042c0208025114a018c59c8007060e147446440258026002400b80150256042c0208615023a41ec2f98019000a00040158193032a046c013817b004a338458d813d00ce090c1118065299e30048af87cf2615009e72582930392359a012c1950326058c85389b11a2e37947638e1f1dde3bcc14e80e71879005e08580250026002401383ad004200c415386f1003204ac015804b0a2a4fac026921703261efca5e85ed1d46070c19f8d61002e02dc2fc85f7178d013601581410099012e00980250012009c1d682a70032005400281a7005b338458d824312dd009e0128019002a04ac00280d1019a33ac2198395021600b4025820b0326070c09981150256002400986f1000a00043fb92231ac2009a025c013242e2ce4003851b119100b600080130056082490b80631672001c18394551191009600c80150256001400080090026013c03d9423004a012c016816a809701f40668025000a002400a807b0032004c217810b1f7a069400080130412485c031804b060d01f60858025000a002400a807b2846000402780190256004c0b585150059012e04c81ec805b00ac016809b04be05ba012c0050012005403d9423000200640958013005633ac19d8647021614540b5802d007a096c1218155051a0092016c013005601dc0cf8196804b04ac675800500020024009802b163a0cec326864705c6042c8fb82e10a2a08e4a3492611922069c1fb8102803300540958009000a006483d93cf004a012c016807b0676191c171803d23ee090cabf402d804a006400a812b1a9a0f3c01691f680f704ac00080130056013c6009113136204ec0c18241048613bc0b894ce809f004c6f2942d02ba3bba025c02500324f3c009958321e2407c0b081cb163a48fa012c01902564f3c903800920f63534009802b0096017c085804f2b064114878816124c20cfc01793eb004a11ac5c28ab1269900de009802b02762e64889927b006d013e00a801901f2411c025812b240e017c08593cf001241ec1468005000209ec009828500f600f41e7804f011a1fdc1048191028620a458e85dd02f6146c0b9404f802a0064146828500f600f41e7812b208e012c903805f02164f3c015800920f60014000827b0026524c02780fd067e05ec00b851b0bee05ca03dc019051a04ac004907b279e00ac903805f02aa004c3238643067617ac00b8057004608a478a405f8026042c7ce401980320a42027d0f123da071c0c840198032459c016c013007a190c322804f001201642aa896f075a01ec75e4019809e00540958009002600ac12183cf031e25bc91082390436042c12e831305263af40788019011a10343fb9579037e066c0c681a1022a18541ae804d27d5006609580050002002413d8013003e02d41ee92ad0bde06fc30a805f01fa3bfc04a84031e2200647ce816d005901ee06b81e904d501361089260804f03f400cc35d063a552a00ac013004e04ac04e8086801304ac1348245017e042c134824500260022002c0050032005414f804c802b001400a8019243e0a4202bc02b00ee01ea026c2c50521006615782a0802b0014095801519d6286200ac257007a042c00980d304860022002c01504ae) (ReplayFast.packedGroup 6 0xf6013896f001202c40568043156a0a4a01dc037178900b601b802d1396168c0178215139609042d1803b0dea1c841368121057a0d3c43b81a3067500ee3c0923d178900be08b802e806f042c00b8bbb006e00340bc849f174100de93a80c703fd00b601380091615009e00c8e0f005a1fdc013402d803200b400c88d0804f0064455834b110a006600b8027021600640bc4033802e05e2013c017004e042c11e8a8c8063127c0cb40278216005c0bc84b71456005c0bc89bf24b2009c5d880e10fee2dca013c01724b205e43fb84a5032e0034013402f82623fda015c44f0475009e08c80ef16e5005e0138091002d009e013808d001205f40028054804f00ac013812b20722e72015c02b0256009c08584ab176d00ae01382f102560092013c02f0352042c01384ab137d009e01781a9095600ac2d58027001200140858a8d16e608a42028ddd0062411c7c29527000a042c09593691fed00c600283da805f0024016c10b119210fc460402b804e40e45cb80091196042c2558bb0804f0024002828f1ba600fa011cdbd0046508a012cb070012234200fc5f9003e0024085812b11a22edc01290390956065a012c10b176e002411e88d0803f007c2fc812b160d007e00f85f902562a52011cab51b69007e30085f90be6009400f85630692008c30085f90be600ac39087cf0cb60b6417c814705e23e5c277802d032e093c013844b092d009e32d80271fc500b616c8c5e8057008c3c0801f0ac60d2430085f90be60bc48808027844604ac5e78a490042277200fc0230a520b6430085f90be6007c012865b05ee1c8439286ef0f22112c2b7838b004e11ec0cb402784de13bc391401f804617e42cf801e804b04ac1a78bcf2846025a011c3490c0217e42f9855f004604ac5e78a4901164b6a011c2f1178221445df8a4312aa508c2f591070c92190c575831280430a449e79422803f04ac4e34019896e06f2000c1810001003e0c58000801309840004005845a0002001c001045a00040858019000a000c0c583db24a60f8c92d4005800200640c3847680070004004824d02560064a5b8187030200149a4801f057a33ac55a8f5d2026000c15980af0c9614ec29885910676003c4d894cf007221dc1a18af3166a025c94e85f70b561ea2007c33b0256003c549899115322a5455d8a8e801f042c61f812b0686003c1cf87f70291007e004812b000a007c0d6801a803f000400c81870012093409594b70302007c0e280ab14c602c49a4818b0b1e164c21a8c4b067e042c09583db06f1007e1498008803b093429c8f24803300041938005800200740858261040e0064002401d80020024130810b0256081c3fb801902ee235a00cc001021609841c68207001200643fb812b296e37042379039049a19341cc88f3021900660008009049a04aca5b810b04c2081c6e0838d223602349dd864f1bba2b141cc8619106d0026004801908ee34bc1ed4019803a00243db93910031007600080090f6e0c9a004cc090012007425b8e0e803b042c5154009821628ac97080010256042c0c5801d25220f64004839d0a2a061c0c08163003d00260048e0c803f04ac167801f1742127c52f401f832e13d46898de11b2e127c074803b020204a43608070803b04ac000810b059e2f8c00f8021138e00747d2402183aa4da200fc1cd03b2345200ec3e31455001600283da803300040858261071a40e428a8477026a030402c8f710371005e1938000802b252c00a810b12a50056095843f2525004e16c865f0b3e0f04294824101b21dfc0cb824f052d003e0cb8009893e05e2003c167008d0016823813f1ee900060008013000a04ac1348245059e021a002c015021600140228009000204ac003834500024cf4000823525ee0004167802b187202a47348227131900260958001059e004c0418009075a3eb41a28a0f079e2c6a004c4350866441c0228001005608d46798154800b00140048395021600040098eab1ac90026009810b00020eb40dd8d64800b000412b803d048608d4085812b000a001c0138cf31cf1001e000823500260b3c28d83931cea02cc7344005821600046b280d7000204ac1678005000e17b4a8182dd04ae04ac01e808f063e0004121823501a20b3c00986490a7e0d04a2b810f01ca01e477840078216004c0124005821600041678013000a17b478f83dd003d00167768257007a023c21895050bdd00060038257007a04ac00a827f048600246758001086a185470482910a82005a000c01504fe004c00784ef000200b45a54001801e13bc095800919d6004c0858001003e0f7421c4001801e001c12b812b001233ac00a827f0026042c01e8005000200ac37883cf0a36007400c8f0d0136348c77f84491d4900760048015072a09fc0098eaa803309dc2fc8caa801f04ac0048ceb002a09fc0858013001e1bc42198f0900663c42007c10b0026008c7888fbd00fe001c12b8009019a008477680231e2207742178013000a0b7418f840d1e1a042c7de800f2882560c77f830108063222007c00704ae04ac0048ceb1da600841a7802b0026005413f81d7007a090c2cc80050002042c178801d1a46003c00c4023800e095c0158013002a09fc0eb8021069e1a1c3e780091dda033401e82430b3204ac017808d00460774714402380ee008c78a8c5b0452)) (q (ReplayFast.packedGroup 6 0x488400840038036001c0138009001608d49108003001a0046011907b0526068c029833b11520f1a006c017001a009c00480070006487c005896f0036042c008802d00021854009835902f22c0c5d9865f0039004e00b80090b46196c753824102f22bfc00e927c801b000c0038027001608d400d8001005a00242f9801f0bee008c5e34003802e006c0038027001608d44b78d4702160004111802d0012000c0bc800d0be617dca178bb5177e25642d58013007a059c0cc80210056454a006c017021600440038223005a0004006817905b2197c001801b001608d44b78d47002a2ec42d5925b002600f40b3819916e6113c06283811f6e2ed479785270051005600b800d000e002c0168001003625bc32f801102f200741a580150032075200ec01302ce066427992c322a5003600180270012002c00d8007046a351c085801100022bfc93e803d087e2bda005c1ad002e006c0858011005a0004006801d069207e40bc8a451766022c5e3834b12ae002c3fb8b77265e037200ec02f001a006c0858011005a000400380270012168c00f925d0fa62bfc40f8699270610fc5168af7011608c413187f7163e0072006c02700120d3c0068a33004e002440f801b0022001c118834b004a24f2017c02700122c0a006c34f003600440038349001a291442b82310696255c012d3e50085003600b8179004e0024003921f0036042c008802d0002168c00f82411d4e185483d808b1d1a4c74006849f1c19006e0138001005a001c008800906ba042c61f801b004a010418e402580220bf4a65401b802e0d0c0048af30ce649b413594cb128a07e44788003035a2cc42d58025003635e2012cb31164e0e0478b401da4fa25641ac83e11bed004600882168033001c126896f2442351c20683db29ce44ac7c380930335004600b8001000e088c01680270012006491f8df724a629bc32f8011005e0d6401d86850f9e1e040d681450b564584490854d12b232240ea852707aa52d2008c01d069e00b40138009003229bc32f8df7247e2ba40008007044605142d5801100a22562008c51928ea0cec00887bf0345007600c834f000e4f94574823114f648fa00cc519000e006411a908d1ac90066000802d004e002400c8673007200bc6f38003004a35e400e402f83f229ba012c003035a009c0048019007209ac1ae86730002001c4aa85ab00370b9c79091a900d100660168001004e002401980190332059c8a984f30ee21f5494f8a9100761a0c32f8a6e8033001c13180139f0e545c007d40b01be00d2000c0011529002e0cc822e8003005c5c680f3004e001c99e800b0a8a25bc6a380090a3200c4127800f002633ac55a929313ba010c19d823b168e19340da8001092d004e99e800b0a8a4a4c00987fb16f5004e4ee9293005a009c4e3933d001600242a280310036093c003896f2442351c0098bc900062d1c0218f3f1be1003e00c8024801b003411a400b8032009400592931782005c0138009000e06b490f8231138e00b44ee80c916f62f2430a8bcf003e0904753890d001e01cc5c6400f80920372005c7f72525001e005933d25261fdc00b802f00164a4c99e89dd001e00b45e088530aae042c5e78b7b1792192429a801f00d6001a017c01700164a4c99e89dd001e009c4e38b8d005a00240178229160e2f3c32f82d90a561fdc5bd801301c2483c5e4811b0efe000c3498300805f002c54a401d887e0a0a007c02700120a4455a81b68017005c07b802d004e00240bc803f0a8a16ac00782cf1b922ba401783492816002c00e810b1456127c1f18197017a30e452280eb13da00da00ec0170a8a33cc1a4817914720e0473f400f801e1fdc007803f01ee00b40138009003a0084022810b087e30fa022c03f004e002401680f7001e00740108045156a0a42022c01702f20e042d5823b067e113c0cc854b02162a4c5da822909e6135c015d38d1241008600b85ab02f22a141418af716f208a494e865f05b214ac3c2898f0c820d3c015401d804e002400e828300420a441598d54803b005c00780f7007e16ac0bc8381003a0a42020c43f124d007614a802700122ad40db8ceb1d8200b40528a191aa600741598de7003e3cba007c017007e05e407b802d004e002491f800f191201044ac829505222ad405040418b5617dc45d87810f4e24ea007d23f01ee00fc2d5802d004e002408588e7001e256450287d3008208a493e92591c5e147c9b0404192b200b4013800914de2a3428d9360807f010401f8047008a15740a2404783e60a0a022c041007e03dc0168027001201143fb8b74808b432442987f70aae2de45bb8af70c960f82020d2f71b922ba4864800a807f03dc0168027001200fc0a2923f2192214c2ab861512b201b41ac864b0bee168c76e80d4807f009c76080f7005a002401f895506ba432442985570c2a375c6f381590bee168c0968f231d0a36dc1768038807f03dc21f803f0b46042c5d98853176100fe07b802d004e00240858bb115fe43244298557176a2ecc3258280807717cc2fb8d92806f009c02d839f1bb500be6798a1b017639ba006c00d07c5003e013800900061efc6b3800f1cb100b654c8bd7021600dc4e5803b0b5600bc5dd928f005a21ac01f402d8216272c01d8877251e2eec43080370b5600bc0168bcd000600f401fc43f16fd) (q (ReplayFast.packedGroup 2 0x240d6896f001e17cc2fb942f13890026013800300122692005c0170006006c085802d000e009c004800b029a37dc006896f001e26ac4d689a70cb60072007c0170cbe05e400e89be801b001c0018df700360034649823127ca003a006c0030689002e001801b0016022c1a2400b8036001c0138009046a) (ReplayFast.packedGroup 0 0x958005000637dc00580030036042c0168001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32051 : (runProg 6 (evenMask 217) (s32051,get4 s32051 0) p32051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h40 h44 h64 h79 h84 h85 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s32051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4203 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z802,(R Z5178 u84 84),Z802,Z802⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨Z2836,(R Z7271 u98 98),Z2836,Z2836⟩⟩,⟨⟨(R Z190 u84 84),Z4734,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R Z5335 u90 90),Z1079,Z1079⟩,⟨(R u44 Z2198 44),(R Z5806 u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3231,Z7555,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5437 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2422,Z6804,Z2422,Z2422⟩,⟨Z3521,(R Z7748 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z578,(R Z5061 u84 84),Z578,Z578⟩,⟨Z1729,(R (R Z5608 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2651,(R Z7072 u28 28),Z2651,Z2651⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u85 85),(R Z5201 u90 90),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u7 Z1990 7),Z5729,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u40 Z2884 40),(R (R Z7354 u28 28) u98 98),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z285,Z4776,Z285,Z285⟩,⟨(R u7 Z1139 7),(R Z5356 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2244 44),Z5841,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3355,Z7615,Z3355,Z3355⟩⟩,⟨⟨Z453,(R Z4915 u84 84),Z453,Z453⟩,⟨Z1392,(R Z5507 u127 127),Z1392,Z1392⟩,⟨(R u44 (R u40 Z2472 40) 44),(R Z6846 u28 28),(R u44 (R u40 Z2472 40) 44),(R u44 (R u40 Z2472 40) 44)⟩,⟨Z3574,Z7794,Z3574,Z3574⟩⟩,⟨⟨Z623,(R (R Z5086 u84 84) u90 90),Z623,Z623⟩,⟨Z1805,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1805,Z1805⟩,⟨Z2671,(R Z7130 u28 28),Z2671,Z2671⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4432 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R Z5240 u32 32) u96 96),Z926,Z926⟩,⟨(R u40 Z2047 40),(R Z5760 u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7446 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4827 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,(R Z5380 u90 90),Z1195,Z1195⟩,⟨(R u44 Z2260 44),Z5860,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3413,(R (R Z7666 u85 85) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R Z490 u90 90),Z4962,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z5539,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z6910,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u40 Z1831 40),(R (R Z5640 u32 32) u96 96),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2693,Z7191,Z2693,Z2693⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z5277,Z977,Z977⟩,⟨(R u121 Z2126 121),Z5783,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7491 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4846,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5405 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6737,Z2334,Z2334⟩,⟨Z3472,(R Z7711 u98 98),Z3472,Z3472⟩⟩,⟨⟨(R Z545 u79 79),Z4992,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5592 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2619,Z6985,Z2619,Z2619⟩,Z3727⟩,⟨⟨(R u7 Z720 7),(R Z5150 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z5660,Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z7245,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R Z5182 u84 84) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u40 Z1937 40),Z5691,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2854,Z7298,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4742,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1088,Z1088⟩,⟨Z2228,Z5814,Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7578 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5441 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2429,Z6811,Z2429,Z2429⟩,⟨Z3534,(R Z7756 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z586,(R Z5067 u84 84),Z586,Z586⟩,⟨Z1738,(R (R Z5612 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2658,Z7093,Z2658,Z2658⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4374,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R Z5205 u90 90),Z879,Z879⟩,⟨(R u7 Z1996 7),Z5735,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7375 u98 98),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z289,(R Z4784 u90 90),Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z5362 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2248 44),(R Z5846 u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3373,(R (R Z7633 u28 28) u85 85),Z3373,Z3373⟩⟩,⟨⟨Z462,(R (R Z4924 u32 32) u96 96),Z462,Z462⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5511 u32 32) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R Z6857 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7806 u98 98),Z3611,Z3611⟩⟩,⟨⟨Z632,(R Z5093 u84 84),Z632,Z632⟩,⟨Z1815,(R (R Z5628 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2678,Z7138,Z2678,Z2678⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4439 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z5244 u32 32) u96 96),Z954,Z954⟩,⟨(R u40 Z2056 40),Z5769,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2961 121),(R Z7452 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4831 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,(R Z5388 u90 90),Z1212,Z1212⟩,⟨(R u44 Z2266 44),(R Z5868 u127 127),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3422,(R (R Z7689 u28 28) u98 98),Z3422,Z3422⟩⟩,⟨⟨Z503,(R (R Z4979 u32 32) u96 96),Z503,Z503⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5545,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2576,Z6935,Z2576,Z2576⟩,Z3668⟩,⟨⟨Z689,(R (R (R Z5125 u32 32) u84 84) u96 96),Z689,Z689⟩,⟨(R u44 (R u40 Z1835 40) 44),(R (R Z5644 u32 32) u96 96),(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,⟨Z2700,Z7195,Z2700,Z2700⟩,Z3875⟩⟩,⟨⟨⟨Z141,Z4486,Z141,Z141⟩,⟨Z986,Z5296,Z986,Z986⟩,⟨(R u44 Z2138 44),(R Z5788 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z3047 121),(R Z7512 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4853,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u30 Z1293 30),(R Z5410 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6751,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,Z7722,Z3498,Z3498⟩⟩,⟨⟨(R u44 Z550 44),Z5012,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u1 Z1672 1),(R (R Z5596 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6995 u28 28),Z2632,Z2632⟩,Z3733⟩,⟨⟨Z758,(R Z5154 u84 84),Z758,Z758⟩,⟨Z1900,Z5669,Z1900,Z1900⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7250 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4286 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5186 u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5703,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2863,(R Z7322 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨Z2235,Z5820,Z2235,Z2235⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R Z7589 u28 28) u98 98),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4887,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5463 u127 127),Z1384,Z1384⟩,⟨(R (R Z2450 u79 79) u127 127),Z6830,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3550,(R Z7767 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1788,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1788,Z1788⟩,⟨Z2662,(R Z7118 u28 28),Z2662,Z2662⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5225,Z909,Z909⟩,⟨(R u71 Z2019 71),(R Z5751 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 Z2922 128),(R Z7413 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z293,(R Z4790 u90 90),Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z5370 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2252 44),(R Z5851 u127 127),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3380,(R Z7642 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨Z1447,(R (R Z5515 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z6872,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7822,Z3633,Z3633⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u40 Z1819 40),(R (R Z5632 u32 32) u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2682,Z7160,Z2682,Z2682⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4448 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z5249,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2095 57),Z5774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z7461 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4835 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),(R (R Z5396 u90 90) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2306,(R Z5872 u127 127),Z2306,Z2306⟩,⟨Z3428,(R Z7695 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z518,(R (R Z4983 u32 32) u96 96),Z518,Z518⟩,⟨Z1566,Z5581,Z1566,Z1566⟩,⟨(R (R Z2586 u54 54) u58 58),Z6943,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5136 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5648 u32 32) u96 96),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2709,(R Z7217 u28 28),Z2709,Z2709⟩,Z3883⟩⟩,⟨⟨⟨Z163,Z4562,Z163,Z163⟩,⟨(R Z996 u28 28),(R Z5317 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5796,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3060 121),(R Z7522 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5417 u90 90) u127 127),Z1341,Z1341⟩,⟨Z2402,Z6764,Z2402,Z2402⟩,⟨Z3506,(R Z7735 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z557,Z5017,Z557,Z557⟩,⟨(R u65 Z1701 65),(R (R Z5600 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z7034,Z2640,Z2640⟩,Z3739⟩,⟨⟨Z780,(R Z5159 u84 84),Z780,Z780⟩,⟨Z1909,Z5673,Z1909,Z1909⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7257 u98 98),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4310 u90 90) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5191 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5707 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2875 u127 127),(R Z7342 u85 85),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z269,(R Z4768 u90 90),Z269,Z269⟩,⟨Z1129,(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),Z1129,Z1129⟩,⟨(R Z2239 u108 108),(R Z5836 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3335,(R Z7595 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z436,(R Z4904 u84 84),Z436,Z436⟩,⟨Z1388,Z5479,Z1388,Z1388⟩,⟨Z2454,(R (R Z6840 u28 28) u98 98),Z2454,Z2454⟩,⟨Z3568,(R Z7775 u98 98),Z3568,Z3568⟩⟩,⟨⟨Z599,(R (R Z5081 u84 84) u90 90),Z599,Z599⟩,⟨Z1794,(R (R Z5620 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2666,Z7126,Z2666,Z2666⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4423 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5236 u32 32) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2024 u104 104),Z5755,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2941 57),Z7441,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R (R Z4800 u32 32) u96 96),Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5375 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2256 44),Z5855,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3386,(R (R Z7649 u28 28) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z484,(R Z4947 u90 90),Z484,Z484⟩,⟨Z1485,(R (R Z5519 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u121 Z2544 121),Z6902,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7841,Z3642,Z3642⟩⟩,⟨⟨Z653,(R (R (R Z5117 u32 32) u84 84) u96 96),Z653,Z653⟩,⟨(R u40 Z1825 40),(R (R Z5636 u32 32) u96 96),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2686,Z7173,Z2686,Z2686⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4455 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z5270,Z971,Z971⟩,⟨(R u121 Z2119 121),(R Z5778 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z7486,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4839,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),(R Z5400 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6731,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,Z7704,Z3445,Z3445⟩⟩,⟨⟨Z535,(R (R Z4987 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1578 u32 32),(R (R Z5588 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6961 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3708⟩,⟨⟨(R u7 Z713 7),(R Z5145 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2717 u84 84),(R Z7238 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,Z4611,Z182,Z182⟩,⟨Z1049,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1049,Z1049⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7528 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4867 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5433 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,(R Z6783 u28 28),Z2413,Z2413⟩,⟨Z3512,(R (R Z7742 u28 28) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z573,Z5027,Z573,Z573⟩,⟨Z1715,(R (R Z5604 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2645,Z7044,Z2645,Z2645⟩,Z3756⟩,⟨⟨(R Z784 u32 32),(R Z5173 u84 84),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1920,Z5680,Z1920,Z1920⟩,⟨Z2830,Z7264,Z2830,Z2830⟩,(R Z4161 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4204 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z5179 u84 84),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u40 Z1925 40),Z5688,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2848,Z7277,Z2848,Z2848⟩⟩,⟨⟨(R Z191 u84 84),Z4736,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1081 30),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2204,Z5809,Z2204,Z2204⟩,⟨(R (R Z3232 u61 61) u64 64),Z7564,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4874,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5438 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2423,Z6807,Z2423,Z2423⟩,⟨Z3522,(R Z7751 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z580,(R Z5063 u84 84),Z580,Z580⟩,⟨Z1734,(R (R Z5609 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2652,Z7073,Z2652,Z2652⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4369 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5202 u90 90),Z864,Z864⟩,⟨(R u7 Z1992 7),Z5730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,(R Z7355 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z286,Z4777,Z286,Z286⟩,⟨(R u7 Z1141 7),(R Z5358 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2245 44),(R Z5842 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3357,Z7630,Z3357,Z3357⟩⟩,⟨⟨Z456,(R Z4918 u84 84),Z456,Z456⟩,⟨Z1393,(R Z5508 u127 127),Z1393,Z1393⟩,⟨(R u128 Z2490 128),(R Z6847 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3575,Z7796,Z3575,Z3575⟩⟩,⟨⟨Z624,(R (R (R Z5087 u84 84) u90 90) u127 127),Z624,Z624⟩,⟨Z1808,(R (R Z5625 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2673,(R Z7134 u28 28),Z2673,Z2673⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4435 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R (R Z5241 u32 32) u96 96),Z938,Z938⟩,⟨(R u40 Z2052 40),Z5762,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2955 121),(R Z7447 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4828 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1201,(R (R Z5381 u90 90) u127 127),Z1201,Z1201⟩,⟨(R u44 Z2261 44),(R Z5861 u127 127),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3415,(R Z7672 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R Z491 u90 90),Z4964,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5541 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2556,Z6916,Z2556,Z2556⟩,Z3661⟩,⟨⟨Z679,(R (R (R Z5122 u32 32) u84 84) u96 96),Z679,Z679⟩,⟨(R u44 Z1832 44),(R (R Z5641 u32 32) u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2694,(R Z7192 u28 28),Z2694,Z2694⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4474,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z5278,Z980,Z980⟩,⟨(R u121 Z2128 121),(R Z5785 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7499,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4847,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1279 121),(R Z5406 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z6738 u28 28),Z2336,Z2336⟩,⟨Z3473,Z7715,Z3473,Z3473⟩⟩,⟨⟨Z546,Z4995,Z546,Z546⟩,⟨Z1659,(R (R Z5593 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2620,Z6990,Z2620,Z2620⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R Z5151 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),Z7247,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5183 u84 84),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5692 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,Z7300,Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4744,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1099 u54 54),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2230,(R Z5815 u127 127),Z2230,Z2230⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7579,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4882 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1378,Z1378⟩,⟨Z2432,Z6816,Z2432,Z2432⟩,⟨Z3545,(R Z7757 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z589,(R Z5068 u84 84),Z589,Z589⟩,⟨Z1765,(R (R Z5613 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2659,Z7096,Z2659,Z2659⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z5207 u90 90) u127 127),Z882,Z882⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z2909 128),Z7380,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z290,(R (R (R Z4786 u32 32) u90 90) u96 96),Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5363 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2249 44),Z5847,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3375,(R Z7634 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z464,Z4927,Z464,Z464⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5512 u32 32) u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6860 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7807 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z635,(R Z5095 u84 84),Z635,Z635⟩,⟨Z1816,(R (R Z5629 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2679,Z7144,Z2679,Z2679⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4443 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5245 u32 32) u96 96),Z958,Z958⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7454,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4832 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,(R (R Z5389 u90 90) u127 127),Z1224,Z1224⟩,⟨(R u44 Z2267 44),Z5869,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3424,(R Z7690 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z514,(R (R Z4980 u32 32) u96 96),Z514,Z514⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5552,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6936 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3672⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u44 (R u40 Z1836 40) 44),(R (R Z5645 u32 32) u96 96),(R u44 (R u40 Z1836 40) 44),(R u44 (R u40 Z1836 40) 44)⟩,⟨Z2703,Z7201,Z2703,Z2703⟩,Z3880⟩⟩,⟨⟨⟨Z157,Z4501,Z157,Z157⟩,⟨Z989,Z5300,Z989,Z989⟩,⟨(R u44 Z2151 44),Z5790,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3048 121),(R Z7514 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4856,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1294 30),(R Z5412 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6753,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7732,Z3500,Z3500⟩⟩,⟨⟨Z551,Z5014,Z551,Z551⟩,⟨(R u1 Z1674 1),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,(R Z6999 u28 28),Z2634,Z2634⟩,Z3735⟩,⟨⟨Z765,(R Z5155 u84 84),Z765,Z765⟩,⟨Z1902,Z5670,Z1902,Z1902⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7254 u28 28),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4294 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5187 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5704 u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2864,(R (R Z7333 u28 28) u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R Z2236 u108 108),Z5821,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4888 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z5468,Z1385,Z1385⟩,⟨(R (R Z2451 u79 79) u127 127),Z6836,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3563,(R Z7768 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5078 u84 84) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1790,(R (R Z5617 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2663,Z7119,Z2663,Z2663⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4420 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5229,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5752 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2927 u104 104) u118 118),(R Z7434 u28 28),(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨Z294,(R Z4792 u90 90),Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5371 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2253 44),(R Z5852 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3382,(R (R Z7643 u28 28) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z477,(R Z4937 u90 90),Z477,Z477⟩,⟨(R u30 Z1449 30),(R (R Z5516 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2538 121),Z6881,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,Z7830,Z3635,Z3635⟩⟩,⟨⟨(R Z649 u79 79),(R Z5110 u84 84),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u44 Z1820 44),(R (R Z5633 u32 32) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2683,Z7162,Z2683,Z2683⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4450 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),Z5262,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2112 121),Z5775,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),(R Z7465 u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4836 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5397 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,⟨Z3430,(R Z7696 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z522,(R (R Z4984 u32 32) u96 96),Z522,Z522⟩,⟨Z1571,Z5584,Z1571,Z1571⟩,⟨Z2590,Z6945,Z2590,Z2590⟩,Z3691⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5140 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z5649 u32 32) u96 96) u127 127),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2714 u84 84),(R Z7227 u85 85),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3884⟩⟩,⟨⟨⟨Z164,Z4563,Z164,Z164⟩,⟨Z1044,(R Z5318 u90 90),Z1044,Z1044⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5797,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R Z3069 u127 127),(R (R Z7523 u28 28) u98 98),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4863,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R (R Z5418 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2404,(R Z6769 u28 28),Z2404,Z2404⟩,⟨Z3508,(R Z7738 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u44 Z559 44),Z5018,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1703 65),(R (R Z5601 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z7038,Z2642,Z2642⟩,Z3750⟩,⟨⟨(R Z781 u32 32),(R Z5160 u84 84),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1911,Z5677,Z1911,Z1911⟩,⟨Z2825,Z7258,Z2825,Z2825⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4318 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5711,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2876 u127 127),(R Z7343 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z270,(R (R Z4771 u32 32) u96 96),Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5352 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u108 108),(R Z5837 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z440,(R (R Z4905 u84 84) u90 90),Z440,Z440⟩,⟨Z1389,(R Z5487 u127 127),Z1389,Z1389⟩,⟨(R u44 (R u40 Z2459 40) 44),(R Z6841 u28 28),(R u44 (R u40 Z2459 40) 44),(R u44 (R u40 Z2459 40) 44)⟩,⟨Z3569,Z7776,Z3569,Z3569⟩⟩,⟨⟨Z609,(R (R Z5082 u84 84) u90 90),Z609,Z609⟩,⟨Z1796,(R (R Z5621 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2667,Z7127,Z2667,Z2667⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4427 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5237 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z2041 40),Z5756,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2945 57),Z7443,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1177 u85 85),(R Z5376 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u44 Z2257 44),(R Z5856 u127 127),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3388,(R (R Z7650 u28 28) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R Z487 u90 90),(R Z4949 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z5520 u32 32) u96 96) u127 127),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6906,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7842,Z3644,Z3644⟩⟩,⟨⟨Z654,(R (R (R Z5118 u32 32) u84 84) u96 96),Z654,Z654⟩,⟨(R u44 Z1827 44),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2687,(R Z7178 u28 28),Z2687,Z2687⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4459 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z5271,Z973,Z973⟩,⟨(R u121 Z2121 121),Z5779,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),Z7487,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,Z4840,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5401 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7705 u98 98),Z3469,Z3469⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4988 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1590,(R (R Z5589 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z6972 u28 28) u85 85),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3713⟩,⟨⟨(R u7 Z714 7),(R Z5146 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5653,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2718 u84 84),Z7239,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z4002⟩⟩,⟨⟨⟨Z185,Z4614,Z185,Z185⟩,⟨Z1076,(R Z5330 u90 90),Z1076,Z1076⟩,⟨(R u44 Z2191 44),(R Z5801 u127 127),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u128 Z3102 128),(R Z7529 u28 28),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R (R Z5434 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,Z6793,Z2415,Z2415⟩,⟨Z3515,(R (R Z7745 u28 28) u98 98),Z3515,Z3515⟩⟩,⟨⟨Z574,Z5039,Z574,Z574⟩,⟨Z1718,(R (R Z5605 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2646,Z7051,Z2646,Z2646⟩,Z3757⟩,⟨⟨Z795,(R Z5174 u84 84),Z795,Z795⟩,⟨Z1921,Z5684,Z1921,Z1921⟩,⟨Z2831,(R Z7265 u98 98),Z2831,Z2831⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4260 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u79 79),(R Z5180 u84 84),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u40 Z1928 40),Z5689,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2851,Z7292,Z2851,Z2851⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4738 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1082,Z1082⟩,⟨Z2207,(R Z5810 u127 127),Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),Z7566,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4875 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R Z5439 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2425,(R Z6808 u28 28),Z2425,Z2425⟩,⟨Z3524,(R Z7752 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z583,(R Z5064 u84 84),Z583,Z583⟩,⟨Z1735,(R (R Z5610 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2655,Z7079,Z2655,Z2655⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4371 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z5203 u90 90),Z875,Z875⟩,⟨(R u7 Z1993 7),Z5732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u40 Z2888 40),(R Z7359 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z287,Z4782,Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5360 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2246 44),Z5843,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨Z459,(R (R Z4920 u84 84) u127 127),Z459,Z459⟩,⟨Z1430,(R (R Z5509 u32 32) u96 96),Z1430,Z1430⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6854,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3577,(R Z7801 u98 98),Z3577,Z3577⟩⟩,⟨⟨Z625,(R (R (R Z5089 u32 32) u84 84) u96 96),Z625,Z625⟩,⟨Z1813,(R (R Z5626 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2675,(R Z7135 u28 28),Z2675,Z2675⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4436 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5242 u32 32) u96 96),Z940,Z940⟩,⟨(R u40 Z2053 40),(R Z5767 u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2956 121),(R Z7450 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4829 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u32 32),(R Z5382 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 Z2262 44),Z5864,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3417,(R Z7685 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4966 u32 32) u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5542,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2560,(R Z6920 u85 85),Z2560,Z2560⟩,Z3663⟩,⟨⟨Z680,(R (R (R Z5123 u32 32) u84 84) u96 96),Z680,Z680⟩,⟨(R u44 Z1833 44),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2695,Z7193,Z2695,Z2695⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4478,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z5292,Z982,Z982⟩,⟨Z2131,Z5786,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R (R Z7502 u28 28) u85 85),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4848 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z5407 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6746,Z2339,Z2339⟩,⟨Z3475,Z7717,Z3475,Z3475⟩⟩,⟨⟨Z547,Z5005,Z547,Z547⟩,⟨(R u1 Z1663 1),(R (R Z5594 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6992 u28 28),Z2623,Z2623⟩,Z3730⟩,⟨⟨(R u7 Z723 7),(R Z5152 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,Z5665,Z1895,Z1895⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7248 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4270 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5184 u84 84),Z811,Z811⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z5695,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨Z2857,Z7304,Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4746,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨Z2232,(R Z5816 u127 127),Z2232,Z2232⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7586,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z5447,Z1379,Z1379⟩,⟨Z2438,(R (R Z6819 u28 28) u85 85),Z2438,Z2438⟩,⟨Z3547,(R Z7758 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z593,(R Z5070 u84 84),Z593,Z593⟩,⟨Z1773,(R (R Z5614 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2660,(R Z7097 u28 28),Z2660,Z2660⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z5209 u32 32) u96 96),Z887,Z887⟩,⟨(R u71 Z2016 71),Z5744,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2911,Z7382,Z2911,Z2911⟩⟩,⟨⟨Z291,(R Z4787 u90 90),Z291,Z291⟩,⟨(R u7 Z1149 7),(R Z5366 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2250 44),Z5848,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3376,(R Z7636 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z467,Z4930,Z467,Z467⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2516 57),(R Z6861 u98 98),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R Z7815 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z644,(R Z5097 u84 84),Z644,Z644⟩,⟨Z1817,(R (R Z5630 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2680,(R Z7145 u98 98),Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4445 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R (R (R Z5246 u32 32) u96 96) u127 127),Z961,Z961⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7458,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4833 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5390 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2268 44),(R Z5870 u127 127),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3425,(R Z7691 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z515,(R (R Z4981 u32 32) u96 96),Z515,Z515⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5571 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6937,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5132 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u40 Z1837 40),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2704,Z7204,Z2704,Z2704⟩,Z3881⟩⟩,⟨⟨⟨Z160,Z4506,Z160,Z160⟩,⟨(R Z992 u28 28),(R Z5302 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5793,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7515,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4859,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u30 Z1305 30),(R Z5415 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,(R (R Z7733 u28 28) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u44 Z553 44),Z5015,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1698 65),(R (R Z5598 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z7009 u98 98),Z2635,Z2635⟩,Z3737⟩,⟨⟨Z771,(R (R Z5156 u84 84) u127 127),Z771,Z771⟩,⟨Z1903,(R Z5671 u127 127),Z1903,Z1903⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z7255 u28 28),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4296 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R (R Z5189 u84 84) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z5705,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R Z2872 u127 127),(R Z7336 u85 85),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z247,(R Z4761 u84 84),Z247,Z247⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z5349 u32 32) u90 90) u96 96),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R Z2237 u108 108),(R Z5827 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4891,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z5472 u127 127),Z1386,Z1386⟩,⟨(R (R Z2452 u79 79) u127 127),Z6837,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3564,(R Z7769 u98 98),Z3564,Z3564⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5079 u84 84) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1792,(R (R Z5618 u32 32) u96 96),Z1792,Z1792⟩,⟨Z2664,Z7121,Z2664,Z2664⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4421 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5230,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R Z7436 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4794 u90 90),Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5372 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2254 44),Z5853,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3384,(R (R (R Z7644 u28 28) u85 85) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z479,(R (R (R Z4939 u32 32) u90 90) u96 96),Z479,Z479⟩,⟨Z1458,(R (R Z5517 u32 32) u96 96),Z1458,Z1458⟩,⟨(R u121 Z2541 121),Z6883,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,Z7831,Z3637,Z3637⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5115 u32 32) u84 84) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1822,(R (R Z5634 u32 32) u96 96),Z1822,Z1822⟩,⟨Z2684,Z7171,Z2684,Z2684⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4451 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),Z5264,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7467 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5398 u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6715,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z7698,Z3441,Z3441⟩⟩,⟨⟨Z523,(R (R Z4985 u32 32) u96 96),Z523,Z523⟩,⟨Z1572,(R Z5585 u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z6949 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3692⟩,⟨⟨(R u7 Z707 7),(R Z5141 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5650 u32 32) u96 96),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2715 u84 84),(R Z7229 u85 85),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3885⟩⟩,⟨⟨⟨Z166,Z4593,Z166,Z166⟩,⟨Z1046,(R Z5325 u90 90),Z1046,Z1046⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5798,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3071,(R Z7524 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4865,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5431 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2407,(R Z6771 u98 98),Z2407,Z2407⟩,⟨Z3509,(R Z7740 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u44 Z561 44),Z5019,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1704 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z7042,Z2643,Z2643⟩,Z3753⟩,⟨⟨(R Z782 u32 32),(R (R Z5171 u84 84) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1914,Z5678,Z1914,Z1914⟩,⟨Z2826,Z7259,Z2826,Z2826⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4319 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5198 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5719,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2877 u127 127),Z7346,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z271,Z4774,Z271,Z271⟩,⟨(R u7 Z1135 7),(R Z5353 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,⟨Z3352,Z7603,Z3352,Z3352⟩⟩,⟨⟨Z443,(R (R (R Z4908 u32 32) u84 84) u96 96),Z443,Z443⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u44 Z2461 44),(R Z6842 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3570,Z7779,Z3570,Z3570⟩⟩,⟨⟨Z620,(R (R Z5083 u84 84) u90 90),Z620,Z620⟩,⟨Z1797,(R (R Z5622 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2668,(R Z7128 u28 28),Z2668,Z2668⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4429 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5238 u32 32) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z2042 40),Z5758,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2946 57),(R Z7444 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4813 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5377 u90 90),Z1182,Z1182⟩,⟨(R u44 Z2258 44),Z5857,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3390,(R Z7659 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z488,(R (R Z4953 u32 32) u96 96),Z488,Z488⟩,⟨(R (R Z1496 u94 94) u125 125),Z5521,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z6907 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7852,Z3645,Z3645⟩⟩,⟨⟨Z657,(R (R (R Z5119 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨(R u44 (R u40 Z1829 40) 44),(R (R Z5638 u32 32) u96 96),(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,⟨Z2689,Z7179,Z2689,Z2689⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4463 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z5275,Z974,Z974⟩,⟨(R u121 Z2123 121),Z5780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),Z7488,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4842,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z5402 u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2321 u61 61),Z6733,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z7709 u98 98),Z3470,Z3470⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4989 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5590 u32 32) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z6980 u85 85),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3725⟩,⟨⟨(R u7 Z716 7),(R Z5148 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z5655,Z1871,Z1871⟩,⟨Z2719,(R Z7240 u98 98),Z2719,Z2719⟩,Z4010⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4620 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1077,(R Z5331 u90 90),Z1077,Z1077⟩,⟨(R u44 Z2194 44),Z5802,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u128 Z3115 128),(R Z7530 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z386 u104 104),Z4869,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1369,(R (R Z5435 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2417,Z6795,Z2417,Z2417⟩,⟨Z3517,(R (R Z7746 u28 28) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z575,Z5040,Z575,Z575⟩,⟨Z1724,(R (R Z5606 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2647,Z7052,Z2647,Z2647⟩,Z3763⟩,⟨⟨Z797,(R Z5175 u84 84),Z797,Z797⟩,⟨Z1922,Z5685,Z1922,Z1922⟩,⟨Z2832,(R Z7269 u98 98),Z2832,Z2832⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z5181 u84 84),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1931,Z5690,Z1931,Z1931⟩,⟨Z2852,Z7296,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2226,Z5812,Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7568 u28 28) u85 85),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R Z5440 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2428,Z6809,Z2428,Z2428⟩,⟨Z3525,(R Z7753 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z584,(R Z5066 u84 84),Z584,Z584⟩,⟨Z1736,(R (R Z5611 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2656,Z7081,Z2656,Z2656⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4372 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R Z5204 u90 90),Z877,Z877⟩,⟨(R u7 Z1995 7),Z5733,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u40 Z2897 40),(R Z7360 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z288,(R Z4783 u127 127),Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5361 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2247 44),Z5844,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3372,Z7632,Z3372,Z3372⟩⟩,⟨⟨Z461,(R Z4921 u90 90),Z461,Z461⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5510 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2507,(R Z6856 u98 98),Z2507,Z2507⟩,⟨Z3610,(R Z7802 u98 98),Z3610,Z3610⟩⟩,⟨⟨Z631,(R Z5092 u84 84),Z631,Z631⟩,⟨Z1814,(R (R Z5627 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2677,(R Z7136 u28 28),Z2677,Z2677⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4437 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5243 u32 32) u96 96),Z943,Z943⟩,⟨(R u40 Z2055 40),Z5768,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2957 121),(R Z7451 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4830 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R Z5383 u90 90),Z1205,Z1205⟩,⟨(R u44 Z2264 44),Z5866,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3420,(R Z7688 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z493,Z4969,Z493,Z493⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5544,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2570,Z6923,Z2570,Z2570⟩,Z3665⟩,⟨⟨Z683,(R (R (R Z5124 u32 32) u84 84) u96 96),Z683,Z683⟩,⟨Z1834,(R (R Z5643 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2698,(R Z7194 u98 98),Z2698,Z2698⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4485,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,Z5293,Z983,Z983⟩,⟨Z2136,(R Z5787 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z7510 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4852,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R Z5409 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6749,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3491,Z7721,Z3491,Z3491⟩⟩,⟨⟨Z548,Z5009,Z548,Z548⟩,⟨(R u1 Z1666 1),(R (R Z5595 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R (R Z6993 u28 28) u98 98),Z2630,Z2630⟩,Z3732⟩,⟨⟨(R u7 Z725 7),(R Z5153 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1899,Z5666,Z1899,Z1899⟩,⟨Z2757,(R (R Z7249 u28 28) u98 98),Z2757,Z2757⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4282 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5185 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5696,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2858,Z7306,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4748,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R (R Z5346 u32 32) u90 90) u96 96),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2233,Z5817,Z2233,Z2233⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7588 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨(R Z2449 u79 79),(R Z6829 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3548,(R Z7766 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5072 u84 84) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1787,(R (R Z5615 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2661,Z7105,Z2661,Z2661⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R Z5222 u32 32) u96 96),Z897,Z897⟩,⟨(R u71 Z2018 71),Z5747,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 Z2913 128),Z7409,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z292,(R Z4789 u90 90),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5368 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2251 44),Z5850,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3378,(R Z7641 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z470,Z4931,Z470,Z470⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5514 u32 32) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2518 57),Z6867,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7817 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R Z646 u79 79),(R Z5100 u84 84),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1818,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1818,Z1818⟩,⟨Z2681,Z7157,Z2681,Z2681⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4447 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z5248,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5773 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7459,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4834 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5395 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2295,(R Z5871 u127 127),Z2295,Z2295⟩,⟨Z3427,(R Z7694 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z517,(R (R Z4982 u32 32) u96 96),Z517,Z517⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),Z6939,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5135 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1854,(R (R Z5647 u32 32) u96 96),Z1854,Z1854⟩,⟨Z2706,Z7213,Z2706,Z2706⟩,Z3882⟩⟩,⟨⟨⟨Z162,(R Z4510 u127 127),Z162,Z162⟩,⟨(R Z994 u28 28),(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z5794,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3059 121),Z7520,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4860,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5416 u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,Z6762,Z2401,Z2401⟩,⟨Z3505,(R Z7734 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u44 Z555 44),Z5016,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1700 65),(R (R Z5599 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z7021,Z2637,Z2637⟩,Z3738⟩,⟨⟨(R Z779 u32 32),(R Z5158 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1905,Z5672,Z1905,Z1905⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7256 u28 28),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5190 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5706 u127 127),Z1977,Z1977⟩,⟨(R Z2873 u127 127),(R Z7340 u85 85),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z268,(R Z4762 u84 84),Z268,Z268⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5350 u32 32) u90 90) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2238 u108 108),(R Z5831 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3333,(R Z7594 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R Z4893 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5474,Z1387,Z1387⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6839 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3566,(R Z7774 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5080 u84 84) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1793,(R (R Z5619 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2665,Z7125,Z2665,Z2665⟩,Z3800⟩⟩,⟨⟨⟨Z35,(R (R Z4422 u32 32) u96 96),Z35,Z35⟩,⟨(R Z913 u84 84),(R (R Z5235 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z5754,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7437,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R Z4796 u90 90),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5373 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2255 44),Z5854,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3385,(R (R Z7645 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z481,(R Z4946 u90 90),Z481,Z481⟩,⟨Z1461,(R (R Z5518 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7840,Z3641,Z3641⟩⟩,⟨⟨Z652,(R (R (R Z5116 u32 32) u84 84) u96 96),Z652,Z652⟩,⟨(R u44 (R u40 Z1823 40) 44),(R (R Z5635 u32 32) u96 96),(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨Z2685,Z7172,Z2685,Z2685⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4452 u32 32) u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z969,Z5268,Z969,Z969⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z7473,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4838,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5399 u90 90),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z6716,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z7703,Z3443,Z3443⟩⟩,⟨⟨Z529,(R (R Z4986 u32 32) u96 96),Z529,Z529⟩,⟨(R Z1574 u32 32),(R (R Z5587 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6957,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3696⟩,⟨⟨(R u7 Z710 7),(R Z5144 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z5651 u32 32) u96 96) u127 127),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2716 u84 84),(R Z7237 u85 85),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3996⟩⟩,⟨⟨⟨Z180,Z4594,Z180,Z180⟩,⟨Z1047,(R (R Z5326 u90 90) u127 127),Z1047,Z1047⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z5799,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u44 Z3079 44),(R Z7525 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u71 Z365 71),Z4866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R (R Z5432 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2411,Z6777,Z2411,Z2411⟩,⟨Z3510,(R (R Z7741 u28 28) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u44 Z564 44),Z5022,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1706 u98 98),(R (R Z5603 u32 32) u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2644,(R Z7043 u28 28),Z2644,Z2644⟩,Z3754⟩,⟨⟨(R Z783 u32 32),(R Z5172 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1919,(R Z5679 u127 127),Z1919,Z1919⟩,⟨Z2827,Z7262,Z2827,Z2827⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4320 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5199 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5722,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2878,(R Z7353 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z284,Z4775,Z284,Z284⟩,⟨(R u7 Z1137 7),(R Z5354 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2243 44),Z5840,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3353,(R Z7611 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z452,(R Z4911 u84 84),Z452,Z452⟩,⟨Z1391,(R Z5502 u127 127),Z1391,Z1391⟩,⟨(R u40 Z2463 40),(R Z6845 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3572,Z7781,Z3572,Z3572⟩⟩,⟨⟨Z621,(R (R Z5085 u84 84) u90 90),Z621,Z621⟩,⟨Z1799,(R (R Z5623 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2670,(R (R Z7129 u28 28) u98 98),Z2670,Z2670⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4431 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5239 u32 32) u96 96),Z917,Z917⟩,⟨(R u40 Z2044 40),Z5759,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2947 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4826 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1189,(R Z5379 u90 90),Z1189,Z1189⟩,⟨(R u44 Z2259 44),(R Z5859 u127 127),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3412,(R (R Z7660 u85 85) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z489 u90 90),Z4956,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z5529,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R Z6909 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨Z663,(R (R (R Z5120 u32 32) u84 84) u96 96),Z663,Z663⟩,⟨(R u40 Z1830 40),(R (R Z5639 u32 32) u96 96),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2692,Z7187,Z2692,Z2692⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5276 u127 127),Z976,Z976⟩,⟨(R u121 Z2125 121),(R Z5782 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7490,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4845,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5403 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6735,Z2332,Z2332⟩,⟨Z3471,(R Z7710 u98 98),Z3471,Z3471⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5591 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2613,(R Z6982 u28 28),Z2613,Z2613⟩,Z3726⟩,⟨⟨(R u7 Z719 7),(R Z5149 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z5656,Z1879,Z1879⟩,⟨Z2735,Z7241,Z2735,Z2735⟩,Z4014⟩⟩,⟨⟨⟨Z189,Z4665,Z189,Z189⟩,⟨(R u30 Z1078 30),(R Z5334 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u44 Z2196 44),Z5803,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7544 u98 98),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z387,Z4870,Z387,Z387⟩,⟨Z1370,(R (R Z5436 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2420,(R Z6796 u28 28),Z2420,Z2420⟩,⟨Z3519,(R (R Z7747 u28 28) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z577,(R (R (R Z5060 u32 32) u84 84) u96 96),Z577,Z577⟩,⟨Z1726,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1726,Z1726⟩,⟨Z2649,Z7059,Z2649,Z2649⟩,Z3775⟩,⟨⟨Z799,(R (R Z5177 u84 84) u127 127),Z799,Z799⟩,⟨Z1923,(R Z5686 u127 127),Z1923,Z1923⟩,⟨Z2834,(R Z7270 u98 98),Z2834,Z2834⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32051 ok32051)
