import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362435670) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 13690830912) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 8191210127429340741640) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 91264834388006) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098442) (lf 1035953265466703896) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 9372062994310682837068) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 720652911562194956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 117110136348821) (lf 963864884029079596) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655833) (lf 1103489670777962516) (lf 3825655833) (lf 3825655833)) (node (lf 15504023779) (lf 81369229738004) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 8117414157133615939732) (lf 9150639001836842729524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042021443) (lf 7453160220494521352200) (lf 55531042021443) (lf 55531042021443)) (node (lf 129207851638955) (lf 7231889376796291186720) (lf 129207851638955) (lf 129207851638955)) (lf 3416479))) (node (node (node (lf 1204363) (lf 1053968765970890854) (lf 1204363) (lf 1204363)) (node (lf 7046897713) (lf 1080981565829988416) (lf 7046897713) (lf 7046897713)) (node (lf 6375989323) (lf 972852292208951304) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 828759095439196208) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1187975) (lf 918820090991263772) (lf 1187975) (lf 1187975)) (node (lf 16107577516) (lf 131955757547606) (lf 16107577516) (lf 16107577516)) (node (lf 66526426865737) (lf 7231979437793722482700) (lf 66526426865737) (lf 66526426865737)) (lf 3178785)) (node (node (lf 117657878806662) (lf 109962706092076) (lf 117657878806662) (lf 117657878806662)) (node (lf 1414164371814629418) (lf 1103500666968145956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727093284) (lf 6789140491931134230550) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424597)) (node (node (lf 87045020344130017658339344) (lf 13422362678) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 954875284611965122) (lf 6493974564656153624584) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8855504637150434525356) (lf 909815091028377632) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1116978478823964700))) (node (node (node (lf 73735) (lf 98960341893144) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 1117019159478976576) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 666609715362562060) (lf 14295916739) (lf 14295916739)) (node (lf 1040505) (lf 972878681561825336) (lf 1040505) (lf 1040505))) (node (node (lf 9731940489) (lf 1116978477548437532) (lf 9731940489) (lf 9731940489)) (node (lf 11363446580124630417428) (lf 139653412798566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14967087259) (lf 7231817312605183361044) (lf 14967087259) (lf 14967087259)) (lf 3457325)) (node (node (lf 31338296188937) (lf 8855464070661142249516) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685107381) (lf 5534653800828964536328) (lf 12685107381) (lf 12685107381)) (node (lf 108203214755541699262988326) (lf 8191210135125922136086) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391845)) (node (node (lf 11476983971) (lf 16107044918) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 738665112659066888) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192058063) (lf 792723701350400036) (lf 132507192058063) (lf 132507192058063)) (lf 131950724382774))) (node (node (node (lf 106507) (lf 126450682822680) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 9150639012831959007304) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 6051225687487578062860) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 999910174259544138) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 125354795368476) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 134699301781512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803997) (lf 7010501419716539875348) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 18143888236565) (lf 8633995059783214399540) (lf 18143888236565) (lf 18143888236565)) (node (lf 2080959) (lf 6493920521460625080328) (lf 2080959) (lf 2080959)) (node (lf 7584161893) (lf 720660607472500762) (lf 7584161893) (lf 7584161893)) (lf 3244399)) (node (node (lf 125906229436579) (lf 117660227125306) (lf 125906229436579) (lf 125906229436579)) (node (lf 14497161352) (lf 765686708141637640) (lf 14497161352) (lf 14497161352)) (node (lf 132507124990128) (lf 7010555472807673069606) (lf 132507124990128) (lf 132507124990128)) (lf 126453166161984)))) (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (node (lf 3825606695) (lf 1117004865827602496) (lf 3825606695) (lf 3825606695)) (node (lf 121509793849541) (lf 7453367386077380771848) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147479) (lf 972868785957175334) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907479523466) (lf 7527046286976412385308) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (node (lf 122060287959250) (lf 738667311682322444) (lf 122060287959250) (lf 122060287959250)) (lf 3408153)) (node (node (lf 954862087519248530) (lf 7896044227642150830124) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542169) (lf 1103472079396962336) (lf 35737953542169) (lf 35737953542169)) (node (lf 15772475619) (lf 5903651740395191353366) (lf 15772475619) (lf 15772475619)) (lf 3342667)) (node (node (lf 2214846491) (lf 109955995140150) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 675614717875765256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062978719843958954) (lf 7231916398394055458848) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 102263909990424))) (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 10920940896786177097736) (lf 15435874368) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 16040714443) (lf 999873891047030792) (lf 16040714443) (lf 16040714443)) (node (lf 1941725) (lf 96764003139632) (lf 1941725) (lf 1941725))) (node (node (lf 113259362467974) (lf 1053928081825644572) (lf 113259362467974) (lf 113259362467974)) (node (lf 3959857203) (lf 8855473100950141190230) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 76972793921548) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326241)) (node (node (lf 31337759301653) (lf 8486457131592242069548) (lf 31337759301653) (lf 31337759301653)) (node (lf 105016045559963) (lf 1103483075587145776) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260004) (lf 6494001593950499291158) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359063)) (node (node (lf 10805805200) (lf 963886874261880886) (lf 10805805200) (lf 10805805200)) (node (lf 1026937276964864197) (lf 720650711867850760) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 69826572574823) (lf 87967910199328) (lf 69826572574823) (lf 69826572574823)) (lf 98965106720820))) (node (node (node (lf 1122439) (lf 102258474139672) (lf 1122439) (lf 1122439)) (node (lf 1053944578863022218) (lf 1144046255204073536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134419) (lf 8191020978444014092300) (lf 14430134419) (lf 14430134419)) (node (lf 991297) (lf 972881980096708670) (lf 991297) (lf 991297))) (node (node (lf 11879456905) (lf 9150485866255372320796) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967005339) (lf 6125039689778361270292) (lf 14967005339) (lf 14967005339)) (lf 3424565)) (node (node (lf 84628054252200188107194376) (lf 900818886352879668) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 6124949611188743929864) (lf 12685058205) (lf 12685058205)) (node (lf 15503999142) (lf 882787997316579350) (lf 15503999142) (lf 15503999142)) (lf 3539301)) (node (node (lf 15235113123) (lf 1117021358502264886) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 6789149491433807593480) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144046262788374758) (lf 828752498369429540) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 12483387450))) (node (node (node (lf 1155211) (lf 139646432968728) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 117661435084876) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 7010456379322219577356) (lf 119311307415701) (lf 119311307415701)) (lf 3244301)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1103466580496564236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1576312102153994270) (lf 7010510426915794632724) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3522881)) (node (node (lf 1279039888305635348) (lf 8486457135990288580660) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11806208975238511067168) (lf 666607517010395144) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8121098345) (lf 792718203792261146) (lf 8121098345) (lf 8121098345)) (lf 3482023)) (node (node (lf 125356406513826) (lf 131953878499386) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291179273090748661770) (lf 765686710423339016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 7010591501604692099110) (lf 811091) (lf 811091)) (lf 136348770959424)))) (node (node (node (node (lf 286739) (lf 16107233392) (lf 286739) (lf 286739)) (node (lf 7046897703) (lf 1026937269984591936) (lf 7046897703) (lf 7046897703)) (node (lf 1062970472097464460) (lf 8781532959386884407304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800631) (lf 828755796904312874) (lf 8523800631) (lf 8523800631))) (node (node (lf 918828892453707914) (lf 8633850931400998748188) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477615) (lf 8486529211176512684116) (lf 4362477615) (lf 4362477615)) (node (lf 122060220809366) (lf 7010528436916257636364) (lf 122060220809366) (lf 122060220809366)) (lf 3195163)) (node (node (lf 30238650343447) (lf 954857684640202796) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120705081) (lf 1103473179177041956) (lf 8120705081) (lf 8120705081)) (node (lf 15772442787) (lf 6272613643467817746454) (lf 15772442787) (lf 15772442787)) (lf 3539277)) (node (node (lf 2080595991) (lf 524342) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 6272586614173472079880) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906726093) (lf 7969822190140798730272) (lf 15906726093) (lf 15906726093)) (lf 126453166161944))) (node (node (node (lf 1409359877) (lf 85766202163224) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 17046683712) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 5903624713299868942348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 855785088968278072) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 102265050841116) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (node (lf 136903762026697) (lf 6493929535256949604372) (lf 136903762026697) (lf 136903762026697)) (lf 3408169)) (node (node (lf 31337759301641) (lf 9371909854331165917228) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276699) (lf 1103503966845255736) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 747680006884605974) (lf 1892455) (lf 1892455)) (lf 3162463)) (node (node (lf 1335331) (lf 1053958868151468086) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 6125057697579801018376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 747687703466000420) (lf 69826438291503) (lf 69826438291503)) (lf 1116991672695062580))) (node (node (node (lf 4899151881) (lf 136347495350296) (lf 4899151881) (lf 4899151881)) (node (lf 24741897609229) (lf 9150539933640156676168) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 5903633720499123699724) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 107759119499332) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 9150621013826612281444) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060556353690) (lf 7010483405318030360596) (lf 122060556353690) (lf 122060556353690)) (lf 3359031)) (node (node (lf 10404224882845128286218) (lf 12080119860) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 69823350956091) (lf 630578719320277000) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500755045) (lf 82470352060438) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 55528894275619) (lf 1053944574500143162) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 7453232278088559411208) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983758) (lf 855774096133701668) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1144016569262653498))) (node (node (node (lf 1155085) (lf 14362001432) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 131955086458956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834291348) (lf 6051252709085342334988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 46731190542357) (lf 9150611967044938924060) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1103483073171226636) (lf 1515577) (lf 1515577)) (node (lf 14967038159) (lf 7969822183543728963604) (lf 14967038159) (lf 14967038159)) (lf 3227973)) (node (node (lf 88521223397517) (lf 126455917625396) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 6051207670890045292552) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098570) (lf 6493992592248802672672) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506547)) (node (node (lf 3691307043) (lf 954873077803057216) (lf 3691307043) (lf 3691307043)) (node (lf 13758980291) (lf 792708308187611144) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 828753596270444582) (lf 2007267) (lf 2007267)) (lf 13422911560)))) (node (node (node (node (lf 1138823) (lf 17046757502) (lf 1138823) (lf 1138823)) (node (lf 3825508361) (lf 14362001472) (lf 3825508361) (lf 3825508361)) (node (lf 5436465223) (lf 74773770584072) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 882798992432857130) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 8412526031313100505116) (lf 647199) (lf 647199)) (node (lf 7583703085) (lf 8855473099850629562452) (lf 7583703085) (lf 7583703085)) (node (lf 48934106603545) (lf 792710507210866700) (lf 48934106603545) (lf 48934106603545)) (lf 3326235)) (node (node (lf 84023517438318590189256710) (lf 1035922479140831276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2031801) (lf 1103489671851704356) (lf 2031801) (lf 2031801)) (node (lf 1603338648727339076) (lf 720658410730946582) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260753)) (node (node (lf 6375596055) (lf 131948912050230) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 693629114774667272) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177901) (lf 882793492593016864) (lf 16175177901) (lf 16175177901)) (lf 85770967187484))) (node (node (node (lf 2483134469) (lf 1035913683047514136) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1117018059967332416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (node (lf 17114710238) (lf 7969876246530466807864) (lf 17114710238) (lf 17114710238))) (node (node (lf 5435957257) (lf 10469507100) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 136354006221000) (lf 6125012668180596998164) (lf 136354006221000) (lf 136354006221000)) (lf 3195179)) (node (node (lf 48930482233365) (lf 136350985551916) (lf 48930482233365) (lf 48930482233365)) (node (lf 855787295844221082) (lf 16442327110) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029808365639) (lf 792716004769005590) (lf 61029808365639) (lf 61029808365639)) (lf 3318163)) (node (node (lf 11208532131) (lf 1144031961552699446) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 738665110377365512) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090855) (lf 7010528450110397169700) (lf 132507192090855) (lf 132507192090855)) (lf 1105974))) (node (node (node (lf 109960827576454) (lf 1144016568389681176) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292645) (lf 128656283091016) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 6493929530858903093260) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3547567) (lf 118753162035270) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9150666050922397696102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810645) (lf 7969714097152671875092) (lf 1810645) (lf 1810645)) (lf 3359035)) (node (node (lf 12550643867) (lf 8412616116499787612212) (lf 12550643867) (lf 12550643867)) (node (lf 96111964126363120197550110) (lf 5682263782215928414216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755017) (lf 6272613645666841002010) (lf 66527500755017) (lf 66527500755017)) (lf 3441003)) (node (node (lf 6778298373) (lf 109963645616186) (lf 6778298373) (lf 6778298373)) (node (lf 57730333745161) (lf 8781397851398063046664) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454063665) (lf 1071946878650482724) (lf 62129454063665) (lf 62129454063665)) (lf 1105984))) (node (node (node (lf 42334217805837) (lf 15704342552) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 8634103159368411021388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 7010483400919983849484) (lf 52232775720983) (lf 52232775720983)) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 98967589650476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136309) (lf 1103503963892465676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859683) (lf 7453367392674450538516) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 121506840682645) (lf 139650057355316) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 6789077433839769534472) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245291) (lf 6789149504627947126816) (lf 131407546245291) (lf 131407546245291)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 1053952271081603136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772246211) (lf 7231979435594699227144) (lf 15772246211) (lf 15772246211)) (node (lf 1859763) (lf 8781478932684030279718) (lf 1859763) (lf 1859763)) (lf 14228185172))))) (node (node (node (node (node (lf 90117) (lf 1035945571099918422) (lf 90117) (lf 90117)) (node (lf 3825524773) (lf 1026932871938015296) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 855758702970912776) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 91266445000742) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 1117019159478976536) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8191075021639542636556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927)) (node (node (lf 98966516703378) (lf 11543167020) (lf 98966516703378) (lf 98966516703378)) (node (lf 8120639543) (lf 134700107169812) (lf 8120639543) (lf 8120639543)) (node (lf 15772459235) (lf 81370840350740) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 8117414157133615939724) (lf 900822184887795766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 675614716265152520) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071986469458690250) (lf 765699902281170976) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707))) (node (node (node (lf 1335435) (lf 1080990363735162982) (lf 1335435) (lf 1335435)) (node (lf 7046832137) (lf 1117010363385823296) (lf 7046832137) (lf 7046832137)) (node (lf 6375989319) (lf 74773770665992) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 7231979457584931782704) (lf 2007277) (lf 2007277))) (node (node (lf 1695889) (lf 954848888547098652) (lf 1695889) (lf 1695889)) (node (lf 16107577488) (lf 136353804124246) (lf 16107577488) (lf 16107577488)) (node (lf 48933972287513) (lf 855760901994168332) (lf 48933972287513) (lf 48933972287513)) (lf 3211553)) (node (node (lf 14362534022) (lf 112161729380396) (lf 14362534022) (lf 14362534022)) (node (lf 1414164371814629402) (lf 1103503965503078436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 130307497681093) (lf 7010501420816051503126) (lf 130307497681093) (lf 130307497681093)) (lf 3473749)) (node (node (lf 10625473221738958618640) (lf 1144024264971190326) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026932878649893058) (lf 6789122469836043321352) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1957999) (lf 8191264183819008819232) (lf 1957999) (lf 1957999)) (lf 900814492534374444))) (node (node (node (lf 188423) (lf 900818886352863256) (lf 188423) (lf 188423)) (node (lf 1053936882281627786) (lf 1144040757645852736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (node (lf 1040497) (lf 882809987549134910) (lf 1040497) (lf 1040497))) (node (node (lf 10805715085) (lf 1144000075715313692) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 131957099724906) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832787659) (lf 693635711173345300) (lf 14832787659) (lf 14832787659)) (lf 3522861)) (node (node (lf 48930482233353) (lf 9150611975841031946284) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107373) (lf 5682227753418909384712) (lf 12685107373) (lf 12685107373)) (node (lf 131407143526567) (lf 855766399552307222) (lf 131407143526567) (lf 131407143526567)) (lf 3424613)) (node (node (lf 12013854883) (lf 16643981366) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8781388844198808289288) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 7010591500505180471332) (lf 140203907735759) (lf 140203907735759)) (lf 136348770959414))) (node (node (node (lf 221195) (lf 128649974513688) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 9372026963314640552008) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 6125012663782550487052) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 118754235842640) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 134699301863432) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832738461) (lf 8191093040436098662420) (lf 14832738461) (lf 14832738461)) (lf 3309887)) (node (node (lf 18143888236557) (lf 7896161325630509187124) (lf 18143888236557) (lf 18143888236557)) (node (lf 17047216314) (lf 6789068426640514777096) (lf 17047216314) (lf 17047216314)) (node (lf 66527500738633) (lf 720660608143589402) (lf 66527500738633) (lf 66527500738633)) (lf 3285391)) (node (node (lf 125906229502117) (lf 125356808634426) (lf 125906229502117) (lf 125906229502117)) (node (lf 118760746287240) (lf 7453250292487068925960) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186096) (lf 792724798580326438) (lf 16175186096) (lf 16175186096)) (lf 128651921014848)))) (node (node (node (node (lf 155659) (lf 15301959780) (lf 155659) (lf 155659)) (node (lf 3288653833) (lf 1144026463994478656) (lf 3288653833) (lf 3288653833)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 1071947978162110502) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379338) (lf 7822194192156302082076) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (node (lf 999917878962176150) (lf 6789149493632830849036) (lf 999917878962176150) (lf 999917878962176150)) (lf 3490073)) (node (node (lf 116560313417877) (lf 102266124582956) (lf 116560313417877) (lf 116560313417877)) (node (lf 3825639449) (lf 1103483074513403936) (lf 3825639449) (lf 3825639449)) (node (lf 15504007363) (lf 7010456384819777716246) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 2214846487) (lf 112155286831158) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 8781325793804024987656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071985919098699946) (lf 792721500045443104) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 4295163911))) (node (node (node (lf 1597603) (lf 774704900767711256) (lf 1597603) (lf 1597603)) (node (lf 10920940896786848202760) (lf 15704342592) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 16040845519) (lf 1071931485487693832) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 909823888732012592) (lf 1941693) (lf 1941693))) (node (node (lf 1187857) (lf 1116978477548355612) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 9150621006130030886998) (lf 3557187619) (lf 3557187619)) (node (lf 119311441764553) (lf 5682272796012252938260) (lf 119311441764553) (lf 119311441764553)) (lf 3227943)) (node (node (lf 18143619768329) (lf 8634031084182186917932) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399648923) (lf 1103489673193881656) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099004218327990436) (lf 6789149499130388987926) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408215)) (node (node (lf 10805805200) (lf 14227767350) (lf 10805805200) (lf 10805805200)) (node (lf 56630687899719) (lf 720650712538939400) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 6494001601647080685604) (lf 62129856897071) (lf 62129856897071)) (lf 1026919680415924276))) (node (node (node (lf 1237127) (lf 4295409688) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 666609717644263436) (lf 1728707) (lf 1728707)) (node (lf 925761) (lf 107757508804676) (lf 925761) (lf 925761))) (node (node (lf 11879587985) (lf 7896125283639350624284) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 139654083887216) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966939803) (lf 6272613642368306118676) (lf 14966939803) (lf 14966939803)) (lf 3473717)) (node (node (lf 1269787) (lf 954862082686631988) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 6272523563778688778248) (lf 12684992669) (lf 12684992669)) (node (lf 15973802150) (lf 8781532967083465801750) (lf 15973802150) (lf 15973802150)) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 900822184887844922) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 7010510420318724866056) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317913796814) (lf 7231979450987862016036) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1026922978950807610))) (node (node (node (lf 1269899) (lf 13422362648) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 8855401037858544992332) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 7231817308207136849932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1103469879031496716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1576329145188204574) (lf 747678908983590932) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 8634031088580233429044) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 8191020976244990836744) (lf 1597507) (lf 1597507)) (node (lf 7584161865) (lf 8191210137324945391642) (lf 7584161865) (lf 7584161865)) (lf 3359091)) (node (node (lf 1026919682631049378) (lf 136351925076026) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12175328513094792527882) (lf 6789194527430081380360) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811059) (lf 7231952430489609371686) (lf 811059) (lf 811059)) (lf 918844284475113544)))) (node (node (node (node (lf 548883) (lf 16107266160) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 1035944469373550656) (lf 7046750217) (lf 7046750217)) (node (lf 1062970472097415308) (lf 909801896486158344) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986798679) (lf 7231979454286396899370) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 9371720694350722990108) (lf 385035) (lf 385035)) (node (lf 7583703087) (lf 8634103163766457532500) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 765688909446594572) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 47830836387863) (lf 963864884029161516) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515700) (lf 1103475378200330276) (lf 1515700) (lf 1515700)) (node (lf 8634112179769926238370) (lf 6493974572352735019030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 4228112411) (lf 125351036977206) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 7010456377123196321800) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726061) (lf 828750299346173984) (lf 15906726061) (lf 15906726061)) (lf 131950724382744))) (node (node (node (lf 2483101701) (lf 918820090991050776) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 1035953265466703936) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 6051198665889813790732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523604031) (lf 855785089639366712) (lf 8523604031) (lf 8523604031))) (node (node (lf 5435957261) (lf 918820090991345692) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 128658162139236) (lf 12148170915) (lf 12148170915)) (node (lf 1117012018962530504) (lf 6789077440436839301140) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3457321)) (node (node (lf 48929945346057) (lf 125355869110316) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 134702523285560) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616135) (lf 747680008495218710) (lf 61029942616135) (lf 61029942616135)) (lf 3211615)) (node (node (lf 2617548835) (lf 14362001462) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 6272631650169745866760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 747687705076613156) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1116991672963498036))) (node (node (node (lf 79791760533807327459983364) (lf 139646432886808) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 117661166649416) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 6051207673089068548108) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 972885278631592004) (lf 3318163) (lf 3318163))) (node (node (lf 3422724115) (lf 8412670146501176623132) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 9150666049822886068324) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060556288154) (lf 7231844334202947633172) (lf 122060556288154) (lf 122060556288154)) (lf 3408183)) (node (node (lf 10404224882845061103626) (lf 1116991671687970868) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 7453115184498247565320) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731273498697) (lf 972859989864153110) (lf 57731273498697) (lf 57731273498697)) (lf 3539303)) (node (node (lf 3557138469) (lf 1080966172667019322) (lf 3557138469) (lf 3557138469)) (node (lf 57730333810761) (lf 747672310303211528) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974385) (lf 882795693897973796) (lf 1974385) (lf 1974385)) (lf 116557292929088))) (node (node (node (lf 42333143965709) (lf 1026938369496236056) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 136353133035596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 6125039685380314759180) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 46732801155093) (lf 8634112140179386712092) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 1103489670241091596) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 828743702276407316) (lf 17114587351) (lf 17114587351)) (lf 3342661)) (node (node (lf 86322065875085) (lf 128654940913716) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 6124994647185017716744) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 6789140497428692369440) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539315)) (node (node (lf 6912532515) (lf 963880277192015936) (lf 6912532515) (lf 6912532515)) (node (lf 129206375243971) (lf 7010591485112017682440) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007251) (lf 7969822193439333613606) (lf 2007251) (lf 2007251)) (lf 1035937874786959432)))) (node (node (node (node (lf 1204359) (lf 1035953267949748324) (lf 1204359) (lf 1204359)) (node (lf 7046897701) (lf 1026938369496236096) (lf 7046897701) (lf 7046897701)) (node (lf 6376005711) (lf 1071931485487415304) (lf 6376005711) (lf 6376005711)) (node (lf 13872496543862660726840) (lf 93465468338218) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 647215) (lf 8486313007608072929308) (lf 647215) (lf 647215)) (node (lf 7583834161) (lf 9150621005030519259220) (lf 7583834161) (lf 7583834161)) (node (lf 66526426882121) (lf 7010591487311040937996) (lf 66526426882121) (lf 66526426882121)) (lf 3440925)) (node (node (lf 84023517546408279848181766) (lf 1053936877918748716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644513972) (lf 134701180829732) (lf 16644513972) (lf 16644513972)) (node (lf 1603338648727339044) (lf 6125057705276382412822) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342673)) (node (node (lf 6375858207) (lf 136347495432246) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 8191047997842755108872) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 882793494874718240) (lf 15906676941) (lf 15906676941)) (lf 85771235622940))) (node (node (node (lf 4630618117) (lf 1053928081825431576) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1144039658134208576) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 6789068428839538032652) (lf 5839151123) (lf 5839151123)) (node (lf 17114710206) (lf 972878680487936056) (lf 17114710206) (lf 17114710206))) (node (node (lf 3288604689) (lf 1026906483658850332) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (node (lf 136354006204616) (lf 6272586620770541846548) (lf 136354006204616) (lf 136354006204616)) (lf 3244331)) (node (node (lf 31337759285257) (lf 139649520484396) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295844155546) (lf 16442523718) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 61029808136231) (lf 8781442895090918227990) (lf 61029808136231) (lf 61029808136231)) (lf 3342687)) (node (node (lf 11476967587) (lf 15301640246) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 7453223270889304653832) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735787) (lf 765702103586127908) (lf 140203907735787) (lf 140203907735787)) (lf 125353654517814))) (node (node (node (lf 13422895238) (lf 109955995140120) (lf 13422895238) (lf 13422895238)) (node (lf 103915728511147) (lf 131954818023496) (lf 103915728511147) (lf 103915728511147)) (node (lf 1531270608053633044) (lf 7231799293808627335180) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 6979977286) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 8412679153700431380508) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 9372026979807314968678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810637) (lf 720657311219318804) (lf 1810637) (lf 1810637)) (lf 3391803)) (node (node (lf 12550627475) (lf 8633977045384704884788) (lf 12550627475) (lf 12550627475)) (node (lf 1564858) (lf 5903624711100845686792) (lf 1564858) (lf 1564858)) (node (lf 8121032807) (lf 6789122479731647971354) (lf 8121032807) (lf 8121032807)) (lf 3457387)) (node (node (lf 55528894341157) (lf 9371846811632964010042) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 6494019600652427411464) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107185) (lf 6789167522324991524902) (lf 132507192107185) (lf 132507192107185)) (lf 1138752))) (node (node (node (lf 80999653353768227677749252) (lf 16107044888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 9150611993433217990732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 7231844329804901122060) (lf 48934106488855) (lf 48934106488855)) (lf 3326223)) (node (node (lf 99516339626131) (lf 8633886968994110799916) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 134699570495500) (lf 4362543159) (lf 4362543159)) (node (lf 6913040483) (lf 882786896194338836) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 121506572181645) (lf 8634103146174271488052) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 7010438362724686807048) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 7010510433512864399392) (lf 131407411962059) (lf 131407411962059)) (lf 3473785)) (node (node (lf 11208507526) (lf 1080973869248479296) (lf 11208507526) (lf 11208507526)) (node (lf 8634004080183119200394) (lf 855758700689211400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 855775195645329446) (lf 1728691) (lf 1728691)) (lf 14228217940))))) (node (node (node (node (node (lf 155653) (lf 1035945571368353878) (lf 155653) (lf 155653)) (node (lf 2617548809) (lf 1035940071326974016) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 8781505937789120135176) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 909818391173873702) (lf 2007221) (lf 2007221))) (node (node (lf 112711552868493) (lf 6641602571436743295004) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 720652913172807692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277079)) (node (node (lf 116558702747794) (lf 1026915279751790636) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136281) (lf 1103483073842315286) (lf 66524279136281) (lf 66524279136281)) (node (lf 15369789635) (lf 909808493958610964) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 8117414155484147122316) (lf 12482723894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 7969669054559328321544) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071986469458690218) (lf 8191120068630932701216) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85771235328024))) (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 1597579) (lf 1597579)) (node (lf 7046897673) (lf 1144031961552699456) (lf 7046897673) (lf 7046897673)) (node (lf 7449731143) (lf 8191327221019652587528) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 855780693203468336) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 10469425180) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 882782499758440460) (lf 66526426865689) (lf 66526426865689)) (lf 3244321)) (node (node (lf 18143619768341) (lf 116559775957036) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 134701181108260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 125909316706469) (lf 738672809240461334) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 10625612834976808796176) (lf 13690830902) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276696404162) (lf 7010483398720960593928) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129856929895) (lf 909815092638990368) (lf 62129856929895) (lf 62129856929895)) (lf 1035922481624170540))) (node (node (node (lf 319495) (lf 12080021528) (lf 319495) (lf 319495)) (node (lf 1053944578930204810) (lf 1117021358502264896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1761491) (lf 666609716033650700) (lf 1761491) (lf 1761491)) (node (lf 1040449) (lf 104460584534078) (lf 1040449) (lf 1040449))) (node (node (lf 11879456909) (lf 109961632350236) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112755220) (lf 136355146301546) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832722075) (lf 693635711844433940) (lf 14832722075) (lf 14832722075)) (lf 3375413)) (node (node (lf 84628054252200188107210772) (lf 9371999926323713490988) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 5903588682303826657288) (lf 12685107357) (lf 12685107357)) (node (lf 15973802210) (lf 7453367393773962166294) (lf 15973802210) (lf 15973802210)) (lf 3457381)) (node (node (lf 15235080355) (lf 17046683702) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 6272640657369000624136) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485287) (lf 828752496087728164) (lf 140203773485287) (lf 140203773485287)) (lf 102263910039610))) (node (node (node (lf 352267) (lf 131948912050200) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 116561923440716) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 6272586616372495335436) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 999917871512141912) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 128653330300956) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 134699302060040) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 6494001592850987663380) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 15944730714125) (lf 116560312827956) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 666607516339306504) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032805) (lf 6789140494130157486106) (lf 8121032805) (lf 8121032805)) (lf 3309935)) (node (node (lf 98967590576290) (lf 126456320278586) (lf 98967590576290) (lf 98967590576290)) (node (lf 1663051) (lf 765686708812726280) (lf 1663051) (lf 1663051)) (node (lf 16175169712) (lf 792724799251415078) (lf 16175169712) (lf 16175169712)) (lf 131950724382784)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 7046832167) (lf 963886874261880896) (lf 7046832167) (lf 7046832167)) (node (lf 121509793800333) (lf 8191237149027105013768) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 7010555475006696325162) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891648401546) (lf 94568469331996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 118761685926038) (lf 7453232280287582666764) (lf 118761685926038) (lf 118761685926038)) (lf 3522841)) (node (node (lf 1237015) (lf 900814488306450476) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 1103489671583268896) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 8191048005539336503318) (lf 15504007331) (lf 15504007331)) (lf 3440973)) (node (node (lf 4228128799) (lf 116553870213174) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 5903651732698609958920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177963) (lf 8191147090228696973344) (lf 16175177963) (lf 16175177963)) (lf 1105944))) (node (node (node (lf 873787397950750854) (lf 85765531074584) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 10920940896786848186376) (lf 16107044928) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 62127843418185) (lf 5534689831825006821388) (lf 62127843418185) (lf 62127843418185)) (node (lf 1810621) (lf 96764003221552) (lf 1810621) (lf 1810621))) (node (node (lf 1140957193) (lf 1144000075715231772) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 9150639020528540401750) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 5903633724897170210836) (lf 136903762043093) (lf 136903762043093)) (lf 3260711)) (node (node (lf 31338296188951) (lf 9150539918246993887276) (lf 31338296188951) (lf 31338296188951)) (node (lf 103916399583387) (lf 134702523088952) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074083391570215076) (lf 7010510428015306260502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490135)) (node (node (lf 1319068) (lf 1026937269984591926) (lf 1319068) (lf 1319068)) (node (lf 98530627489893313900199942) (lf 8191075019440519381000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574767) (lf 6789149506826970382372) (lf 69826572574767) (lf 69826572574767)) (lf 1053941277911760948))) (node (node (node (lf 1368199) (lf 109955995058200) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 116561655005256) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 8781316788803793485836) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 972885277557702724) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 139654620758136) (lf 103915996995749) (lf 103915996995749)) (node (lf 14161633435) (lf 6493974571253223391252) (lf 14161633435) (lf 14161633435)) (lf 3506485)) (node (node (lf 85231410240267290920763402) (lf 1053941275965177908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 130857387704486) (lf 82470351978518) (lf 130857387704486) (lf 130857387704486)) (lf 3408231)) (node (node (lf 1351717) (lf 12482773050) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 7231871349203642138632) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144046262788374734) (lf 855774093852000292) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1080966174479351866))) (node (node (node (lf 1400971) (lf 13690830872) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 125358016593996) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 693631313126834188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293453)) (node (node (lf 1220629) (lf 8486529180390187106332) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 1103472078054785036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12913288357382309134366) (lf 792714905257377812) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178821)) (node (node (lf 1279039888305586188) (lf 8634040095779488186420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 666607518621007880) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 882790196339834906) (lf 1925227) (lf 1925227)) (lf 3391859)) (node (node (lf 125356406571173) (lf 139650460008506) (lf 125356406571173) (lf 125356406571173)) (node (lf 13893214411) (lf 7010555456314998652936) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 828753595599355942) (lf 679987) (lf 679987)) (lf 954873081225707592)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 1053958868151468096) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 74772159971336) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 855777392386883626) (lf 7986798647) (lf 7986798647))) (node (node (lf 385031) (lf 7822230220953321111580) (lf 385031) (lf 385031)) (node (lf 62126769446959) (lf 9150611997831264501844) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603593) (lf 7010555458514021908492) (lf 48934106603593) (lf 48934106603593)) (lf 3277083)) (node (node (lf 47832447000599) (lf 11543248940) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513972) (lf 1103483074781839396) (lf 16644513972) (lf 16644513972)) (node (lf 1876069) (lf 6789122477532624715798) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 6375596059) (lf 126450682822710) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 693629114103578632) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177957) (lf 7231979448788838760480) (lf 16175177957) (lf 16175177957)) (lf 85771235541020))) (node (node (node (lf 4630585349) (lf 10469212184) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 1053967664244621376) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396716465226540187664) (lf 6124985642184786214924) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826438225983) (lf 7969849224932702535736) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731785) (lf 954848888547180572) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 131956697071716) (lf 12148170899) (lf 12148170899)) (node (lf 119311374647496) (lf 675621314945531924) (lf 119311374647496) (lf 119311374647496)) (lf 3522857)) (node (node (lf 18143619751945) (lf 128654404042796) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 134703328395332) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029942616103) (lf 6494019608349008805910) (lf 61029942616103) (lf 61029942616103)) (lf 3244383)) (node (node (lf 2885984291) (lf 1035945568885194806) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 6493992579054663139336) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332299202606) (lf 8781397866791225835556) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 102263909990454))) (node (node (node (lf 9664798854) (lf 102258876825624) (lf 9664798854) (lf 9664798854)) (node (lf 1351106279510458404) (lf 125357748158536) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531272257522516036) (lf 6124994649384040972300) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 111056043720774) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 8486457122796149047324) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 9372026978707803340900) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960373571738) (lf 720657308937617428) (lf 120960373571738) (lf 120960373571738)) (lf 3473719)) (node (node (lf 102814874558611) (lf 7822320306140008218676) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 8190984947447971807240) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047274597) (lf 6051252716781923729434) (lf 7047274597) (lf 7047274597)) (lf 3359083)) (node (node (lf 6778363941) (lf 1116994970222854202) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 8191102041038283653128) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913489) (lf 90166933454884) (lf 62129856913489) (lf 62129856913489)) (lf 117656804573248))) (node (node (node (lf 42334217707533) (lf 15301640216) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 139651667968076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587207) (lf 6272613637970259607564) (lf 48934106587207) (lf 48934106587207)) (lf 3244303)) (node (node (lf 46732801187861) (lf 9150620974244193681436) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 1103492968776024076) (lf 3825655861) (lf 3825655861)) (node (lf 17114587343) (lf 7231979442191768993812) (lf 17114587343) (lf 17114587343)) (lf 3162439)) (node (node (lf 121506572230805) (lf 131953475846196) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 6272568599774962565128) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 738678306798600224) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3252619)) (node (node (lf 6912598055) (lf 13422362688) (lf 6912598055) (lf 6912598055)) (node (lf 15772262603) (lf 828737102924939272) (lf 15772262603) (lf 15772262603)) (node (lf 2007219) (lf 8191183122324250886182) (lf 2007219) (lf 2007219)) (lf 1080973871060746312)))) (node (node (node (node (lf 1335431) (lf 1080989264223535204) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 1035945568885194816) (lf 7046733833) (lf 7046733833)) (node (lf 7449747535) (lf 8191264170624869285896) (lf 7449747535) (lf 7449747535)) (node (lf 16712106200) (lf 7010591507102250238000) (lf 16712106200) (lf 16712106200))) (node (node (lf 81605370723245044590002182) (lf 8633886960198017777692) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 125358687682646) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106505241) (lf 7969822179145682452492) (lf 48934106505241) (lf 48934106505241)) (lf 3490077)) (node (node (lf 84023517546408279781031942) (lf 1116987273641459756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1103492970386636836) (lf 1531963) (lf 1531963)) (node (lf 13134550210374361710628) (lf 6272631657866327261206) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375445)) (node (node (lf 1318945) (lf 139646432968758) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 6051252706886319079432) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676909) (lf 87966299504672) (lf 15906676909) (lf 15906676909)) (lf 10470088732))) (node (node (node (lf 4630683653) (lf 11543085080) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1053968763756265536) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430150867) (lf 7010429357724455305228) (lf 14430150867) (lf 14430150867)) (node (lf 17114579134) (lf 101162049650744) (lf 17114579134) (lf 17114579134))) (node (node (lf 5436088337) (lf 1035913683047809052) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869924) (lf 131956831289446) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967087315) (lf 6789095454835348815892) (lf 14967087315) (lf 14967087315)) (lf 3309867)) (node (node (lf 48929945329673) (lf 8486529189186280128556) (lf 48929945329673) (lf 48929945329673)) (node (lf 846779546229620890) (lf 16442523728) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 108203214782563847118798918) (lf 7010591492808599076886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 12013838499) (lf 15435874358) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 738665111048454152) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 6789194542823244169252) (lf 132507192090831) (lf 132507192090831)) (lf 126452897726518))) (node (node (node (lf 13422952585) (lf 524312) (lf 13422952585) (lf 13422952585)) (node (lf 97318390292621) (lf 136352864600136) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 7453160222693544607756) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 999917870841004102) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 8634040082585348653084) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1103483072902791176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810589) (lf 6272631656766815633428) (lf 1810589) (lf 1810589)) (lf 3440955)) (node (node (lf 837755303000948874) (lf 9150485879449511854132) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 17047216314) (lf 6051198663690790535176) (lf 17047216314) (lf 17047216314)) (node (lf 7047274569) (lf 7010483408616565243930) (lf 7047274569) (lf 7047274569)) (lf 3506539)) (node (node (lf 99517413499043) (lf 112162668904506) (lf 99517413499043) (lf 99517413499043)) (node (lf 14497161412) (lf 7010528434717234380808) (lf 14497161412) (lf 14497161412)) (node (lf 16175186156) (lf 765703203097755686) (lf 16175186156) (lf 16175186156)) (lf 125353386082368))) (node (node (node (lf 81000833945388945089052676) (lf 16643981336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8855473095452583051340) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 720652910891106316) (lf 47834326425623) (lf 47834326425623)) (lf 3195157)) (node (node (lf 117108525670547) (lf 9150395803058917769260) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 1103472078591655956) (lf 35737953558553) (lf 35737953558553)) (node (lf 7181475939) (lf 8191237155624174780436) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 6936696433977169445004) (lf 9150611980239078457396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 7231799291609604079624) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 747685504442744864) (lf 131407411962027) (lf 131407411962027)) (lf 3187075)) (node (node (lf 126455045701766) (lf 1144024264971190336) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 7453340364479616499720) (lf 1679437) (lf 1679437)) (node (lf 134155586912434) (lf 882796791127900198) (lf 134155586912434) (lf 134155586912434)) (lf 1035944471588290644))))) (node (node (node (node (node (lf 286725) (lf 1080981567642140758) (lf 286725) (lf 286725)) (node (lf 7046750245) (lf 1053954470104891456) (lf 7046750245) (lf 7046750245)) (node (lf 1495237412451287052) (lf 882780298453483528) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 91266445082662) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 774704902110019612) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 7010501415318493364236) (lf 122610110881943) (lf 122610110881943)) (lf 3326231)) (node (node (lf 116560313360530) (lf 1144008871808253996) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362543157) (lf 1103472078994309146) (lf 4362543157) (lf 4362543157)) (node (lf 15369789603) (lf 81370840432660) (lf 15369789603) (lf 15369789603)) (lf 3260747)) (node (node (lf 8117414157133615890572) (lf 1116994970222805046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 8191029983444245594120) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071986469458493610) (lf 7010555469509138186272) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9328574488))) (node (node (node (lf 1335443) (lf 1144040758518464614) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848202788) (lf 15301640256) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14966972619) (lf 972852293282758664) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 882802290967740464) (lf 2007229) (lf 2007229))) (node (node (lf 1695879) (lf 1026906483658768412) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 8634103164865969160278) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 909804097522712588) (lf 66526426767385) (lf 66526426767385)) (lf 3277089)) (node (node (lf 13745439023113) (lf 8412670155297269645356) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 1103483074916057126) (lf 105016045559979) (lf 105016045559979)) (node (lf 1099008066820260036) (lf 6272640665065582018582) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539285)) (node (node (lf 10625612834976808763408) (lf 1026932871938015286) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1026937276964839618) (lf 7231844327605877866504) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574827) (lf 999887084515360800) (lf 69826572574827) (lf 69826572574827)) (lf 1116987274916986924))) (node (node (node (lf 581639) (lf 1116991671687872536) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 1144042956669141056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134467) (lf 7969660049559096819724) (lf 14430134467) (lf 14430134467)) (node (lf 991345) (lf 104460584615998) (lf 991345) (lf 991345))) (node (node (lf 10805715081) (lf 8412616103305648078876) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447603) (lf 139653681234026) (lf 103916265447603) (lf 103916265447603)) (node (lf 14967005387) (lf 6051252713483388846100) (lf 14967005387) (lf 14967005387)) (lf 3391797)) (node (node (lf 84628054252196339615170568) (lf 98960341909556) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685058221) (lf 6051162634893771505672) (lf 12685058221) (lf 12685058221)) (node (lf 130857387704486) (lf 882787995705966614) (lf 130857387704486) (lf 130857387704486)) (lf 3506533)) (node (node (lf 12013887651) (lf 1117019159478976566) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 6494001586253917896712) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485263) (lf 7969822192339821985828) (lf 140203773485263) (lf 140203773485263)) (lf 900822189384204346))) (node (node (node (lf 614411) (lf 136347495432216) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8634031101774372962380) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 6789095450437302304780) (lf 121510599237781) (lf 121510599237781)) (lf 3195149)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 1103463281961631756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1576329145188270158) (lf 6789149498030877360148) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3440961)) (node (node (lf 18143888187405) (lf 8412670159695316156468) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 7453151213295266594824) (lf 4362592289) (lf 4362592289)) (node (lf 7047258185) (lf 6789149501329412243482) (lf 7047258185) (lf 7047258185)) (lf 3342703)) (node (node (lf 125355869642914) (lf 128655343566906) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175202411205714526218) (lf 8191120055436793167880) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 792724800862027814) (lf 974899) (lf 974899)) (lf 136348502523968)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 3825524745) (lf 14227767360) (lf 3825524745) (lf 3825524745)) (node (lf 1062970472097464516) (lf 882780300735184904) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523800663) (lf 792726999885283370) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980976582794) (lf 8412490002516081475612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (node (lf 122060287959190) (lf 747674510937079820) (lf 122060287959190) (lf 122060287959190)) (lf 3162395)) (node (node (lf 30238247673875) (lf 918828887084367916) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362543129) (lf 134700912476192) (lf 4362543129) (lf 4362543129)) (node (lf 15772442819) (lf 6125039690877872898070) (lf 15772442819) (lf 15772442819)) (lf 3490125)) (node (node (lf 6375612447) (lf 117653516058678) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 6125012661583527231496) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906726117) (lf 792721502327144480) (lf 15906726117) (lf 15906726117)) (lf 126452897726488))) (node (node (node (lf 872488965) (lf 837755296490422296) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 16643981376) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134156258083004) (lf 7231979461982978293816) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214731789) (lf 7527109337371195686940) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 9372026971011221946454) (lf 3691405331) (lf 3691405331)) (node (lf 136903762043081) (lf 6124994653782087483412) (lf 136903762043081) (lf 136903762043081)) (lf 3309863)) (node (node (lf 48930482233367) (lf 8486466138791496826924) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 1103500668310323256) (lf 105015911276715) (lf 105015911276715)) (node (lf 1099008066820014244) (lf 7453232285785140805654) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227993)) (node (node (lf 1319056) (lf 1035944469373550646) (lf 1319056) (lf 1319056)) (node (lf 98531217785703672605851654) (lf 720650714149552136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 7010510435711887654948) (lf 69826438324327) (lf 69826438324327)) (lf 1080962875944468532))) (node (node (node (lf 1122313) (lf 442392) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8412670170690432434248) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 5682272791614206427148) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 107759119417412) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 8633995046589074866204) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 8855473108646722584676) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060556353738) (lf 6789122476433113088020) (lf 122060556353738) (lf 122060556353738)) (lf 3522869)) (node (node (lf 10404098780955983101962) (lf 102266661453876) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356244535) (lf 7010393326728413020168) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129454243941) (lf 909809593470238742) (lf 62129454243941) (lf 62129454243941)) (lf 3424615)) (node (node (lf 6778298403) (lf 1035930175722225722) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 747672309632122888) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788341966) (lf 855774094523088932) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1116994971498381370))) (node (node (node (lf 1663115) (lf 14227767320) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 128656551526476) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 693631313797922828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 29139004497941) (lf 8634103132980131954716) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1103473177566429196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12913288357382309134366) (lf 7010591491709087449108) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3195205)) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 5903633718300100444168) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 6125057710773940551712) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 1368103) (lf 9372026955618059157562) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 792708305905909768) (lf 129206509478091) (lf 129206509478091)) (node (lf 1666396739890462770) (lf 7453313359374526644262) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 13422878792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644137080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 1117009263874179136) (lf 7046832165) (lf 7046832165)) (node (lf 5436465227) (lf 972852292208869384) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 855777393057972266) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 98966515908636) (lf 385055) (lf 385055)) (node (lf 4362477613) (lf 8634112170965712289876) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 7453277316283856453644) (lf 66526426882133) (lf 66526426882133)) (lf 3293467)) (node (node (lf 84022336846697872777953286) (lf 1026915279751872556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513972) (lf 1103486373316771876) (lf 16644513972) (lf 16644513972)) (node (lf 57731139018789) (lf 7010483406417541988374) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 4228112407) (lf 128649974513718) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 7453178234893030866952) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 855771897110446112) (lf 16175177933) (lf 16175177933)) (lf 837755301926486044))) (node (node (node (lf 1409392645) (lf 1026906483658555416) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1080989262411497536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 855785091249979448) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473609) (lf 963856087936139292) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (node (lf 136354006221012) (lf 6051225691885624573972) (lf 136354006221012) (lf 136354006221012)) (lf 3162411)) (node (node (lf 31338296188949) (lf 131952938975276) (lf 31338296188949) (lf 31338296188949)) (node (lf 855787295844221098) (lf 134703328591940) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731273252903) (lf 765694407004733462) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 2886000675) (lf 1117010363385823286) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 6789140484234552836104) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361574202983892762670) (lf 6494019616045590200356) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060220982))) (node (node (node (lf 109960827576454) (lf 12482723864) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351106279510409228) (lf 126457259802696) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522515988) (lf 6272568601973985820684) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 999910174259494982) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 8634031075386093895708) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 9150639029324633423974) (lf 103915996881045) (lf 103915996881045)) (node (lf 122059885199514) (lf 720657309608706068) (lf 122059885199514) (lf 122059885199514)) (lf 3522871)) (node (node (lf 10537361555) (lf 109963242962996) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705591) (lf 5534689829625983565832) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584161895) (lf 6125039693076896153626) (lf 7584161895) (lf 7584161895)) (lf 3391851)) (node (node (lf 6778429477) (lf 1144016568389730362) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874249) (lf 747672311913824264) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856716849) (lf 972867686445547556) (lf 62129856716849) (lf 62129856716849)) (lf 524295))) (node (node (node (lf 42333143932933) (lf 15435874328) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 8486529206778466173004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 6789122472035066576908) (lf 52232775721031) (lf 52232775721031)) (lf 3260687)) (node (node (lf 83417800140907063963435012) (lf 7822230229749414133804) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 134699570298892) (lf 31339772813337) (lf 31339772813337)) (node (lf 139652943757518) (lf 855765300040679444) (lf 139652943757518) (lf 139652943757518)) (lf 3211591)) (node (node (lf 88521223348365) (lf 136351522422836) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 6493929528659879837704) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 6494001599448057430048) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249)) (node (node (lf 6912663591) (lf 1035937872303685696) (lf 6912663591) (lf 6912663591)) (node (lf 15772278987) (lf 828737105206640648) (lf 15772278987) (lf 15772278987)) (node (lf 1859795) (lf 828753597881057318) (lf 1859795) (lf 1859795)) (lf 1035940073810214988)))) (node (node (node (node (lf 1597575) (lf 1117018061242564708) (lf 1597575) (lf 1597575)) (node (lf 3825606665) (lf 1053959967663112256) (lf 3825606665) (lf 3825606665)) (node (lf 5302214727) (lf 909801898499457032) (lf 5302214727) (lf 5302214727)) (node (lf 16712106168) (lf 7969822198936891752496) (lf 16712106168) (lf 16712106168))) (node (node (lf 1187979) (lf 85766202376220) (lf 1187979) (lf 1187979)) (node (lf 11879678096) (lf 128657222615126) (lf 11879678096) (lf 11879678096)) (node (lf 66526426882073) (lf 828739304229896204) (lf 66526426882073) (lf 66526426882073)) (lf 3522845)) (node (node (lf 10134634630) (lf 1144008871808335916) (lf 10134634630) (lf 10134634630)) (node (lf 34638576050203) (lf 134701180911652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 6493992586751244533782) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391829)) (node (node (lf 35736342732825) (lf 954873077803057206) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 6125039683181291503624) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 87967910117408) (lf 15906480301) (lf 15906480301)) (lf 1053928083772227612))) (node (node (node (lf 4630814725) (lf 98959670804504) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 1080990361923141696) (lf 129205167022243) (lf 129205167022243)) (node (lf 1745107) (lf 7231790286609372577804) (lf 1745107) (lf 1745107)) (node (lf 140203706269886) (lf 1071957873766481976) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5436219409) (lf 1053928081825726492) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869908) (lf 136354877866086) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967087307) (lf 7010456383720266088468) (lf 14967087307) (lf 14967087307)) (lf 3375405)) (node (node (lf 48932092846101) (lf 8634103141776224976940) (lf 48932092846101) (lf 48932092846101)) (node (lf 855786745484361882) (lf 5460866824533992112136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798886) (lf 7231979443291280621590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 15235063971) (lf 15704342582) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 8191093033839028895752) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203907735783) (lf 7010555471708161441828) (lf 140203907735783) (lf 140203907735783)) (lf 126453166161974))) (node (node (node (lf 1138699) (lf 125351036977176) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 139651399532616) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307530437) (lf 675616915288408076) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 118754235842630) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 9150548916650155622428) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1103489669972656136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804045) (lf 6493992585651732906004) (lf 14832804045) (lf 14832804045)) (lf 3473723)) (node (node (lf 1286173) (lf 112162266251316) (lf 1286173) (lf 1286173)) (node (lf 17047216314) (lf 6124985639985762959368) (lf 17047216314) (lf 17047216314)) (node (lf 62129454227529) (lf 7231844337501482516506) (lf 62129454227529) (lf 62129454227529)) (lf 3539307)) (node (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490487432) (lf 7231889363602151653384) (lf 13490487432) (lf 13490487432)) (node (lf 132507124990128) (lf 6789194543922755797030) (lf 132507124990128) (lf 132507124990128)) (lf 125353654517824))) (node (node (node (lf 81000834017446539126980612) (lf 17046683672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 9150666036628746534988) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 7453205258689818394636) (lf 52232641372183) (lf 52232641372183)) (lf 3227925)) (node (node (lf 117110136283283) (lf 954857684640120876) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 1103483073708097556) (lf 66524816023607) (lf 66524816023607)) (node (lf 7181492323) (lf 882786897804951572) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 8117288054694580748428) (lf 8634112153373526245428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 675614715594063880) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 747685506053357600) (lf 131407411765419) (lf 131407411765419)) (lf 3219847)) (node (node (lf 15436406918) (lf 963882476215304256) (lf 15436406918) (lf 15436406918)) (node (lf 44535388921925) (lf 855758701360300040) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 882796793409601574) (lf 2040053) (lf 2040053)) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p24580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da3b8c0b91e511da620d84348ecf1084770476580c23c0a3b1c18b1e1d1d3e0308f1e8e870f5474e40538082014a0a6c063029901fe030807e8473019411c414f80c6053a0a9c06302a50ebe02383ae80f7018403d43e980ce0fa21d6c04707590ece02383b28763011c1d8415180c605420fcc04503f10476021811c8233010c08c411b8086046a1f3c06707cd01f6030807c8103018404043eb80ce0faa30ec5ff0c391c863bc87208e7b1de43a7472f8ef21d0a00bc775002d1c063ba872e8cff1dd433f46718efa19c2326c77d0c991bae3be87008dd31bac37446e18dd61b82367c6eb0d9d1b0e37586c28d6b1bac35a469f8dd61a7a346c6eb0d191cb639e872c8e4b1cf4392470f8e7a1c3a34ec73d0d391d6e3b4875a8ea31da43a847458ed21d12328c7830ca11d563c187548e971e0c3a546e58dca1d9a39dc6e50e751c6e372871a8de71b9437947398e721d9239bc7630e6d1a9e3b186a68c9f1dfc32746ef8efe1bba2f7c7730bdd1dae3b885ee8ca31dac2f740178ca2005a327c64f002d193632680169d8313847604eb380da3aca048c06901210236034808c8a53180429442dd8c0a0b7216fc60505bd0fee03783fa83fb01340fe41ff809a07fa124c06d049109060368240848701b4121424780da091a236c60308d915e603685788247012c091408b80d2022a047c069011d048602581208a4f1804293452f8c0214ba295c6010a5514b6300852c88e3180c238446b8c0611aa237c60308dd0b6e30282da85c3181417042d98c0a0b620aec06b02b93a563028e9484db09b43174f558286068a5b3cb6702ca2d4a7a9c50f00593d462c8862e8d831da4360417f8b1a17920bec17f0c5a05f230ec4af0c393d3e27b8f4d888a1352371c7390dc51c2637287088d1f1df434741fb803607ea7a5c029074d3d2632581a69e8f09e414f4f4580560e9a7a1c1b903cd3b8e1e08ee280b3012402c4677818606ba04ec67701391ab602486ac9dcf3b9c03f4055809601527a0c3b500b93cfe2eb843083f7009c0fd4f3d8dea196a79dc6910ded3ce63b6874c9e6f175c21a4f358dee1c0e3bf87029e6701b40544f31819602a2797c29d01513cb605181ae9dbf027476f81189e5701340544f29879e10ba793ceef034d3c9617287b49e47028c14f4f2181460a8a78fc02f00fd3c7620b804106e60f0c1d74f1b8e2610c278cc01d0032092278bc0c50bc93c5606180a88cf719ec04e4f1388d212d2788c46909753c3e020812b02311e0632f87168ce319c404e476d8f021db42f74f0d8a921742769c09d1da6069a76bc017013a3b5c32746bd8e721af2785c04b090e0482378c7750de11bfe37286fe9dcf3b9c04e4f0983760792339c67301393b6618f809d1db2053273cc09d086a39e43384f07818a0a7a782c0d9023d3c0e02080ad00f6014c780c65f0cd108de18f82369dff019411b4945928a191448d46db8f021b6a77ec71b0dca19ba336c6bd0e7219b277dc0c504ce0a7a044c069018a099c0444ef9819606ba32ac6550e351ace3b486b29def191456346798cf2027238fc7810e3d3bd615482be9de70aa415e4ef181823b9208fc04b023d1ade3be86b68d571dd43554eef8d4a197e3ba865e9ddb010c04e8edf02391b663c186d88ccf1dfc3334eeb8a361abe2f786af0e7d1ae63bf86b89dd306240b1809d00fa3b9e338877d0cc93b9603480888cab027432a867a8ceb19d404e4ee3813a0ebc33a86f98eea1be2770c37308fe0eca08bc11701391a0e3ba86829dbf1a0c3ba8674822f19dc74b81168d031df43404edd809a07ea34ac7630d291a463bf86909db709ec03681bb04911bd63be86f49db31a4476bc77f0ce51c1e34a87630e0d3b4e76986a08d5b030402a46858d0a1d8c356467d8efe19f2357c7830ed5091603682448ca7194c35747578f021d5a76ac3db00b53b4e3be86709da301340dc81fa80b7012402d4ecf88d2041a766c04d037207f2765c02b03c93b262df863a8daf180c1cc84df08d5196632c86d6838b070c0e285fc9d8f17fc258861c8d8f1e0436344818c260eac2404ec59d2200b2761c1f71aed250614d89409d8317fc21e84ad020211b2368c7830da11dbe08a82ea8e431dbc2f7469b8d361a2e3bc87208c3f17fc30f46578cae1a2a5c2c051093a2e1275fc0cb053d3af62ff861c9d771c74394c7830e513ae619c833b056e090a75bceb50bf91b263bc86c89d6b009c01485129d670724121440f8b22136c1fa840e9d6318441aa82e89d5f1254756c43908a93aae01483a09d5306f40dd833c9d4f0cf4752c06d0376090a610c049019201521e2c3c518420f0460b43c59d3a308c1e28c149d47040c750c02703d13a7e1a1833c9d3b0f4c1df8c189d370024002800108320efc23d83ad02323a6637d8e978ec61a1274ac34105620b62749c0a5014e00b2748c1bd037e17f2747c2d502053a362ee8e8b885602a2744c41708653a1e06381aa9d0b031c741c04900a93a06063805780920f6c02b47318efa1cc273fc0d90209275e48f834313ad18862ff86209cfb012406480589cf7032c1514e798efa1c4a73bc1e1005939d62cf85f31ce7138c1a5862e9ce3138c31745798af209123a0c7810e8139be2fb81fb0a9139b65458497154139ae2208443005939a6156834f0641399e0fb82fb044d) (q (ReplayFast.packedGroup 6 0x82c1518e2c8f1f41d4026804b0092379460a8b8317a614dc401878f022a1ef26f2c0a1009a088c10982a31bc941e65de85ff003e00741d3907103ce167c6d8c4db0c5d2ef6026804920f241ec6d88213177941ee0268049040e08745e95079809a01246eacc231c0e08146ea4dbd841608146de4fcf8b3a078c7e782d8a0ef16742975075809a41ce2808548a0e300740f4834703cd12063098e9d0901403e313900ea0df198437d83c3075a002402941cb8bee17ec0e5506d86860ce2835c4dd030d1c161b683b907591a5e37887048cdb363c1058d7e846f028c31b85d080f7071476e4011863e093c03d814d000a0044336407b8d2e1a5435e866b046e001c03d50699dca0234833c3451ce119b613e866ca0cb064406b811ca0c70df42fe506187460e9c23483e0a0bf136c1f684f0a0bb030402c505ba0b217f2373c4570d161b9a82cc4290af60df41fd50578eb615c282ac7550d89414e32386491459414602681fd004602a253bc4fd09fe29da0b6c07902d9413e2df86388daf12c436b42c1870e117439187270e8a1b3c28f85eb058141361c3904b89fa1462824c4450921411e2808526a08b1c3c3a34fd39fa6149a7e5c6c90e5e3f2c15f4fd989fa3f642b85043856a03fc16f50418b4a13fc2b8503f872200b20b6c16d0d36116a81ecbc91bd60ef46f6503b9bb637bc2b78df8a0730c0c0fb8df6a06f13f428d8fd19fa21d2281ac06900da40ce2ce81e304f140c62df85dc9a8f1c74394848298bf03c480c4c5b9a8e317c1ff8c5a9a8f10042018d46a05f0dcc76b502d80463b72668c58d19a140ae3b590298e4a1152808c7250ed532f62ca862e98f316242c5858d0b9d30ee6678cbd02c630ea63ad0110d99313e63a8c79063e313a813c7450d95409615380ef057d408e15382be9c1b38341298c90a043331c0b18c329bbb2f1410e8ddca03f027c7414c4f80d201ac6278c78992b09441268c94a03b321c1278dbe9997075465dc4fd0a3531d60368cbb18ea058c0b28cca98eb32ec034806d186e058463a501b895a3af2655c06f00d61364655476f8c2e1dba80cc4390932115a80bc2bf202b1b3c3934cab887e1352627d01305ca32ac6848167189d404e034806b1aae32e40b38c62a01f1b8c13c46df8eb61b7a7bac7450a3135660ea8fe0997701a4036806b18ca35640b38cba99a301bc0368f7498f301a40358c6998d2403c668816518f11b6e36d86d298d331a46ae50118e4a115a780c06f00d63d3265fc02f00a63c043a742eb857e1df41754c6f82ce05846374c69997e059c634500f82c2058c61e500d838e07242fe500b8bfa072419e500980ca09f433c4f35883e0dcc1d98f3507d5401e29d83b0a00b035c76f4133844608246fb411b8266046a801c0c504ba0232800c33302b93ffe12c821f83760902104c20917e2083c6f342098442082410f8bd69ffb012c2474ffb888a3eda7fcc4fd0a3d3fde79980a900d60cf279ec40107fe30fa2f3c68b0eb10bbe79e83ac85cf0b9c2f382ee9feb00bc200807c8cdb093c03d866d1dfd3fce0c880d702993b7e0218ede9fe306d41288efe9fdf021413b4fed884a14cc1d74feb81c204827f4c33306b53f9e1358fe5818a02327f1c4e3010e061a7f0c4fb0a351d2e3a5873e9dd713ec7754fdf888a13427eec0db02b93f6e2c6862e9fb314647ebc72f0eb13f562ca85e483bf141c0ef85289fa70dd41d04fd18d9e0af27e7c5f90a593f3626c843f08d93f2e2f585189f9305647e3c2b106793f1638f87410a3217a422a4fc3887e11ba7e0c1e305bd3efe21e846c8d7f1d5435f4fbd847a3a7a36ec68b0db93eee26d83f5099d3ee626e8fb782b213427dac50700593ece283850500593ec61a1862e9f5f040416f4fad81ea05aa7d5c3290c5d3ea611e85849f4f140c2944fa5847a0cda192c2a906493e8e03380651f4313f42bb4f1580d23c5279cc4db09a935ae79c853e9a830b540f44d0d9a1a06446a04d0d9a1a342c0cc8d6a9a1b065c0c9819b1a1935060ca81931a813e7e33386f69f3b010c23f87671d320472371c6050c0207a21acc28106ca19e437183589e7b3cf40294f9b81c2047a278c4f1088a133a7ccc0e102b93e5e2ea85330b653d9603d8f6503453e560f6834903da079c15982da9ec302cc01d840500fd3d4e2c78f609cc3057407484ce9caf14447a94e559cae106c2118e549caf398420c8e569f270d041894f918a2617f27c7c62b0bb93e36270862e9db301941438ed89f170d2416c4f0f9e1e0c827c4c5c30c713e1e20d86709f0b008408f4f83805e0f3c20280531f033c0403e4f7f8b2216227bec5c70c713dee31b84f69ef3140c2934f778b1a3dd62dd85869ee7012c0544f71851219d27b7c31f032605327b6c34b0b3209e27b5c1050216037416c4f6986da0eb27b3c0d902413d9633386a29ec709bc1d24f5b88563d6a7b0c5030b113d7e03d80f70cfe19a27aec58d0b113bbe77781a29eb718dc2e74f5985520c827abc40500f93ca674881e69e3f17fc3174f1b8ce23c6a787c6e10bdd3c0e26f862e9dd3009c0f24ee78ca21b1213ac36d075d09c613a862b04e13b8631b83609d3b1cb43b547838cb217ba1bbc59304ed09be1bc83770bf909b6137826c8eff0654338477d8da21b123bcc15f03591dd60308ee68ee702bc774423780ca) (ReplayFast.packedGroup 6 0x2f43b44767808e1d9a3b2c02f0ec9427e26e909ea127136484941c3838607f26fec4171bf9193e01b864ea14b153c7f04ffb89ba3fea7d3c5951f4d1d3e056874ea11f0ac48475035868e40d2759c57d1d65428e84b808ca1430fec21f837508dd3ede1fd802b06f63edc123509f82b2134a84ec62b0c52426e0ac909989a217ec19e509781464256121802b07f5424e0ac8e4ea12303cc80c508f86820cda6acc5551ab142363a086b0a11717e42a450898a06163c294507585620d0419c5009888a13cc2444ffd89e63f7a7e7c3891ff13c461e187bc878f14042a243c5878e0f12527c0c90545256619e82591d4d1d0e1e38c230e86309a463c959149e03d44634e71809203047454e6987aa10d272fc0c101153966444888f0712222a729c1bb03cd393e21f84d09c9b17f41378e4b8a1a00b26fec36f07fe0f9a6a8c1c1048500fe01f83cd0a2e0e326a6c3471f9d2d6614f859905451fe611e82728ac7126424f8a8c82270db420c840500763d843ba866902261be41d642e38096012417187f90ac62e0c171908c8ac7012c1e18d5085c72d6417180490ac61e3409390871755158e2b182e296b30b8c2b187f907862d626a3c5b90a9534060f2852c8d7b3bfc35e9008977b0ef47284b79833211fc08c47f9a10e1fe23dec7bd079e0f4472d47f98ff22de45de8d9c982f136c2084c0b97ea1f625bcc7f905c604d43c6464f82ce2de20dbc065036e193a5bcc0af00f91fe6171804900962dfc0508d470ac704943c642e385c6158c02487f916f2301a3fccb650ff12de660a83cd18312d961e08c0a8ac72d941e883cf0ac6396a5b4c25300fd1ef63de8e4a96cb0b8c2b1804d1bfa084c727479d8b2a411a2b1c2e3077a0f0c1e48e5087b313a439d868685c70f641da801f0ac61e741d08469212201241da801f074211a4171479d87b20ed43ce8b650ac6423c0248b6896cb158c02483c307822db232ac6550865158e024856316ca34022b1c3d9076a158a404c2311cd1158e23485628ab31c9c36782c487b315641e38809009213947fe804b182e2de45bf43c7878e0f62404c049078e20225bcc4790ffd20261e28c2700920f141df8c228f3b11a473884690f391ef61eb8e4e8f3b007c1d2859b0741158e00f87bc8ab341d42b1879d2116029c40a8049101215643fccc0f076e308a3cec5630f3a0f1e1e183c9078d1e763ce80a7102a01245bc87ff093635323cec0a7102a1fe425080490f3a35361e28c268f3b029c40a87f90942158c83a83b5003e1e743dec3a50742166c738479d87920ef47294563814e205402485630f3a1fe425087bd182e39341e88e5e8f7b029c3de479da1161e725fac64910291e7683a80a700922fd43c68049210e2ea43ec831b033e04043ce4563814e205483a8e590ac6029c40a80490ff212846a68809876a3c422b1c469073e20242b18e5f014e422440a4e59876a007c1d084691cb2422624d8b790ffd39661da801f074211a40248d4d982e0f661ec83d507ae397a1ecce5907b2396a5b2cd4d16c941d68448d03014e20542acc5590ac641d2844d08921230f0c847c3c91a0d422e028878ca1130124171c2e316d1302e1dd8c0aa10b14042945005a10a2f5a738c01b020e0414731c6051ce11dce0318772878f0f1c7314d618d8e0b12636cc6d1ac2059463e4c6d82ce05846364d4d87ae340a6a3c1af17512d66843908a968b0d141af47bd876a12ea3c7c37307cd1cb60c8900488b3075c779412d825a2d6c59f816316b104b60968b4502ca2e32096c16702c22d0a053cebd0f1e1e3405384af095a1fbc05081af1a9a422c846812d024a0b8c22c804917ea0f045fb4459803604142ff80a1009a012400f831305aa116460c8bd717820edc1008c0f17e20e8484482a288b3013402483c11772081c5e742e380922db41e08b64814f4244053908f01421e340d78ebd092601243dc82e30fde04d425883df0ff20dfc3ff86170872351c22c42e3809a012c68c82131a1d029e847878d1d7a124c02490910fde1ffc25883df0ff20dfc21c87b9009601245c48b7f009a2dcc29b80a7170e13dc30b87bd090615242a5872d09f218dc3b582e316f542463c687b9022a1ffa847c0a10f1a06bc3c78d4d0ffe423408a87b8a11b012c0248b8907822dfa6a6c04b07ae0f0c6a6812b1b3d422e0248baf07822ea276bc0510aba0eac60c448189fe12025dec3d71b3d200e1fe83a68ffb1654293411189f61462087c111021e3b5a3dec7bd0ffa200c21c81151779333e079845c99673b9c15e4cad9fa23f825bcc04b087a1232406c7b903ee20323c7c78f1d792d5e0968b568d0b04945bc4131826205040958135196504c63428ccf026232b2342c1270276345208ec1f90d0a0472844c5971ce1421e05081aea10b08045f84fe386963f8a841c6c7057d42061728d96a0fb16fc2a5478f8f1e41f26a8c3c91aa141f63c6804d00921fbc0288c15184641f45e9507f841a2ed283ec5370ace41d64069075101141ee1a0862e9ce30d24738478f8c3e12c43c75079973e08345d050718426088c6bb501589ba18ba75dcced16c2084c6724de5a02a3bd23c7c61d00921e3c1ef4bbd89063aec22a478f8bfe02845de878f1bca16542f2831303c60a7a6f2c01f074e41c46d8c5971b611e3e050804d009241e43c78c231c0e))) (q (ReplayFast.packedGroup 6 0x96c4bc8fad14160f9448f80f502be33f43228a0303b61ea412d87d504be3c7c1fd802b06f604240f584d119c60ca43198ce09f5b282c1f2897914ea33f603c87990db9282e12d8d0112f203d44918a0b0c5a131419e82a51266240c17a82bf0d961d140eb8fce9417096c4bc83e5123e248c07a815f1416191448b83890c8a1ea412d891d04be3c7c1fd837b06ea04242688cfd065218cc67a4a0b84b624ea388c0f5080e1c34388868b0d3e116c7d684370296134248fc6490c82247c505807915721e660ed83890f31247e3208649123d15de2bb83fb216710a42ee4577805615da12fc0a304bd416e27f85af0ae11a7634e90a320b542b626890a58be618ba84cc28f0bc942564d2892320df076c15382c2a0b70d140ac8f18a04710dc22b4d0184b6425c84a825f853e097a34ec027048515de1be83751a01096e1a1806f04b615dc34e8f1f098a0cec1b08f8907f6007c79785e48d3b42ec3f3869d07ca2b3431e834d15aa408c47490558c9222e2811d04f01ea3f2c7f7899b14820a9c30a81f705ea0ba43be90229fdf03d455f89c309fe0bcc5fa90229f9703d4324899114524304749c4ff17eb1b2c3ad8a818ae2168c31c47e3858617b422d47d38b4617723d8c72508b91e667e79045080d15de12d83430aee42ec3cc90b48aef096c34e83430aee1e643e98abb12f21ec43eec8eb0c8a22e23d8c3e5045e1b747d087590d161b2407a8ebd0c3e124c83745778fce1f7412d823b0f621a741f2822f15aa2a0447480f517ea2afc4e184ff054e0bcc3f1857697eb29044cd84ff0aee1d6436482f520452a063248a291172264427f80f5218241542bb47dd845e096c34e83e5159a413c3ee87e7a16e2b123eecad50fba1f9c07a88e88fcf28bc4e18ab7054e0bcc7d087e3a0aa0afa3eec64915aa289c45c8991145228047d0838901ea0be42a88fcb0eb11f56504864515011f4e2f282590f6f14a482c85dc8f631ec4842802904b2097c1fd47b18a02149c1ba8e9307f51ea6226815b09a11e662ff863d1e3e18e419784c320b51dae1c48eac8d3b13740ac90c484b70d0c26d825b2136096c26d8fb10c020d0c84c84cd02963c7c1f6806f1fde012c852849100e21ea45fa87dd0fce1e643f187b70fa61f5427e8fad054e182c21c869d0ed51ea63d486490f61429600e81e904f13fbe7978fef015140460cf88749fc70dd47acc46f01b6040a78cc10703093bde545864715193b6e76d864b0c922b2276dca2f0c8e28b2566cacd1d5f19243208a30959b28bc3228acc9ceb115c5c2c4931d792b6e66a83b719ad2b564bb8aaf8c922542531c5f70a89290e223802c947f0c6c58a4a3b8e4a1d1a512c37d06ea149a510c249039206ec29445e78bce115a4fdc3070ab2115a4f7c4af09111d0e08a8b848dc300a434dc11f092115d601682b9090311242fe43c5878a1d0a192ce8307bd097e21485e084b7096c043848106963b6c4f783ed09b6021c24089fb02963c6434d822f07ca3ccc0658fe3082603b41bf8f0f1e1a18f431c834d0b4615d43ac875f0d161b84192825f08b6117421c8493201227824fdc34b030a1344226810693df1a6c4ba49d793d242944f2469b80de0fb4240808706961a6c12446dd944e191455c469b803a06ec797827a8903136c0ac8e7509a1096e34d825b218e0f9424090b48a9b19145474481845e18f431c834d0b462a244b2825f8aea1d7c3708f5913bd096e34d90c7215a136c26885f70be610dc7ef83ed045e0f9412f8ef712f2096c2e68a3b049206ec296837f07361534125862f13ae191432189fb13a6288436e8a3f092a0aa4319848093af28944f7864b13fa290c55789d693df27bc5318adb155f0aa475784ff0c264042512ca250c962aba51dc22f049618bc51d864b0c8a27bc5578ad50552151c27e8adb0aee184c8554a3b9476190c4e98a21146e0aa430784fd0e421d642bb4a3b9476275c51284fd055215dc2a387591486184c3904f0d9e1a192c8594f0d9462190c516425b89b642b41f6862f04b63c342ef497992f219144a84ef7a18e43241f284db09a217cc77b822f0c7a18e41a685a30aea1d7c3708f59219b2734865c64b13d11b764e989fb1eb21b7475750c989b613442f98ef712eb254432589749def18bc12d90a684bf1a6c86384db09a23f7c12f8abb9dee28aa12fc9730bee17cc21b84db045e18bc31e863904be0d3455d8f0f9456192c5614abb8b7e14a454f89e715762acc154861309f63c3a863c4db218b13442f98fb0a1870bcc81150c185f2408a85fc39b07bd42ae39087588d371a6c85550bd93da19144e650bb951a192450750b994ba19244fa50b78c9228aa85aca8f0c8a283a859cacb0c8a28b234dc4db06860ccc317863d0476056c1f8806f0d3600b2838c0f301ea20d234dc5ff20e105a607a845d0d3605a2858c55908b942be8068248a15b070412450ab8492009c0ae50719032190440a506f88ae0bc42f682be80230a040084133809e04ca7b2c0af1ec93b660c98ed89cd302e4734500f8c46403a80ec0b920dd19b6838866c992b325480e50398ab640e27aac0b51ea93e760cc8f9c9f2f10947cb4e7180d239c23fcc5930ff12da601c8b689b7b083c6de41b7808a06da5b2c3c916c942a60ca8152a00f10948034f5781663d5a853c5970bc93e0e0598f828ed3) (q (ReplayFast.packedGroup 6 0x1b440fb82e88e431804317888501ea2244390899713f2287c44c8a448e4303d432489c914c22ab48618495087231d22f3d04f113a256c4b687ad12fe0eac31e8329021202a42f280c51e62221a22ac4db0c0218bc44286390b461f4c82783e5111211542f388b7117a226c44f45e78c0218bc44286390b46413c07a88910bce1c844fb8a1d1482226624a843918ea4302390c2a701ea13fc30a85710eb21b2439090c10872288a2f3c99b132a263c27f8439092e179a22ac4db0c0218bc44286390b461f4c82783e51132229c31e8ebd0652124c26884370bee149c1bf8455114a238c47d871c914f192447a88ab11be226e27f8615054e10e44af489989b6413c1f288d5112303d4300862f0c7a187c75e832905e2124c26885f70a52149c0e6837f2161222626d86010c5e413c31c85a307ca2b5431e8ebd0652124c26884370bee149c1bf84550e461d6c2b884ff12e1221e636855d1a0522167fe83290c791b062bb84db02d21f4c827825b11a6221444e889111de22fc47988a903b613ec41586cb0e8a1b0428f837f1111221626d86390b461f4c1f28885113613f42b887590d921cbc44c888703b61afa44cc8991119226e31c85a30fa6413c47688a7117613fc30a82a70c9215c447887590c7a3c7c48287209133076c41588a4910b413c1f28899110a22d444d48d382d215dc827825b07ca234c07a88d7156624f448d8a3d132e076c27d8615054e0b0c36586c50e8a19447f084390aa6154450f89f90c3a291249ec0f509b61f9c31e8f1f0652134421b89bf21861b343928e7491af03d426d86390b46413c46b863d1e3e0ca42688437127a2534519899309fe1854153895fa15615c249ec0f5127a253627e85710eb21a2c73a493d81ea413c4dd90c30d961d6c2b884ff1561179e2f3857091f713fc15386150ca1235e07a904f11ae23ec27e85710eb21b244af891d20de266a47dca391466264c27f89a72181235e82788d58c923fba469d04f11a625fc4a688fb12f607b40ff81d50aaa07dc6d948d3a09e18e42d183e511f225bc4b888b589fa15c43ac872f1ab10c161828840912f3ed429447ed85c61fb20b4c16921691f5615382bc82d315dc12d81690fba0d1426d87a907da05643ea824301060074799470d89b60e6c44b85270a5e0d140ac85f91d4d05a6037825b0aee136c3d4870d02be225c30083f10c5e05a43ec88b5088a3f7c1958fb50bf922d64518acc82d32b344bc80f502be191452f88a31fbe3af40a58493021606b443f819f15b605a2451c4b51d79225e1cd84131de242fa44ac4cd0bf91c362bb84db0e1a1f4c3ee488b8c8a23aa444d0a708260a3c03882568eab270c3aa89388fa70d140ac90ac8d7f13f47fc837f082617742f280710b460a3c2b886bf04ad020e0418f188e1b2aec12d89790dba03d41f287d3122a076c566888909fa1c32444c9ef05891f4e1f286451276076c27e8307058a1c363e986ca8e17405c84846338e4e1a340a445ed822a1c9c34681448aef096c1f28633209e1c2c2bb85ed0e1a222c46b88d5114622d4469889503b613fc49e470d84b615dc2f6870d111224ac53389b1152628540ed807910561b2c360909904ad22261f28889142224444c681db054e260436582f5057922261f28a85124a076c4c086cb135620ae15382f305791d5615382f303b60af2386c25b0aee25942f6c25b0c661c2c82785ed0e1a1d54467889111e622a447788bf0712076c27d82a705e63f4428f47558e160f9441588bb110e22cc27e875490570f943858897134a13f4444896101e620ac3aac1db1f9e1d5439f49a58e162382444c4fd111222840ed893d854e0bcc5fa82bc912f192445d88871166269444f470d912e1c2e26e87d51f123eda2f6c633209e096c1f2870b0bda1c34503891b146a28f41c481db00f213ec489c407208a147a386c3e501ea2acc5378389126a01e4203870d137e1b248614905886e24f2388c38900f21c422f6c25b0c661c2c07a83e512be24144b08a6d07122604365872308ba116c24985ed0872402416181db122529b627e898b121e0a9c0ed86390586168c4d3d0570d9525861f2896107122604365872308ba116c24985ed0872402415f82c305e6076c480498189fa1f4e3ad87d292c313f41f2892303b629cc2ff825f07f618e41bd837d0b4617f42b882a50eb21b24161493d86521342482c3e50c66413c12d870b01ea2584482807902be097c1fd802b005207ac048810903a630ca482c93d1d2624124b0ca7717ea2582482c9052186245a4b0c9a72186280a4afd04f1f951c2e82783e50e16258447d897b12fe0e2403c84fb080e1c34397868b0a3215442a9898112b63af430e84931d5a25b2385c3e512de13f44af838911f201e4203870b0eab1d545404a0b84be0fea4f7c2f10c3d18ce85a8d010faa18cc472825b0aee096c68087d50c66225c1f2888d119a238427e81db1f9e1cfc3aa87d38fa615c24d2c1db054e0be47e88fce923f0a9c17c82bc8fab13741a2909a8c6718cc55d479986f6418a319c25b0aee25e407a8d0104b60f9448f8a0b1f5a18cc31684c3098a0cec19e834d054a17e43ea80790f3226ec30882f5057e1b2c362875b0da2416c1748ab103de15223eaca7314da269484a84fd03b6184436586c50ca21d1421c8ff914d20e1c4f78a4a8c67) (ReplayFast.packedGroup 6 0x252e189861e892b1254529849910d5251e1508a2d122a264442e8a1914520a6408a85a51a7522a626e84d32146425c454469d89ba056434e84d2892b12542518870928b0d84847493d9bfe3b545eb484782b21374423492da07e149a495c595110e1744051829f0bc924a61b083388e1703cc3854847889a211a46ac34502b2235405086010bfa0ae40838676924f06e42a4491392263b6a48dc3611d71244e26e83450ea9241621383fa91ff170c2ee46bb836a005c35d8efe91f7140429548f78b2a421247ac5950a5d23ce1c189f4830b06040c280c3011923c601583a091df29d41c18a5e91db13cc7fd48df91be21f2250c4a1060b129443542ff91da0bfc18248ed8622251a46fc4a314b923562fc85070e1d211e083889c908340e4514483f8dae20fc42082ff108d234e21384f68d7f22fc19b449b8936234c35f449b95062a3424d8a4c91a7125c2508a52914f01ac011870e8daf0c3445346bf94ba125455140a1868a1384050839f072e1afc1588101116a0b7c0f088d3210e2352050c4e1068a0f8405086bf89c20d143aa86bf12e9179e21385e681430ac4080846f116a0b7c22084431cee028484386d6913b0d1433b46d7811a061a35fc4e10d7e227421f909302b213d436b84d491bb0ce419d806d117d235e035806d067523561a288bf005a055438748d3868a22d40c38181011a0554050802c917f0adc15c802c916b01ac034818491570d1475c48a9835e060a33bc1810cee061244ec34509c21afc3aa843f1956424c0ac84f509e611bc26a80ed07ca0f841fd802b06fa1c3c15288a9057e1b2c3628f0f0eb61b4475c889b069a3b8444e85450c96410451448a985ea213c1848990914f270c1798a2e913b2a843b7887a9137270444cc64b13211ea618986208f47182430589b28ebb0cdc75985fc8eab180465e46d7873e0dd41fd46bf89c20d14300862f0b2a3c32244c5951e3d101e22f8ebc87c318042cd906686f73bc41ef43298d8e1caa0b5c43d091105a60b4860309b20ca41bd816b15750ca61f0816909b210fc268816b0b2e3c7c194863d15750f860b587e6865716647d8425f944a0fea12dc6290bb905ae0b48603087e1364268816b06f6165c203416b82d21364849843f09a23f8c301832b07f610a412f825b02d50be608a8c5082d705a421f84d909a2424c17c8fe306560fec051842907c206ac301825f0b32022c244814b07ca1afc3228899122a22e40b58a008d7f24ec53a8ac1154a297c51888eb10fe0eac03c819f18f90f8625883e11842178a12fcfb104bd0cae4bc816905f2424c21f84d909a21d5430185970c5e0cac7d886d70f5201bc1f286dd0eba187c1788f590bba39342d182e30d7e1e8a3aec59702d21364301862f07da1d7244cc64520b628a23aec5d11f1d122625684888eab136421f839f1eb11cbe3aa8a2e8e1f090c19e46c98bf20cda34fc6c90e5e0b0c44d851e82d71d7c3ae869f0e1e05aa17cc16905f213642ca843f09a2180c56684079f5618f217cc16911320be456a8407113a136449c859707ca2b3431c85a30d7d22760b4909305f223a40b4843f09b2424c3d4840709fa226417c8ad507ca24e453981db00f2244c1bf810308dd101e55b82f991322b543248721159a413c48a8a2905f226420b5c079080e05ac44dc37f01da11ba44cc59902d213643018fb0912342341134889950a356449248878b2a1772442c5a3051e17823f6c2a719651f8e82587d3a0521d1a3d8c5990bb91eb64f782bc8f3f192424b8a188e7b2adc390c649144d1bf639c86fc88ab0e247e2416982d2188c314859706f6115217cc1db0aa20a9c17c8cac88ab115485a4711988211fc624469d8c5242747db85e7885218e229ec6491229115622a81690c52188c2cb837b8c7a3e2431c83fb20b20dec26883310bf911560b485970b320f9422a853d11ca165c31489730bce1a743888a6e8d3b165455945e78b32251229ec1690b32165c22a89790a7a179c34e81db07123f3c3a387490e4a1b3c83887e28e1b405c22e469d82d2165436e45e782d21a742f346c18872194234ec6450b2e28022f3c59714e915de3d887468a7b05a429e86450b32245229ec1690b3224ea22ac6290d3a427212dc5970b3215141be83fb01460a7c2f1416984b615dc1f884db0f5205a431c85a308aa179c36086010e1a18bc4428a89209e0f94390873d142627c450684ff0c2a14f239ed04f0e422a1c17987ed00de0f9427f85710eb21b2441581cd112d1c861f289af1352267c27f86130a7b0eac2b887590e7a14f2360c57709b605a42f384550c72168c12d83e50d82284450a86bf12211b062bb81690bce1154827825b0d8224ac5498a971362076c41586cb0e8a3562360c4db0c72168c82783e50d8218f478f832909a210dc39082a70f5a1afc54884ff0f3d1eb6493892909fa1e7e30a895e8e430f9447f86bf13591b061f286c10d7e192454a46bf89fa076c2b88fd70d7d1b06324892c8bcf11540b4857709b618e42d1904f04b60f9447b896b12d2252c27f86150ae21d64397873d0bce259c300870d0c5e25544428963075614f62ae853c8bcf413c6ac896888ab05a42bb84db0fa6413c3d483ed07e2096c03786c10c021c34317888508aa179c39088dd0f3e22fc47988a90c2e0a9c179863d112e0d340e6882b0d8a)))) (q (q (ReplayFast.packedGroup 6 0x106480e4763824a1d8a50ac4e514290b0626e82c08ff30d0c3fc4b6981622da234fc4dd0d3d077e2ce81de94cf0d0453341138086044a087c043021d045e021811686b306341ac47638316287a177c3cf006a014a002c12b203a0f0c74b8763002600141774d019d56041267ecda70802368a671c7410a4132f62ca903099670d1c3174c758b8602a2613c5d10bb93096035806f09a92fd67328e5d079230925f5c06b00d2027c0be4ba3818202325b1c505072e149a008c0b1002113c626e84f09427284c2974adb826a04945bb4abb8d221972424c351109113c627880a89567061c0c180db020d2ab62838a80953b375c61382051c112a5e1248278952b08c412a468582622e8c3428b6288830e5c220846e952701ac036833c94b701bc52d4a91813e0a7a34fc1570d3d29865308fa692a7254c14f4a818b2a14a253bc03b1ead091e0dd824694db06f40f24a6785620b6a530c5950a063f4c5084a5b86ea00b2522c5f90a5128ce0fb8a86943f033c08c4a1588423952509c3a10a0a14a24c0c0c5130108e62b78238940f0d24503472d88fe1cb2508c5030b2a16240dd89be940f39dc4d280fb05b5260e1a8898293f300c402949f385163c6a455c8ab176e36f46d649f183a63bca072c0e50bf9272629485f905b126fe1208588936314a42fc85050a0e0b7c4d7c0fb005926b628185891e1214a24d4c31905b1269615982b5005925d61a4839712e926062f0895381461742455c953115525ee7128c03041637ea182c305149925d6080896a92e30c6417048df91be2a324b5d04305be0acc0164953842a08045e4494782020b8248dcbf71c42082c6fb4859869e2162455cddf1b7a2faa110c22110a30bec18788508443266c180886684130824112822104222f1a423c0dd01be17f2405c5930c5d18463088ddf04262faa3f3c2a9054e26120bec1af02f91e8e0fb8eb08daf27042ab89bc8d8b07dc55f469f889a1342308c20d04462f22186c81305ff0c3417f446b8c8e39b21b8c9f31312045442d42c182b2135215bc4fd0ae107ae3bb861a814303cc160408383d60284041873c83d7020c3f38083159a0adc30888ed0f46211c0f5853c856f020c566808310160ac44bb8939138618444768aa30c2e07ae40585fb09c20a9427e81db0d3e1d6415882b9056e020c050831d02b213541f281210ae21b5c27084fd02be0af436586c50e8a194465d8ff906e20dfc23584b9062e07ac1da8d651a423fcc34986f91fda3712423c80b0562211a405c80b0c2122a62fe889d8a16392a1c9c39308dd226e01581e6908f020c56a483f822a3452409c6d7107e0c3c4a9480b82b20d14301843f12f51b06360873e8c23020c3088acc8fdb165c20947ad871215dc7e746118c22028439086110142020c55b47439dfa10ba308c8ed0c211cbe2cb90308d7b09f435e4611810618443f390bb15aa13f436b872f0c921e8c48a8a191322076c21c87ec8e5f2a8c21c89c3135a1cba22bc7410e3e32ec4c084568c230ac41a2808302b23a9c194c3191d290bae308861715490afe51d8fce8107246c04180a113760ca44b782a7144e0bcc15f84e1153a185c4058159115621d4175889c86531eb415fc08301422a7454289bb09ba0afc04180a1153a0d14513864b156a267c4dd832910ea269425a805b0e8629522a2c5bf0a89020e041894a8b430e24409408392361eb404185a090270e1c52547ad82b226a2041c34509c625fc787889b108e25d4454864b126e076c4158ebd0d961d147fc8083203612bc545838707c1020e1a284e312fe211c4ba88a90c9624dc0ed88130bfe3c3444d8f0f0d3a251c3d68083151522a61a284e312fe3c34476834509c625fc4238975122a076c3ed85ff1e1a226c34e8f0f14321eb40418a0e8f5b0a9c27e84390c2e17bc36787ac908f0d14271897f1152211a4b0c7490d6a399a454c64b10f624dc158889b068a056448d8ea7128e2694150811503aa0a5c68f4847868a138c4bf885d145a2454158889b068a056448d8ea71432269414c82a112c1020e2708159087e020c4b584d48fa70e2421c87d31f9d16864518329814217fc1a284dd0c5e1684454897085d70d34076811505d50afe0508a2712de0bcc15384390c2e0564423889d10ea3ee40768499022a139415f8329090525c648d8970935b185c1538ee693531384080889c92370d140ac88ed09ba3c0448d49a7823e12324d2cfeb0242009c15c870e933f138c4bf498181da073416f497f8b2e3c7a4b9c4fd0ae525c64b985fb12e125ee805870e92e713740ac8fb911a7234c26a497182b20d14494496d8d861d224b5c3f1117d211e21f884692d320ac8138cba92cf045469c49638536363a4b0c1d5022a347a4afc1f70a7d229e215863c8107138c4af8345114e1c3c19e801d004e4034054843f0105257e27a83ed09a522a61a282b10142056483a870f067a007401588a9074e13d431b8f330bc603241ef495b8bca30841ef491387121f8a050c91301420d14786895589ba12224a3ca190c962a8246ac85d1023192c43d469d9022192c3ec43e193ea192c52d40a187c21374050884711a90f861f08601068a1374317869d0eaa226c78781591ffa0ac483a833d02460a8431b8d51078e251c3258aa1126e21ec55e8115052e07dc694470d81e61c324a6c4392055) (q (ReplayFast.packedGroup 6 0x13dc26d861d074e01dc5f242338a620a1c18f806b00de2e5c1b9841f008e029404f805f1e9e13dc26e847303560ecc5cc8b8d0dfe229a0b5ccab014a009400c806f00d63d3c27b862d09b6187446e83a716ca1f1a039c61f1f0a043c2988069004201b4035807316aa2e6c5f3831f050e05ac37b86b90d223fc47f98bbf02be05947478b6a82d701bc60e8373083e01ac5cd806916aa011c04f802507660ebc23d83b507762fd460683a3074a0ff42348b6b006e06bc3b98bac80e714c4037802500da01ac211847f00e62e5c5f1831f050e08cc1d983b106da0ed460483a502d62002119c06b00de2e5c0368be300d22d4c37b86b90d223fc47f98bbb02be3a8c5b340738a6201a403587670dee1a44119807316860c7c06b90a884671d9c37d87371d2e11fc211819700da01ac5c880d720ca3cec1ab84ee80e714c43b386f90846065c023805f00d60a1c039867501662e62087c53100de01a402f806d00d62d3c5fe8b9317ba043c5bd80731801043e0378bfd00d22d3c052802500d63d3c27b84db195618741d38bff00ef2d9420087ea80e7064406b8373083e11fc7ce87671e6a1bdc37d86910e063a5c854814f07ce0464119823500e601dc08747939e4a3b243c987ab103d1ebe036806b06860cea3d5c61f05760c4a3c9cec9013e01ac40f87ab20ea0a8c3c9881d0fbe1eec3e5829b069e2fb23c9c021023e15842b387e50f821e4c3e687f5069e18745bd8115100d1eae3d585610f5d207e414881e9e4b3c9430f88169f2701b403583411f8d3cee036806b17222dd45f387671e7642a2792d02d0a9217e41ad8f93152520a62b0882897f73b742a54bdb96962ecc1298bda96ff2dfc8204be19dba15225bfc0231dba15242fc80231dba2f3c0358b9500da2f8401082071772079c74f811f06b62dfc5fd831f1e4941068208555004607f45e781f70f75306e60d8535179d4106412881b0042159c3f9861d024220143c88b7f022a1efa44bc59b112d1a5e34b90a6a053166c293501d8b323c7a79cc0290896057479c5017847a0ae40ad8e9ea01b01b40378f528ff308f41a187f9167709e4062808a92df13cc31c496d8c8e270247ccae511f22cf212bc25712da147a47cc3c3167519664b781d511f117ae0eb81d312650af62f582bc827f19643a9413da01a04f409c813f0bfe181418d8b0b1d0a2b72806cfb90bfe21f2805c31b166540167e588769ff713ec357c6af0a31294652680f511891bb637a86ec92bb102c1d342ef81720bba464c5ff0c061814528895d01ea23227f7c169099d0ee601e83b8847f08f411f81e692bf18544af4fe38b1a3f5e2dd85dc8bcf149c29482c903c217f4137844d0059097e2f3825e8ebb0cd4264875c9f1b180c1a58f8c9fa3075c17a82a7206d3f2e46a8fc58a8a17c42fb85bf00f6152a7dcc64910b93ede2ce81e321093ed62ce85289f6310ac7984fad8b8a18e27d5c3f5213d151e2e28546947b07dc15682e8939f246451e8231139d3ea67d4900517813ea67d4820b040a37027d4cdb3042a379a7d2c0410086011c5bf4f59842e08045eb4f57808202dc13e809c9ab718a431581829993180c26c862e8d2f308485f436f86de0fa434b838c912b225419e4ad199922b440b28d5a9e7f166c2974dd789c211ba664c16715a1318e0b3816118c52a6e71885371bd1220e555888309322a6a453c18d017a19ea2e4c5c9114e172a661c61503ee375a455c209115511c626f847099730e1428c4c6b98d605940b08c7a98d731ac0b38d5e95b32b646204ad395a630d2633ccc102c6334a56cccd502c6330a569ccb902c63322568cc7702c2319a2b4c56915a125f60e981d512f915a62ad85650ad22b3a568cad915a6155c5684ad98aaa158456c4f19a05a02a2784c03300a53a8e16a8ea29e03035c08c4d419d223502683c3331cc1340e68383c31a0532d60958cb49a1740341204cb1831a342a5b0c02f00a52d5e778815c86470ab41914137826e2d5a56dccb115b62d825abc19d02622d5c3424c6580ca018c6324ef180520e8a379c6f30cdd3b9e2ce85269d7302f40d14eb3914a07dc4714eb183823b72755ca3111d6067c43f4ea7877e10ba749c37d09aa13442958e7586ea24122d9c53307661bf42d94c0b8b1e302a736c62b0bc939961fa8f389cbb03cc8414e55882e10c23bec77d1055393e1a082de86fb17dc26884d506fa2412725c4dd1e3d18ce319845c9c4313a40a786910e65382605f8f3e838b07140fe4abb806203440b080b5029e2aec029470588461c126c6c41908f61c126c5c41f06e60eb26b2c245048207242c14d3b831e3d521dcc36d0772114c1c54cb1826a04ac6584caf9b1a362c23f8d129817140c2c248198b76161240ac4d91c9d20362848d648877033c21d84828fff0d1419c47ef8afe0fea3ecc32b01051ee622284f309211e366f6847f1be91a760938125175d0b8e0cf8d0e80971a7460588151a760b8c3f7861d0ffe029c272804b00921ee43ec861f1296421c3c68115195e2034827836110320d546a1821316f532be026804b00922dcc6998d0f043a04d468d82d5195d375e156834f05d137163a087571fc225cc0e6822f04e5302e30c8c0a9b7b04546994da78c0617f423082de9b470d0c7d24d3b9a761f626b2c5931f5134ee17d87b89a4316541ce90469a2b) (ReplayFast.packedGroup 6 0x2c5410e8b328f4f17fc302831b061a2bfa3d2c0b907aa10d43c080528f2f0a743cb479b83ae2ada3cbce830f2d04ee2ff860500a604ec10e8a3e83e701042ff86050df2197c00b83af00a607cc298813b03fa0c6c59346119dfa10c202ec29d076a184459e8b390792017457147978bfe181418d830d15b91e56015900e8c230ed430883cd079e39f45724611876a184482e88f907820f5c57046118b320ed414e8611076a2cdc1eb805915bd184631286010c060ea420883750749089600983ac8437086c6e48df7040a2fda10dc21b0426081c5db421b9b5a08745e44219843236cc1128bb08433086410d8bd684130824308891a8e6f2124425466d8cda41e45d74685840e084c5e145e78bce16f62de8d6f04262e722f3cd19210235fa2dec21d040e2e7a1a8c35106aa26122d3c2d10625054675d815116da082c675437981ce05720a8c737041a2d7a039cfa902a2169c039436b86aa260a0a8cfa9042e08741038bc6826f281403c88bc826305441b5412982621a1409b8b5b02522dba1b5cfe304c7297c0f2c64513e90546025858d02a20dac746858d0bca17742f3861f009616f40a8836b1fc617fc14e80c504c60de20a8c15103ca2d943838e51077a308a383c3c3076e303a2f3ce7d078905460a8804b0b1a17742de85e503ca0f1460c87bd06d616e47f18f2f04c6179c3ca8e3d041e380a2f3c26306d602a406285ff06f30de484485030e0e0e842f387968e0f09bc1648eca86f30ea41d28375182d0dae012900d19560e920f2c58d1cfa17920a8c58d0bca39f400c83c503ca30541e68c070b1a3f8c2f285dd0b7a30540258f31175205442ff836b09963cbc74684f7018a12b4208861f0752140c2f389ac86d70dac1fa905904c63f4c1d4436b89aa3d3420384b482a315b423284bf1826105c26e84db09820ea45ca90891ea606240448fff07422d4418e836b02c60fac383815083cb16342ee85b90bfe1ef41eb81e50c5e11943ca82131c0107962c685dd0b7a1ef47f181e504c712b427b41e58c5a16342f281e507520e941bc8375082200ac7bf8263075216342ff83a506f20dd420889bf018a41a20f2c58d0bca4224132879b0b1a1794844826503ca0d0450883f514c11e6e84481e111e21e5e1fa89ac8f2b3b3484485ff03863d8a3c9c1010692138445a479180de01b47ae45458bee151200cc0190c921f6a3bec06900da3db23b9c02303d10dde034806d06ed1d9e2e586388ec3165c2ee47378426088c6724733813e0a7c5ac83471e3d1bf6128824f19bd177e2cf8e7280bf0f243de401980be006440b45b7a04232da2d9cc711aaa0594663417d833e0da20b5c09f0351006630f8019014a027c78c806900d6084c2d98313195605ac1a485b705aa05f22dbc09f00d201b42d38b591e8d05ae0108105013e06a4034806b02d60d6c7c2879b0f2e1e543c2834f1a5a049c67445b38c3e3e4c18945a78426088c10e8daa8abf107c81742358ba2177a0b5d01315a6058403ac16518e5017e02f855f00ea2a4402f859d206a252c034806d0f86209418a87b310261fa430a81f702d60a9c3d78343069a09e417481cd0ef905ae1ad802303fa1f0c3f487b30f9e2094179834f153501d680f8074821f31b456c407580be01d41ad810f1f2605aa087c06900da1674087416b804607940b5894b0f4d05ae034806d17b605ac5a3824d169905ae1278251176901d602f901f201a029411a855f0fc201d40b5863a8abf008c2b7423580be008c11a855f0adf14045f0455f8c764034052816a846b017c80f900d014a08d42e880750abe16542ef407580be403405285d1004607f403a8c1a8abf02942e88823104e1efc41085a706aa301211ad00d014a0f1c11985950b9901d629b8074846714042a48ed1210905ae7ea85ca821f0d0c13b405fa03e017a039d07f1761017e0398b7f00be01d429b88270c8a1f8203ac02303fa0294036806b178a2e3c03a85d102d617e41b08bcb067e0c7c3e287b506aa1f4203ac02303fa01bc5e8841f00d22d240358b8f00da2f14023810f17b214cc41085870b2616443d287f706c208cc03c80751db22f2a02fc02303fa01bc036863100be08d45e28bd1021e2f6420f83730a660a242db881b10421d847bb86f91046157c1d742358c6201bc010806d0a6e206c41287bf1d7a08d423981210ace1e4408a8b7517022e2c142841f06e615bc2db86fd1fd908d629b881b00de009403688050c3a12b43f983a50776157c5ef8c0918220a1420f83730ade16ca02fc05f0a6e206c4128733100a187411a47338a6e1efc0378069004211cc09085670f2204545a08b81083e0dcc1d786f90e2e15845c180b3080210c211ac5670fe508ce0358b8f0042035c08f8b7280bf008c0fe805f1f0a2dca02fc02303fa01bc5e8841f00d22d240358b8f00da2f14318804700be035c0c8823317aa18dc5e58287063e054c34a809d01662f4a119c06b171e06440378bd106e6107c012847f09de1cd439986f90e060eb41f383b507760ff41d18bcc82d70294037806d18f1043e5e2856f17b101ce039879306c101de0b181a280e71e4c2988b7f00de01a402f806d00d6205c7c2810f00ee34340398b4116ea2e1c5c0828708460dcc5c1804701663b8a03bcf85021e0294012806f00d201b40358cab02d608cc5a58be31e9e))) (q (q (ReplayFast.packedGroup 6 0xd340c9809b012a09fc34a857d082a10ac214867b18823124621870921520dcc18f81b307d515f60fd8c3500420c9e625828d841a084c61c87cd167d0a161fd84db09a109fe04a80e1185e064c0fd8c35008a018c00b87e50139026e04a809a836715b404b8c36813731340708c2f032607ec61a804500c6005c3f486750df2048c2398c41200e0ed402d87e1167d025e124906d048502563f58c4481270fac18e87da802f009c76e801680670f0c3d58b3e802f00a400d8021186a0a2c13f8285187a30e461b80170f9a2cfc01988bf06660c9c0498959040a30ca049cc35050a30dc1458c3d006600a4010801b002e0a34626802715ce15f40498c490aea3dea049cc35050a30dc1468c4d0afe310c2b6828b187a00cc1998c2f063a026c06690a90d321c241f58373188100ce61a828b06b630f200bcc35051630f404b835f051a31342148c4318820dcc2158c4900360a1461b827f18720a2c61e809b012a024c066802900420c7445f8333064e30bc85486930d321be438483eb0ada256461981b3002e00cc59f87ab0f75025e1468c4d085631241428c37051630f404d8097019a009c31885c704920c741998c2f21521a6439d84ea8fbf063c3ef400d988200342998c4a801b31041b68419076a0ebc37c8717001a1da2402c06f084e1f341ef47a7809203243d382a318ea0d82401c0b50286014a11cc2890471200614187cd18711fde32587688fd702e405e87ea8feb0edc7b447f3817602dc3f5cc311d0a2cfa3f4c42518811c4623f83b0838314cc620401d838230dc0dc8c33004600741448c4d0fd23a2c38847e984fa1fa461c411d884e3122006c5d51895002e005800d0239039609080e301c91f963f28c448fd331143f28c41019630c40648b3f0256062c0328041188a02ac05183c3000a11fc78484731892196c32f86710f820a2461e8f7b18991f9620c8c408fc30f2462547df883639e23edc56d04911f4673e8c388f9b012406480a88f97174c15047c5831a0a0433847c180ca0a1c33a47bf84de00b23dec4871fd51eee1d787b58a6e312a3d8c0bf0bb210d23d7c20d18951eae1da805a8f4f00646254797841a085c3cacc351da230ca253c4191889128608f80e1024630bc0ca8193189230f42798360860b237c18284a1094e21ba3b9cad118751d9639b885910d11cde39b88528e9f26441ab89cc86372c7c58c840515d907ce0f98251049a31620f9cc53049e347a0f4cf3d19f506de0db8d05080631120dbc40507fe310a0a0c1411b6e0a046dc414184fa0a1c6df401f803e1e5a09dc419077e10d2084c6050bfe0c6a00fc5ff0c0a0c6c14e81af003e1eac2ff86030c0a174c02e8b0b016a041c3d38135027a2cbc25d83b5165a3c2408486630d021c6c09d8769166104ee2ff8603096e3c2c23987631609042605a80330cb60424597814307aa3c22084c7130cb602d42ff8603096e12ec1da80530ed204ac5988487160901762ff86050619007e02e801f0276050400f808704b21e5430086050ee61eac14e824b0ba607a40db84050bfe181408441b7817217fc3018605036d07a605c86010bfe180c30283a707fa06de65f874f0cde0c6c18681070f4e1c6c0938431160a10547b941418bfe181418d830d165904ee2ff860506360c34578410986360c3459540878bfe181418d830d1629007e3b281e904ce050402787ab0c06181414e85d316360f0c3d88b25003e0f7c04387cb0c02180c30288c90aca231a043c2671636174c14e87ab028207a43b287b1164a007c58c836d006a0f0c20c825d162601a402085f502be05c40bb8b071d3e2bf4068813b1db2197458b81b706be2c442e18f2a803f0f0c20c826704ba2c4c03280690c02180c3d78b1d06e6021c3dd83a70116007c0af817102ee3ec45838afd16460344018819503e61a4c0a740878c0618141fe80870862042438b8afd0cbe00c409d47af8c02180c3e2476584ce2c7a0f4c26701722c7a0a0c141016a02b45848efb15d5050602e87bf0f561804301824b02822c7c59a8b0f1df609643e08af70f2a200c65f41418f7e1eac301860504961ebc0a081e9161a2bcc3e0876502be059c0848b0083d317fc30287bd0c0218140f481b9003a180c12c8795074e0ff43d5824b0f821f340848cbf15ce00c402986630e361ed23e6c24b02be1d94577821315f51ed62e98431082a1ed20a0c6030c0a2c2457681410eca057c0b387cb82122bf23d7c7bf0c02180c1338b190f5e1f161ba895c8f5f1efc1338b19161205043d586030c0a174c58e87c500a600c43d747c5882e196c33186f50e3610c41fe87bb16363c7459285310a6e07f458847bf8ba600d43df87c504ce2c7c1e7814100a6197c33187170f961f1c58e47cb84ce050458f87ab0ba61c6c3b48b2309961f2c58341418bfe18140a047cb8312180c3028abb0f5d1f163df80350f56189431386030c0a174c3e28af7079e1f0402986630e361da457c87c715ea132c574818303122aec0848ae68f8f0ffc72a47c58f56092c02e87c48283050451f47c5806a180c30287c100a61d9432e815f02ce199c0848f6116051f063018605026a041c3d347bf8bfe18143dec31b061a2c2a3ddc6010c063d123dac6010c4e181414e85991e5e3ccc3d9c0690ee609e23d7c10715f91eae3cb86050bfe0c3418d86011d42) (ReplayFast.packedGroup 6 0x1a462a88cac8d0b316c6a2467b80e207cc68e82531a6919e633c884d05f6216a33cc30f06022622013c027020900ae013802b11e2225c1d2465381f622722dac2d5020d15f626d84128ac70d6c31e455f869e0d5c4fe453b80ce157a06fc0df148504fe51e813f12bd0c862b986df064114661a381e312d5100e64284031b3514466d08403190113be061808a80671814019861e843711342258e76843318144d285fc8423086c10882188407086c10c820f04062f02172c1d705ca0b12253c3f51eed1296288814c8943009c0f344159f6614aa1f5c593047a0d0c13c436389be25fa1acc3591c1637641028c2a86b31a145ec821d1b690d562dd863a864f14ac29785f90c560b7a18fc3890a3106061a5818085cb409c28e429f83ae40da146c3471f8109fe2b1827f094a2a0a126c06f084e02a204ac095193232241268c9284ff158c551404d90fa1e7c437400f809a003a13ac0f51bca117211bc4db03f7181465941f986923eba0f8d0891d25070624b876a82ff12e42364155984217920a9c593047a16220a6c3f51efd047620d819b0ce1006e05d801a822f1cdc3b2835506ae215204ac0951c1e09446e0409584a6093c6dd4045817a3e1a00ec2b11c9d003e0dc87be8017002c625400d9d623b4413c400b80162cfc109821d0f29002e7418045001a313404a8c350a86312c0648c39188a31041e084190a622b9c0058c2d0f621c5c37c83b108e60392005c095186a312c0648c39188a31041e084190156011429880471d0a30c4024800b03161ec438b87130df20ebc00b83b1001e0dcc61f86711886007452d40959896028c00c828c808b312c00c81ff186a3a0c051828c801b312c0e0800d1889006e1418674801b312c3cb8c391cfa006c6238c4118961e5c61c83c10baa1fac7428c3107b630fc00b800d0df2312438b88050129006e022880f1882312c1e085d50fd6109402380191d0a04ec38b871b0df20ebc1d8837308ee310c624801b084e200433d40459882312c3cb8c3901920f042ea87eb084a168c00c854b1e56011408b8c3f07b6311c09d87170df20ebc1d8837308ee047462141179882168c2a58045189600643cb8c3901923cac1e085d50fd63a146188017001a1be46248717084e02563e38c42808b312c3cb87d080670b242fe401b9862063c0c48c49099630ba00bc419076e09d200ac59304f5002e6208033185e002c211841f022e3122005c095008a30b40fd8c3500360084005818b18623a1459f820b18723cb4798400b829a011461681fb186a00540a98c3d1882002c6248033185e010c00b867b0ce61b9435c87b503e21ebc61c8ee1189a3fa41ad8361186e0c743188eff0b6a092c3e54015801600546244153808a30b40fd8c35001631241728015802a3134215857c802b07ec61a8c41008a30b402180170a76053433a86f90d561ebc0fc8c39002a0ebc62283c318422cfa0a6c00b189200cc6178067022f132c621409388563dea005c00b03f630d2005c045185a002c17281171879002e6208093189a14ec0228c2d033211fc00b80cd012a002c77641178126139431c836081271ebc61c8045185a0664620847f006630bc00b80cd012a024c776811705ca30c461e80cb06b605540d44093806630bc013806500ce30dc0498c42822f1ebc61c8095008a30b40cc8c4108fe005c0668edf1dda04ac1728b3f0f4e30f204dc57f0491024e2bf815b049100ce6208045185a010c00b8063032207ec61a8033187205343f9853101263124211867b0dfe1c441da820b00b62cfa049cc41094e09fc6268093187a18dc0198c390fe60114616819100c6010c00b80cd0ce61a440a98362812700cc61c81fb186a011461682e5013500ce13f8c4d03f630d40228c2d0322018c6208017019a006c0108095006602a43e680cb167e30c4622812b08321cb408b8093189100ce13f8c4d008a30b40c880631882010c00b8415085210ac33d8c431892311437f837308fe00cc1d6414d98820114616827f189a30e40a681fb186a0b9461e8ee1189211fc3f98191002e018c021817f0cf61cec3398691019a08dc31884ee846f0d8c18e90a882ff011461681fb186a05341728c3d04fe313462084231dc231220a6cc41094e30e404d8c3d0fe609fc6268045185a06440318c41002e033400d80211dda11fc6248e8b1eb605fc11b409b8fe609fc6268045185a06440318c410086005c01387e50ce6026c0a68703186e0c74124856d0afe310c1b983ea84ff02540228c2d03f630d413f82e5187a31042128191002e018c02186730d2203340a9835a84ff31042128045185a064400b8063008619ec37f86790ca607ec61a853b019a045c0fc87af002a30e41d783b500a239f459f414d808a30b40318191019a005c02186730d220d640a687791861026e0228c2d00c606440668017008619cc3488f6f063e057c1ac81ad1861024e1728ee118790116010804503f60c9c61a4045813630f40fd8c3501c2038c0518095008a024a0d9c64309d5024e3d78c3906b63a7c14f4045894210540fd8c35008a03846178063002e027433c867b0d2a1ce43848093189a310462281b30ada3e5c62541b3819a009c1248153863a054a049c415019a009c21584291882312462190a906e6024a04dc1fb186a01140708c2f00c6038c00b80cd004e)) (q (ReplayFast.packedGroup 6 0x3cba591c04b1e292c7e0258e8a963b012c73b40a9809602a2016c04b00592c560258e6a9577012c73748558b3240c2397c74d12bd1b861c48b150ed5095e14b84fd04ad15662c690308613424418485588917167c0fd42a985520f8485c84f50bfe122c26d8855088a13cc424904f0e5e135c37083fa89170aa42458855914642e2397c15d089a231a154ca4d07c242e44ec8a5509ba1f6c4fa89210552296458b885514ae1cbc525485583aa0a5c55d8fce855313742c68849163640c4529895708720aa2245c4f3091513c602585970b76334427884a71e5e1782253c5970b760fd46b284a689e3012c05184f08c7316ec31c448b90aa122a58dc60506923f6a190c231064117be20d842e83d711540f542a98552295c52984590d9e17ba58cc5f90566090440c4b179ab2075414b8abb95761d2258ac7230e8a2bc22c5c5090b8a162a589c04b1cca056c1fa833304391b2611e86c902a505360a683331cc905362c883f5029a161c2848f5a961f3eec7d585f7161d2c461a29014961f136c1fa814d1a0e134a586cb0b0bf9040e15c82b102052c2e0258e56901b17144064b0989b63d42583c16f035126be02589ae87170db41c54b0583c616744e44b0383c609ea580c59713612bfe1ff8405194d1cde21c873695f704040fc85fb1bad2be608081f90bf611b257bc20b1a652bd67ed808295e734b40958bca95e315540884aef89b23f0a576c5bd1aea2ebc1028d7e95d7035c0a74ae988320eb2573c59d1f192b960c781a295c704041a48dd70bf60b6a570c59903f52b7e2fe83351a151c1e3838c23177a396a56cc5f90bf601ec2a447079e221c1c60c43c78b8a0f1a32cc1f70aba2f5a2f5c5551ccd06e628381b90a5116de2f586588b6716cc2db4ad195a205940b18cd695a3002c0b08c808b6716cc0b3816118c12aee3618a94952f101401d83b706da005c376838c93fb27f400b4425884a0ec253fc61f096d100e2018da494f729fc2b08a7a94c3105c200842f1dfa01fa3d6c0f10f59263e735846e84ff0d5c4e9404d84fe0132188c31105f60c0c5114311936e0c444c74a5f8bfa112e226844b005908d62fb82348d0b316c3428c5d080a353a521c8e7033e21ea058c1250161107620e8f36947f103404547a385f61e8a0cbc3ab021d064e0c981910316065c6ae4193947e06240c98d16947f32c468447ef88521fba51ec15b140b113407549fd9f3e3d824edc06d1d151dfe031877e937f0cc41bc491b89f6075c48d49b18c063c0a37ec6fd0015260e70d8ca9049e38b24bcc47b1bd902c601b80b1049e03440b28f5e92bb019413e86748fbb16743ee81df207d0c7e1c48577063d25667728410925b154c27d8cb89237155428e4459860e1162185c30b10b923e607a86db104523ce3258a8a91e3067c7e548ef8c96270246fc649139922d61b589da84eb02cc13a47dd9f66149a191c1df125909d620084170ee9029e1a1834b116a029c566423581d6227207ac34f0645029e1a58343116a0d0c1a3834b014e406c85a89790fba42f407a861d04ea187c1788ef50d9a1c9411a8b850a3509d630e864511de09d445ec30910fd09d65c28274846b23cc50040a786960d1c1a1862b0c3a406c30f8ebd05e2124c05390b512f2098c11a87dd04ea42f2426c64513d908d61bf8387208e1b72053c34b0686187475e88bd0c5a213482f8445184a18ac82484e5014e3c3479782349193336c34e8d18918f0de475b815c917b12b4222834b0686189c73283790bfa140c7b1840e853f0aa414f48b5888a18b42798ffd1f321242453c19f1161122e22284f31ffa3e64245489789e6158a42dc28b050e376a42cca2b11ca067c43c4855a09221362438f991fbd21262dd896e904f17d4413482981c60482413c5fb215d1fa60ae84d480ef062403b47658eca1fa2388c4230e2104ee05e813a8e0f0f04383482587e23ce2411c2fb1985085610a8f58904301947ab481f883a3822008c193002104ce10581328f1f107c3c747f588321fd211bc59f046d0e4e26f83928a8f14242a3481d815a2d82382c4770e0920662c6881889df05dc277481b8b1e3de240bc06118c901260248ec490270d244d84113876e044a407c599152d04ce147813287b30f6450f4077815e01da3dac1911e0115461ba840b0745125e27d8551092e1ed2403c35b1d9110f6256843c8fb313743ec48058b323e32400c2fd069e1dba3f4c7e901051fce2798ffd1f3641223f5c0f119b11fa62cf90668fcb185451e44f589ea3e223dac7b51d591f862ad81f704551f6e1a5901c8edf0ab43b747d184760cf23e5c4fb12bd1eee1c4876b0f6b3dd439147af8aba07dc701416d871210e4078816c8f5710fc794451b81ea1172161c51b204e0b0a278c0a909ea3df21fbc4f107ee02a23d3c5ff088a17f233dc34703c625c224ac495149a21bc24e8a8283e719ec0f98c5685870aa4161479f868a056438747979af234ac0958bc88f2b13ec18f443d887a3efc782848c8ecb164483347398c2a0ba239bc2ad0ed91cb620c84308de700ec1c586f300f90af60ed87410d8e0af428d4709829a17dc732421d9cae3d72108c205043a37fa101c21104051b7e31b84dd0dbe05641af400588320012372c18b03451b7e5a281828d73176c31746ab890e048a2f7c4fb0c2617ba349c39b1e7d) (ReplayFast.packedGroup 6 0xac4533829d86e21c3a123c3031f72182c30d85950ef61d44359861913ea01445668cbd145213fc4af88850fc104de324817b0c320c6412382b3053a0c0c2ad813711723ee418186190632283c0788cf3159a009c65e81fd108104de55d8d2106f63b340489039193e04dc48c429d868e40d40f1867b1a9a0b644d1829c85ef0e5c4d242b3848e156c30c830315aa182c30d87770d8e415417b8fb8848f0c0c30c831902f60acc52c808308c6091c0f0855b1c2215bc7668df70c9207dc4e744638b2a18641a4831913910ace32482b281fb03f459e42b38566020c2ad860b05fe186c3bb86c70c322b5448a89f113990ace0bd84dd06961d5214ec3471ed625c20f5c75d02023e520bdc7210c9205ec305855b0606186c3bb87411976075448a417b923e0d1c0bd860b0c320c642ad83030c361ddc3a08cbb039a25c416c8e950566203c7b581eb08c6022a0f5c599053a209c139417b8c92247c30586190632156c181861b02f61ddc3a08cbb039a1d7416181d5122207ac487417b8ab6186430583490c361ddc3a08cbb039a26a44b883290566203c0bd8ae0923f156c30582ff0c361ddc363861915aa1c840eb891e921b24340824a4b896e3902409d0350b3a204a28cd0350b3a2d8c0ef8518940f23848088a26883b045455043cd8b2e0f3205fc0bf083900ae011802a89db106c27649ad817a26b2002c0b50009251e4a384438f26110a4fbc793149511063c9844085ef0bdc81246c986861b221cac505072904fe30a813e8a77011c29d49d3832a3882089c0b302251eae30187aa8f8b02ec3e24045831e0112276c18f09d91fe62c987f8935b106475349758b1e26b235fc8d70d7d25ae50389d2928f1e4c4ba43938bf60b2c1c9448b84de0e9a231c4df09150e3e1c790430c0a27dc4b58463166d0e661cc84b88f5322743d4475d8692251a1c9c393134918f61a08605211e41d431e875d0c752bd681185fc95b3078448d444382022bec2218dd695a7099c7f24abb873a23d252cc34706322c1252bc5f515b1181e087853700eb2b4c63180751aad15f62ca86930736429c044857c88db181c2364a558bf20acc15a8a51966a1ff21bdc59709be0e641bd8412947b0ae451e4a4b82020d2457182db13ef0e3c4d249d3934a3e2a4d7c9af05bd272e18c8a66936b0b6416d84a10209246e159891a924f249c55d46098c922642236c6090c1626d2221c1e116291106270810108822be42368443163917062e085e29363167c4d849a3872e0acc26a43cd89be104202fc05f16ca301c1e68c148c8319044e249498c0214944a448478c92274a1cac3952051160e42381048ab7414c7578583197a19242ad8a289343112c26749898b3a2c0a191c59d0645146626a851892af238c0cf88769293117c2fe47bf8c02006459e87bf0ff9243675a8846916b006434d483f95de2d5c40a47a9962a17f233cc58d0b72177233bc603087e17f22c1c6190aca1cf22afd06107bd135607f802c82af055c50244478c8e2ad221ec44711510dc606d810486d7082c5c442fd840a2e22171c3f90b050b0e2cb8e6284af095c4c482570abe272a12bc8b5069e0dac4d140f5a172095c16187a9095a095c1f080f505c60b0e12b83e101ea42e41a2860309b20cac655843f06820ac43d5807b0bfa0b7c0d69043087a3d9c44e89f505862312171c123068a27d40d6831305fa20fc46242c394ae294c4d0886b03ee045417140f5a172252c52a82c307c2095c301843f112e1eac0918807038a03d44fb898906e224340fb81d51a3503d61f08807058629544ec80f509e2248452b8b1714b103d61f082571292225c301812309ea136421f80f5035a231446384d506fa19e485085fd059620fa07ac4d90692040433b814b01e90c861a783208587095c1f08599100a295481884d915c227644628a5710d6255c0eb84fb0aaa0b0a4a4c35b06a90d16402860309c20d12421c4d915c10d161a28af4858703bc16145c98b9218ea17ec30712920bf4421483f90d6294c4d0819f107d27ee85087e8931f3bc43df40f593b221ac4d08a5305fa0d3c07a86db0edd25fe06282a29237009c16f425784ae2932047c0c5011d1a6e2cc85eb9656179212bc25713e91686813891a84af42e45c28256855307546ac82970e921ad42f54257a17217fc1f082a904ae16843b28a5512ae294434d8a530872075c4fd469b89e6136c42484451fdd168612b82a914aa255c52585a10d3623b44628a510a36268439386cf21851a6e529876b03ae1c9c367882b1341095e15483e121720d0412b84db12fd095e1f090b90552295452585a1114623b434d8849118a248452c807903aa095a34dc2b10bfe166481884f3109211142fe8eb50d35012e025898e93b7012c4ed4a5f8096297a225c04b089508d60258234967f012c76247dd80961f72191c04b06450fde02583f6843b012c10e45198096146220ac04b0829086e025821a849b012c126402b809600aa06fc04b01bd2276025889c9153012c45446538096194a10cc04b04311efe02587be967b012c7d94575809615d235fc04b0d7d2ce60258c749027012c4094a5b8096296a503c04b140d269602589a492eb012c4ba496b809625aa45fc04b117d237602588dc966f012c7264b35809640fa598c04b1e652cbe0258ff6965b012c7984b2b8096))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c4f5816b069e28ba16dc31905c1083e2aa820e859f012c4218eda841f13f46e2872e8383012c10781c109e20b3c1aa834d05b627ac4e1816b82d60ab439e8a8d05f229cc1c4888309f62bc439f86d10fca155416e86ae85f30be42aa8abe85f305ac5468a7315ae11543698abf055a13ec3f2902b05bb10e418842db8096070410784f10f220b3e0f18fa68383012c10782cf0ad207040b582db156e270c11b82ad1dee29cc55f8aa307122b8a16dc9eb0383083c235896d0606211c236804b041e0b3c2b48ef7046e186c3bb871f0c8e111c22a81c114d613ec39b42d78632292a167c1e321110b364f289e110ae07dc6de420f8096164c1a38cc882d705ac4db8613138d05ae30a86171555012e02585fb02d6136c4128c25134905ae0b5804b05b604dc76d84f50b7604dc15a85fb09b21fa485082cb04420be20b5c04b02d6083c1668edb09b61d52107c59b148905ae302804b0bf6071415a82d701220b6c09b8edb05ba048416782c9041e29541ad87c30f421f3c0b58c4e841f126c2598221041d0b762ca82cd19910b6e0258b191db50b5e02582b50bf217ec8448edb0b2a14b416b87e90c5a25c416586c10e9d0b5e1ba8a0a80970b5c16e8edb0afa0e6402584a705b5012e16b82dd00960c6476d857d0f120e6651c8399142d1e2642882f88afb04dc253879085bb0b5c18c8edb05ba04dc3a786c10afa2144259849b026e38ec85c8abf07562a8a3a7c137145d1b0609b8851026e024447486c114e601e44e18abf03ee07fc64542e383c20b8a360c13712710b5e18c804b035a3b6c3608789156e088449c82f91602129c16b82db03aa2c146b942f9927206b47b3809114e621f417c88e90e9e01e463b4789809603fc58e81368d8332ac07f8b3d0ced18e66ba8d2502562f0216dc13705b624e21ccc399123916ee85d89390e7a0b6c1ccc99b1482288c4ea82ad0c2a13ec3608d5885b727ac16d8ac485c72cf452842dd8b76302c10f8aad04810b6e55f8b17156d05fe1d587ae8253165c7eb404b82520c6416d82dd0c5618b40e68edb035a012c250889b05c604dc1108ab70c720e6425b804d02fd18e609b8789087e1fa447f83fa85c716ec25089a280970b6c16e81ad0c5a18ac0f0804b096e01343f58a110b7618e4171812309962812107c1ad193a37cc6788d9102ce3aca094c06b004601a404f8f8503fa06a474183190252083c3c24867957a356449b47eb826e08840bfccf10fd6219a025c1e100962c541ce817e89732b8476d438f99563f34577838f0971220644e8da690e721642d28956906f192c5214197906e22040cb88728fd7013425b887d151a1d3c3f588e890cf230443380f1142d1e2602687889683017c07a4b3b9fb63b6a504ca270c962ad23c4cad714121d1c85d87251d5a2a8a237c5f70a1e0e8c23742e1868e0b823c3c7870f0a313c3c4444988923ada56dc6ab0ac5002e6358c6700150df626e8159067a0df411d8a5e90274224409808295af29cc1c490ba9413147c7fc84fb15ad0be60d6891d1182266c5048a23160a01e417c4aa986b6172254cc9eb069e270a53ec2b1003a3ef40b983ea89ab2b6c6668ba1024e344a216c42d10d50e5e1cb84d48dfb1bf466e47918c32192485d873d14321aec24bc49714511616037809f12b10fe659d8790843b00b41fc821c85c716140368b0b05c600b20e0ca7d1552070454c4b1d99562c7229fc4fb0a7d2cee2fb8c24908f191c4234b378b8a2bd61ad863a911b067c446474f833e23a21a8caf506a21d3a54bca9711d12cd66818b6c963b2c2c33b4b0590ce2a5c4604b039f3624a219bc361066d2bee23483a48d3b33dc6a181251b2d00561a38014887b10f434e8b6c874b00a41d24af98c8a28a241fce75107d09467098dcb04a2328257ac9ed14620d3c4e24ae388723fea56ccc031c8e0f0c72244d7967609ca142c4d109ae18a48598284952f067c5174a598a2e2a5a469c95710c10fce1f98f7e8ee7234c268420f8ee604b410780748fff078c409417581061ffc0ba8b1a851b0a340f185f91f6927262348d009193272409644819b520f0c6cf443d919204d465a43bd821e04b41de8c6b001629640b18cc083d3120421e802c836f06dc0f48cf894b3334c1de8cd493e3138427183a88d3b1a745c449c98b66081403a42118422374a216c87b085a21b2493c927179114d668d8d2704a23152299c5330a6a14dc71f45339bda14cc6fc49a39ca61612493cded123f0f0c6f845858b0a161c0378b0a923307dc03a4911979e0f045e94841815e3b4a413c89b074900a60148104901f181407682cb15e91f863028f930562297a3eac2591d491ece1288b488f2700c4017800a8e0f02d40d3405f80be1c1a3bdc5f7124d118653384610bf2142c28684d505b515de1c3857720991d7608a89c288c311842fe470f8d6208b2170c1e31ed60b821cccfcd07322bba35dca010712283a359d00510fd19ee47688968bd317a422d460b901224da13cc06d00d209e22b7c59900da1eca144cfa3056e3e8414486ba893f02e402944638106277a09bcfb9026e127c24986490c3228648048acc826f04dc85b41eb848e07aa1bdc1d70fa904de09b86088567067c473424795c61e4c1cb896a826f414c324813682f70d041594137826e05ec2ad824685b30ab417642b395b2) (q (ReplayFast.packedGroup 6 0x3b7420a81e51d5506a6193907300563b72010c0210202148a011ceb1066d008602d82d5063206a40118021020a3b7475e84670e6601ca0d4c2d305aa0b2c07f8249096a410c44041219b320f245d340ff81fe04845f582d5014a065e04f8a910efa0a8a090c0ff1f260d6c010812100b6008c0fe8019013e06a40cb831901fe3e4c01181fd00b6070c16a81fb08ce1ccc05241fb81fe016c1e287f08387027c0d4835b0042048400c8105032f10f43c340ff832e07ec07f852310861eaa0cbc31903f6148c0cb8349133e016c08084e103f23c7c0e182db1fce01ca16dc1871df201ca0cbc05b049206b4291852b03f603fc30282db003a017c1bf846508be2b840e282f70b2e0e4c2f285dd0bfa168c6858f0702460f341f2857b118e0f0c22d8197107611bc7ec42f780be007477882f71fc60f6217bc05f1de21fa417f883e85b72bec02f41fb81fe0c6416d82f703f609ac203882684d70b2430281dd0bbe263a0fdc2db01fe0bdc4f8805b069210b416f81c3092a07ec039826b1df2061a24ac34900b610b416f81c30a0910b630282cb02023d8a16dc0ff0c0a0bdc21682c91ec610b416482f705a203fc295805b0c0a12540ee8b1505b60f1224ac319080f18142038f28885b03fc29584d905ee016c296842d005607f424a84b5153910b626c81ad0ab20d1c16f90430726070c090843d085a37522acc2a103fe01ca296c31915f63af216dc46504de0b6a295c0ff04c703d413144d98ad615742b38ace882b16f46cb42f781fe0ca478640ff882a136407f82491e2612d414682f712924224495441589b20924789828d09b2092415084b500b6181417b845f12921052291c4b50491136626c850f84922bbc25a44d985aa016c302852f0a5623d42ce85f7054210560e2807284933af418c40ff863207fc75e805b049203fa1cfc4d5087a05443368223041a04945b940ff896a2bbc16a80ff0829092618c81230c0a12d4123851908ca101c17b839f08d202442fe89490a0e140c59e8523003a0924075825f0296398426c8505854201ca26cc1ad110e3b8426c886b087a16f4462819f13e913660d6845b08de2cd426c850f10961414430450f909e179c4ab85058bce07dc0b38c8e89b320b4417883111f220e2237c1ad0b7a1574469445b835a014421e89110b7a15741038957139e2eca1e1c12d087e0f0c08742db90160b6a225cded084637d21cec297128103f61ce80fd0a4d10fe5688d6315a231bc66243f38bfe177a1c7c9ef071e0c0a1f7c8bd14610fae3258a0e8617191455243079476317a181c303061e0c1c42243038616254217fc4d908960bfc7ee846e857f0afc18142ff89b20bfa1ecc4d9087e13d44fd42ff887e1dca094d053026e18640948acc85af16441a1823d07d602141f98069117e2cbc16b83ef0b0d05361fa81530d9217dc0a640df8c320e3c32482ff026e037c0e68619155e3abc4c88edb054e1a442ac8a2881bf0f6406f872086070e2422d40df8c32141417f830301be1902282c5650c32141415d81d7062a3722282c6191d5e012c56a430981e60c22278c5550f950dee17a837a85e70bcc1bd44d7868e26221f9c50f07e5134e05e87de829b2c4c0a68b0e897301ac03784d282eb0ac40ba44b794b62682253c0b314c111b62d7885881fb17dc07e8dd6889710fc26c844b0ced11ae2ce908488970de43b944498ba22cac2f144478492135a221c3490bf2141428389ae87b3422409b439983320f621c7c04b15990df602f83df01e90dde54880a5813e02948288e8300e50c461888b0a8653016c5a04311813e0a8c1bb42f98c5640c2167c509059e17f2170c6051e510b3e7d684c70b1505ee3568c2104ed012e0bd804b11da037e0bd804b05620d0422284f301be0cf47cd849081bf0b84025838f047608f40bd8f930c0a3c1476d8ae10b320c6406f8e9503c640c44868467091908867de844882f7012c15883411f2618140bd89a902b20cf47548a5f08960b042c0876506fa1e7a0bdc38f1db616640bd88ff116905ee0bd8329026e0b3a0bdc38f09b22b8417c81dd065204dc0bd804b0632299c1888221035a15a46c98a9710f90e3e0bd838f00960d04158839888830a5c6574399863226d21c7c17b0f560be2194c17b00960ac41a08605071e3ef42c9815b16120ca43fc438f871e163476d438f82f60be4250832980960ac41a08f930c0a08fc58588950b1105ee0bd85951db505ee02582f90682078c1948cc9063205ea194c04b056218147c982f90436140c2fe42cf84420b3a188c2b11f26181407f87a885f30ca402542e19396012a16ec2590bc901362ca8fd68097013402582c31db50b6e7488f9085af171c05442358c0a07741648a5e809b012c02684dd09710136025867b05ae08d416e82db096e013418c813704422a3455b8a7312720e240ea8e391b8e226c1d342db85b6012a16ec04b0c0a13741a48b3a85b70d2408087ab071d08d611a82d7078e04da16bc04b09ba0c640f582d7046a3b6c58d867b0b7508d6025831903d613741a487550cf608d216bc04b069213743028b3b026d091e4a382470882110c1648948859f013416b4235896e01341108ac906320a8449c82991c3d012e44b804a83831d2c6ac416b8bf208d2025c04b100e3b6a025c1c1009604dc4e1404b809607041678237026e) (ReplayFast.packedGroup 6 0x134c33a811d179203242688dde80ff01fc6f8841b026a2f240648ddf050209f46f48ddb097e1c543818667010237bc1b9840107cd02066f880ab0afe06cc5b48dad03763a9404d824b0666131404041b387fa10143f783751bd504d60c78df108361204055811d0e2e1cd40d98434823b013c0ce84810cbe113440e407f9bf201fc6ef80c91792032c6bc8047090237c408e84250ed21c5c389865f043e1cc440e85b109da1e5c09a847308bd109603f8ddf019635e40c780c9179237c420d85ab0b5a087c39a84ea843f120437c865f084a1c4440e84731a5604d422f411d9af237e40308df10902134c05fc5d51bed01fe03080471be2106c24080ab164e0a3c14185d7017e134c38a87131af2199c338811d0efe031c45581991bd2359c5e4821f1a5600bc6f780e100fe10147f58deb088a3a4452d44d18bb237da266c0c501820822262c1631acd12d62408df1015610bc2008c8b018a12d46ef44c380821c5c389865f008a000c02944bf890237c425ac7b11bed087e5e4802f0082377c0308df1083612040558401094e10bc125824f0e2622ac6ed877f023a087c6b383331bd10f4e1e98df6892b11bc6f74481876a016c493446f82c6132c6b344679ece34aa232c797026a121c22f407f80fe01f4127815f2002376a22fcf6719cd116e6b387bd1a5511662438d2a889b35e45e48797026a3c14673442d88862a02211c5c5101a2bd205bc7130d4202dc0d3829b1cd110562ff8764880f0d247e443dd912235621ecc34b02b20ac43e887e087af2c0c248439386b20e4c03942a3854621ea1aac6010bbd0cbe2fc8355065e206210ec15b04390f46356807287931c942f440eb8bee17e407543c1835a020c1ad406580ca3dc2089c11307a20f241e08baa87a336741eb8ba8879b39c436f43c583da2c941cec39d12fa075c47e439d92fa250a0f4c02514ae07a21c9cf210b950cfe30f804a85ff008430f4265953228ba10cc39d146e0a6448b400f801e3f520f8c79300a5044e2408bae801f044c00784cd0c0207c47c7905904a21ff20f8c00f098a1d52089c5950f6d003e2ca82ff0a520bfc3fe8595144a044c0378601043218b47c781f108521fbc26882b3043611341a885fb001e1f344a58315061a099217fc595144a17dc2818905050909965f98de9042638da10cc887085201bc59588870b2a289430086b9098601bc13282191dd109960378601167d07c626584c7097e07c42ca87550bba416403787fd06ea086413242b3917e0cfa132c265084e044c27b8a6d0f4e2b3212bc257056630641068bce8567088c1058e0284af38a45f782131bc509462fe8e9102af039c52d414192f6050411182131bc105065f6820d1795044e2ca8fd70b2a28941fd8905085218fa06dc3471d7d025e0238067083e19d201fc03f012e0c62057cc951c1a044a01fc38f0d5a326c05780db1c661ab464d8ed51c5e101402d83b51d0638dc71880c908320db470e85d903f21c5c37c86f1075e00fc2988a9b1d9a370a06dce35027204bc6778f051a79025e30f85ff05fe14c404b8ed100b6050406d83dd1c8a41cc2a483930bee092c79441419daa3af206dced120e63af474180a3013e3b442ff8549211617dc44e8d411e5222d41e282c702ad025e75e82c7012e05041598ed501b6145c17f88fb140e0c4c1a4825681b734fc0928cf4812f3af416382ff05663b5447d80190a621ab46108a57079a1524284850d113a036c04b8250879b23ec29886ad1d620946138811304a224cc28b82171c45094664a82511c2e385452c8c90878b0a8c2b08a0685670bfc29886ad194637446108e2504a60acc72283938d5a328c76a8e4713fa390a17fc2ff184207fc1c983c51b7e081c6f043c5841a085c6d743939bf637441008e2485ff0bfc189819d06921ab416a906a828333840928d228227373c6dc8dcd190e348c6e58141192a044a17fc313033a3af476a82c705fe1a7416a8c211ba23894100832783fe37ea17fc2db00b6155c2aa82a3140e0bde2ca895a85b7255c51442c7824612bc02d42b39c9204e40978cf71e0a350a151c2b3145909ae6c3820d1af509a67e581fb803a012c30f8257068e0be413486ad0c56421459b8245058e0d2430282a30bfa07ec13582451d7a2b6c0d682a1141224dc04a81f303aa1bf40928d71041a35ba151c6ad166e0914226815d04d628240d6893703aa16cc473426b854209ac325891484d702542b08a0884d3095c1a382a100960d2400e8ebd035a2b6c21e84d50446085c5ce8b71024a2d7212bca5705bd048609083bb07a22ea2123c5a108b1089620b83ff0ee107e61db872c83871a0437a847f084608945bc41bf806a014c17780b51af906a6302848a81ff21fc019c64510b9008618c80ff0042070c0df82470a0200cc0d441bf80420c640e180ff0a4607e45f5825704d6079c7a181bf0a91095e6eb85f7006507e652b81f8849309a415041e5870e303a0e1c31901fe070c16880330bee1404285852303ca0e8c4d882e083cb008428740338ef600ca0e1c249004203fc302852300b6070c193907308be01ea0e1c5230492008407f8a5715de117c16f81c303c907ee2a18af483cb0d1c150860500f601ca0e1c2df0c5618142fe850d038600748188edd06ba06b41a8841515b2159c50341c3803a03d412b835d035a))) (q (ReplayFast.packedGroup 6 0xe027819d0899000603f8003000e359c0d98c8b02ca339c000881502be17e45938582800f000c0af8df1000237d420d807f01ce26fc0ae8de9066a066c6ed80071916030406280c31792377c6bc882106ca1a9c2268706800f01fc001815f137e37a4073815d066a376c0008df5033637c420d80ab000e377c06580c91af22f24020811d0f81001e03f800302be039c0ae83351bb626fc6f4885b000237d40cd828f049e001c5e480c71af2059c0818ce6800f37c40008df5083601fc2fc85fb01562c9c0278041005e09d43ba88ab1bde10141288dea800704cc0018c8b1be200046fa841b00fe1204055819d031e038c69580071bd600e4274873b0d52068c3cb812f023500e6000878c800f10143a18a76800701fc07180c31af203040558d2b0f2e1b94352865f0269000603f84810006026c6bc80dd000237ac0038bc9027206fc32d868f0126359c01c803b0101024e0008deb0902026c0038139179206fc32d86eb1be2132c0a1403b800237ac240809b000e04e45e481bf0cb61bac6bc8df108de050a003c007013635e403f80c1191600ec0b181671ace339c0818378807700046f58df10182322c003807f0006026c6bc80dd14ee1994347803b105226fc6958aeb1acd00ee6f880c1191600046f58a770cd61a9c0648ddf000e01fc001809b1af203742fc80ab164e37a41b288b7034203946958115113d00e6414814f01ae34aa003c15f000237ac6f88007179204e47c18080800f057c0008deb00fe000c04d8d7901ba12046f880ab019203046ef8c8b080a29dc335866f0d4e1c6c40f8df9079a37a41b281a48003024c5e4811b01262f240608c8b0192377c03f8003013635e406e84811be202ac01c815f02c611bc6b38def00760de420b84a7063a0cd400080070d7a376a01cc10701262f240608c8b00fe000c04d8d7901ba37c475c86a90e36028c01c83751bda37bc20089ac814737c4083809b1af201fc00180dd1d721a8c33380931792030464580c91bbe02ac7b2807d014610041ba8dee81bb062c4148d2a80730304645807f0bf6027c5938039006e36b467380dd0091041e04d8d79000601fc2fc8b27025e03946954093813635e40278139037a34ac0c580931be604d433086630d4e1c6c7aa81571bde11bc08341579be2105c25a4093813635e40de8d2b0316013c09c804100fe37c40558ded0832087c0628ddf04a6197c4ae8ddb038e024c03380631bde055c6b34093809e026c6bc8ded043e03146ef8041037a34ac0c58df1083204e4129865f000609046f4801b012637e2129c04f02690906027809b1af237b410f80c51bbe37c420c813900821f1432d8134837b000c414807e8273026c001807f0bf22c9c0728796814701fc04f824b04a6093c6d68ddb037a22fc120403b80fe17e42fd8b270496093c09c40039be211cc0018deb014600ec5e482ef0cb60a0637a87f51bd9050e6fe8dee8147028c01dcded000637ac0608c8b007637c420284730fea1bdc381866707cd028e03f80a301c7038c08f40a388e6000c6f58df1179237b43fa86f70cce028c3cb8b231916101426640039be202dc001413995be376a09acbc909022074083c333191502762ad84a8800711cc03f8df1000602746f984871bda34ac0838ed51792345474b87b51ace0cc4279835e820f3b5403f8bc9024e339c06e8469020e0ac41ad409d892601fc2fd848d00fe17ec07189a68007028c04f80031af2031c09a40039bd202745e4800302373b546f94003813a2f240648ddf06ca0a040c680031916046c09c812f19ce3c14695411b80c21e2c420409d831a000c645806108e601fc2408df101560104017827d1be6050c23288030cb6198434086710d4e216c1a980771eaa046c6b3815f1a560cd47cc4003890237c405580c1018a030c5e48ddf1af20d940c6827d1be61194001809c84fb09f46f6446582863c9c40140b7883237b204ec143008206343e280b680ff01fc040c1b3191501fe04f80a300fe35e45968ddf013a0202212c4171bdd01fe04e8bc9005e11946f9807f090237c440181430cba198433186670d4e1c6c03b8d67092a10042124495890237c4055807d085e105c24a409d9bda03046458061018e35e40648ddf08ca37cc03f8df10156027c59384d11bd6134c1fe84011bde131c73a84cb1ace058c0c4809d029e0334586409d8832011c34c86950d1e1c6c04e86a102760a540d244d39be210640638d790182322c2328df300fe12044d687170e2a1be438186670c9e339c1f38009075a119e239847b08cd0f9e0608c8b018e0f9c6bc44d1818e35e40608c8b090237c40558405007626b438b87150df21bc43338d8d07160ee403e8d2b089e339c0af8e7e88cb01fc6f880ab1bda06cc64584650192031c6ef8d7909a237ac202803b1bee17640fc87150e06199c1f344d19daa1192266c02f01561de403e44bf88e61fd2232c09f014601fc6f681b3043e35e409acb2d0269087e6458bc91be2106424080ab033a047410f86a50e2e10bc03b840108bf359c212c4cb1bdd0f9e055807d0f1e125209ac13517910cce062820884fb11cc24380051a55087e6bc8465179106ce0608bc9018a04d66ef82231bed01fe6fa8ded099a322c03f81339af2026e0658ddf018e02060998bc880ff01840238df108361204055818f00fe) (q (ReplayFast.packedGroup 6 0xd40028ce7000637b481e81f10cb61bd43408f690132112c50f845880af00146738093002637ac0028ce700063fac69580cf099637d46f6844b16f211fc34386ff1ed201561dd8df6802700d40028ce70006015464580b71bda37c400980b302ce05946bc8d671d022f2449381f10cb63fac69581c3010101561ba800519ce000c00080cd0816022c0af8057179200c402c83b51be202e4029865d0cfa01541d3844f01f2018606780d11a563fac6b340558002102c045808d03be296c03084dd00a90186000840b0116109c34f40558002102c046808b06ea01541fd40598002102c045808d06ea0e84573855080af000402b803580c2322c02c8df51be6001467380011bda11dc01a808b07fa102c6f88deb0fea1bb41dc403580b237d46f98ded08ee112c0028ce7006a359c068815f13a50166000824c80ab0d2c593880a806f0d2c405403580de000402c8df100c2322c6f983e5000600d401b81711af2063c05e81a30d521c6c1e9876900aa031e03780c6806f00d40308c8b1be200dc6f9800519ce397c2058deb08e2114c468403580c2322c6f880371be6106c0af8e5f07fa102c6f583cb019610bc01a8716819737c40af8037017a3a1c6bc4037979202e401b406180c202766bc809b800a339c0b3801280c3001467380610127359c0b2801280c301f40308081899637d203ec081002500d637c803480c32f24056803680ab37bc214809a806f2f246f98df107aa001467380030062014c32d873108361e946f684770c86139a01ac7051bd9004e02a8ded002637cc01a806f000200dc23b80599bea109c05440379be237dc01b85d91842377a01bcdf11bda10640098df307a602cc00184350e2e1c0404e4035802637cc6f8800519ce00dc00180011bde100401a8bc91e82001467380371be237bc20080b300fa19bc38d8417085d00d61ea80348027004c02acbc9124e030402a8df080273b546f88deb019637c46f58a770cd219fc37c8003000a339c01b801308a2016407b8ded14ee19a437886f90cca1014030804701260db43fa8017071a193430981d10a9e0aac7754059800a339c06780d11a56359c7f584bf1bd9004e53b86690cfe02cc01b8059002603e2049c419080a0edc04940cd8002102c6f8808b019a37d420d8df508e6001467380030d3e0e6408f8d2a819b00042058375011601bc1fb8904816f11cc0378003000202dc1da83db1bda2f246f88df7103a106432d86f5075a0ec40098533019a10a47b98d2a816f37c405b8007179102de05b806f0002035c21480a881af37b420c84730006001467380370166014c32d86f5076214cc6fb40cd8006345474b80c380022de405fc24d1be902de6f683bf0236249a051c2ef0f02089204dc0bf1bf101de1fe840b084a10ba02ac0ad0006207403b86611bea1a9c5724035903a02b47c04009943a155450d40059be23c1469580b7000a37cc4bc8009000237b401a8191160e359a01ac0051be637c406183b500063a6c01a865b0072127c5e44009800a37cc6f880c3076a000c0008d79001201546f68df71a5611ec20c818b006a1c4c09d87b10ba6293c6ef40358dea1a041d68013023100266f88d79006a37d404d8deb000a37cc06183b51792028c00480cd1915002605e8003000201a4772808b07fa102c6f78417085e1c5c38a865f0e06200c78480091b5a0fa41308b1f2075028e5e48df11af200d46fa80c3076a057c03b80a3191501de05e8003103a197433086670d4e3fd403b845e8147057c5e480051be637c400181731ace062475c86a71bda119c68a4035800a37cc6f880c3076a000c000841b006a057c06b8d2b00aa2f2405c80a31af234ec35286a90cbe1c6c40e8f09085e322c6d683fd15a6082206bc0051be611e408684e50006035a01ac0051be6139401a80031cfe34ac23c80d7891e21c2066c03500060dc426288348193063c05e80030e2e1c64261865f0d4e2074784870719160a446d680891bbd026e01d800506fe030c02783e28037000400d807f963e37e2017cbc90006197c40e8c8b04123bec10140059be20004017807f000a37ac6bc80bd01860ed400182ef0cc61c6c04d80cd019217bc6fa40cd80020ff4202808b1915032601a827d14fd026e00180051bd60bbc33086a71af202f40af8f83191605cc6b38189034500166bc80bd0186000c1ed8bc91bda026c0af80051a5603647858df5031e068c3538d1508e63d9a002c0c31bda0f6c5e480350009026e0618ded07b62f246bc8035020a03646958005800a11cc53f402f9be2030c1da8001019237ac1ed81ab1bee00646f88bc90172000c0af817702de322c6b3802f103a196c32e868f0cce01f47fa83fd1bde0dd4830896b1d9e026c0668d2b0322053a064c0c91d0a2f22064c1ad0006057c0bb80c88187187c06140c99f06322a061c0c3006a12ea061cdf3006a188418240359bee00d400186210ab621f201acdf1089e00042348deb01920ff403f80cb000600d406182ee81970edc6f640c99be2000c43684691bd600042028c8b09de022c6bc815f02e6359c03f8189017a000c77782ee818f000405440c39bda1974377838a8007000c060cd79014700040d7409b81b23b3a049c0b30c2201f2040c15f1d0d01fe7418bc880b310143794003800600ee5e4803980023a0a003c00100b1) (ReplayFast.packedGroup 6 0xc677c8fd4805b0e8c25883a6802f00b449283eb1516166401a803d150a283c4d5802d124a2a1c01886d30d8e0bcc00b4031950e00f454283eb1516283c4d5802d124a010400bc965002e00c2020c02d124a2a1c41189df0aaa0bec15381d712d201143d18a89069a2a3c1978da2807b010400b83eb007a2a2a022ca8714661ce2020c3eb151600b449285991356283c17d9085146607fc0008313217600b44928ebd11ea283c3ff886f1daa23440d6819f0b7a35fa01eca0f005a24942cc90310a99005e50789ab05f63b345198001150e00b4492831303c62a142aa803d2176187400b403d950e2a142aa886f149a00ee02d805117ad00d681890b4805b283c4d5802d13be0ab401d8a850c962a2c2a68fe3151213f401a83208077153447989ab005a277c1568fe3197a221c5448a870b4613fc190402da176192c54589ab04960a5c01d8595005a15347f1903103fe020c5198de711a23afc6bf819f10dd00b63258a8b007616542a6802d206229342ae8a868077192c5458a850076159c526802d216900ee54281d50c962a2c14b89ab049600ec543803d0e92332c85a8fe3151100f60ea864b15160a5c4d582fb04961ba435a86c30d9e089c12a882b03de08bc4b28d47211e020c437834d02fa234201dc961111100b630e8fe3150600b454385bf10aa1d8409189ab141e2994492886f1512045401c846311a206b40cf80790bc6023c628403990021b6c404402d9fc600e4542859511fe1a5c53287fb005a24945958fd4807314c4437861d150626ac09181ff0aaa28cc6de403189f6155401889df141e42d44d582fb069e04fc01ac5a315e900c63028a0f006229f432587d9151500c62aa853111a2283c0ff89ab10de06b4519819f1afd00be16b8a7d0ff100b630e8a830b2a0ff4125886f003642d412f89ab03fe048c08a8a331a5e283c14b8d291e0e34c42008c5480371654119401790de2a0c4d58013822a001e0918d32800b0b840f6400384d6365a000c0c100060004003818f1be2026c05e8c8b00260ff4045815f0346001435240138136322c00b80130082015a009c0071be202f40098def0842063c03380030036011432a86a11e91006e0168d2b0036001600b809b1916001482e8926800b197c6f880bd000a339c001803913f22f2200dc09b1916006c6f58069000e37c405e818f09ca004c6f7800519ce000c00086a50e2e068c0d38e8902be058414a8ee5147e359c6ef825d04ce038425b81cb099d00b60038df1017a063c001802f005a1a0c3528f48805b001467380cf000e000c016402f800a339c06780071be202f40098def0842000c21987170d0600b65bc8dec8037005c04d8c8b1be2004c6f780030146015a00bcded076a026c64580071be202f40c780131bde000c0008373005a37ac00d8df308ee2ba437d86f90d4e005a016c0131bde37c400180a30075006e1da809b1916001c6f880bd031e000c00083db005e1a9400bc717002e068a003c0131bde001c20f8dec802f057c03b808a800f001c6f98df5002637bc0028ce7000600046f8809b017a322c0348b1f1bf2005c5e4803101460f5440187a51bd6196c33185d70d6e1c6c6ef8077011a400c569824b1bb636b40da8238802f001c6f98df1000237d404d8c8b00d22c7c6fc80171bda004c6f783731bee17547f686f90e2e04ea00bc3b520b9001e0038ded002e01546f54017800e37b476a891f1791001e001800519ce37d40038bc9006202d402986630e36196c32f8ded1be2026c64580171a56062c00d40179bea00f404d8c8b00d237c400b803514a637b40098def083e0dcc001800519ce001c5e48031016a014c32d86f5075e184c331871b0cbe011c249806700022c9c00d818901ba359c0708b1f1bf209bc29c802d0362193406980d51d3a10ea00dc069002637bc20f83730dea0ebc0238067000219c400d80a91bbe10ac6fc80650b56376c0388430800f005c0034057a0ba2f2201ec0131bde37b420f8373002e37ac02b871500b20ebc02380671be202f41ff87c7007a19cc0c4818b08b500f62e98531000a339c01e80131bde16ac6fc842b0b96173c2b680f50a2a0dba02cc6f700af004c6f780571be100d66f680131bde001401a8ce6802f016400b403588e6121c6c580351a5501661da80131bde37b41b9841f000a339c001800107b637c45e48df7017a00c402980190cb61bd41d78b1f0a65005e6f580131bde37c41ff80bd1bda37dc00b81f90e2a015e3818dfc802f006400085d500fd004e0098c8b002e0272009c0c707da004a01ace990ec5004e0098bc91746397c01a8017000a132c26e8180802737c40098deb006a005c6bc800519ce000c177865b0d1e132c6b380d1031205840a74035802e35e46f880bd002637ac0018df5031e00d40d181a702be397c5e483cf01921fda01ac003002637ac352865f00b1005e6f88ded0006004c6f5803917920bbc331871b0cb61bd432f80b90082015c01a8c8b0002005c0308d2b1fd6359c031807d032a02fa03ec419002637ac03780010cea02a42148df900ca16ac1418ddb03f2377c038c3fd2005018602b80610006004c6f5803917920bbc32d868101850186002806119cd015e0098deb0006015c32d805985de00ea02bc47300260a046f5403580fa015c0388bc9015a2f2423980131bd6)))) (q (q (ReplayFast.packedGroup 6 0x159c5038120814310f441a409d8b2a078429380eb167a1efc21e87848137012c19f805b05920b5443580f51d7a16540f08adb087a149c07587be8133283418f8a1a812718244e1408d90ba213c17d81f7026e21f443c88750c8a21fc046883d102207dc29881ff00020c4c1a3855509fe166404785a30082257c107874d0ea60a3c3ab86b50456381c0518570811f18ec1ad85ff04b60caa046c555052e07541ee40858c52020647f85ea80ff075c16282e507921b3203bc1d719c501c62a38eb1059d01be280860103be07a42ba40699d82201401081ea80cf406c01040638c8a2b02030c34f1365016636289c280770ed42ae803a80af2abc4a58976806334e45f8812719d9001e4e690cb00d2015c018894f00b2187433c801b1d8e27844f389e310ae005c00381d701e610e415f89dc80af01644f280690c3a00c44a7806900fe215a018c9cd00b20e3c4c2803113c619244f590cd0c3a001c4f089dd0c2e015c4f28ebd0cf23b1c24989e710ae005c3b5807709fa04541c484390e461c743a286d10e52147c241820709ca0b9c827835080af433400389dd00b218744f0853109f6155402b80170f76126442b403180d2018c030890b052e261402c87c900de18744f289e10aae07dc4f481ff10ae04542ca861d217a048c01888ff1a52343c1ad87cd06ce2bca031c98500b2192432590bd13d627a465e861d03fe048c166406180b216740f183470ffe077c8448693088d01661c7806900e2019c866805913ca23dc03088a280b327642ae8531219a016442b806713b20144031805b00c22f0202cd0cd039a02144a780590102019c2ca807106aa284a042c059039a019c3e484431502433202cc1cd139a019c02c8595219501664588059139a01c400b89d9010a0dfc42b80f100a2229c319405980e2005c02c89d8810b14bc033408183a6242a038c069219a019c2ca823300ad019e03489d913c601c44a78067139a020485e838f10ae159c028807d1216167c81890ca810327644f18071129e019c1c789cd13ca13ec2a981d710ae014403e890b07e622c445380ef05ca0e1c6b080170d12406c0a4849d13c101f60eb8297057a1c3a033c8df13d627644f189dd070a01c44a7807d139a0e3c2b381d70a421d2435a86cf058a215c02880f3045a005c14d829709c2019c4f4407d80e222c44ec89e313ba0e144a7838f0ace075c29087490d9e0b14077885680e327644f18567139a215c187805100d226140408017070e128c866800713ba115403e86b113ce01c42c689e503ee0104442822a80ff261417a81f70c2a14c43f389e1022a0bb43698e5d00ae005a032c6d10e7d015e4f289851d8e406c4ec89e1075607fc3d740078b2e273400390311099001e4c2812913d6015c4ec861d13c2215c08a89e503fe07dc2aa800680af01fc4a7812913d60ed44e680851216075402b82ff20360192042c07f046e253a040d01b05fd01fe4c2812913d61f9c17a808113b2159c03f40818c3a3b1c4f080170e16215a03fc9851fa2279c7f190bc80fb1d34369898500ee279430a81f70a7e168c4e6898513ca07dc17d864513da18ec1a682e712de215c08a89e080ef15b409b89eb09fa005c75e849300ca1eec4ec861d13c101c64e68679219501be4e6801b219501a64e6864913d5019e3ed890a80cb187c28a83b510ae17fc00b84a300ca3af400b838710ae019c028856717823b546e94067802e0e1c249838f10ae019c4a787e70e19019e00b83870926215c028856703aa242c03381fb084603b42bb89e680cf0d441ae8e431daa300a032c9d913c6005c1c3838f10ae073402d80a1129e0b2402885671ec6303a031c9e510ae27844ec805b1dad018630e89d910ae014402d898500362794766865880b3128c42b4057930a279427d855d00ae1d044eb892d1ab214744ee890b070e04a41a3801706c627aa02bc2fb0aba07dc358822900a2215a029c4b1159a016402984b100962b5402b81cd15761e6a02bc4b100ae2a5c1c7804b15aa12ac24988e901de0b14366865700ca0512029ccab00b2014c1a2880500c212c403140658eba2a8a031c04b062e0e3c0f6835b04ca370a030c059100a32ac02984b100960e7202cc4b11db5015e7dc84b110f9014e2ca80fc808b12c418c89f6808313c43a58110807b320c63e847f18a100d626d85970082011401e805302d20fc426580350106015c3b08ee10565015e2cb84db0b0901561ce8dc8808b136c1fc8709094a0872020c4db0b2e00f41fa80450081014e302907a808b0cb4265862f0c0a05a2020c597006a00f41fa82430392071c1f884db0082131c02285970bba18dc19c86270bf9011601a803d07ea165c12183ed184e072401a8d510a91010614281690be641ea01ec597182e00d42cb803d16223b942cb803d09b618bc0628e6c807b165c60b85f3058200d426d85971e2e256201ac59709b60d0c01e862f003e00d413d8273010a276c2f04035806a165c26d83430c5e1d5411b803d0082098460b4041803e0d0c2b7859704ee021458f85e0806b00f41a1859709b6132c1f680410c5e0d0c2fa801f067a2cc40428034808300f41f684cb00de0d0c2cb82b9067a2cc4595808504f6136c3aa82371d4100f626d84b9007a136c1a18597214a133a01ec14d046e05a201ac3430b2e09dc3f6823b14b5) (q (ReplayFast.packedGroup 6 0x20a035c065008a17dc025806b0c0a160c3bd826880cb01940258fcb1f260ac400286050bfa01ec19f80750c3a048c04682d50ca606b40478c2100d20a8c4788a070536229446c856112cd023e0d68fcb15da0a8c4788a07114a23642b081151a4a0bf4699408d8096019430282b100ea18740918f93147a22a2042c07911ce2b0c3d68a7080f315844b14075808a012c30282b100d601c202fcf6300bd01c67b1832880d73e4c15883410c0a12b4258802108c101967e582b1008a124c002804b0c0a187c2808fb70bfa020c21b863d069a0194030801680cb0c3c325893711ce0a8c14b80f10dce0da2023c60500e1011675e804a807b192c55e403b802e0d3c504864b14e22af43ca80650fc900e611a815b062100d66ac87490d6a089c0fb8898805b181408f8f9b04421282004cab111c224644dd400580120014025833f1d7a018401682f90b7e246c5fd402d806a39b419f8035009600f431588ff00760ed475e834115b6011c7f1824505a618b40ff8009035a00b400285d315220d6c2b185dd0f9a168c7d283df06fe01141fe841107ca132c40b819300722bb45038859015a3f62022c03d0096011c548833f006a18ac47f87cd07be00ec75e834115b63f8c12282d303fe018400481ad005a00147a5815d1192011441a403d867e00d431687f3004100d601a803b808e00240488f07214d00d602580350c0a18bc0048005067e3af4030891b008e3f8c01d82b1053a007201dc1ff001206b40238fe3005a0014122803d00d2012404a803b05b50126024883c80d301a40358d77042e35fa035c2070402363a034cd711ade08346ba40358c52011c0258009000a01a401a861d024623fc0ff81ad005a01ac16f82b502ba179454887cd15da232405680a080d700b402584db0c5201a419f8ebd00c21814165815509160f7a01ac04b067e3af4030802d0012001400e8155005200d42af4069800a0cfc0108069003a3c143dc4069805a03d4025833f0c523af40308009035a2b6c2b184c10bca39f402f8113074a281c1e185670141018676384ad0041011e0258005068e166413c808f0b861a6a01dc555140d00b67ea802d068e00142ca8279110e170c595402d80963af400285950a5e3b5447b81ff1502141c2fc84f9001206b47d382431faa0a3c54888871672168c062802d15b600ec5768859008a001c41e82310ae61d7c3618a951bba081c1028be8808b2bb416d843d00c2081c29b8213177100ee2ca852f150217e4283802d1daa124c27c88f71f4e0e5c034869301da14bc1bf81ad15da216403582db008a00ec023892080d7001c437806b08b901a62ca852f1daa0dfc2498a8109f223dc7d389c90c3a01a443c800710e221bc756806b8e461d6c2b98231107901a60d68aed008a01860238049911a2452023c53502562f143d98bb0808b0b6c0fb8991033e3aca016c341003a0cf4005c39706e10026002800b001210b447b8376801300b400583490586001402586050c52163475e8493008a020c023824515b600f402d8ba31daa178c30e85bf00920b7c0768e8503060d6c2b1814b0992132c2fe84f9008601840348009022a26544c9898b131a155418f4009801202644ff406983e61a14487406180c201a404a81f3022a26ec2aa89bc80d301a408a890280d31a14491406180c2240448488f9125d01860578061000d012600582c317460d2419f82cb1d0a061a022c04500d1011e002803d00e6201c0ff403d8bb62bd2016c3491c96012a005c04b06921664725400580160cfc002867b00410016016833f05aa002c16182d11fc600f44ad86290b32020c0c2856309920012021c08d10ed00f617b802d80160b0c19f82c905a2012c302826f1d7a2554016400b80960cfc00580110c0a0b446d84039887e043c096807518d2106405c89f280231814164826f05a23af401681e303c2149424486290bca2a4452f400b835a002c35680890022429c4ad85990121004602f8fd501e9002e005801112b616642ca84a102ba002c035801112b6166402584f51d7a124c7f1861d1d8e0cfc7cd82d5039a181418e8ed102b600d405482e30156226c75283fb07be308402481e7086e151426481b1010a026c01e8a07007206dc342812510e21f4c4374039807221b201ec03d0d0a100c04e804319fa01e40cc8a15008e362435e8d80807b29a4491803d195e093c6c18d8508fe344204ecc7b19020ffc63f409b8b32187442c887901362a9c49f8a7900f200f204dc017153e24d40b68a6e810b16640258fe30c3a026c04288e48137281c46d88bb0882223a042c04b1d7a3b1c24980a3002e244c4664039833e2802008c33f1f361ee4010400b80160cfc16882c91f260cf47548fe304860214570400b80960cfc04d8ebd15b63f8c30e8ec7076a0b542e98605057602747688c2112b60c9485385e31faa16642bc80ab06b616fc79488170ac6064c263800b002202c472c898315fe00e2058cd9b1a9233fc6b68e19194a02c47134011815a02cc6c08d8918f6357c0088d94816739640238039914220cc45988cb115e00e44674047808e1442056ca07014715544714047880a0ffc64b820d1919002e21f800b021e01d4634804706da106414586751e361be457f8607075d02761ef809b867e0b54025805b01360ef475e833f05920b5456d809d0142) (ReplayFast.packedGroup 6 0x1429e8acd21763b6c35d8855092d001606f802d0c32001429e402f805e192450c402f8c3200bc56640238562008a017c1370c32212476d402d8c322b3430c8edb0006015c0ed8619061a04dc2c68093054e19243489031145100ae079887e805314dc71d402786e6107c1d9401d80060c4a00cc0b501762fc200ac1ff06b1004e08586ad1d0a2aca004cea10b6900164028eda8007012c00a81ff0012000c0228005145a289c42e8991145201d418081f70002018400b801901ea18740098a18803301441c3893c802b002400180450926001402586051f9628b45138561002a0cfc0308547002e28ac27e8019039a0b2465d873f0e8e1c9400e8a19095e03d47b1805b00a2079200ec005145a15844c8804b0c2e10e43dd8c5f0ca2280445c82ad082a433200cc04b0a8e28ac4c88301000a28b4513856104d203b416982cb1e0a15dc07a861d1432045421c8d331a4a115c1028689028d0056025861f1d6207bc0258991060200145168a270ac21f5c24980611da2005c13480ed05a60b2c7828047145613f42bb80f50c3a286408a8617087240646928d370fc6115c391871d03b207540e783810d121b4c395875b0ca205140a382e7090a0ab415780b5031a0a1c29d82888013000c0228493009621744c883010012187c2808061002e00540f78ed11dba23ec134802b004e203c30e88130e3a286400386d1022a185c16c4015a0e600260048003000a07fc51689911452155c0fb80391bce0a6448a4009800a00247db82a08013000c022800503fe0a840f18a29054228b483b90891daa28ac2d283928007001400e800300120a8479081e306b611ac31d90890b950026001801d008a00140258adb001207fc00a861f0072012400c807305aa135446a4019800a3b5440d8aa8802b002400e8003000a18140d683491552163c80a40098096011400e8003000e124c30f8061002e41cc0258005078e3edc280861f1da209a4407871d0c963c3c36c860b1381000e00e8007008a124c002804b0c0a0cfc0308adb002e00540e682c911aa00b40148ed1001230841ad8019008e1dec41b8f29000608dc1a7808513750066025833f002a00740228adb000a001c03088d5005a00a4004835b18423b5476882f11552103c00c803b11dd006636b8075069e0a8c00140099da20b5416880050c0a10f400c839f0542092404485630c5e130401780750012155455e402f85aa05ac11a402d800a00740038045067e005446a82d515b639ec742835b1da205041a789c113760a6c2b080308053012c19f801505aa001400e804500c2235416482d115b6181401486ad005a18bc13682491e860e7a016c4e303520df2014c2d505a241aa00ac02d002a00a43568e85006a00b40ff801500523a140178069000a20da01ac34920d500be0028a4e805307fc00280731cf60a84576834712fe41ac41b401580960cfc02280610c0a0b2c038833f05960b4c025802d03fe0114030801d000a181400a80fb00521ab47428c21014a158c55490151ab6132458640298c0a01cc15085df03520f7a00ac33f005a1814025804505a6018448d8029002a144c2c14015835a00b40ff8005002a20dc5764015835a0cfc01681ff000a1ab46108069002a255c5038049006900b6025833f003a001c7e58269005a013c7428c2100b63a0c30e809f06b600bc2a480690ca623c401f834f114900b619f804b04d23f2c0228061002e00740038493000a00b407a861d00862bd42a1880f0e3a1b4432589c110022a82021c04500960cfc00e802d01ea187413482cb05a62b6c0028605011e01cc0cb80fb1cf622a42b1897f099212f40c1402f809609a40768fcb008a018400b82f1003a124c0028af50a86203c393868d028e192c20e89c0805b012c13482cb008a018430283b500bd0076025861f00ca07fc002801d005e01ac0168e7b149e010c3ff81e3072621cc5764043808a0ac40258005005a293c017806106fa08dc0d4402d80d60a6c017824b00ca0014025801d0b9201140ff831d0072010c03a802d1daa1ab41638e851c5a389c64c8d391b1e3d84092819f0cca33b434782d51fe609c47f48d68805b07fc03982d5005a00c203ac5570ac22ac2016c2b1005a048a035c02f00ca07fc002807900d6001403281ff008a012c0178abd138207dc03c8075003a2b0c43d8061002e17241a6855501063b547428dff1afe0e24151841514e1020e1788073042a2f5c16a8cbb19d61cfc09386d105cd01e60328005157a27040fb887b005e007402281ff1cf63c8452787670d5601e455a85551a6635fc0958bd680f31ffc0f182a315d901d66f3855500d72ad401cc4d703c60f42017c065000a00742e481ff0542020c02483c10c962af44e082a31d8500767c982b10c0a00742819089043617f200ec06503fe001400e802f13762ad455881f70536155c6f38e7b1afe101c503402f86820ac400e833d1f2600140358039005d01ae03281ff000a0a84024803d0aaa379c0fb88ee803b01940ff8005047a0a8400e81ad00d6012401a8abd12ae01e2024c29b052e24da01ac555035a001415082f11b1e0a8c02481d5006901ae0d682a113762ac450382191d850076002823d008a01947c98493003a040407d80171616203c39187451412192c433401d847e0072032c2b1008e01942fb806b07b2))) (q (q (ReplayFast.packedGroup 6 0x17a016c6450b5228b401586450b5e18c40008029143201a44318a35022a13ec0fb8555005a0ac41a08023160634ca016c63113a20094156802c80d3168c2c685dc805b183401686d30daa1db43a885410052286423e843908ea014c00b8d531ece3f32026c38f00990026004807880cf0e3c3b74065871e18ca016c38f05d1009e013854a802305440088127044600b202ccf230b81014e0298016808f1374023403d800a00f2027c01d1e1900d600b8013009e280a000c001006901261638034808f1f6c01a4043826200d201fc4af0069007600e807880570c4c03c40298c3a00d2011c341004500365c28034801700d47868001157201ac01a887f1e1a000455c802b001629d401484df00e22a9403380571462016c00d8043127600fc0038059158e19e40068ac11d5606b40328ba8805700d4014807100ce015c1f78f0d00022ae443f804700ee01a400d8689000e0d144758eab009100a601a806700ae3c340008ab9002e00ac0144069806a000455c8a31048e01645608679158d019e02d801500320d4443f805f8036300a023c87f00d22a92014c38f002601fa013c1ff14c600a2010c1d706110066001835d002b00541a082b1000605644944015806a00541a080230562000c0078a671606016c0108067035a00640008047004e19b400b8a0700d6004c7138c0f041637fa013c03500aa1f542228131092100661a082b1002a003c533802108e6016c0018b03004601f424889290996006403d82a0803306b4336815104ae0a8c02f80190102020c3b186870d061bfc042802703ea062c04b4085983e082c715408386d634e2040cd331bce38140c5876305261a0c04b407d802a003c53384450041003e0078034802b00d41a080230562000c74a805b004201cc03881ad15da005c03e8001211241cc79085cd002901f60238a0700d6004c1088c0e80f7096402a40798c3e00d200ac1ad15da0054755846d05b5007e271801e80eb07042784071a03600d2028c051141101be75e803480c300d430f8ebd00c20c4a028c0050db9006e028801a80db157400d406b8ace006a034c49d003501961d5801a80bf15ac00d400985aa002202cc38f053d008e001802280ab000c4a24043871e01f201acacd000a3b6a005c3850035001600580050b3200d404040059f8a010c0018303003a187c00280590aaa1cf201accd1000600d41a1856e8017000c4a5800a80831554020400b8086000c39e800b0e7a3f1402c80550d961d142aa8fe080ab000c56a873d071e0dec779805480bb0dfc1ef400b83ae2b52002c0050015014e002805280b3001455f4055800a261a027c383003501360788c5f093217b200fc597003d00de1a381dd123500360068036809700343cc4047801a3d8a022c00d0d7100fe006832a805f00348334029801a01ea00fc00d0c5d00160028eae80270e1c00d400d805e180431386230c0a00340f686e3037605ea006c04b005200bc00686250c02189c2ff86230c0a004c1ed85e50d5a09ec2098045073a0c6c00f4013802604f4014802f001a180431385ff0c461814590839d0d5a09ea009c02f0c4a189c30186050026188c0068627008e09ec01486010bfe181401f404b80b600ba023c6ad005f042402e8add166600341118b28805317fc302830d0212156c599401f8c0217fc53d400d8052007c3118627005e17c44bf800d0a91011630085ff0c0a0f12017c05d005e18042ff86050ad2402a01fc39d15f900be00f80298c0218140f685b7010d006e85c826300020f82002c6191db6001409b804d0e4100460a8812715ee00c2005c1ed00a900067ea800100863c8c2ca800b0f3a206c613400f85aa187a005cfd50002010c1b0801b1522221c4a980112112003c4ba8a11005207840ba800a80233f540008a91110e010c1b089530a06422400789751422078453380110c020e6c1ca85750041003e00784090c3e169c3aa4029a11200044ba907514210096523899706ae2742000c59d004a005c0008007005214a477381cd03c60dfc02b83031de61b3475e872509263ab428d8ccf10e220d40538e4a80530094000859d0a06140401780291296000c81a834703c610b40259032805300940008503005e252c2ce8347007e2b842069032800318041a1832b005217e42818a930002000c0f1842d051a0dc41b09074805316742948ee703c6000480680450812054a012c519129500061a18035008e0094000806f089210ac443402580da00940144047800200d41a180471f6a17dc2fc83d6808f000401a80470b3a1792023c34304b20cdc2fd849106c23e6c19d402986c21afa000c05f20e6013c02c805f0b3a04dc023806516c6252c18683150966126c55f800100523902032c3430b3a14a416e86be80bf077c76e4059809e00d41b08ee707220d0c30088d711ba1f7445f80e90bf9013e02385f9009e41b41a18a9302b61f72027c5010bee18040e2813712962afc52e8aa302fe270a023c361006b077c76e907d03be3b7401a8137061a011a025c981011501260778148808b16742819017047a3d4c1918fd28087013409b80030626187c0218cbd06060112023c315008b016400040438b2a06e465e81fc807f078c297403b84fe292201cc0570006271201ac003129500be2ca8a20805b084c6944005825200b430c8649005e) (ReplayFast.packedGroup 5 0x13c01380730cf2001403784930052010c50c860f0872264451584fd000e0d0402a822f12e61d64345876b18be280400f88b88013002457c8014801300540198069002a005c004855500d900260008015002e07fc0148123000201a4005802d00560094014801100360814007843d001218e2007c001005600b40148011004a06b40078031008e3afa007c069035a0d24076800902f2003c0228358803700040148e0b1bce048c699812b024e35fc67581ad01b605e4022401180160a3c00780ed0246004200bc00100d200ac00a860d004a18c401481ff03ee19140218a19002e10e408a8a27068e13ec2aa8d6b000e34cc1528b02802f01a40128645144e01d448a401580e600040158003002e010c00a8869133a230c0148a191d56013200ac017002a00ac00185550036214c0fb81ff0045006e00a802b002e0aec00d803703fa00e401580030aaa07dc011ceab035a35fa00dc0010056000c021801b0552224c0cf8029009a24c200dc0010056000c02188ad120e00a46ac83071371005e03b802b002e006600080290025005e01580031596005401583490006155427d801f00e200040148aa50f7629d200ac02b00062b02006c0290001002e006800a8027000c0218013093203fa009c01300060c2a009c01710b9002e034800100de00fc02780050026005400c8043005628643078439144e264408a800b145219e451584fd000e008c0918b8916e60834103805516ee1f545b8400786a2001c156878300cd0066322801580d2014402780051462010c000806f009e001401f8aa50002004c037804f000a00fc010803905d600542cb800b158219e456384fd00ba01844a6888b055a00bc85e40158026008402b8039009e001453a83890ed61c8c3a28af1000201a4009806f009e001401f81151582295c091807b16f9004e027800501fd002e298855503ee07fc5eb40018016013c015801500060d44015800100860064009803510be165c731805e803300ac000801900b601941a4801f00f22fe4721801b00d6217a032c85d00bf0004015801900b6006c02f81ad00d6281c5d2405f8056006402d805e80c303c4032400b809e0014005403580c200d201bc061006d0026030800880f701840d4407980c20ea2005c645001501de2e9804e80e701a4028407180c242d2036c645132501960cf806480d30004027401780c2005c24c8a18801f054400780728087018400b4027804a2be42d180268077008c2a5402d8c8619144cc40258c8a26442d785a90a6218c4322802b005a005400c805b007607dc03683270c6a045c012801b008630a201dc05b0032005403688650076)) (q (ReplayFast.packedGroup 3 0x14001885d144e28c44c8800d00262864091811500de0f6c0278009004e28041c4876b18b601046a58723145216e43ad82b7145500163568006800719140008069000e000c03786ad009e19e4002805307b600a42988ab90d662a94010800914ae012401c8a750016045402c868500960fea001c0690002003c01580030086013c01480090032191455c8aa50dc229d2007c03d00c5002e000859912b500260038c21214d001e015800100160aec0398009009e19e4002806f092600a4021887f00722a9456382eb087213f400383410076168c02a822f12e61d64345876b18be29d400f88ea8017191400080330012) (ReplayFast.packedGroup 0 0x1d0002001c01580690086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24580 : (runProg 6 (evenMask 217) (s24580,get4 s24580 0) p24580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h48 h64 h66 h76 h79 h84 h87 h91 h96 h99 h104 h109 h112 h116 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4596 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,Z6853,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7613 u99 99) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z271,(R Z4889 u76 76),Z271,Z271⟩,⟨(R u7 Z1137 7),Z5752,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,(R Z6941 u104 104),Z2210,Z2210⟩,Z3422⟩,⟨⟨Z485,(R Z5213 u91 91),Z485,Z485⟩,⟨(R u20 Z1402 20),Z6138,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u121 Z2535 121),(R (R Z7153 u99 99) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨Z701,Z5413,Z701,Z701⟩,⟨Z1720,Z6758,Z1720,Z1720⟩,⟨Z2764,Z7426,Z2764,Z2764⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z988 20),(R Z5622 u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u7 Z1992 7),(R Z6874 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7695 u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4955 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5799 u48 48) u112 112),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2256,Z7001,Z2256,Z2256⟩,Z3469⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5251 u48 48) u112 112),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6386,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7205,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3710⟩,⟨⟨Z779,(R (R (R Z5447 u48 48) u91 91) u112 112),Z779,Z779⟩,⟨(R Z1760 u66 66),Z6782,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2821,(R Z7474 u104 104),Z2821,Z2821⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4786 u76 76) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u87 87),(R Z5645 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2117 121),(R Z6894 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7764 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4989 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u58 58),(R (R Z5846 u48 48) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u109 Z2325 109),Z7060,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩,⟨⟨Z563,Z5300,Z563,Z563⟩,⟨(R u126 Z1533 126),Z6714,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2637,Z7262,Z2637,Z2637⟩,Z3776⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R Z6804 u116 116),Z1824,Z1824⟩,⟨Z2857,(R Z7520 u116 116),Z2857,Z2857⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4833 u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5703,Z1108,Z1108⟩,⟨Z2166,Z6918,Z2166,Z2166⟩,⟨Z3355,(R Z7834 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5036 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R Z6002 u99 99),Z1340,Z1340⟩,⟨(R u126 Z2393 126),Z7086,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨Z653,Z5369,Z653,Z653⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),Z6737,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,⟨(R u20 Z2679 20),(R Z7300 u99 99),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3821⟩,⟨⟨Z899,(R (R Z5552 u48 48) u112 112),Z899,Z899⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z6822 u99 99),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7579,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4452 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4650 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z975 20),(R Z5606 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1955,Z6857,Z1955,Z1955⟩,⟨(R u57 Z3021 57),(R Z7628 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z294 u66 66),Z4926,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u7 Z1145 7),(R (R Z5770 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6957 u116 116),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3433⟩,⟨⟨(R Z491 u66 66),Z5226,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1406,Z6294,Z1406,Z1406⟩,⟨(R u121 Z2544 121),Z7173,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R Z5431 u91 91) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6762 u116 116),Z1729,Z1729⟩,⟨(R Z2770 u125 125),Z7436,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z994 20),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u71 Z2019 71),(R Z6881 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3207 126),(R (R Z7716 u99 99) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4962 u91 91),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u57 Z1242 57),Z5808,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u48 48),(R (R Z7029 u104 104) u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3475⟩,⟨⟨Z549,Z5272,Z549,Z549⟩,⟨Z1476,Z6494,Z1476,Z1476⟩,⟨(R Z2608 u116 116),Z7216,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3716⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5464 u91 91),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R Z1764 u66 66),(R Z6786 u99 99),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2830,(R (R Z7481 u104 104) u116 116),Z2830,Z2830⟩,(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4799 u76 76) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u87 87),(R Z5651 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7792 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z366 71),Z5000,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1316,(R (R Z5850 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u109 Z2334 109),Z7069,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3566⟩,⟨⟨Z572,(R Z5315 u91 91),Z572,Z572⟩,⟨(R u126 Z1545 126),Z6718,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z7270 u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,Z3783⟩,⟨⟨(R u65 Z856 65),(R Z5504 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6808,Z1828,Z1828⟩,⟨(R Z2873 u87 87),(R Z7529 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4837 u76 76) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5718 u48 48) u112 112),Z1115,Z1115⟩,⟨Z2177,Z6923,Z2177,Z2177⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R (R Z5040 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,Z6038,Z1363,Z1363⟩,⟨(R (R Z2423 u45 45) u48 48),Z7098,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3619⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5377,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1627 u30 30),(R Z6743 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u20 Z2684 20),(R Z7351 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3830⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5569 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1894,(R Z6827 u116 116),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z7588,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4662 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z979 20),(R Z5611 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1974 u104 104),Z6862,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3031 57),(R Z7650 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z298 u66 66),Z4933,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u20 Z1187 20),Z5774,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6973,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3443⟩,⟨⟨Z499,(R Z5237 u96 96),Z499,Z499⟩,⟨(R u20 Z1412 20),Z6350,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u121 Z2551 121),Z7190,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3679⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5436 u48 48) u91 91) u96 96) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z6767,Z1741,Z1741⟩,⟨(R u126 Z2806 126),Z7449,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4738 u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1032,Z1032⟩,⟨Z2053,Z6886,Z2053,Z2053⟩,⟨Z3211,(R Z7734 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4972 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R (R Z5838 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2282,Z7042,Z2282,Z2282⟩,Z3509⟩,⟨⟨Z554,Z5284,Z554,Z554⟩,⟨Z1485,Z6558,Z1485,Z1485⟩,⟨Z2613,(R Z7222 u104 104),Z2613,Z2613⟩,Z3750⟩,⟨⟨Z811,(R Z5469 u91 91),Z811,Z811⟩,⟨Z1790,Z6793,Z1790,Z1790⟩,⟨Z2843,(R Z7496 u104 104),Z2843,Z2843⟩,Z4306⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4811 u76 76) u91 91),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1082,Z5670,Z1082,Z1082⟩,⟨Z2145,Z6902,Z2145,Z2145⟩,⟨Z3321,(R (R Z7810 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5014 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,Z5855,Z1325,Z1325⟩,⟨(R (R u109 Z2344 109) u125 125),Z7073,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3572⟩,⟨⟨(R Z623 u45 45),(R (R (R Z5345 u48 48) u96 96) u112 112),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1557,(R Z6724 u99 99),Z1557,Z1557⟩,⟨Z2668,(R (R Z7285 u104 104) u116 116),Z2668,Z2668⟩,Z3789⟩,⟨⟨Z873,(R Z5517 u96 96),Z873,Z873⟩,⟨Z1834,Z6812,Z1834,Z1834⟩,⟨(R Z2877 u87 87),(R Z7537 u116 116),(R Z2877 u87 87),(R Z2877 u87 87)⟩,Z4420⟩⟩,⟨⟨⟨Z247,(R (R (R Z4869 u48 48) u76 76) u112 112),Z247,Z247⟩,⟨Z1123,(R (R Z5735 u48 48) u112 112),Z1123,Z1123⟩,⟨Z2188,Z6932,Z2188,Z2188⟩,Z3382⟩,⟨⟨Z453,Z5045,Z453,Z453⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨(R u109 Z2438 109),Z7133,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3635⟩,⟨⟨Z680,(R (R Z5398 u48 48) u112 112),Z680,Z680⟩,⟨(R u1 Z1668 1),Z6750,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3840⟩,⟨⟨(R u20 Z919 20),(R Z5588 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u109 Z1902 109),(R Z6837 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2951 121),(R Z7592 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4488 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4670 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z984 20),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u7 Z1984 7),(R (R Z6867 u99 99) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7665 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4946,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1195 20),Z5780,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2246,(R Z6990 u116 116),Z2246,Z2246⟩,Z3449⟩,⟨⟨Z515,(R Z5242 u96 96),Z515,Z515⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z6370,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7200 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3692⟩,⟨⟨(R u7 Z723 7),(R (R Z5440 u91 91) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z6774 u104 104),Z1749,Z1749⟩,⟨(R u126 Z2813 126),(R Z7461 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4746 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5641 u96 96),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7744,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5842 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7055,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3519⟩,⟨⟨Z559,(R (R Z5296 u48 48) u112 112),Z559,Z559⟩,⟨(R Z1496 u125 125),(R (R Z6634 u99 99) u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2625,(R Z7246 u116 116),Z2625,Z2625⟩,Z3756⟩,⟨⟨(R u65 Z840 65),(R Z5480 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z6799 u99 99),Z1820,Z1820⟩,⟨Z2852,Z7503,Z2852,Z2852⟩,(R (R (R Z4342 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4825 u76 76),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1103,(R (R Z5689 u48 48) u112 112),Z1103,Z1103⟩,⟨(R Z2160 u58 58),Z6906,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3339,(R (R Z7823 u99 99) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5022 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,Z5866,Z1336,Z1336⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7078,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3589⟩,⟨⟨(R u109 Z635 109),Z5357,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1574,Z6732,Z1574,Z1574⟩,⟨Z2674,Z7295,Z2674,Z2674⟩,Z3805⟩,⟨⟨(R u20 Z880 20),(R (R Z5525 u48 48) u112 112),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1838,Z6817,Z1838,Z1838⟩,⟨Z2897,(R Z7566 u116 116),Z2897,Z2897⟩,(R (R (R Z4442 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4885 u48 48) u76 76) u112 112),Z267,Z267⟩,⟨Z1127,Z5739,Z1127,Z1127⟩,⟨Z2196,Z6937,Z2196,Z2196⟩,Z3388⟩,⟨⟨Z462,(R (R Z5201 u48 48) u112 112),Z462,Z462⟩,⟨Z1398,Z6090,Z1398,Z1398⟩,⟨Z2507,Z7146,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z691,(R (R Z5402 u48 48) u112 112),Z691,Z691⟩,⟨(R u65 Z1695 65),Z6754,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2749,Z7413,Z2749,Z2749⟩,Z3861⟩,⟨⟨Z943,(R Z5594 u96 96),Z943,Z943⟩,⟨(R u109 Z1914 109),Z6848,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z2962 121),Z7596,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4562 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4602,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z972 20),(R Z5602 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1931,(R Z6854 u116 116),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7616 u99 99) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,(R Z4896 u76 76),Z288,Z288⟩,⟨(R u7 Z1139 7),(R (R Z5754 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6943,Z2212,Z2212⟩,Z3425⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R (R Z5215 u48 48) u91 91) u112 112),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u20 Z1403 20),(R Z6150 u104 104),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u121 Z2538 121),(R (R Z7156 u99 99) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨Z702,(R Z5419 u91 91),Z702,Z702⟩,⟨Z1723,(R Z6759 u104 104),Z1723,Z1723⟩,⟨(R Z2766 u125 125),(R Z7427 u99 99),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z989 20),(R Z5623 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1995 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z7697,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4956 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5800 u48 48) u112 112),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2257,(R Z7007 u116 116),Z2257,Z2257⟩,Z3470⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R Z5261 u48 48) u112 112),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6390,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2592,Z7206,Z2592,Z2592⟩,Z3712⟩,⟨⟨(R Z780 u48 48),(R Z5453 u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1761 u66 66),Z6783,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2825,Z7476,Z2825,Z2825⟩,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4787 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u87 87),(R Z5646 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7774 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4990 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5847 u48 48) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u109 Z2326 109),(R Z7061 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3534⟩,⟨⟨Z564,Z5301,Z564,Z564⟩,⟨(R u126 Z1535 126),Z6715,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2652,(R Z7263 u116 116),Z2652,Z2652⟩,Z3778⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z6805,Z1825,Z1825⟩,⟨Z2859,Z7522,Z2859,Z2859⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4834 u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,Z5706,Z1110,Z1110⟩,⟨Z2171,Z6919,Z2171,Z2171⟩,⟨Z3359,(R (R Z7844 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5037 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R Z6010 u104 104),Z1352,Z1352⟩,⟨(R u126 Z2394 126),Z7092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3611⟩,⟨⟨Z654,Z5373,Z654,Z654⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z6738,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2680,(R Z7302 u104 104),Z2680,Z2680⟩,Z3823⟩,⟨⟨Z908,(R (R Z5566 u48 48) u112 112),Z908,Z908⟩,⟨(R (R Z1870 u104 104) u116 116),Z6823,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7581 u99 99),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4652 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z976 20),(R Z5607 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1957,(R Z6858 u104 104),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z7632 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z295 u66 66),Z4927,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u7 Z1146 7),(R (R Z5771 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2238 u123 123),Z6961,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3437⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z5228 u48 48) u112 112),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R u20 Z1408 20),Z6310,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u121 Z2547 121),Z7179,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨(R u7 Z710 7),(R (R Z5432 u91 91) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z6763,Z1734,Z1734⟩,⟨(R Z2771 u125 125),(R Z7437 u99 99),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z3997 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4734 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z995 20),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u71 Z2023 71),(R Z6883 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),(R Z7721 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z334,(R Z4964 u91 91),Z334,Z334⟩,⟨(R u57 Z1244 57),Z5809,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2270,Z7037,Z2270,Z2270⟩,Z3501⟩,⟨⟨Z551,Z5273,Z551,Z551⟩,⟨Z1479,Z6538,Z1479,Z1479⟩,⟨(R Z2610 u116 116),Z7217,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3718⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z5466 u48 48) u91 91) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1773,(R Z6788 u104 104),Z1773,Z1773⟩,⟨Z2832,Z7490,Z2832,Z2832⟩,Z4292⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4800 u76 76) u91 91) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5656 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6899 u116 116),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7798 u99 99) u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z368 71),Z5003,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R (R Z5851 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u109 Z2336 109),Z7070,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3568⟩,⟨⟨Z599,(R Z5317 u91 91),Z599,Z599⟩,⟨(R u126 Z1546 126),Z6719,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z7271,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,Z3784⟩,⟨⟨Z859,(R Z5509 u96 96),Z859,Z859⟩,⟨Z1829,Z6809,Z1829,Z1829⟩,⟨(R Z2874 u87 87),Z7531,(R Z2874 u87 87),(R Z2874 u87 87)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4842 u48 48) u76 76) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5722,Z1118,Z1118⟩,⟨Z2183,Z6924,Z2183,Z2183⟩,Z3376⟩,⟨⟨Z436,(R (R Z5041 u48 48) u112 112),Z436,Z436⟩,⟨Z1364,Z6042,Z1364,Z1364⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7105 u116 116),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5378,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z6745,Z1659,Z1659⟩,⟨(R u20 Z2685 20),Z7367,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3833⟩,⟨⟨(R Z915 u66 66),(R (R Z5570 u48 48) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1897 u45 45),Z6829,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2946 57),Z7589,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4664 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),(R Z5612 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1976 u104 104),(R Z6863 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3032 57),Z7652,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4936,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1189 20),Z5775,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2242,(R Z6980 u116 116),Z2242,Z2242⟩,Z3445⟩,⟨⟨Z500,(R Z5238 u96 96),Z500,Z500⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),Z6354,(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2556,Z7191,Z2556,Z2556⟩,Z3689⟩,⟨⟨(R u7 Z719 7),(R (R Z5437 u91 91) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z6770,Z1743,Z1743⟩,⟨(R u126 Z2807 126),(R Z7451 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4740 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5638 u96 96),Z1038,Z1038⟩,⟨(R Z2054 u48 48),Z6887,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z3221 64),(R Z7736 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4980 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R (R Z5839 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u112 112),Z7043,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3512⟩,⟨⟨Z555,(R (R Z5292 u48 48) u112 112),Z555,Z555⟩,⟨Z1487,(R Z6562 u116 116),Z1487,Z1487⟩,⟨Z2619,(R Z7225 u116 116),Z2619,Z2619⟩,Z3752⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6794,Z1791,Z1791⟩,⟨Z2848,(R Z7499 u116 116),Z2848,Z2848⟩,Z4308⟩⟩,⟨⟨⟨Z163,(R (R Z4812 u76 76) u91 91),Z163,Z163⟩,⟨Z1088,(R (R Z5673 u48 48) u112 112),Z1088,Z1088⟩,⟨Z2151,Z6903,Z2151,Z2151⟩,⟨Z3326,(R Z7813 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z395 1),Z5015,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1326,Z5860,Z1326,Z1326⟩,⟨(R (R u109 Z2345 109) u125 125),Z7074,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3574⟩,⟨⟨(R Z625 u45 45),(R Z5350 u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1558,Z6725,Z1558,Z1558⟩,⟨Z2669,(R Z7288 u116 116),Z2669,Z2669⟩,Z3792⟩,⟨⟨(R u20 Z875 20),(R Z5518 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1835,(R Z6813 u104 104),Z1835,Z1835⟩,⟨Z2878,(R Z7544 u116 116),Z2878,Z2878⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨Z262,(R Z4870 u76 76),Z262,Z262⟩,⟨Z1124,(R (R Z5736 u48 48) u112 112),Z1124,Z1124⟩,⟨Z2189,Z6933,Z2189,Z2189⟩,Z3384⟩,⟨⟨Z456,Z5047,Z456,Z456⟩,⟨Z1395,Z6070,Z1395,Z1395⟩,⟨(R u109 Z2439 109),(R Z7135 u116 116),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3641⟩,⟨⟨Z683,(R (R Z5399 u48 48) u112 112),Z683,Z683⟩,⟨(R u1 Z1672 1),Z6751,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7401,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3841⟩,⟨⟨(R u20 Z921 20),(R Z5589 u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1903,Z6839,Z1903,Z1903⟩,⟨(R u121 Z2952 121),Z7593,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z985 20),(R Z5619 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u7 Z1986 7),(R Z6868 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3095 u58 58),(R (R Z7680 u104 104) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4947,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1200 20),Z5781,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2250,Z6992,Z2250,Z2250⟩,Z3454⟩,⟨⟨Z518,(R Z5243 u96 96),Z518,Z518⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6374 u99 99),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7202,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R u7 Z725 7),(R (R Z5441 u91 91) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z6776,Z1750,Z1750⟩,⟨(R u126 Z2815 126),(R Z7466 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4747 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z5642 u96 96),Z1054,Z1054⟩,⟨(R u57 Z2099 57),Z6891,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7750 u99 99),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4985 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R (R Z5843 u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R Z2294 u76 76) u112 112),Z7056,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3521⟩,⟨⟨Z560,(R (R Z5297 u48 48) u112 112),Z560,Z560⟩,⟨(R Z1497 u125 125),(R (R Z6646 u99 99) u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2632,Z7247,Z2632,Z2632⟩,Z3757⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z6800,Z1821,Z1821⟩,⟨Z2853,(R Z7510 u116 116),Z2853,Z2853⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z4826 u76 76) u96 96),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1104,(R (R Z5690 u48 48) u112 112),Z1104,Z1104⟩,⟨(R (R Z2161 u46 46) u58 58),Z6909,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z5023,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,Z5867,Z1337,Z1337⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7080 u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3591⟩,⟨⟨(R u109 Z644 109),Z5359,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),Z6733,(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨(R u20 Z2675 20),Z7297,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3806⟩,⟨⟨Z882,Z5531,Z882,Z882⟩,⟨Z1859,Z6818,Z1859,Z1859⟩,⟨Z2908,Z7568,Z2908,Z2908⟩,(R (R (R Z4444 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4886 u48 48) u76 76) u112 112),Z268,Z268⟩,⟨Z1128,Z5741,Z1128,Z1128⟩,⟨Z2198,Z6938,Z2198,Z2198⟩,Z3390⟩,⟨⟨Z472,Z5204,Z472,Z472⟩,⟨(R u20 Z1399 20),(R Z6094 u116 116),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u57 Z2509 57),(R Z7147 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z696,Z5404,Z696,Z696⟩,⟨(R u65 Z1703 65),Z6755,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z7414,Z2757,Z2757⟩,Z3862⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5595 u96 96),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1920,(R Z6849 u99 99),Z1920,Z1920⟩,⟨(R u121 Z2963 121),(R Z7603 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4564 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4604,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),(R Z5603 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,Z6855,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7621 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z289,Z4921,Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5768 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,(R Z6944 u116 116),Z2213,Z2213⟩,Z3427⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z5216 u91 91),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1404,Z6194,Z1404,Z1404⟩,⟨(R u121 Z2541 121),(R Z7158 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨Z703,(R (R (R Z5424 u48 48) u91 91) u112 112),Z703,Z703⟩,⟨Z1724,Z6760,Z1724,Z1724⟩,⟨(R Z2767 u125 125),Z7431,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z990 20),(R Z5624 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u7 Z1996 7),Z6878,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),(R Z7703 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5801 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2258,(R Z7014 u116 116),Z2258,Z2258⟩,Z3471⟩,⟨⟨Z547,(R (R Z5270 u48 48) u112 112),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6394 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2596,(R Z7213 u116 116),Z2596,Z2596⟩,Z3713⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5457 u48 48) u91 91) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1762 u66 66),Z6784,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2826,(R Z7477 u116 116),Z2826,Z2826⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4792 u48 48) u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u87 87),(R Z5648 u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6896 u104 104),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7780 u99 99) u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4995 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5848 u48 48) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u109 Z2330 109),(R Z7063 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3563⟩,⟨⟨Z569,Z5309,Z569,Z569⟩,⟨(R u126 Z1536 126),Z6716,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z7266,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,Z3780⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z6806,Z1826,Z1826⟩,⟨Z2862,(R Z7524 u99 99),Z2862,Z2862⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4835 u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R (R Z5710 u48 48) u112 112),Z1113,Z1113⟩,⟨Z2173,Z6920,Z2173,Z2173⟩,⟨Z3372,(R Z7849 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5038 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z6022 u116 116),Z1358,Z1358⟩,⟨Z2401,Z7096,Z2401,Z2401⟩,Z3613⟩,⟨⟨Z657,(R (R Z5375 u48 48) u112 112),Z657,Z657⟩,⟨Z1614,(R Z6741 u99 99),Z1614,Z1614⟩,⟨(R u20 Z2681 20),Z7310,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3824⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5567 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1871,(R Z6824 u104 104),Z1871,Z1871⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7583 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4460 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4654 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z977 20),(R Z5608 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1968,Z6860,Z1968,Z1968⟩,⟨(R u57 Z3029 57),Z7634,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4930 u48 48) u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u7 Z1148 7),(R (R Z5772 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6965,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3439⟩,⟨⟨Z493,(R Z5235 u96 96),Z493,Z493⟩,⟨(R u20 Z1409 20),Z6318,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u121 Z2548 121),Z7185,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩,⟨⟨(R u7 Z713 7),(R (R Z5433 u91 91) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z6764,Z1735,Z1735⟩,⟨(R u126 Z2800 126),Z7441,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4736 u76 76) u91 91),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u20 Z996 20),(R (R (R Z5635 u48 48) u96 96) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2042,Z6884,Z2042,Z2042⟩,⟨(R u126 Z3209 126),(R (R Z7725 u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4965 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5812,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z7038,Z2271,Z2271⟩,Z3503⟩,⟨⟨Z552,Z5275,Z552,Z552⟩,⟨Z1481,(R Z6550 u104 104),Z1481,Z1481⟩,⟨Z2611,Z7218,Z2611,Z2611⟩,Z3722⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5467 u91 91),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1787,Z6790,Z1787,Z1787⟩,⟨Z2834,Z7491,Z2834,Z2834⟩,Z4298⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4801 u76 76) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5665 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6900,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3317,(R Z7799 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R Z5005 u48 48) u112 112),Z387,Z387⟩,⟨Z1319,(R (R Z5852 u48 48) u112 112),Z1319,Z1319⟩,⟨(R u109 Z2339 109),Z7071,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3569⟩,⟨⟨Z620,(R Z5323 u91 91),Z620,Z620⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨(R (R Z2665 u99 99) u123 123),(R (R Z7276 u99 99) u116 116),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3786⟩,⟨⟨Z864,(R (R (R Z5514 u48 48) u96 96) u112 112),Z864,Z864⟩,⟨Z1830,Z6810,Z1830,Z1830⟩,⟨(R Z2875 u87 87),(R Z7532 u99 99),(R Z2875 u87 87),(R Z2875 u87 87)⟩,Z4412⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5732 u48 48) u112 112),Z1119,Z1119⟩,⟨Z2185,(R Z6925 u99 99),Z2185,Z2185⟩,Z3378⟩,⟨⟨Z440,Z5042,Z440,Z440⟩,⟨Z1365,Z6046,Z1365,Z1365⟩,⟨(R Z2426 u48 48),(R Z7126 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3632⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5386,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6746 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7375 u116 116),Z2719,Z2719⟩,Z3835⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5571 u48 48) u112 112),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u109 Z1899 109),Z6830,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2947 57),(R Z7590 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4666 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),(R Z5613 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,(R (R Z6864 u99 99) u104 104),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7653 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4942,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1191,Z5777,Z1191,Z1191⟩,⟨Z2244,Z6983,Z2244,Z2244⟩,Z3446⟩,⟨⟨Z503,(R (R (R Z5240 u48 48) u96 96) u112 112),Z503,Z503⟩,⟨(R (R (R Z1442 u84 84) u91 91) u96 96),Z6362,(R (R (R Z1442 u84 84) u91 91) u96 96),(R (R (R Z1442 u84 84) u91 91) u96 96)⟩,⟨Z2560,Z7192,Z2560,Z2560⟩,Z3690⟩,⟨⟨(R u7 Z720 7),(R (R Z5438 u91 91) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z6772 u99 99),Z1744,Z1744⟩,⟨(R u126 Z2809 126),Z7453,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5639 u96 96),Z1041,Z1041⟩,⟨(R Z2055 u48 48),Z6888,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3231,Z7737,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z339 7),(R Z4981 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R (R Z5840 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7051 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3515⟩,⟨⟨Z557,(R (R Z5294 u48 48) u112 112),Z557,Z557⟩,⟨Z1490,(R Z6610 u104 104),Z1490,Z1490⟩,⟨Z2620,Z7227,Z2620,Z2620⟩,Z3753⟩,⟨⟨(R u1 Z817 1),(R Z5476 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6795,Z1818,Z1818⟩,⟨Z2850,Z7500,Z2850,Z2850⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z4813 u76 76) u96 96),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5687 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6904,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,(R (R Z7818 u99 99) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z396 1),Z5016,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1328,Z5861,Z1328,Z1328⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7075 u99 99),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3577⟩,⟨⟨Z631,Z5353,Z631,Z631⟩,⟨Z1560,Z6728,Z1560,Z1560⟩,⟨(R u20 Z2670 20),Z7293,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3801⟩,⟨⟨(R u20 Z877 20),(R Z5519 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1836,Z6815,Z1836,Z1836⟩,⟨Z2884,(R (R Z7559 u104 104) u116 116),Z2884,Z2884⟩,(R Z4434 u96 96)⟩⟩,⟨⟨⟨Z263,(R (R (R Z4883 u48 48) u76 76) u112 112),Z263,Z263⟩,⟨Z1125,(R (R Z5737 u48 48) u112 112),Z1125,Z1125⟩,⟨Z2191,Z6934,Z2191,Z2191⟩,Z3385⟩,⟨⟨Z459,Z5049,Z459,Z459⟩,⟨(R u20 Z1396 20),Z6078,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u109 Z2441 109),Z7137,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3642⟩,⟨⟨Z685,(R (R Z5400 u48 48) u112 112),Z685,Z685⟩,⟨(R u65 Z1692 65),Z6752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7409 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3854⟩,⟨⟨(R u20 Z924 20),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u109 Z1905 109),(R Z6841 u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u121 Z2953 121),Z7594,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),(R Z5620 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1987 7),Z6871,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z7688,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4948,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,(R (R Z5796 u48 48) u112 112),Z1224,Z1224⟩,⟨Z2251,Z6997,Z2251,Z2251⟩,Z3456⟩,⟨⟨Z519,(R Z5245 u96 96),Z519,Z519⟩,⟨Z1447,Z6378,Z1447,Z1447⟩,⟨(R Z2584 u58 58),Z7203,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3707⟩,⟨⟨Z758,(R (R Z5442 u91 91) u96 96),Z758,Z758⟩,⟨Z1752,Z6779,Z1752,Z1752⟩,⟨(R u126 Z2816 126),(R (R Z7469 u99 99) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z5643 u96 96),Z1058,Z1058⟩,⟨(R u121 Z2112 121),Z6892,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z7752 u99 99) u116 116),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4986 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5844 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u109 Z2322 109),Z7058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3524⟩,⟨⟨Z561,Z5298,Z561,Z561⟩,⟨(R Z1498 u125 125),(R (R Z6682 u104 104) u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2634,Z7248,Z2634,Z2634⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z6801 u104 104),Z1822,Z1822⟩,⟨Z2854,Z7512,Z2854,Z2854⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z1105,(R (R Z5691 u48 48) u112 112),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z6911,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,(R Z7827 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),Z5025,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5990,Z1338,Z1338⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7083,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3593⟩,⟨⟨(R Z646 u79 79),Z5361,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z6734,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u20 Z2676 20),Z7298,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3808⟩,⟨⟨Z895,(R (R Z5535 u48 48) u112 112),Z895,Z895⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6820,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7576 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4446 u96 96)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4887 u48 48) u76 76) u112 112),Z269,Z269⟩,⟨(R u7 Z1132 7),Z5744,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R Z6939 u99 99),Z2204,Z2204⟩,Z3413⟩,⟨⟨Z473,Z5206,Z473,Z473⟩,⟨Z1400,Z6114,Z1400,Z1400⟩,⟨(R u57 Z2512 57),Z7149,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨Z699,Z5406,Z699,Z699⟩,⟨(R u65 Z1704 65),Z6756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,(R Z7418 u104 104),Z2758,Z2758⟩,Z3866⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5597 u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7605 u99 99),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4612,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R Z5604 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6856 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R (R Z7625 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R Z4924 u96 96),Z293,Z293⟩,⟨(R u7 Z1143 7),(R (R Z5769 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z6950,Z2222,Z2222⟩,Z3430⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z5221 u91 91),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R u20 Z1405 20),Z6238,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u121 Z2542 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩,⟨⟨Z704,(R Z5429 u91 91),Z704,Z704⟩,⟨Z1726,Z6761,Z1726,Z1726⟩,⟨(R Z2769 u125 125),Z7435,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z992 20),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u71 Z2018 71),(R Z6879 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R Z7710 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4960 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z5803,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R Z7025 u116 116),Z2262,Z2262⟩,Z3472⟩,⟨⟨Z548,Z5271,Z548,Z548⟩,⟨Z1475,Z6410,Z1475,Z1475⟩,⟨(R Z2607 u116 116),Z7215,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3715⟩,⟨⟨(R Z783 u48 48),(R Z5458 u91 91),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1763 u66 66),Z6785,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2827,(R Z7480 u104 104),Z2827,Z2827⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4797 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5649 u96 96),Z1074,Z1074⟩,⟨(R u121 Z2123 121),Z6897,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7789 u104 104) u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4996,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1315,(R (R Z5849 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u109 Z2332 109),Z7068,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3564⟩,⟨⟨Z570,(R (R Z5314 u91 91) u96 96),Z570,Z570⟩,⟨(R u126 Z1544 126),Z6717,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7267 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),(R Z5501 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6807,Z1827,Z1827⟩,⟨Z2865,Z7527,Z2865,Z2865⟩,Z4376⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4836 u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5713,Z1114,Z1114⟩,⟨Z2175,Z6922,Z2175,Z2175⟩,Z3373⟩,⟨⟨(R u65 Z430 65),(R (R Z5039 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1362,Z6030,Z1362,Z1362⟩,⟨(R (R Z2422 u45 45) u48 48),Z7097,(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,Z3616⟩,⟨⟨Z663,Z5376,Z663,Z663⟩,⟨(R u64 Z1616 64),Z6742,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u20 Z2682 20),Z7322,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3825⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5568 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1893 u45 45),Z6826,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2941 57),(R Z7586 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4655 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z978 20),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1971 u104 104),(R Z6861 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3030 57),(R Z7641 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z297,Z4931,Z297,Z297⟩,⟨Z1182,(R (R Z5773 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6969 u116 116),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3441⟩,⟨⟨Z496,(R Z5236 u96 96),Z496,Z496⟩,⟨(R u20 Z1411 20),(R Z6330 u104 104),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u121 Z2550 121),Z7189,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩,⟨⟨(R u7 Z714 7),(R (R Z5434 u91 91) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z6766,Z1740,Z1740⟩,⟨(R u126 Z2803 126),(R Z7442 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4737 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1023,Z1023⟩,⟨(R Z2052 u48 48),Z6885,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7733,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4968,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),Z5815,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2276,Z7040,Z2276,Z2276⟩,Z3505⟩,⟨⟨Z553,Z5280,Z553,Z553⟩,⟨Z1484,Z6554,Z1484,Z1484⟩,⟨(R Z2612 u116 116),Z7221,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3727⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5468 u91 91),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1788,(R Z6791 u116 116),Z1788,Z1788⟩,⟨Z2836,Z7492,Z2836,Z2836⟩,Z4304⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),Z141,Z141⟩,⟨Z1079,Z5666,Z1079,Z1079⟩,⟨Z2136,Z6901,Z2136,Z2136⟩,⟨Z3319,(R (R Z7801 u99 99) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),Z5008,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z5854,Z1322,Z1322⟩,⟨(R (R u109 Z2342 109) u125 125),Z7072,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3570⟩,⟨⟨(R Z621 u45 45),(R (R Z5333 u48 48) u112 112),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1554,Z6722,Z1554,Z1554⟩,⟨Z2667,(R Z7278 u104 104),Z2667,Z2667⟩,Z3787⟩,⟨⟨(R u20 Z868 20),(R Z5516 u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1831,(R Z6811 u99 99),Z1831,Z1831⟩,⟨(R Z2876 u87 87),(R Z7534 u104 104),(R Z2876 u87 87),(R Z2876 u87 87)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R Z5734 u48 48) u112 112),Z1121,Z1121⟩,⟨Z2187,(R Z6927 u104 104),Z2187,Z2187⟩,Z3380⟩,⟨⟨Z452,Z5043,Z452,Z452⟩,⟨Z1366,Z6050,Z1366,Z1366⟩,⟨(R Z2427 u45 45),Z7128,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3633⟩,⟨⟨Z679,(R (R Z5397 u48 48) u112 112),Z679,Z679⟩,⟨(R u1 Z1666 1),Z6749,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z7398,Z2735,Z2735⟩,Z3837⟩,⟨⟨Z917,Z5585,Z917,Z917⟩,⟨Z1900,(R Z6832 u99 99),Z1900,Z1900⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7591,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4486 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4668 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R Z5615 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1981 7),(R Z6865 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7655 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4945 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1193 20),Z5779,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2245,Z6986,Z2245,Z2245⟩,Z3447⟩,⟨⟨Z514,(R Z5241 u96 96),Z514,Z514⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z6366,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2576,Z7193,Z2576,Z2576⟩,Z3691⟩,⟨⟨(R u7 Z722 7),(R (R Z5439 u91 91) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6773,Z1746,Z1746⟩,⟨(R u126 Z2812 126),(R Z7459 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4745 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5640 u96 96),Z1044,Z1044⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,⟨Z3257,(R Z7739 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z340 7),(R Z4982 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5841 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7054,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3517⟩,⟨⟨Z558,(R (R Z5295 u48 48) u112 112),Z558,Z558⟩,⟨(R Z1495 u125 125),(R Z6622 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2623,(R Z7236 u116 116),Z2623,Z2623⟩,Z3754⟩,⟨⟨(R u1 Z823 1),(R Z5479 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z6796,Z1819,Z1819⟩,⟨Z2851,Z7501,Z2851,Z2851⟩,(R (R Z4318 u91 91) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R (R Z4819 u48 48) u76 76) u112 112),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5688 u48 48) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6905,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R Z7820 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),Z5017,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z5864,Z1331,Z1331⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7077 u104 104),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3579⟩,⟨⟨(R u109 Z632 109),(R (R Z5356 u48 48) u112 112),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1566,Z6731,Z1566,Z1566⟩,⟨(R u20 Z2673 20),Z7294,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3803⟩,⟨⟨(R u20 Z879 20),(R Z5520 u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1837,(R Z6816 u116 116),Z1837,Z1837⟩,⟨Z2888,(R Z7562 u116 116),Z2888,Z2888⟩,(R (R (R Z4441 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z265,(R (R (R Z4884 u48 48) u76 76) u112 112),Z265,Z265⟩,⟨Z1126,Z5738,Z1126,Z1126⟩,⟨Z2194,Z6936,Z2194,Z2194⟩,Z3386⟩,⟨⟨Z461,Z5198,Z461,Z461⟩,⟨Z1397,(R Z6082 u104 104),Z1397,Z1397⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7143 u116 116),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3644⟩,⟨⟨Z689,(R (R Z5401 u48 48) u112 112),Z689,Z689⟩,⟨(R u65 Z1694 65),Z6753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7412,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R u20 Z926 20),(R Z5593 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u109 Z1911 109),(R Z6846 u116 116),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z2961 121),(R Z7595 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z987 20),(R Z5621 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u7 Z1990 7),(R Z6872 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7693,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4953 u91 91) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5798 u48 48) u112 112),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2252,(R Z6999 u116 116),Z2252,Z2252⟩,Z3458⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5246 u96 96),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1461,(R Z6382 u104 104),Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),Z7204,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3708⟩,⟨⟨Z770,(R Z5444 u91 91),Z770,Z770⟩,⟨Z1755,Z6780,Z1755,Z1755⟩,⟨(R u126 Z2818 126),(R (R Z7472 u99 99) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4784 u76 76) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R Z5644 u96 96),Z1067,Z1067⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6893,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7753 u99 99),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4987 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5845 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u109 Z2323 109),Z7059,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3527⟩,⟨⟨Z562,Z5299,Z562,Z562⟩,⟨(R Z1499 u125 125),Z6713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2635,Z7257,Z2635,Z2635⟩,Z3775⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5490 u48 48) u91 91) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6803,Z1823,Z1823⟩,⟨Z2856,Z7513,Z2856,Z2856⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R Z4832 u76 76) u96 96),Z194,Z194⟩,⟨Z1107,(R (R Z5692 u48 48) u112 112),Z1107,Z1107⟩,⟨Z2164,(R Z6912 u104 104),Z2164,Z2164⟩,⟨Z3353,(R (R Z7828 u99 99) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),Z5027,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,Z5998,Z1339,Z1339⟩,⟨(R u126 Z2391 126),Z7084,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩,⟨⟨Z652,(R (R Z5366 u48 48) u112 112),Z652,Z652⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6735,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2678,Z7299,Z2678,Z2678⟩,Z3809⟩,⟨⟨Z897,(R (R Z5544 u48 48) u112 112),Z897,Z897⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6821,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7578,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4888 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨(R u7 Z1135 7),Z5750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6940,Z2207,Z2207⟩,Z3415⟩,⟨⟨Z476,(R Z5212 u91 91),Z476,Z476⟩,⟨Z1401,Z6130,Z1401,Z1401⟩,⟨(R u57 Z2518 57),(R Z7150 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨Z700,Z5408,Z700,Z700⟩,⟨Z1712,(R Z6757 u99 99),Z1712,Z1712⟩,⟨Z2761,(R Z7421 u116 116),Z2761,Z2761⟩,Z3868⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5599 u96 96),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1925,(R Z6851 u104 104),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7610 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4594 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24580 ok24580)
