import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s30462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263909990424) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 7379562406379015110684) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 7453223270889304653832) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 7305766433879904206896) (lf 15906726061) (lf 15906726061))) (node (node (lf 79791760533807327459983364) (lf 128652189450280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 94563771777068) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 7010483400919983849484) (lf 119311039013001) (lf 119311039013001)) (lf 1933500)) (node (node (lf 9731940489) (lf 1116994970222805003) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 9150611983537613340730) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352197) (lf 855785094202769428) (lf 14564352197) (lf 14564352197)) (lf 3309863)) (node (node (lf 102264984453258) (lf 85765396856856) (lf 102264984453258) (lf 102264984453258)) (node (lf 855787295844221082) (lf 101166881873968) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7449927751) (lf 7305793443383040573466) (lf 7449927751) (lf 7449927751)) (lf 3211601))) (node (node (node (lf 1335429) (lf 136348502523928) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369609413) (lf 7969759126551875895304) (lf 15369609413) (lf 15369609413)) (node (lf 663601) (lf 8781623065464292442182) (lf 663601) (lf 663601))) (node (node (lf 1400971) (lf 1026915282369413164) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 1116987273641639980) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053954476615417994) (lf 7969786150348663422988) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3178761)) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1035937872303800392) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 7231844335302459260950) (lf 66526426767385) (lf 66526426767385)) (lf 3260721)) (node (node (lf 88521223397517) (lf 1116987273641295896) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 7453115184498247565320) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 972878685319921696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 85767678558219) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 1116992771199516712) (lf 2751782949) (lf 2751782949)) (node (lf 126457260597382) (lf 7969849198544423469064) (lf 126457260597382) (lf 126457260597382)) (lf 1859763)) (node (node (lf 112711552966797) (lf 125353386082356) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 1117002666804314164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 828744804740546580) (lf 130305886871693) (lf 130305886871693)) (lf 3293455)) (node (node (lf 10537312389) (lf 1035940071326973963) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8634103159368411021388) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 882806692101259286) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 4228112411) (lf 900825483422728216) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 6493929528659879837704) (lf 1581121) (lf 1581121)) (node (lf 8120770601) (lf 7969885242734605287460) (lf 8120770601) (lf 8120770601)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 102263909990440) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1035940071326973992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286981) (lf 6493920523659648335884) (lf 5973286981) (lf 5973286981)) (lf 2023607)) (node (node (lf 1187975) (lf 1116992771199516683) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 9150503894947532996662) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7010483405318030360596) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 18143619768329) (lf 128649974726667) (lf 18143619768329) (lf 18143619768329)) (node (lf 136352328261814) (lf 747672312786239496) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 7453232287984164061210) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 2617548835) (lf 1117021358502264856) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118368) (lf 7305604282303086018568) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1071986469458690218) (lf 7969885243834116915238) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9059893259)))) (node (node (node (node (lf 548869) (lf 112159514787864) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 9150485866255372320796) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 828753600028393480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1067481769849749676) (lf 909831590682116158) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79174032212100) (lf 94561490010123) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819656) (lf 7453223273088327909388) (lf 972891882211819656) (lf 972891882211819656)) (lf 1958079)) (node (node (lf 10805715081) (lf 900825487919087680) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 900825484630753344) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497235140) (lf 7453376399873705295892) (lf 14497235140) (lf 14497235140)) (lf 3195179)) (node (node (lf 15944730714125) (lf 85767678558232) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 909831586185822270) (lf 12953559227) (lf 12953559227)) (node (lf 61029808365607) (lf 828752502127362080) (lf 61029808365607) (lf 61029808365607)) (lf 3490135))) (node (node (node (lf 1335431) (lf 774704906874748956) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 109955995041832) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412634141899923931268) (lf 7453277314084833198088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1007735)) (node (node (lf 42333143932933) (lf 1116987274648551468) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460059277) (lf 9150620983040286703660) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 7453340366678639755276) (lf 44535388921869) (lf 44535388921869)) (lf 3293449)) (node (node (lf 14161191059) (lf 109957203165195) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 1035937872303833160) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2040025) (lf 6125057705276382412822) (lf 2040025) (lf 2040025)) (lf 3424565)) (node (node (lf 103914654638229) (lf 136347495333912) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732412989545260630046) (lf 5903624711100845686792) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 991335) (lf 828753601907441700) (lf 991335) (lf 991335)) (lf 3441003))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 105558888153128) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 7453376393276635529224) (lf 48933166964805) (lf 48933166964805)) (lf 958565)) (node (node (lf 7527046286980976582794) (lf 126453166161972) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 136347495645236) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 7969669061156398088212) (lf 130305886822541) (lf 130305886822541)) (lf 3277077)) (node (node (lf 47832447000599) (lf 1117004865827602443) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 126450683035734) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564335777) (lf 7969849206241004863510) (lf 14564335777) (lf 14564335777)) (lf 3277119)) (node (node (lf 35736342732825) (lf 109956934729752) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 7305586267904576503816) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609034) (lf 7010555472807673069606) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3449251))) (node (node (node (lf 188423) (lf 109960223064104) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 126450683002920) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 7305577262904345001996) (lf 48933703852041) (lf 48933703852041)) (lf 136905775325369)) (node (node (lf 95667176423558) (lf 900822184887795723) (lf 95667176423558) (lf 95667176423558)) (node (lf 16040452267) (lf 9150611981338590085174) (lf 16040452267) (lf 16040452267)) (node (lf 5436448785) (lf 7969714097152671875092) (lf 5436448785) (lf 5436448785)) (lf 3178785)) (node (node (lf 48930482233365) (lf 1035953267949748324) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644571321) (lf 792710508485935116) (lf 16644571321) (lf 16644571321)) (node (lf 1876069) (lf 7305676349792728727578) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 11208532131) (lf 85767947091996) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 6125039683181291503624) (lf 4765294659) (lf 4765294659)) (node (lf 893035) (lf 7453277332776530870314) (lf 893035) (lf 893035)) (lf 136348770959367)))) (node (node (node (node (lf 548875) (lf 9328869400) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 1116978477548617756) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907571876035) (lf 7674593206973476683784) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040943847) (lf 1071965575314260038) (lf 16040943847) (lf 16040943847))) (node (node (lf 109960827576454) (lf 900814492534374444) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 900814489246040108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 50032947060803) (lf 828753600296828940) (lf 50032947060803) (lf 50032947060803)) (lf 3195139)) (node (node (lf 14027071633) (lf 1026926274868150283) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1035933474257289280) (lf 1466419) (lf 1466419)) (node (lf 14497120404) (lf 6125012669280108625942) (lf 14497120404) (lf 14497120404)) (lf 3391789)) (node (node (lf 51129505521677) (lf 1116978477548142616) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559197) (lf 5682227753418909384712) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 7305658338692754096160) (lf 135805726941383) (lf 135805726941383)) (lf 3359067))) (node (node (node (lf 1597579) (lf 85771235524636) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 128649974415400) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 891813890416492552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811091)) (node (node (lf 81000834017446539126980612) (lf 102263909990452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 102260353220660) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 7674755338759085572108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3244301)) (node (node (lf 12013756563) (lf 1053952271081603083) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8634103157169387765832) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 828753600967917590) (lf 50033349713947) (lf 50033349713947)) (lf 3359031)) (node (node (lf 846764701413228692) (lf 1116992771199516696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691372719) (lf 7305577260705321746440) (lf 106115691372719) (lf 106115691372719)) (node (lf 827465) (lf 7969759141945038684196) (lf 827465) (lf 827465)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 1116978477548142603) (lf 9463472261) (lf 9463472261)) (node (lf 10920688686960707141640) (lf 109956934729768) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5436416071) (lf 7969903241739952013320) (lf 5436416071) (lf 5436416071)) (lf 8121147447)) (node (node (lf 385041) (lf 136348770959412) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 7379535399074901999670) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 7010456383720266088468) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 125353654517846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1117021358502264918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 7010483408616565243930) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 10625612834976808763408) (lf 1053952271081603096) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389105) (lf 8781325793804024987656) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407546245323) (lf 855785095410728998) (lf 131407546245323) (lf 131407546245323)) (lf 3375485))) (node (node (node (lf 1237127) (lf 6040125451) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 128649974726696) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125765) (lf 8781316788803793485836) (lf 119310502125765) (lf 119310502125765)) (lf 16711876792)) (node (node (lf 3288473613) (lf 102263910219834) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 900822185827434554) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 828753600833699860) (lf 14027432081) (lf 14027432081)) (lf 3293473)) (node (node (lf 50031738724379) (lf 1117018061242564708) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 765696606900404250) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497681061) (lf 7305703371390492999706) (lf 130307497681061) (lf 130307497681061)) (lf 3195211)) (node (node (lf 11476983971) (lf 774704903586414620) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 7305631303900850290696) (lf 13356277955) (lf 13356277955)) (node (lf 893029) (lf 972878685991010346) (lf 893029) (lf 893029)) (lf 2684551179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 9150620974244193681436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 828755799051681800) (lf 125907840344261) (lf 125907840344261)) (node (lf 909393) (lf 7969885257028256448574) (lf 909393) (lf 909393))) (node (node (lf 352267) (lf 94567328825388) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 8486421102795223040044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99740291179273090748661770) (lf 7969759128750899150860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3350935)) (node (node (lf 1543675923) (lf 1035933476740448320) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 9150620994035402981440) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 7010456384819777716246) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 10478164982626875817996) (lf 125351036780568) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244535) (lf 6272523563778688778248) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846502) (lf 7305703374689027883040) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 837755301926486044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 100061329932328) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 1071957875511640072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651)) (node (node (lf 112710479126669) (lf 109960491499572) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 918844280247222324) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 6051207677487115059220) (lf 130306155323595) (lf 130306155323595)) (lf 3162383)) (node (node (lf 29139004497941) (lf 112159514869836) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 1035940071327055948) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 7010555464011580047382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359035)) (node (node (lf 2214846491) (lf 1026922976333217816) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 5903633718300100444168) (lf 12819325111) (lf 12819325111)) (node (lf 6778593321) (lf 7453277329477995986980) (lf 6778593321) (lf 6778593321)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 94567328481320) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1053952271081603112) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899528713) (lf 5903624713299868942348) (lf 4899528713) (lf 4899528713)) (lf 2040055)) (node (node (lf 647199) (lf 918834388870463542) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 900819986804178998) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 7969687075554907602964) (lf 7449747535) (lf 7449747535)) (lf 3195163)) (node (node (lf 12215050374) (lf 136348770959446) (lf 12215050374) (lf 12215050374)) (node (lf 9076653869361651826838) (lf 1117021358502264922) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 828752501724708890) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 12953329821) (lf 136347495612440) (lf 12953329821) (lf 12953329821)) (node (lf 106115557171361) (lf 6272586614173472079880) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411962027) (lf 936849888703545382) (lf 131407411962027) (lf 131407411962027)) (lf 3473789))) (node (node (node (lf 40133852209157) (lf 125353654517800) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633913991695816810634) (lf 1117018059967332392) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502125705) (lf 7305604284502109274124) (lf 119310502125705) (lf 119310502125705)) (lf 1007725)) (node (node (lf 5435957257) (lf 1026922978950807610) (lf 5435957257) (lf 5435957257)) (node (lf 3288703017) (lf 1035930175722405946) (lf 3288703017) (lf 3288703017)) (node (lf 6107619411) (lf 7453250299084138692628) (lf 6107619411) (lf 6107619411)) (lf 3162407)) (node (node (lf 102814874558611) (lf 1117021358502264843) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 101166210785318) (lf 105015911276699) (lf 105015911276699)) (node (lf 125909249589412) (lf 909828290133966874) (lf 125909249589412) (lf 125909249589412)) (lf 3457357)) (node (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 6272631650169745866760) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 7969903260431649685546) (lf 7315693613) (lf 7315693613)) (lf 9328558104))))) (node (node (node (node (node (lf 90117) (lf 105557411430411) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 7527172387765978988572) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 7969732104954111623176) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 7453340386469849055280) (lf 15906676941) (lf 15906676941))) (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 1116987273641361452) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 7305631306099873546252) (lf 972891882211819716) (lf 972891882211819716)) (lf 2023663)) (node (node (lf 10805715085) (lf 1116994971498381370) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 9150620990736868098106) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352149) (lf 909828289731313684) (lf 14564352149) (lf 14564352149)) (lf 3326247)) (node (node (lf 1286173) (lf 837755296490422296) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 101166881923120) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7449927719) (lf 7453376403172240179226) (lf 7449927719) (lf 7449927719)) (lf 3244369))) (node (node (node (lf 1597573) (lf 136347495104523) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1035922479140667432) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 828759097586614280) (lf 13758931077) (lf 13758931077)) (lf 1657385143260282928)) (node (node (lf 1663115) (lf 1035922479140667403) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 1116987273641672748) (lf 103915460059301) (lf 103915460059301)) (node (lf 128656485138570) (lf 891813890684928012) (lf 128656485138570) (lf 128656485138570)) (lf 3211529)) (node (node (lf 10134659219) (lf 918844284475113544) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 1053952271081717832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549287205854838808) (lf 7305631311597431685142) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3309873)) (node (node (lf 86322065875085) (lf 109955995041816) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 7969624018563054534664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 843877) (lf 7305766425083811184672) (lf 843877) (lf 843877)) (lf 3506533))) (node (node (node (lf 4630585349) (lf 85771235803164) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 900822184887795752) (lf 26940786663433) (lf 26940786663433)) (node (lf 126457193447558) (lf 7305793433487435923464) (lf 126457193447558) (lf 126457193447558)) (lf 1728691)) (node (node (lf 6346382602072256233604) (lf 125351036878859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1117004865827602484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 7010438369321756573716) (lf 130306155323589) (lf 130306155323589)) (lf 3326223)) (node (node (lf 85771907383428) (lf 1053954470104891403) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 9150611993433217990732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777873) (lf 891813891356016662) (lf 1777873) (lf 1777873)) (lf 3522875)) (node (node (lf 4228112407) (lf 918839882200645656) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 828744803935240200) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 6494019617145101828134) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 105562176487464) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1053954470104891432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166948361) (lf 828743704692031500) (lf 48933166948361) (lf 48933166948361)) (lf 16577781943)) (node (node (lf 1433745) (lf 1116992772475125814) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1026920777310191670) (lf 16040468655) (lf 16040468655)) (node (lf 44535523156041) (lf 7231844334202947633172) (lf 44535523156041) (lf 44535523156041)) (lf 3440925)) (node (node (lf 48930482233367) (lf 136347495645195) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261814) (lf 891787500862357512) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442819) (lf 7969741122048971030554) (lf 15772442819) (lf 15772442819)) (lf 3260741)) (node (node (lf 2885984291) (lf 900805692213231644) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305052832) (lf 7674539163777948139528) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1062978719843958954) (lf 828759099868315690) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85771235328007)))) (node (node (node (node (lf 155655) (lf 9060401176) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 8412634117704157593628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 7010510420318724866056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 972881985465417790) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 819749699509993516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 8412580083304722071596) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882211803272) (lf 7969732107153134878732) (lf 972891882211803272) (lf 972891882211803272)) (lf 16510730430)) (node (node (lf 11879456905) (lf 918839882200645643) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 9150485886046581620800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14497235092) (lf 7674737328758622568468) (lf 14497235092) (lf 14497235092)) (lf 3244331)) (node (node (lf 51129237069837) (lf 85767946993688) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 936859781019861066) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 7305649331493499338784) (lf 61029808136231) (lf 61029808136231)) (lf 3178841))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 6040223784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7969786148149640167432) (lf 1630279) (lf 1630279)) (lf 974947)) (node (node (lf 42334217805837) (lf 1116987273641295883) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 9150638997438796218412) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 7305793435686459179020) (lf 42336231399437) (lf 42336231399437)) (lf 3326217)) (node (node (lf 10403111059) (lf 109960491647048) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 1053952271081750600) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885001) (lf 6493992586751244533782) (lf 16711885001) (lf 16711885001)) (lf 3473717)) (node (node (lf 103914654638221) (lf 837769590141796376) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405495) (lf 6051198663690790535176) (lf 106115691405495) (lf 106115691405495)) (node (lf 843849) (lf 7305658340891777351716) (lf 843849) (lf 843849)) (lf 3457387))) (node (node (node (lf 2483200005) (lf 1035913685531148316) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 1026926274868150312) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 7674737322161552801800) (lf 4899528773) (lf 4899528773)) (lf 958517)) (node (node (lf 7527046286980775231620) (lf 128649974415371) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 1117018059967332404) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697860) (lf 6125012668180596998164) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3162391)) (node (node (lf 84022336846697872777953286) (lf 1117004867103031372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1035953265466703958) (lf 105015642742935) (lf 105015642742935)) (node (lf 14497218720) (lf 7674737329858134196246) (lf 14497218720) (lf 14497218720)) (lf 3309887)) (node (node (lf 87045020344130017658339344) (lf 109957203165208) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691421881) (lf 7453160220494521352200) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288176133265261609002) (lf 7305703377987562766374) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321))) (node (node (node (lf 319495) (lf 109960491499560) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 136347495612456) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436416009) (lf 7453151215494289850380) (lf 5436416009) (lf 5436416009)) (lf 16712122584)) (node (node (lf 1187857) (lf 918836583665713163) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 9150620988537844842550) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 6125057704176870785044) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211553)) (node (node (lf 48929945329673) (lf 1053967664244621323) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 693636813839089686) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 7453250302382673575962) (lf 6778560549) (lf 6778560549)) (lf 3260743)) (node (node (lf 11476967587) (lf 1026906483658653724) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 6493974564656153624584) (lf 5033730115) (lf 5033730115)) (node (lf 7315742821) (lf 7674638261661448142890) (lf 7315742821) (lf 7315742821)) (lf 85770966892568)))) (node (node (node (node (lf 286739) (lf 125351036649479) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 1026906483659063324) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758931139) (lf 7969741112153366380552) (lf 13758931139) (lf 13758931139)) (node (lf 16040943791) (lf 972888582535184458) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 900814489514475564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 58829979623499) (lf 7305658327697637818380) (lf 58829979623499) (lf 58829979623499)) (lf 3227907)) (node (node (lf 14027202705) (lf 1026926277485690944) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1116998268757917760) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 6272586621870053474326) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 51129237020685) (lf 3489988632) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 5903588682303826657288) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 7674593220167616217120) (lf 135805726941351) (lf 135805726941351)) (lf 3440987))) (node (node (node (lf 1335443) (lf 819740903148535836) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 136347495333928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 909828288926007304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811059)) (node (node (lf 81000834017453136398098442) (lf 105557411659787) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 1053944574500094004) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 8781559983183671934988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3260685)) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 9150611991234194735176) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374922) (lf 7305658333195195957270) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3408183)) (node (node (lf 846764701413228684) (lf 900822184887795736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575607) (lf 7674512142180183867400) (lf 12953575607) (lf 12953575607)) (node (lf 827433) (lf 828759099465662500) (lf 827433) (lf 827433)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 1116978478823964700) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 109957203165224) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7969930263337716285448) (lf 44535120453641) (lf 44535120453641)) (lf 7986798679)) (node (node (lf 647185) (lf 837769595577647158) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 1062963875027648652) (lf 7305604288900155785236) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3293463)) (node (node (lf 100065692762246) (lf 126450683002891) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 1035953265466703962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 7305631313796454940698) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 10625612834976674545680) (lf 1117002666804314136) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 106115691389089) (lf 5903651732698609958920) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407546245291) (lf 882806693175001126) (lf 131407546245291) (lf 131407546245291)) (lf 3391869))) (node (node (node (lf 1368199) (lf 9328869416) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 136347495645224) (lf 129205167022243) (lf 129205167022243)) (node (lf 110514274869385) (lf 6272586616372495335436) (lf 110514274869385) (lf 110514274869385)) (lf 1007723)) (node (node (lf 5435957261) (lf 102260621656075) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 900822186095870010) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 6494019607249497178132) (lf 14027399313) (lf 14027399313)) (lf 3326241)) (node (node (lf 85231410240267290920763402) (lf 1053968763756265483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 909811794976522266) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307497435301) (lf 7969786158045244817434) (lf 130307497435301) (lf 130307497435301)) (lf 3244363)) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 7674566185375712411656) (lf 13624713411) (lf 13624713411)) (node (lf 893005) (lf 7453367404769078444074) (lf 893005) (lf 893005)) (lf 9328459800)))) (node (node (node (node (lf 1106053) (lf 126453166161944) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 9150638988642703196188) (lf 125355869642884) (lf 125355869642884)) (node (lf 15369576645) (lf 7010528434717234380808) (lf 15369576645) (lf 15369576645)) (node (lf 909361) (lf 7674737355146901635140) (lf 909361) (lf 909361))) (node (node (lf 614411) (lf 94564040146955) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 8633995055385167888428) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206375243971) (lf 828759097855049740) (lf 129206375243971) (lf 129206375243971)) (lf 3482023)) (node (node (lf 1812111379) (lf 1053947873035026443) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 9150639008433912496192) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 7305604289999667413014) (lf 66526426882121) (lf 66526426882121)) (lf 3178801)) (node (node (lf 10478164980977407000588) (lf 126450682626072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244527) (lf 6493884492663606050824) (lf 35738356244527) (lf 35738356244527)) (node (lf 1071983720075411622) (lf 882806692772347936) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163))) (node (node (node (lf 1089541) (lf 864776894657298443) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 100061598367784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 7305766411889671651336) (lf 127007083520195) (lf 127007083520195)) (lf 2023635)) (node (node (lf 95118293049477) (lf 9328836660) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 109956934729780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 6124994653782087483412) (lf 114912724082829) (lf 114912724082829)) (lf 3211535)) (node (node (lf 83417800140907063963435012) (lf 112159514902604) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 1117004865827684428) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388194831515674) (lf 7305703369191469744150) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391803)) (node (node (lf 2214846487) (lf 1035930175722176536) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 6051207670890045292552) (lf 12819325103) (lf 12819325103)) (node (lf 991305) (lf 7969786163542802956324) (lf 991305) (lf 991305)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 3489988619) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 1117002666804314152) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852101) (lf 6051198665889813790732) (lf 48933703852101) (lf 48933703852101)) (lf 16712130791)) (node (node (lf 647215) (lf 100064886997046) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 900819987072614454) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 6051252713483388846100) (lf 5302214727) (lf 5302214727)) (lf 3244315)) (node (node (lf 18143619768341) (lf 125351037190155) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 9150621013826612281444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 7305649328194964455450) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 12953329809) (lf 136347495645208) (lf 12953329809) (lf 12953329809)) (node (lf 106115557105825) (lf 6493947543058389352456) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411765419) (lf 972878685722574886) (lf 131407411765419) (lf 131407411765419)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 126452897726504) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 1053968763756265512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 7453178237092054122508) (lf 119311039013061) (lf 119311039013061)) (lf 893021)) (node (node (lf 3288604689) (lf 1035930175722176523) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 1116994970223034426) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 7674611227969055965204) (lf 5839151123) (lf 5839151123)) (lf 3211559)) (node (node (lf 85772310036618) (lf 1117021359777448042) (lf 85772310036618) (lf 85772310036618)) (node (lf 105015911211163) (lf 101166210834470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1062975421309026468) (lf 972878684917268506) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 6493992579054663139336) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 855785096081817648) (lf 7315497005) (lf 7315497005)) (lf 100064618266648))))) (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 900805693421453340) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 6272640657369000624136) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 7674737344151785357360) (lf 15906676909) (lf 15906676909))) (node (node (lf 79791760605869319544422404) (lf 136347495235595) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 7379517379178834346028) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 7453205258689818394636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577847487)) (node (node (lf 11879456909) (lf 900825487650652224) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 9150639005135377612858) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161584277) (lf 972878684514615316) (lf 14161584277) (lf 14161584277)) (lf 3457321)) (node (node (lf 18143888236565) (lf 900805692213133336) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 855780694075883568) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6912794663) (lf 7674737332057157451802) (lf 6912794663) (lf 6912794663)) (lf 3342673))) (node (node (node (lf 1138823) (lf 136348770959384) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311429) (lf 7010555456314998652936) (lf 125907840311429) (lf 125907840311429)) (lf 958563)) (node (node (lf 1155085) (lf 1053936877918584843) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8634103141776224976940) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 972878683977744396) (lf 1679437) (lf 1679437)) (lf 3227913)) (node (node (lf 10403094675) (lf 109960223178824) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 1117002666804428872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248486395928) (lf 7674566193072293806102) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3375413)) (node (node (lf 103914386186381) (lf 125351036878872) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893935505438) (lf 5534689829625983565832) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121016421) (lf 7969885240535582031904) (lf 8121016421) (lf 8121016421)) (lf 3539301))) (node (node (node (lf 1409392645) (lf 85767946993675) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 1116994970222805032) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 7674728314962298044424) (lf 1646665) (lf 1646665)) (lf 135255098540210)) (node (node (lf 7526974222789667537028) (lf 125353654517812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 126450683002932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 7305586274501646270484) (lf 114912724033677) (lf 114912724033677)) (lf 3195157)) (node (node (lf 1237015) (lf 1053954472319729740) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 9150621000632472748108) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777825) (lf 936849887629803542) (lf 1777825) (lf 1777825)) (lf 3211583)) (node (node (lf 1318945) (lf 1116998268757737496) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 7010438362724686807048) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 828755801064947750) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 1105927) (lf 105557411561483) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1117004865827602472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899512329) (lf 7010429357724455305228) (lf 4899512329) (lf 4899512329)) (lf 2039929)) (node (node (lf 1433739) (lf 864793387331960843) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1035927976699150390) (lf 11745452199) (lf 11745452199)) (node (lf 5436465229) (lf 7305631310497920057364) (lf 5436465229) (lf 5436465229)) (lf 3490077)) (node (node (lf 48929945346057) (lf 136348770959450) (lf 48929945346057) (lf 48929945346057)) (node (lf 16644513974) (lf 666609718516678668) (lf 16644513974) (lf 16644513974)) (node (lf 15772442787) (lf 6494019610548032061466) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 6644080675) (lf 918820090991149084) (lf 6644080675) (lf 6644080675)) (node (lf 869299194036617376) (lf 7969687068957837836296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071985919098699946) (lf 7010555475006696325162) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060024331)))) (node (node (node (node (lf 155659) (lf 9328836632) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 9150503880653881835548) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512800755716) (lf 7305658325498614562824) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449960551) (lf 936857586492899398) (lf 7449960551) (lf 7449960551))) (node (node (lf 900799099506311300) (lf 837764092583575563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 9150449846254446313516) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 6272640659568023879692) (lf 1663051) (lf 1663051)) (lf 3162371)) (node (node (lf 14026940553) (lf 105559156588555) (lf 14026940553) (lf 14026940553)) (node (lf 105564995960976) (lf 9150503900445091135552) (lf 105564995960976) (lf 105564995960976)) (node (lf 118761350267028) (lf 7969885233938512265236) (lf 118761350267028) (lf 118761350267028)) (lf 3309867)) (node (node (lf 18143888187405) (lf 1026906483658555416) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 5460866824533992112136) (lf 12685107357) (lf 12685107357)) (node (lf 131407143526599) (lf 6494001599448057430048) (lf 131407143526599) (lf 131407143526599)) (lf 3227993))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 125351036878888) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 855785093397463048) (lf 47834058006599) (lf 47834058006599)) (lf 974899)) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 1116992771199516724) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 7674737324360576057356) (lf 44535388872717) (lf 44535388872717)) (lf 3178765)) (node (node (lf 12013723795) (lf 1026930672914726923) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1117002666804461640) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 828752501456273430) (lf 16711885001) (lf 16711885001)) (lf 3506485)) (node (node (lf 103914386137229) (lf 900819985864507416) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405487) (lf 6272559592575707807752) (lf 106115691405487) (lf 106115691405487)) (node (lf 843817) (lf 7305676355290286866468) (lf 843817) (lf 843817)) (lf 3506539))) (node (node (node (lf 4630683653) (lf 1053928081825431563) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 1116998268757737512) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 7969885227341442498568) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495)) (node (node (lf 139275) (lf 136347495333895) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1117019159478976564) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 6493947549655459119124) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 9328869462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 1117018059967332438) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 7969885235038023893014) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 1026930672914726936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115691421873) (lf 7674521149379438624776) (lf 106115691421873) (lf 106115691421873)) (node (lf 109412288176133265261412394) (lf 7453277330577507614758) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3187075))) (node (node (node (lf 581639) (lf 112155286634507) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 125351037190184) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973286921) (lf 7674512144379207122956) (lf 5973286921) (lf 5973286921)) (lf 16712122552)) (node (node (lf 1140957193) (lf 918836587893719098) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 9150639002936354357302) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 6272631656766815633428) (lf 14027432137) (lf 14027432137)) (lf 3244321)) (node (node (lf 48930482233353) (lf 1053967666459263076) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 693636814241742870) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076771388835266596) (lf 828759098794573850) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511)) (node (node (lf 12013838499) (lf 1035913683047612444) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 828750301493461000) (lf 5033746499) (lf 5033746499)) (node (lf 7315742797) (lf 7969786166841337839658) (lf 7315742797) (lf 7315742797)) (lf 85771235328024)))) (node (node (node (node (lf 548883) (lf 125353386082328) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1116978477548650524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543875) (lf 8781397851398063046664) (lf 15369543875) (lf 15369543875)) (node (lf 16040911023) (lf 1071975470918910040) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 918828887084204043) (lf 106507) (lf 106507)) (node (lf 11068532859376786292748) (lf 8633977040986658373676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 58829979639883) (lf 6494019602851450667020) (lf 58829979639883) (lf 58829979639883)) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 1035933476472012864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 1116998268757950528) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 6493947550754970746902) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3457325)) (node (node (lf 10477894764999764770828) (lf 100059182333976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864795044787617948) (lf 6051162634893771505672) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 131407143297191) (lf 7305676353091263610912) (lf 131407143297191) (lf 131407143297191)) (lf 3473755))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 900819985864507432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 936849886690279432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 679987)) (node (node (lf 86321394720901) (lf 109960223064116) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 1116994970222805044) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 5682272796012252938260) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 1117002666804314123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 9150620998433449492552) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388745191374874) (lf 7969759134248457289750) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3424567)) (node (node (lf 846763051944411276) (lf 918836583665713176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 7969660047360073564168) (lf 12953575599) (lf 12953575599)) (node (lf 8121000009) (lf 7010555471708161441828) (lf 8121000009) (lf 8121000009)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 94567060045864) (lf 11074084997) (lf 11074084997)) (node (lf 25841543503907) (lf 1026930672914726952) (lf 25841543503907) (lf 25841543503907)) (node (lf 5973286983) (lf 5534689831825006821388) (lf 5973286983) (lf 5973286983)) (lf 7986798647)) (node (node (lf 253963) (lf 900819990092513334) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 864791189785149494) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 7453178241490100633620) (lf 5436465227) (lf 5436465227)) (lf 3326231)) (node (node (lf 10134634630) (lf 126453166162006) (lf 10134634630) (lf 10134634630)) (node (lf 9076653869361651925142) (lf 1117018059967332442) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 7969714100451206758426) (lf 15504023779) (lf 15504023779)) (lf 3473729)) (node (node (lf 106113677893777) (lf 1117004865827602456) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 6051225685288554807304) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307900137643) (lf 891813892429758502) (lf 130307900137643) (lf 130307900137643)) (lf 3416479))) (node (node (node (lf 1630343) (lf 125353386082344) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1035953265466703912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013063) (lf 828747003226963980) (lf 119311039013063) (lf 119311039013063)) (lf 1007707)) (node (node (lf 2214731785) (lf 102263910252602) (lf 2214731785) (lf 2214731785)) (node (lf 3288719401) (lf 9150485882748046737466) (lf 3288719401) (lf 3288719401)) (node (lf 114912656949392) (lf 828755799856988180) (lf 114912656949392) (lf 114912656949392)) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 1117019159478976519) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 792723702222815268) (lf 105016045559963) (lf 105016045559963)) (node (lf 129757741859012) (lf 855785094605422618) (lf 129757741859012) (lf 129757741859012)) (lf 3342667)) (node (node (lf 15235080355) (lf 1116978477548339228) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 7969714090555602108424) (lf 14161584323) (lf 14161584323)) (node (lf 892973) (lf 7674737340853250474026) (lf 892973) (lf 892973)) (lf 94560952975371)))) (node (node (node (node (lf 1138821) (lf 128652189450264) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 918828887084204072) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 7305676339897124077576) (lf 13490495621) (lf 13490495621)) (node (lf 7449747505) (lf 7969885260326791331908) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155211) (lf 94567328858156) (lf 1155211) (lf 1155211)) (node (lf 103915728511147) (lf 9150503889449974857772) (lf 103915728511147) (lf 103915728511147)) (node (lf 112163810721930) (lf 7305703363693911605260) (lf 112163810721930) (lf 112163810721930)) (lf 3547567)) (node (node (lf 3422724115) (lf 1116998269764829248) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 918844281186779208) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 7969687076654419230742) (lf 48934106505241) (lf 48934106505241)) (lf 3211569)) (node (node (lf 10478164982626875768844) (lf 136347495235608) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356244511) (lf 7010393326728413020168) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108012517094375590) (lf 891813892027105312) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795))) (node (node (node (lf 872488965) (lf 900805696709787676) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1026920777309929512) (lf 26940786663461) (lf 26940786663461)) (node (lf 109964519030918) (lf 7453340364479616499720) (lf 109964519030918) (lf 109964519030918)) (lf 2023603)) (node (node (lf 112710479093893) (lf 6040223755) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 109957203165236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 6272568606372032331796) (lf 130305886871749) (lf 130305886871749)) (lf 3244303)) (node (node (lf 10182728842672787832836) (lf 1026932871938015243) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091751) (lf 1026932871938129996) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869901) (lf 7453277321781414592534) (lf 6241869901) (lf 6241869901)) (lf 3440955)) (node (node (lf 4228128799) (lf 1053944574500093976) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 6124994647185017716744) (lf 12819292335) (lf 12819292335)) (node (lf 991273) (lf 855785095276511268) (lf 991273) (lf 991273)) (lf 3424627))) (node (node (node (lf 13221601413) (lf 9328558120) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 112156226453544) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416069) (lf 6124985642184786214924) (lf 5436416069) (lf 5436416069)) (lf 16712130743)) (node (node (lf 81605370723245044590002182) (lf 1035927979182309430) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8633977046484216512566) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 6125039689778361270292) (lf 7449731147) (lf 7449731147)) (lf 3277083)) (node (node (lf 13745439023113) (lf 125353654517850) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 9150639028225121796196) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 828753601236353050) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 105563922071696) (lf 1117018059967332376) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115288670369) (lf 828747002958528520) (lf 106115288670369) (lf 106115288670369)) (node (lf 129207851638955) (lf 1071957877524906022) (lf 129207851638955) (lf 129207851638955)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 126450682626059) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 1117019159478976552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 7969687071156861091852) (lf 114912455598217) (lf 114912455598217)) (lf 1711434936395595868)) (node (node (lf 5436088337) (lf 1035930178205564986) (lf 5436088337) (lf 5436088337)) (node (lf 4362477609) (lf 1026922976333479994) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 7969759133148945661972) (lf 1728707) (lf 1728707)) (lf 3227943)) (node (node (lf 102265051635850) (lf 85764591550488) (lf 102265051635850) (lf 102265051635850)) (node (lf 102816351084699) (lf 792727000757698602) (lf 102816351084699) (lf 102816351084699)) (node (lf 129757741613220) (lf 7453340374375221149722) (lf 129757741613220) (lf 129757741613220)) (lf 3539277)) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 828752500516749320) (lf 15235342531) (lf 15235342531)) (node (lf 15906726117) (lf 909828291610361904) (lf 15906726117) (lf 15906726117)) (lf 100064886702104))))) (node (node (node (node (node (lf 286725) (lf 109960491499544) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 8486403079600620503068) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953832472922519257092) (lf 6494001586253917896712) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906480301) (lf 7969885249331675054128) (lf 15906480301) (lf 15906480301))) (node (node (lf 79791760605869320014209030) (lf 136348770959400) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 9150404810258172526636) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 7969714092754625363980) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023615)) (node (node (lf 14026940557) (lf 900825483422728203) (lf 14026940557) (lf 14026940557)) (node (lf 105564995961004) (lf 900825484362317888) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564237461) (lf 7305793440084505690132) (lf 14564237461) (lf 14564237461)) (lf 3162411)) (node (node (lf 18143888236557) (lf 918820090991050776) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 909823889604427824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808365639) (lf 7969885237237047148570) (lf 61029808365639) (lf 61029808365639)) (lf 3424599))) (node (node (node (lf 1204359) (lf 85771235426332) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 100059182432296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543813) (lf 7305703361494888349704) (lf 15369543813) (lf 15369543813)) (lf 958547)) (node (node (lf 24740957888517) (lf 1053936880133685292) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125925) (lf 9150611975841031946284) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 7305766414088694906892) (lf 44535388921925) (lf 44535388921925)) (lf 3260681)) (node (node (lf 12013707411) (lf 109960491614280) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 1026930672914874440) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777865) (lf 7969714098252183502870) (lf 1777865) (lf 1777865)) (lf 3391797)) (node (node (lf 88521223348365) (lf 126450682724376) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893667069982) (lf 5682263782215928414216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040457) (lf 6494001601647080685604) (lf 6913040457) (lf 6913040457)) (lf 3359083))) (node (node (node (lf 2483134469) (lf 85771235835932) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 900825483422728232) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 7969876220142187741192) (lf 44535120453701) (lf 44535120453701)) (lf 991349)) (node (node (lf 7527046280383705464964) (lf 126450682724363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 136347495612468) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 7674521155976508391444) (lf 130306155323533) (lf 130306155323533)) (lf 3227925)) (node (node (lf 30238650343447) (lf 1117004865827602439) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 9150639015030982262860) (lf 105015642841255) (lf 105015642841255)) (node (lf 1712289) (lf 972878684648833046) (lf 1712289) (lf 1712289)) (lf 3244351)) (node (node (lf 18144022470681) (lf 918844280247222296) (lf 18144022470681) (lf 18144022470681)) (node (lf 175926223028256) (lf 7231799291609604079624) (lf 175926223028256) (lf 175926223028256)) (node (lf 58830516477995) (lf 828759099599880230) (lf 58830516477995) (lf 58830516477995)) (lf 3424633))) (node (node (node (lf 73735) (lf 105562444922920) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 125351037157416) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973352521) (lf 7231790286609372577804) (lf 5973352521) (lf 5973352521)) (lf 1693419988264583256)) (node (node (lf 1433735) (lf 900822189115768890) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1116992771199778870) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 7674566191972782178324) (lf 5436448841) (lf 5436448841)) (lf 3522845)) (node (node (lf 18143619751945) (lf 1035953265466703883) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261814) (lf 792710508083281932) (lf 136352328261814) (lf 136352328261814)) (node (lf 8634112179769926238370) (lf 828755800259641370) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591)) (node (node (lf 2886000675) (lf 85767678656540) (lf 2886000675) (lf 2886000675)) (node (lf 869298094524989600) (lf 6051252706886319079432) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1941613) (lf 7305703380186586021930) (lf 1941613) (lf 1941613)) (lf 94567060045835)))) (node (node (node (node (lf 286731) (lf 6039994379) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1035913683047989276) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495683) (lf 7453232278088559411208) (lf 13490495683) (lf 13490495683)) (node (lf 13503516619794991923246) (lf 972886383511928902) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 109960357789828) (lf 864785690750451723) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403915789) (lf 7527172396562072010796) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 6494001588452941152268) (lf 50033081294923) (lf 50033081294923)) (lf 3187075)) (node (node (lf 11879587985) (lf 1026926277217255488) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 1026926274868330560) (lf 105564995944592) (lf 105564995944592)) (node (lf 14094467220) (lf 7674755343157132083220) (lf 14094467220) (lf 14094467220)) (lf 3375405)) (node (node (lf 51129505521685) (lf 1053928081825431576) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559213) (lf 5534653800828964536328) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526567) (lf 828753601639006240) (lf 131407143526567) (lf 131407143526567)) (lf 3277145))) (node (node (node (lf 1335435) (lf 85765396856843) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 126450682724392) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 882806691161735176) (lf 56630687899719) (lf 56630687899719)) (lf 1007667)) (node (node (lf 81000833945388945089052676) (lf 100064886702132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 900822184887795764) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 7969885229540465754124) (lf 51132727140365) (lf 51132727140365)) (lf 3195149)) (node (node (lf 14161207443) (lf 1026930675532202056) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 8486529204579442917448) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398212635) (lf 7969732112650693017622) (lf 51133398212635) (lf 51133398212635)) (lf 3522869)) (node (node (lf 720662262378037388) (lf 1026920777309929496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575611) (lf 828743704423596040) (lf 12953575611) (lf 12953575611)) (node (lf 991333) (lf 7453250307880231714852) (lf 991333) (lf 991333)) (lf 3539307))) (node (node (node (lf 4630814725) (lf 1053928084040663068) (lf 4630814725) (lf 4630814725)) (node (lf 3288670217) (lf 918844280247222312) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852103) (lf 8781541966586139164680) (lf 48933703852103) (lf 48933703852103)) (lf 8121147479)) (node (node (lf 253969) (lf 136347495333899) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1117021358502264884) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027697804) (lf 828747003763834900) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3227927)) (node (node (lf 84023517546408279848181766) (lf 125351037157387) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 1117019159478976598) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913040483) (lf 828750302701420570) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 10625612834976808796176) (lf 1035937872303685656) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421857) (lf 7969669054559328321544) (lf 106115691421857) (lf 106115691421857)) (node (lf 109412288167125515646877738) (lf 7969786164642314584102) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3219847))) (node (node (node (lf 1122439) (lf 112159514787880) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 126450683035688) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614661) (lf 7969660049559096819724) (lf 114912455614661) (lf 114912455614661)) (lf 136905708208312)) (node (node (lf 2214731789) (lf 102260353220619) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 9150449853951027707962) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 6493992585651732906004) (lf 114912724066449) (lf 114912724066449)) (lf 3277089)) (node (node (lf 1269787) (lf 1117018059967332363) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 101165137043478) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 130307497681093) (lf 7010555466210603302938) (lf 130307497681093) (lf 130307497681093)) (lf 3342663)) (node (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 6644392003) (lf 7231844327605877866504) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 909828291207708714) (lf 7315742765) (lf 7315742765)) (lf 9060024344)))) (node (node (node (node (lf 548899) (lf 125353654517784) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 9150611967044938924060) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758963909) (lf 6494019600652427411464) (lf 13758963909) (lf 13758963909)) (node (lf 131407344877742) (lf 7674737351848366751806) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 221195) (lf 94563771711499) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 9150485875051465343020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99739700883462732043010058) (lf 7453250294686092181516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3318163)) (node (node (lf 1204243) (lf 1035933474257109003) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9150611986836148224064) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 828747003898052630) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3506477)) (node (node (lf 10478164982626875818004) (lf 109955994943512) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564735) (lf 6124949611188743929864) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 7453250305681208459296) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139))) (node (node (node (lf 1597603) (lf 837755296490422283) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 918834384642424872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 972878683709308936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 111830139851395718072385586)) (node (node (lf 95118293082253) (lf 109955995041803) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 1116998268757737524) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 5903633724897170210836) (lf 114912724082885) (lf 114912724082885)) (lf 3326221)) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 9150639012831959007304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696388745191309338) (lf 828759098526138390) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3522871)) (node (node (lf 846764701413179532) (lf 102260621656088) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911309487) (lf 5682272789415183171592) (lf 105015911309487) (lf 105015911309487)) (node (lf 8120999977) (lf 7305703376888051138596) (lf 8120999977) (lf 8120999977)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 94560953106443) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 1035937872303685672) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 5682263784414951669772) (lf 48933166964745) (lf 48933166964745)) (lf 7986667575)) (node (node (lf 385055) (lf 918834384642424843) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7527172402059630149686) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 7674539170375017906196) (lf 5436465223) (lf 5436465223)) (lf 3162395)) (node (node (lf 100065692762246) (lf 136347495612427) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 1117019159478976602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 6493992588950267789338) (lf 15772459235) (lf 15772459235)) (lf 3506497)) (node (node (lf 10805813393) (lf 125351037157400) (lf 10805813393) (lf 10805813393)) (node (lf 106115557171377) (lf 6125012661583527231496) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411962059) (lf 909828290939273254) (lf 131407411962059) (lf 131407411962059)) (lf 3441021))) (node (node (node (lf 1122313) (lf 125351036780555) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1053967664244621352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 7010456379322219577356) (lf 114912455614601) (lf 114912455614601)) (lf 1007675)) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 9150503897146556252218) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 7305676346494193844244) (lf 1728595) (lf 1728595)) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 1117019160754192486) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 792723702625468452) (lf 105015911276715) (lf 105015911276715)) (node (lf 129757741858980) (lf 891813891624452122) (lf 129757741858980) (lf 129757741858980)) (lf 3375437)) (node (node (lf 12013887651) (lf 7379517370382741323804) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 6125057697579801018376) (lf 15235326147) (lf 15235326147)) (node (lf 7315693645) (lf 7969885246033140170794) (lf 7315693645) (lf 7315693645)) (lf 94567328481304)))) (node (node (node (node (lf 1204357) (lf 136347495104519) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 94564040146984) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907571875973) (lf 7453250292487068925960) (lf 125907571875973) (lf 125907571875973)) (node (lf 892977) (lf 7969930297422576746566) (lf 892977) (lf 892977))) (node (node (lf 1269899) (lf 1026915279751708683) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1035922479141011500) (lf 97318390292621) (lf 97318390292621)) (node (lf 128656552321162) (lf 7453277316283856453644) (lf 128656552321162) (lf 128656552321162)) (lf 3383707)) (node (node (lf 5570207763) (lf 1116998268757737483) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 828750302432985110) (lf 66526426882073) (lf 66526426882073)) (lf 3244337)) (node (node (lf 88521223397525) (lf 900814488306286616) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 7305541231908302716936) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108016365720617126) (lf 909828290536620064) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424613))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1035927976698888232) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 7674701293364533772296) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1859795)) (node (node (lf 112711552835717) (lf 9328869428) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 1053952271081603124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 6493929535256949604372) (lf 112713566560397) (lf 112713566560397)) (lf 3260687)) (node (node (lf 10537312403) (lf 1026932874555457612) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 1117004865827717196) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869853) (lf 7969786155846221561878) (lf 6241869853) (lf 6241869853)) (lf 3473723)) (node (node (lf 2080595991) (lf 1116994970222805016) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 6272568599774962565128) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 598057) (lf 7674737337554715590692) (lf 598057) (lf 598057)) (lf 3506547))) (node (node (node (lf 11074183301) (lf 100059182333963) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1026932871938015272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 6272559594774731063308) (lf 44535120437257) (lf 44535120437257)) (lf 2023655)) (node (node (lf 1187979) (lf 1053942377691824182) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 9150485880549023481910) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 828750302298767380) (lf 7449731143) (lf 7449731143)) (lf 3375389)) (node (node (lf 48929945346069) (lf 126450683035659) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886417590) (lf 9150639029324633423974) (lf 12886417590) (lf 12886417590)) (node (lf 15504007363) (lf 7305658335394219212826) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 1335331) (lf 1117019159478976536) (lf 1335331) (lf 1335331)) (node (lf 869299194305118384) (lf 7010456377123196321800) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071986469458690250) (lf 7674737338654227218470) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 126453166161960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 1117021358502264872) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 828750301761896460) (lf 119310502109321) (lf 119310502109321)) (lf 1941693)) (node (node (lf 5436219409) (lf 1053944576715079738) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1116994970223067194) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 828759098391920660) (lf 1728659) (lf 1728659)) (lf 3260711)) (node (node (lf 837755303000948874) (lf 774704900767711256) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 855787295844221098) (lf 909820591069544490) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892455) (lf 7969849208440028119066) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 24741763391523) (lf 9150422815860589019164) (lf 24741763391523) (lf 24741763391523)) (node (lf 14161633475) (lf 7305649318299359805448) (lf 14161633475) (lf 14161633475)) (node (lf 15906726093) (lf 972878686393663536) (lf 15906726093) (lf 15906726093)) (lf 102258473893899))))))
set_option maxRecDepth 524288 in
private def p30462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c0a54f7f813e1be2384c70904c939160508e448d7f01bc02a808c8a6314c42978e4681bb1afc06e4f5b80aa39b237cc11301d11b3e37c80b08d931ecc36446bd80ce037403386bd0f821b3c7ad814a9efb0f0c0e54f7b820e06da7bcc0991e213dde3b286a08d2f019c04d86971ec13dd625284f49ddb3bb406e4f7385a23b1a3b8c7cf0ee13dc605082dd01d1127e051849e8d73019c06e86b90f9a1a8404180071ea93bbe06e8eef02991da606e86b90d7a1f343e086a10ed2020400484309edf01cc16f80e89edb117c2754f698382025c7b44f6b86661c027b4c12106663c422c4c5891c8d3d9e01e80b09ecb1a943854f6189aa019c1f68f609ec7019c7b0c45308653d7e06e86bd0d4a020a361c6c301b93d76033816102993d6e19682329eb31a943c14f3182c23cc27abc6b901b93d5613c82269ea7017c0a14f5180ce08fc020807e9e9f1a9438f4f4d82c203d412182cb0e013b46033804308ca0202380c0671dea1e6c38082250026001c7684ef580ce1aa43698ef49ddb3bb411447498f661d227a5c27f06093b6600c80dd1db21a42386c79b0e19055e038815682ab01c40aa4f4980e2048c0aa47618f821d827a3c1eb0581054e09181528edf1d343b74f4587a20c32206c7c10ec2103237cc6f901b90a9602d82a51e8707ac10846bb8d76037276dc36d01ba3b6c0b94f419e520f2279fcf1503953b8e0f48ee29e7b017c78c4f3b8d4a1ac279cc1210295097e1b6825e8f6f01cc3db4f378132097a79ac2f707913cce20d85748e771f5439d4f3180ce03d40dd81cb02963cbe77886ec9e4f04147934f2d821e0c32795c7850e9a1ada21ec07507e210f2784c09d020a0abc7844f298f8e1d4a793c2af06113c9616f82329e4719f43e287d50fa53c86210857a8e0b1cac3dc87049e3f3b540e74ed380e23b4a3dbc2df0f6d1f1e3e487c68d831b0406e47398c960c54193469f878a1a7c39c4f1d83b20f8a78dc31506493b0e0818ec28d33040434c4f1983d20842787c64b1e1d054e038833f02a53c3e18a8f0e8e13037476c87088e0f1f343834f178f821bf278ac6ed0d4b1f043524f0b80d6090c7854f1382c2072a788c06901ba3bbc0a84f0f864a07d41b84f0d8fbe1ce2785c03f00fd1abe3e786ae9c8f18dc33e8e470f753c2602d80c29e0f1bec782c7cf0e113bb677686fc9df301ac77c4f038372061c774c0dd015e1be635c87cd0d591a6604e805101851a5e3b780dd0d321b0a347c6f90e021a3c34b86a10eda3ba2780c6bd01b93ba677480829dff037421986bd1dfb1f043b44efb8e021e6c3b64ef983ce089a77bc1a703b93bd603f800502951c7605682ff0d5e1f3c38e408980a60222779c0a301d13bae77580dc9de31f043674eef8d9e3bb63e086bc9dd71afc73b814a8e471a5c3914ee9801210ca761c09d034e3b0a365c7cd0d953b9e034804101ea0584772c07f1d8b037476286a09dc70bac770c073067a08ca36ec7b30db93b3676686f89dbf06fc0a54edd8f9a1be236cc7cf0db11d963e687649db71b6476cc7cf0d753b5e37481cc9dab037476286e882fb027c0be4ed38246054a368c6d10f661bfa768c14b00fe3b3e3658ecd8f9a1a82765c7cf0d89086e050821a8947028c2514ec98d2e1c0213cc70101ba1a5c360421b85ce09e2109c2130042086a0c0c09f03013b1e0f38224830304ac0c0471b85fe037438d8ec58f9a1ae2761c05901853b0603982eb0f6f07a4119408f80de023a34dc69b0f6d3afe01180370421396e02b8e5a8fa31f4433e4eb58836142239bc09f03011a7634e873683eb3ad439c41f383e607d43224ebd8a5619aa75dc171032d1c9e3ea87269d73105c2844eb78cba0d74337474f9ce600e234fc69f0e9d1cc63ef87309d6b1f7c3924e75864e1ca633e8e750e51199e32386669d67052419c47bd8f7a18da3c8c7910fbe1b7a758c6590d153abe03e851d179d3ab6217807d18613aae02f82149d531e5c3ce87409d4f1f7c3c84ea583b2152a751c38107060c7c13b4ea18dc63a7e3e487289d3b02e40eb81b29d3707e417482769d330b9c13a4e9785ca09da74ac6030842132a749c5290cd53a460f681eb07093a3e0f582a304e93a361d783809d1701bc08580889d130fe424e4e8781460fe42514e858246050a741ce8318a611446264e8388ce11546254e81828600cc10b4e7f87160e1273ec38f0d01022e0378109011539ee00480050002135c22785130862053473cc76b1cef1ecc3684e758f921f5a739c1ed03de1912738c075087939be03a866b0cb6110a736c1091cd701bc0444e698212399e037847f011519c629686709ccb19643374e6380de042c0464e6187ba0c3224ec0a30939396605183f31cb1397e03a846f07e210fa72ec06f08ee10fa72dc06f021a11f40454e59896e127272bc4770879395633e83c50fa61f543a84e538c0e39461c986809c9f0e443404e4d8a7a19d424985ed1c9714cc724c67d0f22391e3ef87d09c8b0ba413c4e4383e209d2720c6750bda124c2e64e3f852638f633e87150f721f6271dc6070d0138e633a853d092614e271bc5951c4d38d60948133036138ce27980e89c63191c327851f0ccd38be099817a9c5b191c32886669c5713f427f80389c5319dc18b839906dd389e0f882e50475389633a84f90a65388e17d85f50525) (ReplayFast.packedGroup 6 0x1ac3b68efd1d923c040078226a08b027408180e8a087007c10850418cfe132a81fc3f108e239c281ec05d018940ee1b683a8a073017c10b503787da11647bbc4331eee020a81ac11101d140ce0c680aca0630b341e183a2a05f010c07b824f08ca020a816c55d0bbd40ae16683c30d821d1c1d1502981e212ac02480b0a04f010c2268433204b3ddc040502380a20312810c09f01d2009c0bd501f8c0e134280ec2e106113f4e0568fd30399406e0e18333029540660798049095a02c27e7c5fd1f9d403e087900f1ded405e2358082a02b1204048501382260c22808c035024e04a422185918b1a1644322500f9d860ad41ed500d8a5a0da2805c3fd07f6191276dc09905a63b6a384c09905a60db438450099d9a089a803c2e107a23ff21edc3db0d0140160d58680857f0ad415f500383c23d44800cecd04493ffe23c808c9ffb044c1864ffb848e01fa7fcc7b30066050a7fbc3d70d013fd601e845f095a3fce0408ff19e7602ba7f7c5ff0bc53fb62ff8e4e9fd7007c7354fe98aae15d27f3c2e306093f9603880e89fc7044c27a4fe187aa0b847964fdf85aa3c027eec2b50d013f6e26c875a8e8b0acc3a24fd985c21be27ebc55d0bc53f5601a8e709fa71abc3754fd185de03a27e7c5570bc53f3678a81cc9f970c541b74fc9895a02ba7e3c32d077d3f160c4813c9f8710a401b82169f830c943938fbf8ea20f127dec14d1cee00623a2c1030e893e2e15c8f8a9f773c343e84fb98eb61b0c350876f0106002421841ef8bfe07ba09dc7b502753ede11386fb0ebe102a76bc75b1dad3ed62b5820a9d233a441084fb38f1207327d8c3f108853ebe01482109f5b15fc2214fab8d2a1c927d4c5851f4f0fa42194fa587a60d7a15fc4c7018d0aee15f867f057507be10881ef0bc53e8e2ff86808f133d8c37646378f1218da7d0c6c501013e063658ede9edb041c26280c69ed318041604f678d623d8e363813c87ef19f43ac83c687eb0fdc1fa86449ebb016c15c84c9018d3d5e03f8ecf1dbd3d5639887249e9b0424787c0531cd51c76078804705121c72781c77b0fad3bee0b08ede9ddb1bfc3a483a68e8b3e3427a42bd80b2069c15e43599e0a1d121a8c3510c7a0d62773cefb08651af603986bc8e3b025438e46cf812a1b3a740c06b1ea91f7e0358eec8fbb03bc781469789b61a5a347c06d0d1d1f6e0dd8ee68dfb01ac37e425f8132097a3ecc0f91ed91f5616b8f688fa7017c74047cf83763e023e6c0750df11f260dd8f5c8f8306ec7a647bd89ae3d8a3dcc0951ecd1ed633b8f0e8f67017c108408380ce020a03fc06700fd021603380848103019c040408780ce021a2e6c6730b99173e33985ce8b9719cc2e545c98ce6172229dc6750a7514de33a85368a6719d4299456d8c9215b20b9c09702e508960358224816302540584261813209820bac09702e905de04b8176886b01b421a443380da10ca056c0950159126604d8498886301b4218443980da10e221bc06d086d08ae035822a844f01ac113422980d608a20a8c06902a10536034814c829f01a40a7414b80d2052a24bc09b092d02be04a80ae8167025405943298c960ca2193c64b064d0cae325832a864b192c1924265813209921b7c67706dd14e633a85388a6b19d429a43738cee0dca1b8c67706e1098e04c8262811301c404447ab8f921ef23c3c7c90f0d1cd63e487348f3f1f243cf479d8faa1f4a388c7d50e211b863ea86e08d271f04349478d8f821e3237bc7c10ded1b1e3e086c68eb71f347ab468d8f9a1a323acc75b0eb11d0e3ad87428e5f1d6c39747198eb61c62373c75b0dcd1e5e3ce87968f131e743c4477b8f3a1dea372c79d0dc91e9e3dc87aa8ef31ee43bc47a18f721e8234ac7df0d291e163ef87a68e9b1d343c2479b8f361ed23c7c7b30f1d1bbe3d986ee8d231f3c348475f8f9e1d7a37ac7cf0de919f63ee867c8faf1f6c33e47d38fa619f23dfc7d90cf91eee3eb867c8c6f1efc31b46958f7618da00cc69500311a4e34980188d231a4400c468d8d1a006279fc0f500ce3cfa7cfc36d03820b4c1d14f7380d63dca76fc12100d23b7a7cac1b91f293c960398f249e37192c78d4f9d8cb63af274dc0a11d353a5e0508e969d33028474c4e8f81423a3a72bc0751cad032e04e80ca818f02740634e3780e638da119c0730465128605184a0847701cc11d423780e608da11ac073046908e6039823884fb028413e4275814209d213bc0a104ed390e0508e4284f7028413d443f80ea10fa048c06f0121031604e80c48187027406140c9813a0322046c06f011938be04f8e2e82f7027c0bd417f813e05fa220c07508813e6e1fc8e709cc701547314e6980ae39a2713c0731c4d1b1635187cf0d8a04f27ccc6030d013e5e0b681cc9e7f3cfc03f4f95812e046c0c281729f27131427a4f918e561c563dc87149e1703dc7854f8d898e1a0215ec103013a031406181dd1f1a181c1c782bc9f1f3ce40ee415980e205627c6c103013a031406186071f170adc3404f89859a03ec1e182fe9e730e3c71d4f2f83823ce479781ca9e73070403583331e713e1e02881011cd53bd602c8142888701d42214ec787160e0a3a5cef50e8f1e6c3a546fd85ae07041b68ec707521bf43e087468eeb1d343ba4f8580aa3a2a36bc7cd0dad3e0e04a80f10512011c0564f818232)) (q (ReplayFast.packedGroup 6 0x3572045d0e90f6a22743fe88310062007442788111986149c2a4894d125639c404581491a862f0c2298d449987330c705851f1299330e1cb894d21ee1f0c718484f8cfe1ed407280df06120f9a418c84710621ed405180a1198620fc2d788491f9e34a44274cc38c063442418c847014602744188cc30a7a20fc26884211a2316bc4244cc399860c5c32886470cee19f43ce872f0f8a3c6c1938d110cce07f409b88490a32142c31f85769a5309642498dee9a23082478d4cc3814602842f785f9109e3f3c42448018bf6200265fc5f50f3932f666f8ccf030e318a44ec88b0f6a43a444e809f0fee1ff441681711a2e052444c48a7814602844534cbb864e2f4e39787cb0ccd229e2fb85ed11423f3c453493b8a8214fc49d4b91813a028416082bb0c0a438a4a2c5270a1123c63d0872a91a716f443048c586260c9a45dc09d013e06d245cc811027222fa458ce9f1e3522be3948f1a9087210c100820910f1210e42e8203118920e612c8b708f6b1ed41b24801814602842f785f912891ed63da87fd8722076487847f9892614ca3dac0e5005e08cc874883910861ed43fe8139115d1ed600e80df1cd622c43fc88010fe620440b8880d117214a43da48b98fe6037c00e8e6b013e34441238bb68f6b037c00e8e6b0062027c45c87b51ac6144c7378d5e8f6b0ccc11f87b49173027404f8bd717220ccc0c68bdf07a62f4a458c1391162217445f81711172052445d48b9813e34445db822100fa23247ce88b8908700b400e814301ca00bc11980df1cd620d43f68831104e14a442181491d5e20f48368f9d1092085c4258205044234a241cc02d003a050c87480a1013e234c41a88390fda20c418b83270e4a1cc4421831721f9234e016801d02860394017823321d2234c47890f5100123c6469802d003a050c072802f0466037c73590e9013a027c65e886111e2052465d8ba521f6090c1ee8cbe997b234c016801d028643e2469c02d003a050c06f8e6b21d20274050809f11a61ff44578cbd062a0c9c39686e5198614fc46d4cc3a1fe330c0b08529176943fe0b18cc3832e05c446d4cbd997a43ec1e98cc2a1fb195c0a48cbd067143ee65a8c55030e32da87cd0e901ca00bc11990f5062e028404f90f9064e1c9487b8cbd02920ccc4a68171199532f665e836d196943e604f88bf117605c40a48cb4a1ef0c5c3988f0d06e205c44a68eb38cae3aca87ac317013e1fe4408832702e21c9465a8ccb1e1a0ccc1b850f382e22592878c09d013e06ca877c6051cf943b627c8e38a1d716cc44350e9805a055a873c03d00fd3eee0b88d7496e319dc050809f06e62dc47dd50e581ca037c186503789b640da871c01d005e085a870d05f0b95437e3df869b0c45437605180a10bd217cc2f88945928a3f3c49f50d98cee1e72867c5e90bea229a6a8c677219d32062f885e912d931de6408c7699c3194486e4c81a1b233840c48c8098ef31dc6a850dd86721a76333869d0f95436e18a8e749e7700f40408f3b0f713d563288317064e3d5419c4e0b8142027c6bd8df106da382a668c0e501be0c2263bccd1031a31da86cc185030e3192643c189190d435e17281f104694356767814aa1a70b7c86650d180ba031a147c64b0e4e1e74147832aa19f17bc12c87d11e1a0dba0fcc1f703f21912866c1e90469432e83b83930189432603581e10d19431e26e83ed0b1610e2862c0f101f62e4a861c37b02fd12f625e8680a183043c07450bf85ba0c2285ec2dd053642ee0f58274a17315442b650b7a14a03a404f8384a16b0bec72a5025a04a10c2859cc6f02ca3152858c5e50bfe1272337c35f0cdd42be088810318d942b601e84a9015d323616482cb191942ae2ca823aa15306fc0908172a14f013409e50a581420b9c07450a38bfe1782850c2eb04653e862318fa09ddf01a47774f659eca3cda84fc1e71e6d42760318038a137078c1428f36a133198c3224eed85a6079c1998eed0455425e16481e30502098284ac4df0b0210ca849c12b02ad42461bd82e7077d423e1bd8e98a11b0ad4187c105018d0c1e18780e3060d422e74f8752a1130eac18c837ea10f03040db4a2d945a28cc2d98aca945b16f42d78a2ca10b0f9c7ec854aa10704940bf5081882e144283fc63f0ae941f61748e8ea0f7181434050798c961efa83bc107018d41d6189872f064941ce2f5904aa0e3025404c895ea0df17bc3e887850b9941b620d8510a0d71efc3d385ce92e71e1438749678e7a3a7c39c495384da39fa4a0c5570bbd245e0ec83e091f71b943eb48c78282143a451c55b0ab200e243ec9530f321d0c3ca87a70e2a23ec4b985e92096259c463860510fa228a47dc8fb1282254c3ca85f30f321d0c38a88c710fa180445148fb92a61e643a187950e2a17fc463c8fb0bea228c463868091f7025c04a80990d02231c451829505f623ec48b48c7812e02641c588c690fb254c3ca8715012a026414a82f910f941a60eb80e892bf0bec14a4953812e026c4af895320cf13e429d50658c0e418e1c58680a0c307140cc477d8efa1c6414b505f8f4e1efa82ec26d0bc1416e3a087970a6d416633e86290ccd415e3e883151e1a0dca82ac3890d01414e136837ea0a31de43ca48fb8712231e47d88c7209f0c541b9504d83d609da825c09b01324122791cf230ccd41262a885cea08f) (ReplayFast.packedGroup 6 0x1eca5f3c46d09712e4e0708c44971f08fc801485585e2090c6e544b9988601d40378e83188601d4038806f0a8e12e46188bc3186e45945f644b9888a038425c84f48d6b2f841c5817e8973339462186b509711b3e1df8c3a89732e3c2528547088a039c070807500e201bc032802917ce31345e78bf51806311c0dd804f10aa1a0425c86070bfe131c628830904ee2e8c26d8c2b172603bc8b386ce90ab01bc60180731826039c013801b218a30ac11e8ed510c60bec8b488549dab009c00d915c97cf2e3c2a380e700ea01c4037845517922fc45ff816317ce1a0476a8c27218b0f5c7fe4ed580e601d40378c0d047a1fba5f3c06f00ea2ffc0398c0d01ce038401486070bfe131c1848277173e309c8b3823d10a92e3e013801b005244bc3d991690d011ad62628ce50986310c25284b70d6a1f9e8a183688d6b151c82a87e70d6a00a473e87b28fcf01d4037868107ae309c22a8c2a8d6b0f0417886b5071e0b1235ad16b00de4314073807500e2019401482750fce2e3c5c986b517fe2eec6018be7180206ec64684db1da91ad6039807100de011c05886b30d6a1bbc39182ff047a304c5f48bbd191b058c5d0c1bb03a12e4e039806f05960b246024b8f80de431403a807300e201945cf8b93172a2e845cb8b8f191a06ec11e84db0e3545ae073806f005209fc13a9167172a0a045cc51698726050a8b3c28305122fe28b0c6110d15386e1428c16988b130c27a4c438a86339470d8c451885453e07380e10611311603784510896141c6224c439c36339403a806f189611742838c42a24f19848934e1b88ca386a25cc0e1097213d270dcce50a86141c70d4bd397a61ce270dc07508d6116470d47c58f8a1c9c4624e1f8666385a683c46b08da387a672d14f00ea01bc5d88ce508d6342a672c06f00ea453c5d88071198a111407085430a8e34340b284631a0e459c7c9807519a633940d7916118d1453e22c914ea2cf0384013873702f60e347c981b6a2c3061c3f5514f80de01c45d29161175245945da8543229e2eca8b2c16322c7144c40551618a8a151c5da844f1765457e3b58efd1cee3c04006814ca2bb0e440a1515b889631126cdc5550aed1f7604b87dc8b3f0b5c7b5459b8b3e18e42cd4d419a8205846cd4d53831a3d9a63ccc791aa606246414c79831a061463c51598d96052a8abc07500e2348c0ae8ce485670acc18251558f8a1c9c1925153830e2e9a7b3cf67015d454603a806f08a230c28a7c07500de11445d84f77802e001c7bb514d80ea01c403784511791452e0218081081245263af86a2a28f19741ae866ca28b41ec10b4e6586be39928a1c6590cd53f061898fc0a2830bf41e4502787d2409a6e5c07500e601bc6068dab9b5609246e5513f91e20c9289ec3e9080d44ee351875f080d44e632d866aa26f30dc0b18bc2a26b056c5e14cdf99be05840b38cc099bf337c0ae8d1ea26708ac3688150a2632f340ad8bb2a25f006c01486030c0e0862843c393210d44b60b08167198d206640c912110292fae5f4824517d544ae07380e106193636123824f1b1944a61d7838907c5449e039807107720c641ad512590322014217880aa247090c11f8db2a24301d4039911f8aaa167288ec01b0052085a88dc07300e20ecc1a851199d6219641e8866ca22f1a9c3b584530862002404051158bb617742cb5031837a40c2889c2cb1d011a3e3478226a22318fc32181faa21f09f413b910d8632442e1c58380a2130fa42248430a20f0b641134fd780a23f5a286c023005600c401b8e2b0a1944162ae85e4a20712fc880c3f3093943fe330868aa1fb0b3c0788f00a1f307cc11950f7871a1a0287ac1bf02420542871c4010c894226168822aa0fb04bc0ab5009838605427ebc10101193cce1c98f1d836606dc09287369e331efc3d385c89cdf06141e44e0b8f4e1e526b3c3892111358e0398235005e03a23c8c7910331356622184869a8b014c0474d438cfe3c72694c5571f9e41f42ef47a38aaa15d23bdc77b0f45344630685530b91107e1c9860701820b02208c411083e00e2661c05d0195237e05180a11fad236e32588ae91a730246e9844d1ba922fe6e28dd70b8a377245cc7b5117222fc33688d311b325dc2d68886917f22e445f88d38b7a16a443f48bf917222fc32c8886917f16b432c89769173197c04588b90b5e16f42dd8879113a21aa45cc7b50cda022c44385b30b7e25c449b889d8c0a213e2aa8f3290733a7c192408b8116213c469890283df4024041408b8f6a20d43fe81ef01161ed44568853113a259445685f50ffa214c18b81710a7e22e441c897a9173028c04e80a11f9e17fc4b884cf0bc613b42ae89370b4e25da44ec09d013e252c055896502e231d2445c3970d15213e3da88358cb219b2418c02f046507be3da88db0ffa20d40b881ef1115022e3da889d0ffa022c41a88db02e207be051809d003a028404f8d6718ea0964055828511be23640f78d58811743a43da889d0ffa20c4045884f0bea22fc051809d117224ec268842116e316bc4ae48b98c8e19dc33e872f11721ce2427c64701ca0274050802f013e14fc0b883170cee359c63a8d17050e19f43a18371066608cc6ae408b913a43a43da87fd10620c5c3238677013a007404f85e7011614fc0b8867d16e231d468b8743050a0dc46ac83331e32))) (q (q (ReplayFast.packedGroup 6 0x16a45974c7982661cda629c06f02023f42625c1012045311e0f58214988314fc75d4ba38c8a0fd42b0803897270e241c2485583e23a5a405c19f1c5d119e6d5824308cd1f860818ef68f9f17fc2b1849b0bbd0d3e2cd8597069e055a385c2df04691ad673e81dc85670c4c72342ad8b16441a015c2ad00560acc22c807100de11545e745b5831a1ad2156c54305590ade35886f704150ab601582b700e201bc8a68bcc80570adc015406583420312015c02b00ca0acc03785431c3100ae3858065055a16d4015815d00de15142a18bf280570194294802a8b6b019429482ad02b600ae410802b084216d440a402b85661114015801b0852449432f91208e17114415946cd837603ec77746c5865a4242348c18d030a31f2032c2b7055a0194159815f22c501961598b9300ca10b44054065972601bc15688550fc22fd40398c130e160acc34883331882152c0dd807300de304c032900718560b2c07d80dd0dde039c070806f039a060c0c2902117c91a463f081bb00de01cc6098119088a039c07080650f9e1b346258eeb01fa03bc07d8c53174630ac3628c4707d201343488c21053e0c22625c07300de304c16582d718563704620485590aa0aca621c1370a212e4e15982ad00de056c5fa88558a8e310a385c2b700de1c2c8a88c348e17151c0378071056e2f0c1598bed22ca150c61b46c581c23e4a15bc45905671b1415b82b300ea151c68346c58a8a0ada35ac2890159146e17d83c88747181421442b785660ab403a82b71b3a146c6cc83a3229e0ad46f043a380ea01c4691811900e6364409b9157007e320c07683a30d6a1ac4056827f1926362c3628f508d6b0e8c03a80711a46046409b9157007e3d8a1d1c075190603b40388d23023201cc6c8813722ae00fc07380e1004e060c63c817f06d61c2c6d181c305ae0ccc80d8f6b0da608fc3a38d8b07460f04182827f05361ad46ca470b804e05fc1b580e701c201d41e890c31b2a3d2c35ac07300ea36440f382d101da3cdc38586a51ff5146e15682b3056e01d409b80731b22090c8ab87ee856f0acc03a8071056e146c35a8855037611ac6a5485585660ab40b380f5007e01d40398071039a1bb435286c717263c2c42a8d32972701d40388d3b10ab046409e46b5856611ac28d82b705660ab403a807300e238346ef8d4b023244ac1e083d11c3e3cc228dc2b705660ab40b380f501c201d40398071004e006c0c1818d030a1ad46ef8d4b195a36140dd80c302fe09fc1b5851b1e120a7c6df8df51ea207841688f648a37009c0bf836b00e201d46a580731bbe381428d8f0b04863dac3508e170e0e430c84f8df48d6b11ac159451b80ea009c16582d705a238048618de6856f01d403882b7037606e468d8da505660ab40b38137088a1a0428d8e1d036e1faa233c23f1b6d0ade15982ad02ce03d401f813701c2006c5c986ed0d4a01fc35a82b708ce432c3f580e701c201d400d8029210e0c2410888548d6b0acc1568167026e1ad40db851b0fd51ad615982ad02ce03d401f86ed0d4a1bac357844501c21ad46258f75015d215642a8dcb1ea236da649c01b1f5d312e33f807501ce01cc6518c931e16381c64e46b582ce039c070807500e6009c0c1818d18f2324c0bf8f0b07120e2c35a4b9385660ab40b380f501ce038403a8027039a07440c1818d07820adc63c817f0a360e2c1ba8ca707861ad61828c9c8a3701d415682b3056e063422286811726119465542b78306038400d80c5098a12ec15b8467888a388215bc0e10306006c061818502ce03d401f807500e601c4032802705520adc1c5817f1b06356c6b48d811abe346c1f58f5102321a4435142b380ea01bc156844501ce03840388c3117920464233851b17e2056c0dd814d1de21bb477c8c4b0d6a03bc07d8b9f184e388470e8ff705651ad6037807500e22f240dd815b039a1ad40c68e21173d3be6037807500e22f240dd811902b6053477886ed01c2006c07e81cd0d6a060c0c68b9f018a38ec0614669831a19a2348c09903ce1a42334c0ef015d146e03a806f0a361514626451b80de01d40388bc902be202a233c06f00ea146c625866908ce313240cc0451f8919a60378075055a01c45e4866902b615145f846b580de01d40388bc9037604640398c0d01ce019435a81cd0dda1bac77886d90f9e406c1968c3b07960efc1b583751f2a2f8235ac07500de06345cf80e100ea01bc013801b0306061435a80c28a3701bc03a807117920ab409b854717e2056c28d866980de01d461885bb104219a42d585b11031146e0378075189a146c410866b0c76142a6a9c04501de354a76ac5751d0718fc28742bda01e3b0c15582bc9c431a0470ec0e1098e13d270cc45122b5381e7fb8ffc8f830ccc3e04df782c23f3403f40b1851202c26f0cff7225537061e8912a9b4b009c39b8d4d871a05ea672c72f0655311607b824305961d6c77786a1000a01fa621c07500de116474144b983ce3a02156c4b908b20ab25f3c2d121350ab662184b900ea341c6728c430972111403a807300e2151c5f38e0f1a9a37846d280f502c206ec23282471c3a2e4c34082ad1c0e0b2c7b58e190d12186c71042ad80ea00a41eb82ad1b82010403a80731bc2091c07380e100fe1a843518edd0dea0c2c0f0827f053a082c6fb85a70f670b4477c42ad855a) (ReplayFast.packedGroup 6 0x45ee1009088a077194481d51798f3a45de3a883c8a2eb17d45554ba380720c7c5d1517385120caa54dc5f30bea2a6a74bc7870f252cc62d785bb16612a962fa85f1154918a674b86290c5e32ea8b8c05901853bb67769088a2df192c37186e71d3e19f43178326a2db2d7459b85a716bd45ae055877ca2d3068c1c1516586ca0f828b1c4bf0a21457610482051449456e27c8b4ea2af21541bf5155870a0e0417382769d2f191c74b515182920824696514f8c8e3c8a50fc209143d23de320837e8f3f3a7c3cf832911ee15b23bec31302721df40cd514d80c210a274bd03b0f7618b474b48f7880623da897c319076e0dfa895c06300be143a892c2f71ca9448674f9088a23318f42ce511782aa0d6a883c319070d43f63cd876ca1c708cc2ce50db82de094c1c250cb8206030a862c3130caa1a5285cc6330b9142c60fe8576a047408c716477b896a1dec2b650ab80b6032a84fc20921130c4c192507587fe438a672cce50cf941c605584b4a0df08240558296a0d741d433e505f87120c641d58380a0af016c062504b86264122478c8f1065141260fe8324a077192c791503382f639fa811c31322a93c6633985510bd63c62810c4fd09452296051803902862292807c5af0b622cda463c423118d400e09281429ff7191c3248aca9feb00ac4994905805624127e9cea906e53f2609b87389f8b04dc19344ef89de03a27a0cf410ccd3ebe2f590489f2f10042514f7783ea3f2a7b2c6770c96436a42dc85b0c4a189c2e78e479c1614e242dc7d11c8e3a9c42d4f638cbe16827a5c3f30ae93c2e20c87a29e0704ac0bd4ef983fa15ea77bce9f06553bb61028a7e9db7231484583c89d77413c0fa8f1a8f8b1f147164425884a3a6e107857a9d2f3a7c1934e8d83fa0caa723c67320d522d601588b49c8707c4172827c9c4311d42cd4e1f8cee415a70ec5f116b92ace33b8673156537de07a8df69c3303bc7e94e1783823b6a384c1c10e1116d607d85b49c1b03e488b4e0782120242702c09521f9380607a8f969beb070c7764ddf85a640ea34bc0f90d2d36163208d8498a70274629481982362062058c047016134a633f8d289b9703cc7e44dc185c243026dfc045206536ae0798ff484bf0b4c12f4669808a19a26d2c5eb2171368e09581549a2317a46884d9d85da42aa639c10721950afe08382be8f7303b43dc496187123a324a0c5fd1281229e2fd88a6925b176474d491b85ca390a452c3f30a1d21b62c5868e90b718c429c484d812e0264827480b85d203a23becea1064d17462e8877d10da025c04d88a5123621b442d85e7012e026c04a87950f321de437384b309c224b42a581c503b221323bec5d112c219d42fe86010bce025404c889b12b608243be880a92c3174432585e71e061744405c09b012a179c42d84b309c212d42018601012e0264496854b0a221424761880b18f6175463948f7826e143a452c86d0c96179c04b809b114a180447b87d11d4e246e29b896091ef180433a8960914b246c43685e711ee229483887151b3923de48d864b0bce025c04d8da320e236943e88ea711ed369633a889a9b4717f404b809b0e1e3a9c29b895b0b5e24b48a18962923721b42f380970136246c30085fd1b461c3c75385371219368e04a8099111e24c44884d9d8c96258433a87be9b23192c33b87be926b18f41bf484d83322132498c209052d24b643685270a5224c42fe892d0b6216bc49a492d925a16ec4b74931926216ec4bc48f78a6e226a436c5e710b621b4325809b013223dc82585cf0c623644726895a9b231814726889a92d719b433585990b2e0bac19e903f0af224f60f4823291ef179c339864b20bd21b6339864b01360264837809b012a026471e82950c3a1efc3bc84b290b7192c2f3809b012a026443685fd0c0a180c4a188950ce6417c2e68d110b9e182c43e86330cbe1a2c42d88eb9c7a0a5242dc39705f6242c6a8885a90db21b432585e7012a026449e86070bfe227c4b5867311d60a5417d891120be19cc04b809b0132173468885cf0c1621f431987d10cbe3c343458373075e23da475c6731c7921b66c888eb0c0e16cc4364d918bce026404a8209052e1c4c74f87190c960c94317867c91d716cc42b48cb86320d4a42dc3af11d5174642d85d105f23642461c67320dd174642d85d1119617f446145d190b617446c8cd91111117466ce88cf0ba220d26cec5bd10b5174642d85d10b7a233a6ccc3af0d1536561d990fe8ba309fc2f38095013217441ae8d950f5e1c6414a4d958b86179c04b809b0132173468885cf0c1621f42a6865b22321a2c2cc83af076a21541198d6500661cda2e8c5e7012a0264459835f052a174438a8755078a0e5c87f45d190b6179c04d80950132182c6c88889052a1c3c3c285cd1196174c2e883071bd1364630288c38b66230a6c5c2df04711da63b48003002240926c2c381070e0e2c74d4d8383d208da6c0c5570bfa15da6b4d0b10bc1355607b868e9a97190c1ab4d3387d210d2691c2811f11341e17485db0c2d1a3e7bb868e990f079c8444b418bd217cc2f88b408d231a446438d54990716c46414cad8b6216ac2dd8b5a9957198c2aa85969947328c653c5a90b7a295a651ca5b0b5a2cd264ec10b06192cce6418b330b7a2952641c5bf0b7629e263ec5a30b6216bc59a4b2f9666)) (q (ReplayFast.packedGroup 6 0x56c0ae8bf4a333466454142618b8a0982910c3ff0939486e0aa8356a37b0bac11a508ba37a422c78d5219805608f443452178c76461a909c6631eda19128fbc03f0101448e2fd8298847b08f45fe91231b5147be18a8d50a37f080478d51b586ae469e0978644a3332ad412c8acea317155c2f18f430aed3db618d918a984701747b6423d847a308a8c5c31d007145b60158868a2d30bb411a4c4580d6311211ec249047a30228b2ce2b007204fc2854e1f8c96387a611cdc72246308a8aac32307e91da60368768a2a3049c09486448cdb0d7c3364faf863a0d4a6c4cd891b8e091c6114f4b83ce1c22799d06901d202dc7994e6587323f026c4c245049e302244cc5570c0209b42f188991e961272478c6011ca122a655b82fd1465226633785570c0209b42f180a30bc20e4c0608425083e126c16182e3041a0c34070810f007205e40d948918d0a19123fbc3ad01d119be3008e7c86c70d8c28c915506c614643fb838d063246d48be83b921fe0ba433747f78b5e0d8c28c88f10fee22a44568d8923de190c28447f791e20d8c28c921b11223624321850923de1fdc449851d113123c61b185191cca362432183111d72142c2848ff5026e100c8f7897b11e22342732c3630a3239926c4cfaf1b110d8e1c683630d0218248aa905922a145561c6868103b2152c26185090c860ebc6c451518a5207641c69164a16f105c2768eb90a2213f42a581a71f8b128c2664e9d8c121a02448c02b11210d8e2d783629c2b18ec2844e1389fa37c62098508918f276c29e89d48f5b2aa41048acc86c71eb41c686810c120d8c6c486430a1614244638413098646fc0cf854a9b130e348da837f0cde09bc174868b0c7614244638413234d19be9108d8886c70e3434086090f5a0ee47d78643063e0c841bb8509118e08640ab84bd0d1219bc1b18df11d3a38542e28e128cdf18f43374faf87760e348da8d89005245547e2819f0a16144431d84171f5d3f162a5868709da3ebe3358ff49b13485450fd0690a951eb6294919906c6149c7fa838d23ee1a042f386090f5a190c188863d063e231c10c8a1f026e141c6c4868b0a86182c74e8faf1b7a47cc246825322d213327d7c7a91d3e0c9c2d88ac09d3b2aac5678aed16a245444f04dbd8aa217226c4c38d07760de474e854521e203a250fc643071a22ec90947ad871a46d434086090a4e14a47fa87ad143e0dfc2a281b7017a1324260850f2316485a50fc5290f5a0e3434086090a4e3fd42a283bb071a06dc05c90b68f5b149c6a285070a060c1c109838d0d021824294919906c647dc911838106fe48640b7819f0346094c42a865f22da362450f8543099a12347d787a90f5a3a7c3cb853b09f23f145634d8997fa34b46d48db31b7a1f046c452238a4e141c2818529071a1a043048ff507761a1c1c691b50c8a3e5c90b5221805209da90fc1491a8d48768ee87d0a43714b47325219925a1a2a8cdc3bb23360dfa90bd215099a02e4074521589e203a28f7c64323dd382e7058e38a41b0c4c906903aa42747bc28748f1841223c46d2520d8a32483428552118b92382c29b51978ce614f48cb520f8a7a483609b8e74a417104c287513fa27e3692904c4030a21455e1dc866122ad287e50f8ac8a40f3a9c29b52058b6629ca901c5f90bd62aaa795cf2b09d54806129860b0b95436e86d8e389e530f1c7948e30a3ff47743924fab9f560ca28c8d19101d13a5e74b8534a31f13e48c751578632455c46551fd86be20d250fc205143d47ee2f390f68f570c4c32b87aaa3f305bc0d851f7a126055c019832122a947d63ce87510a3547ce2a885ca954b17a455251f185f623aa8f7c8c7082637328f6c109036d3a5e74b8514a3d7382c2e451e980ea03a2258c4930961479e8058442a3cb139c25851e385da43e24b5c55512d547862de8a34a3bf197c34550df85f6437a8eecea70a692a3e54785bf1439426684c91db80ba06d28ecc4110ae941261889048a3af21548eac33d06fd3a8e1d78ea2a3a7080453951d185da08ca8e7c3131ce947361008a7ea39707ac8ce51c983fa471e2aa8578a0b30e3482c51c586260ce28c7c64b1c99006608d81730dba006282cd17f02f2416284cc1b1036a040c06350599ace2154330918e9e47155484c462da0b21cbc192862f0c5a3c8a8e1c2f9052547061898651066d46fe1c68381070646e418f91a6a37b0bdc1e251bb805620128dcc09f004a46aa8dbc5bd132d46be6e6837ea34f46bc8d351b5813e00bc8aa51b382aa0d428d8c5530c1a172a8d7c0e704ed46b62dd85bd145146ae1c08383014237328d4c09f01420e0a8d3c38d1b9a00e40bc9154a3330e348bf8179071a05548cc4dcd863e0c8401c4d3d9a7a0ccc6e64ea387060e04050863d1d4539d63258e74a34b0ebc1f05165875e45928d1c6750ce62d6282cc7cb20b146863018574a33f128c268519d85ba09da751c3af1d460e0c8cdc2e90d15466618c83b90cc2455c1ad492d86fe24b432251978fa23a9c71c519587e612828c9c31f0ab619128bac5e922e92a6e2f48a9aa32307541f14fc589ee18d47e2518f87560c6488b518d84020c928c5c26f1c553a3609b8e8ca31308bc8c3ce710b393c2e3018f0aa30b180c87b4fc59f8a143a8c1c0a50529460630184210f4545fe18c83b9070145f618c83b906fd) (ReplayFast.packedGroup 6 0x33340e886ed0d4a1e3474b85230a2649f45f040a7838e159c2838061030e060c07792930782415484186810762029c2378d75199a2f6464686ed0d4a1e3474b85230a262f826bac1831d0934161e086ef03a206f476983b31ae92f661e083b1030e060c0778bb71d2e1a9c37781d1037a3e5c68b43b1830e060c0a1812319aa3332053c0a701de061c2b3818320aa420c73e8681038e01840c683c117b23a5c35386ef03a206f40dd8f97076235d2402c1831a090ec64038697100a26cc4d192151eaa0ec44d64f97879634667428d1897b3029c0779293030e159c0c19055210639f4340806107823e5c0de81d10de21c8c87d8ff717b60a0c1448bd91e862f52932c3ed09b610ca87dd0fb1fef3fdc5ee50fb97b616f47c44f9797be0f2c5ee40a7a526159c0c19055210639f41e080a69d2f00f404040a78a0e01840c3818301de050c0198123199a029c66ac16d02c62eda053c697133e268c2928421014e1e3c10c89cd0d4e08240408bd4999b03bc5f28d1d007a06ec0b0926503a1159e0e385670a86142a499c6510c9e2b6234bc9c70156267a2b3c1c501de4a4c0c68187030602941e0850109fe38bc5d38cd9007a05b404086a70dde32340aa90fa838f06340c39293014a07142a585270a52140428385670d2e33344e989330306071494f81c6999b4a4c0e2854b0a4e14a42838697207e06340c3818325464a8494981c50a9640fc28385290ace3354666842119af16c44ee4cd5830e06349518da313962ece5d8845117651a5e82a86970d0133364ea8c77815626824e5c161225a27262298cc48d2f07142a5903f0d2d159e0e2854b0a0e14a481f856720aa1a0434bc697030605f234bc18d030e03bc0528095038a0f046698cd7199e01b426b83d70796333463b82cd037a03743a4926f074d159e0e2854b0a0e14042938519207e06340c38183252602944e481c702f6009c94f41c7a536071c81f81c519a6335c5d3929d02aa05640198035025a4a941d98661068219147cb8c77199615bc2b38cd505ae15fc34b49c9a37606340c88187030603bc05281c507824a7c5d392a3007a272404089cb0c9e1a9c27c8e970dde2e8294fc67f02fa05ec1d792a100660c841bf92a5013e467494f52a5806a007c2ff85fd08514a8e6698cd708a62e9a1b8c31706e14a6e94d8da3199d4a863028607254210a401a817aa543007c0bd529f822a1fdc1f1529d996a05845d3529b838a337a94cc0630072105410c5293838a015c949810d0a96149c047529782324a5a67dccfb095233e28aac037006a455294bc1bb02b6063402287898f12074294ac09905920a0438d5293838a015c72d808d08fe152a80ac10d20294a4602a8217042218142ba528f8c021a02946c0fd03994a2e0f882e504654a261fc8442a50f004400b8e80895f12bc14c5279889e13aa929c5fd24f135ee1768238994b32946d08d05831a061c68290831af52a6629f9252951f2a3c50eca9d0b7a287210cc06304312a3e5478a1d0b5a3e7454c4207840e3c6a942c53f0f394a0e0318c989aab3aa429a4a6380ee36223bac2cb1aa9125e2f485f314c502ce1f684db00da026c0df86c30d761dd478286af092e3cdc0b880b29ebf019c7af52818142027415d8858a213135c2899108a4ff136c1f68430a4fb11bc21e4ff388c612ac7f94fa1807e3e8293dc3cf0d0149e62ab85e0a4d749ac3a8527787660d92697c1611a5d49d620d85af102949ce07b808297a7193c5e947618ec21022938c55d20b949be196836489f7046427d8514a4db0e341c0526b8e7649a618a8370a4cf03d40e592659e2a0202931c66106c90cde18b8399066d498603a807300e2198c89a864106b5414e1c59052a4bf181492ece830af523de82e826d11ed4176300905ca3e716548b445b5808a16d26efc1c11bbd46e6060901e9b7b17ac6de515f8bd647ca845c01d2371109630384249e43180c79040b181e202c26dfc0ef1b7d40ae302908a9ff7192c7fd42b38c960aca298c6750a613bae0348eeaa04b06f48154e8f80d2457a4b5c65b12d50a8e1518e8f2452086417489409dcf162c77382ac9c1b117c02180808f93058470684531cee1f2400a8005204945ce02a874e8cf345cc147c679051a0a3c8bb51738f3a1eec3a88e9f22e60f2292dc303060203a292cc53d0f75495e029808c9d7b196475e52558cbe1854345525382e214d2750cc411d421ce2928c68b05d2466c1c1924f826205ea926c2e32181492e1da80e8a4930ed434582e31a8546961c491a4a48f17a42f98b46a48b341461b815d1a8d490e02b808ea483178448d85a0a47f027405184d0a47b18ec31e8134a477040406352398ab210542ba523782ce056c5e045218a3e14844935235901214f440852338b261912912c39103b206da89ac6630b39422e2ad820d0aed37b618e87369b7700e40bc91aa852709641494cdf99be2fb489a8bae9b7308048454db1882a13f42874daf813e02841c24ca1991236e41418dae9933028c9124c8b991637b465082851b75322e645828105123262645cc8b050636c2918c0df01ca0c12917c2dd04e948b612c836ea317155c2bb918b2457018c2ba4dcb8092372a914c1eb04f5489e82f8364a08700cc821522587e600e2693cd2719d22ed40b08cc8a44704640a64d2797ea2f3c0b38d2697eb)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc1e080a703a61bb43528e97097a123c3c68efd0dd20cfc0a98507252602542928bcf189a314403483ed09b6159c21982c70afe274c75b89ad044608e460942f381de0f0405381d30dda1a9474b84bd091e1e34374833f038a054c283854b252602548db8525179e01a42b389cd130a10841c886811fc6181461582f3133d12f624783c1014e03bc0e986ed0d4a0cfc0e281530a0e152c9498095088a106c2378e970782074c376878d1dfa1ba425e87fd088a07142a584e3102a204c71982c70ace14942de89988acf2f3c6268c510376136c3ad44e38b5e168c2928c4d24ca314225ec98d0b6625f2248d1510285123e0a98507038a39642a544679a5636d46ab8f2f1b4d10b60238e9700fe3d4423384571b9d0cfe7a4815284af011c7c18e1b015909561c881b2843307e413a4153a52607140a9825502d208642a581c71a4d08660a9825501de4a4c053804507824a5c10c80950a8640fc12b8da302b2055482f8033085a06e40e786eb0de21abc3a380af015a129413f9101067e30d42548c32867f0cb419f83410922123c61f4491895230f4247cf9f074e0b1c16b8275180910b65f08bdd17c601b426b833f06822f7c5eb81bd05ae3c7a12bc0ef014a07141e08bcd1792337c26b8257037a06e45e28bb707960f4404f8115246e104c5e584a90cd21adc3a684eb005618747e88bd0882712f48804257808a03bc0e786eb0d5e02bc25284a922022f2a12ac0ef2526029c052922502a601141e09297043209540e281d313221bb4363881904ae149c4c285c112f9095e2a58b6d038e2eda12ac3c10a523adc5b68159176e2f3c0dc811b02d21e2210cc3c101de054c94b80452526029491280a702ce074c37686a50d8e3a5c03f8819088a17044c885291d6e2db421e81590acd054e0e280ef2526029c1e081530a96149c294903f0432104c01e848f039e1bac35780af038a152c81f80a5244a00f424780ef0782073c37586af015a095403e825709c6342c21689e6891f06e40dd92a31b462724663425784fe129401e8067038a152c81f80a5244a03bc04a83c1039e1bac37486d90eb60b1c12a89cb1b4605640aa92a320be00cc08b817304ea095c8808cfa84ab0f0412a8f3e88274a4c05381c502a6152c2938529043240fc5d94219814a489450485bd13c5054e94980a5244a029c0a98219007a0f042098543038e2db46648cb502da06e493344138376058493342198a86071c5da8805174a058c5d8846f1309054e05292250432054a12ac5c11321054e222843d01de4a4c0529225014e02541e081530372073c37686eb0dd21b643578413176200f405780ad04fe129403381b90a86071c2858d0d198a48840b690a9024234244c5836b0922123c349875b03be0954163827519ed104e9498412900b2ed45d281630a262622209c54308b211545da41c78a86142c27f815482a7111421e8412814f060c0c3818d014e11140a9843d038e23045b68cd908ae334a0e3c1c702a64a4c0c18187031a2e9c10cc54316d9054e10c83af02a50bfe14182c905fd054e0e380a72526060c0c382190a0e420c0a983cb24fa20145ee4b6b83f23a62402c187100a115c6bb46a99e9e0bfa0a9c1c50a0e060c84181c7014e11140779293030e08641e683c107ce054c5ec8be50376074437686a5087a1aa45b58be08d532dac01e807f1ae21aa41218ee31abd2f9668e846d176d2f6666a8be502c234721e6c3cd074508660539293038a0f0410c83e107122f640c1850700c2111421e81430306420c0c380a5022e048c2b38ca51a0a35da652c183038a058c6524d058376060c07780a5038a07443768ef1029a144c6524bd9838e029c222818d030e4a4c21e8bd9174e334c22b854319b12f660c188c116db38bc28548c18a86071a209cba708b2334a10cc0a7088a071c0c6818703064a4c2a182190a1610f47178cd3174e115c66c4219838a071c053844503060ec41f183892106060c0e281c7014e1114949818707620f8c030838f0cfe150c1e082190826050c82185771182155472f48c1822e048c460441380c2111421480350285086603081c5038e029c22292930306061c1d883e3071e0f0420984210432050a5b5c45508b22f9210cc543088a00cc08b8123043239c4460c567118205840b18be4918303bc04a856700d206ec0e886ed0dde1a94778814d0d52144c2168d7f1ae60b3406e46a997c2356c6b8803d0d2f092403f4567976e347422b8d1a87630f5c1d1c68109863f8a053c0a70cfe179c0e381c50ace141c030818d0322061c077929307822f641d88d0507c60f9c0a98d17176e345468e8b6b16da3a5c35386a90dde1e3c39181d10a4a035c1d1841b09e6093c17f87bb05060a2474f8d130b5e0cac46090a48747130c34383af076645541d186969a2f0714053867f1a0a159c1f18183075e420a682c3c101de4a4c2b380610a0e0ec45ec81c7014e130c33f81870306044c27a840f1aea3a5c353900307821bbc0e881bd1a0a0f4468c4d059a0a345a1d8c18320060ec26bacd7507a2400c5ee4d7587823d546ba90831d0a2eda6bac36b211635d27aacbdf178a04ac0a14d7582263dbc0de81d10de21d1c1d282c705ae1be40388bbc97b3071c2b3850703064a4c1e08bd9199b04940bd4c8d8a26148a5ecc1bb028a01840c380ef0762) (ReplayFast.packedGroup 6 0x46ac1b68902973f028460e80a31892313c2cb85c50aba25ea5c9c0a3013a2594249894b09da133a367c835013a039406f801d014200bc3679147042e2ffc5c9830d05752e4e04e8b9f01423074142923110b2092c61346cf8cb615fc07280a1005e027c119859d0c821b3c5c987b48d9f03940178233181a00745dd80a1183a09043678f070f651b3e0508c1d03ce027c5f0809d173e03941428be704be0dac3674bc19782168c2d68878978321fc072801d005e08d460682411777085c5ff4bb7806e00d41914bb588423a0c7904bb38ce617b42a0879c93970e4c4e54bb1806a09b45d3c49d1f9d2db605080a31f9d27c630284271d35279e2ad820d1e41273633985e9229d272e92d9190939309b46b3498f8d4201fa4c6c4c52079262e0e19222931303e47064987935208244ee49859302124c72086311c8d26062f684930a7a48424bfc31506e709641b945e18aba17824bec26d04e608524b5c55d118318442f0488b873221b633b8e5490630bac87c482d86ae46d40aa45a18c16222a1a3c6450b4207cc1a348298c22165a1a3c2eb068e08ca40cc0590195204e30184210ae920163028ebe8ff318446ca47ed92d63ac23f5c1fd1e411f4e21085088f43197c30885988f1b19fc0d94789806e00bc0148021071a46ba391c1d304921aa2390c11903763eca38ec05124751bc602d90768d3f0184284469389f21fe2207c26d0706493c1bf43cd8d260f3420746978c0615f2349c18d081d15be16b82288adb137c436456781da020a292c1bd01fa1b0a271c2e904f9130e71483990d3d12f625e824b0482371a25ecdb3048a36a2216c42d18b9123e011808c88cf31bc66c818719d110b6665818719b9104e6338c5d18d2137c0f083e908923b9a207cc7f030a31d21e6c1891a9d0ade17f82b714f2168c53e43b194f228cc1048a24867f08041018aca85ff16f42d785a914e90ade2d985ad16b50a364b888ad0412234212bc04705120adc0584223906203a20e9c0410d2d054e1278086814f0104040400187824a4c05381530a0e0cfc0e983a3000204fc1c886810446095c14683d105fe0a8a146c0ef2526054c283833f03a6029c000813f038a0e4434084130446095c023854b09861ff41d1806107820f8c1d88445081e106c14683cd04fe02b435986ef039e06f40dd8bc4879b044c30483cd06110a360b0828c879b039c17182dd22ca15942f24223838a029412a83910ae614941f182b10425000694981530a0e0cfc0e980a70782000413f8e7d0c0a088c3e982568797073c3778720844703bc02380ad0d5a1acc38386ef039e035c0de81b903762f64092908306d6426c111816d1a6a0dec6a44223978a430c5df4001a526054c283833f03a600041118256874744dc0b681611a8d00061e080ef2526029c0a98507038a152c19f81d30746011c1e58285022600041e6816102c642fc61043cd851a42fc5df428d878205b46a3824d07a2020c6a486a7037a0a321e5c0ef105220b40568fd90d661bbc0e781bd03762f140b68d488747074c19f81530a0e029c94983c10546088c12b82ff84960bfa111c15300c23fe2000c1c52526054c283833f03a6152c0538445091e088c21e800085470a8c0b681611a7d0a8e1518bc08447111403080ef07820e8c1d883cd0712050c8418033022e2f640dc81cf0dd61b640b98223245e30641b68c2c844701f41114001885a11140e2854b01de0f0400084c30d26095c7c1828905fe1acc37781cf03763abc4f8425784ae05b469742ff81de3e0c38e86b301ae0a3637781ce8003111403080ef07824154340908302862f6401980350372073c37586f10dd21abc3918f83051a000417f83ca885b1e240b082a382c630aa000c27504f60a8c16382e90002250405784a508510f2e1e5803d02da37dc69a428d80fa410c12bcc0302c62eea111c03d02da37dc6a341d3851a15bc73e81c501de4a4c0538153067e0f040e986ed0dd61abc24784bd0446138c2b385070a961ba435290552106095c216856d01c60b1c233878d015a00f400081b917a91e360528c8b0f1a2fec22b8db68f1b0a0c8b384571b59119e23382128adb0a342b78e7d038a03bc94980a702a60cfc1e081d30dda1bac357848f097a088c27185670a0e152c37486a520aa420c12b842d014a01844c581430fda1fac4bf80352086485465089870852124c7e7898e8797308422a8c1c851b15bc73e8681038a03bc94980a702a60cfc1e081d30dda1bac357848f097a088c27185670a0e152c37486a520aa420c12b842d00c2100c3c683cb0519119e21084f480030254000803d0eb62ffc26d8c00851b246c0778143130625fc4c080331e3609d413d82a30e560ba44a085df08ce1e844c6854d051a15b23c6c3e5028600cc74c442d8a0e152c08984f5084216c44c64257a0aa011c05784a51fc6011c056827f1f0602543c4842d04ae2f6c6148c27123604841f690c9180d10b6142827f03fa0294216891b1916115c6f3456f8ace12f40e2856f02a51e2669f8bc108ae34ea349c0610ae63f0a2b7c5070cfe152c1d1856f07c5170601e80ac8adf130c03086870b8200d48a8856f0851170603081428acf12f40e281530a0e152c052813f0722095434083a31a8614961d7873689c712f421e42f382420532111c4bd087a088c2d782f28447)) (q (ReplayFast.packedGroup 6 0x5cc44340258e0a02a4018802d12f639c44ac8157004a1ff44298965051a0e5c5dd808b0b8e0cc2146c7fd10a614fc27c88e3051a0ebc481808b02e20dc42e38ea90a71171e5c9849310850cc6051809f12061ed40b88d78851b027c5dd89030f6a3eea012c97b1242238c32b80e5004a037c0518031003a027c32f8965051a1a2c2ca83310732240c5ec91ab115a0c2c33f82fb172634f2198c9210582039406f80a30142027c45788ad06160bec69c8de51ade380c6e48b850662171c29848af81462f6448182850a7e14f4429894b082e46e2146c9210ce6238c16080e5072e0efc468864b051a0e2c4578e5505e22e42457c53d20c6210e303894a851b234432588ad05f6088c7e0853d051a3c2c4a547e9926e16fc4434705815200c422146cf8146028488243a58c7a19042cb42c18be217a44b88b6d12f50a1646886770c960274050886d115e0bc40fe82ba844717d485a40a98152097441a835f228e0e9445c418b848e093c1268da68153062c3fe80a9110e088c490818b110e05cc4bd80a9049e091c03380e501be028c04e8093014200bc04f8285220e240c1608305115a09646e18de91bce32546f2823508b2136c1f680ed073a0e6c2bf8efe8583039406f830d07261b3a142c18b110e05cc4bd80a9049e091c04e80a1005e0d6448182850726439415d82c11176181481c46cf813a02841608605173d0a1607280df01420c1445682591b860cf46f1418b8152221c126824f048e039406f801d014200bc04f828512060e94367910703160c141088da7067a36ca367c0a9110e0a1448183a50447039401280df04460d841868a62874b0ebc5dd428590a6221c0b9897b015209341278b9f074a43bc45685ef05261c4c74f8284874b24844688f1b0e4a1c9c7538751074a1b3c4ac89650a7e1b6627c85348d9f0db41e243a5a1e63aea142cf1b11a105ce5b685b312e102a60b980a911b2097632e8e9284b7106491f4251872643c20c5c0a1013e0c6473f4173815205cc07280df013e155489a821d03160bc4184830d0c0a451c82f8d9b110e234448181fd04a21c1478d418b874a2db405083590316096c4bd8887120622b417c8259182d096e00e802f106a450c19d82111e4614048e3418b86b2198c2aa8b6d013a028430282bb058215d473e81fd0726062c41a866b06761404791418b813a027c4bd88871206234449088530ce617a432582fd17362f6c0c588ae815302a4668825b11720ebc5ec425ba1ca02a2059d153175102a61d281730152096c12e83af0165097604e80a10c0a1b62059c01d005e084405991fd1159096e07288b9077d02ce04e80a1173202cc5ca8281173502ce141828517f502a60b98b6d0146027404980a1013e210c1d288fd0fd2238c4bd892111ba1b3c874890311920e645ef8c1b173a30f46128bc504b6096412e80f109b60fb40df81210166037476c84930dba02a40ba46cf96da0394050809f07061b3c43fc67f10fd23760b98b6d12f619cc49088e301ca0284017809f12ee08ec46e891912060e1c1c18bd911a2190433f838d115a15dc42985ef12ca07f429f906a923323241cc8585181523f60b980e5005e196447e855521c523f67588b6d01ca185a46ecb630b0a2d82464c0a1013e30745e68be090ff24f46cd47b185f61ec2421c09d01422eec0458605071e0b023d8c2591bc905ce1d281728db30e2c16046cf8b36028404f83871b0a44622d3cc5b0ad6319a1d2c0df003a39aa1acc0a1013e0e920b9c0a1013e05cc1ac83a58772441a1acc17310861b3c1d285810b0a0cb4072809d003a0284017809f046a085c5fb8c0517ae2e5c60a81e3050a1a246058ddf06b2097a1d2c0e5003a0284017809f12d225dc47e9147123208d443f82171192081478d8bd517f22fdc393836d048a3efa0b9c8430d9e0394017823b014602840b983a5180a303c5ee8c1509b60fb42c082d50c1e25a43d88efd0b6210ca1d2c0a3005a02842c2896911ba169c0ab83a5103605245df8bcb17a20b4426d83ed0b8a183c87e90948b4f16144aa417382e616144b489550b0a2374051802d0142055c1d2881b02922efc5e584db07da10cc3b68ec90b661eca0b9c0e5005e08ec016817311ba25540ab8bbd0292206a1d2c5b910fd05ce01680e5005e08ec0b98157177905ce072802f0476028c60784db013a2e5c04f8bd70142301403681210d12302c0b985131826150c2a28c1117d203cc0c38e1682e70284602809f17ae302c1b682d3037e04840518c0f09b602745cb806d01be024c2d3844524fe1d9c3b58efd0db21d247808173074a03bc0c183c103ba2fa22d3c9270b4e25425eecc050b8a30525e7c18703992eee050809f179d210e5dd8843173d2f66050809f1d8d210e050809f106a210c1ae87b5179f0e241c14843906a20a407280df013a0074050802f013e085c18682bb06be441c5e78bf9182e210c1258858977720a45dd883512f6028c0508c1918661a242e28c38979f027405082bb178216cc4b688a104b223e25e0c881250209644304bbb81ca00bc77086890b352e7e875897097332e645fc8289182d20a632f855d10511b3e5e086cf013e2f840508c1d01ca037c32f8b9f0d1230ec5dd836d0cfe240c82a906312420c2c45682fb184d2f361b68c3a9777027c5f080a1183a0094018801d1876) (ReplayFast.packedGroup 6 0x113c2238b8d18de39a4633485d8682318a42cc33d18c5214e239828c8973026425c484b98be424462b484981fe0b6412184530ad9211e63384b723291636636857f059607bc012807705e21ae426b84d918d231c403a856f18b204547e88c650f8231542c68f9a83df000c00781ee8adf15fc03a859518ba0b2c12280250c2a40d40748c6d02122e34235883f18d615bc7cd483f8136135435c456f98da04245c6846b0b2a3174122857f0d1231942c68c55108e0ccc633856f1d9a40ba2c6c43b004a09142c6857f00ea20fc196856f1dba1a84041803b02aa04bc90948479d1201d4012924d18c212dc421c62118d920fe0ab907d025a164241ecc5521663daa413c38d036d207686b8c5e903709047c28c5a902f009430c861b18da318417087cc9023162c1f484df08710f2e7c483c3037a0f2a406c393016e06da1e6c3cd197920266d08bed02ca347a400c16502d605b465b47f381ea3c4a3f4c6771ce91f1e6a08c2e8f6b1ed468784ab18d91ed625684a718d51ec68f985950d2300dc221414f8376144c0a7463381da3cea290ceef1d1e005421845178a2e091c1208bfc8a2f36a41268c0888cf119c5cd8245172d119e123824f191d0cc66c68bea8317119c0c5833108ce062c5fd44c3821a495a233c24b049a09046034331848a2fda185c5f720dd0b0609c8eda851b015c046402f82160242012c025005e1f1a12dc2fb098505ce301825a805f00bc01285bb0b520b04185833102e60a341988b6d0c8e00b400e814308ce19d428b852102721f4440e880710363a9c785880d0d262022290c0a91079145e198828d0c51119e4238811079f04e43144331813a027c28b833108ce14fc1e786908a2f027404f878d04b6133c491853d1255133e20d907f1289119e04e802d003a027c0a183310a7e119c1e7c52712550cc641e884b1e1620fc29e884686170b0401285a90b7616bc0178817125e25a419883cf061618a21e7c09d013e04dc09c81af10910cc62f388df19010c2e3d8809d013e14fc29e88490a2e1e3420b923e858300942d485bb0b7a16bc017830b10f2146406f809d005a007404f82c102861e3412d92350a96147c27a841b0f462552185c0250b7616bc016801d02e6050c16088170a3e2542160c51920da1484403428d8bce437412dc421247d05ce01285bd005e027404f81af04a243c409b838d0f6a05cc2fa90cf16da0b020b9ce75062a2182017c02f004a16bc2de85bb10f221ac301825a805f00943e381c5004a037c01781dd02e604dc45d838d07261ed419885af0b760c2c146891301522422185c137058202a4449428d85f6133a0b9c02f038a0f3c18585170f6214f433a8633004a191c86e817305191ec65b880248c67145c33a853d09260a3601285af0b5243744b689690f620a3417d82c08a2f00942d7893e879f00941e787e90c662db401284930a2d1fa63f48024879f00941e787e98b7a21ca1e7c025079e18ce2de886e879f19d45b6802f004a14f41e785178b7a22021e7c5ed004a07142de83cf0f62219a1e7c0250c8e186c3df8e750f4e42e20b9c7bf1cea1ec43d386330c361722017c1d902e600bc00e802d0286009405485bb100e04e441e40a98a4e41b2017cb6d003a00b40ec8143004a199406f809d014200bc04f8e6b079e489c1ec83dd172208440548cf319da317c5d6824f051221621e7c0df003a39ac01681d902862ebc3f483cf07aa2e4467f824f0a2d1fa60518d03014233d404f8ccf177634041b688f511da124c47f417383b2071401285af21ba205c424895d127604e433a916f1cea3104188817311f11f1e2de885c8f6b19d433b88f4899f0f243d887530f8e133a3d8c64722f11c1633283688b8f149c2854517803a00b40a1809d10ba209c43787f310b204e40558c62899f48d4267853d1c6224e2267ce3112990cc640088a7151d0c2e01285af12250b0601285af114102a60548024850b0da41aa40a98b7a2f02018c4930bda47ac2994025815200c40128e711f3a110a0b9c3891b5d0096382857f015210ac05180a1013e00940b983c11ace1ff44818853050a22b4146897b1b2a0ecc19887e90c1616544b2893b12b2252c2e381710d2613e46b58d7d1ac226043c98df50c561e1c28b428d8c02237a142c02502e61c1405487fd10a602846b38903014600c404f8d950c1618444b28e7112b225ec0b8853f09f209646b58535130a2e4c3ca894b0c061e9c8af897082e70a341cb8705004a05cc4bd892101ca037c05180a106b2240c18587b112ca0b04198894b0a7a0a121cec6491e310cc605480a3013a181c80f84cf08de1fa2185c965004a0d64481828d072e1c140b9897b0616171c3f4430b9242039406f80a1013e22b418582fb04b22df46b2852f1aa20c54468428d81521c14012817312f62484331832d0afe039406f809d012600c4050809f220e240c34589651ce225642ca84f9051a0e741cd83310b8e124c24a88ad0616252c17d825909da3c2c6f58c951b8625c407985b30fbd0cc649082c101ca037c05180a106621ec6456830b05f609646f443318146027404f833116e6465c4a58417203d0cc605180a106da05c45bf8330851b25644b284f90146027c14685c71afa2e240b883319c9a214c729894a851b248407280df014222b418587b082e718443674025804a))) (q (q (ReplayFast.packedGroup 6 0x1bfc1cb803318da1be40868c61171a090c4ac8c6909b631ac602857f0f66317c2ed894c980b185c2ebc5d718071a0c32249598b22256421f4bf9804e00b45fc497d804e00b44be8bf981d603a24becc7117f2298c01a844318d2318c0ac885d18ba162c035812b18ae025c10581c10d823b241cb812f025a007c019832d068a321c11587df0c8a317c0f08245221e316c630855712fa42f2531c4df09ba298a5fcc65f18e204ac62b81c1072e217462e806b025e04b41058035006619142ae894d18be079c1b68bf904ca17162e28c01894631aa277c035004e00b426c84df094231b463484ef1ce12fe604b820b1e0a1aec26f84dd18d23a1c635494d84fa442c13b485d90ba25325f6cc6d215e044c0868c5918c22e340b0845902a5082e5fc8c71041618445f682c717ff00cc11a4bf997da0b1c019823305b62fe463248af806a22ba5fcc85917d92536019823284172fb4163803304662fb41058c7105b62efa105cbed058e009c016803301d22fe413e8c5f05a6319411a820b12992fe601682c7004e2fb401a801f006637345fc8bfd846a2fee2c7923297f300d40168027003e37345f681330d122fde8858855070d2fb662e82d718ca0b6446e4be982aa315240ec4d909be13746368c6918d6028c3e6474b98b206ec19680df18c201dc0b0811518c60cf463288f50e9505160e186a500d22f144848c5f0d421d940a2800d002a1d6c16b82cd18ba318440e8b8d21ae15fc2ca87bd18d120760f8814f25151ec60e18069178a058436a8bed0d421a943b286cb0296003400a8be918e21ec463484d70f7a24242bf881c97db2f145f5c46b01011b560e18069178a000c00480050082052c62d86d51de2434c3b7857f0f7a31a42ca8c7117d3136416d8f0097cf319446cc1c318aa070446c4be5848649ca5f1c2e3004a24e25f0c0f502da02025efc7031dba1dbc350843300120212130c2d504c12f76747843097b70b1c167893918c12f5e7648c8697ab058c6374bc581f203f45e24bd1888a11fc7d48c66979b07e413e4bcb81f603dc5e2cc5910ce2e325e0c0f703a52efe42c8c64977b093462d4bad89be136426e8c6918da31ac23a8f9a8e472e341278c6507860b3407a893d18b60104391827f0502317c0f88e371c4e09dc634857f0bb640dc63547db8fb62e7e945809918bd1d2e07a83c3049e1d2c1d34b9d85360c225cdc32d04652e6603a802501d20b845b14b9781f23d7a5cacd6920412e4e7358b8c915f1654221469185aa31c41648c6104161a42068c0d10afe35ea068c0d1172631843db88af18b52e4e16487b4971307c4945885d029d23d61668c6110d7044c7b747b5a516317a0a7c10b05be08d4735866318aa219c62c834b004600ec02a80570b4e318c19e8c65029e319c636845d10ce316407e806902160244435847918d2135c1f488f50ece3bf43af89090812317c25287b5222a1282435cc6d10d6120a0a7c05718ce15fc4338c5902160cb480a8c6f08c2058c048847718d2144c0a78e791a652e160878fe496fb13541f5849896e32d8c638486790ce01bc084802501d20bb45b88c70891f11dc2478e5c96e718646364b719ede2d8e30d8c6090df0ccc7b987030ede144c699486798ba04244338c710c3631847c280911cd6316c02b824110de31bc30c8413110f11dc636486798ba04244438c6110ce31a404884771085219e122886f18de219c6368e5b18ce0fa422a8585059604247358f5b0076316c2d381e11f6d21be80a886f18d9221e1718109110e0c325b0c44508ca10fc1f88c66930b0b7c63082ed12db186c63846f585be318417688808da3070c03483330da23c047888f17002608aa368c00d001e44ca25bc2c705be0b8462e8c6503ce0ccc11586d121e90d2e0dd81bd18aa0d2c632420b81c6037c1058b8d021a24e443c8c6c8417078c0fe859518d215fc075804108b2093404190370d421a8c635870712da1bd46308281212e082c2e185a70c420fcc63684b7094125b60898c6d12da135c26c8c690b2a31c24b6c10f18b203ac04c898505a625b2547c12d234d261603387db0eb631540dc81bd18ae31941a5909290d716544354691822631b454780eb02162e340898c6d021e31644c28c5d01c62d84634869104692d860878c5902162e340b081bb0132019c0898c6d01d6114c05386a10d4a1d6c484896d85aa25b2547c4d509ae298e635928918d1261604c816103760b4411f87db0b3e13644b6c8dd18c925a60b088a692b311140758c6d215e043423a8c59171a31bc0b6815292a31364636494d98c63b8c62d493f821a31b408588789277395c636493980de042c074492f98be24ae14d83069247114c22b8c6d1243150c637491986d6060c0bf4913837a0b343ad490981320b4c78048ff81a6036426b84d509b231a46358c7101464a24926856f18c123f606980d9215e043c26b84d509b231846348c6b18e215bc94448f987ea427247ac433212a15fc2c28c7118ba45a40108e6a91bf187446ec68918e123666d18c569193187463048af849a010481b48a782ae3152450c4d918e1224e62f8c5b18c20aec140824b1441221e1ee8c6291031874638486f90de21e63108c6090e703e4041486f98c621ac17181091cc121ae30c8c7090cf042421584e10a32219c241809090cf015c736486188a6) (ReplayFast.packedGroup 6 0x2e320a3c033028e0bac277c85904650cbe06e8c6900d6315404b81bf022e082c788851318de01a41b69025055b151462c414798ca05bc06e8c6900d63154013802d028e0bb45fc82ad09ae03a463690af17da044c0868c590d4231845c686cb1df605841968722855b01ac06e816f028e0bb45fc857f18aa06fc04b8c6900d2082c013802d0d821b0c3ad87470ede1a8415680e917da114421983ed18d6377c1d48c5f06d6176c7214147a47a0e942cb863f0269037636e8b8d10ba15fc06e832d00d631541058035004e00b437a8c5d06663194631832f019e06ec0df814718b2315c1e990911b82317c63081e70486089c76e86a10bb10cbe37a8c5d0dba2e341238035005a01ac62a80dd06663194105885d0afe0cbc36e8b8d11fa0cb4631893b18c20f443e68c6d178a12e462f909118ae025c27786b892771b745c6832f10ba15fc10580351796090c738844503de1ae247ec2e105ce318462f8bcb048612e237ac85d01ba0cb401985951e4a2dc236ec0dd065a01ac62a80330dba31941998c5d1faa08cc23b86f518d91b76013802d127e03a417782e116e10cbe19786dd18c90cbe1978b8d01ba0cb40358c55006a00cc1998c5d04661bd449d46dd865e2e3401a8027005a24fc07482ef18e2395c4a8432f81ba0cb40358c55004e00b401986dd065e42cc0b08bad18b231c46ce8c5d0666319417788fd01d11b7606e832d005a00cc36e80e3049e091c63089239ede317236ec233048e3172197c32f01a600d42ec432f81ba01ac62a86dd18da1364638832f18ba228619985308dbb00d473880dd066a318412784f30d423b7442e86dd18ba16544b646dd90ba15fc06e806b18aa009c19987b318ca429462f433580d63154013802d1fb2044c6328f6f0666317206ec0351ce201ac22283351cee1a9c4508b8d0dba317406e8c61124642cc238894da05e319a491cbcb02a522be23a846f21663b44633432f89b222bc63840dd8066037416f832e8dbb22845c683351cee1a9c3698ec9088a082c37d86dd18c2034c06e48a188ee31b43108c6101ba2f8c45046dd888a082c12386dd01051bee1218be50dbb001c112433580d6315401a86dd18ca0cd406c81bb037e316462b81310266110c37d8591215e2e6463846fb81ba318401a84430b22220219ac6dd18ca01ac62a8117004e00b40a58335171a42cc0b0847518b231b46e088788dbb01ac62a8117004e070c0a58335171a42cc0b0847518b231b447f80dd10f1171612381ef0fbd0cd6433847917aa316206ec06b18aa01a41058117006a0cd417182df05c20b746388c5d18ca317c0e1809901ba3c045e28c6d1ce211d42c18c871d9211dc3698b8d2166406a19ac06b18aa082c08b8027005a03a43e6893901d6043c6368b8d18b205840dd814b1dd639dc00186a717d50cbe40e8c710b2a08d2156c0331735037678b8fad190d01ee196823680d700d41568c0501ba01ec63882ed18ba01ac1748c5f003e038c1718c6104ca1b747b9426584862e4a035c0dd00f631c41768c5d00d604ac62b82ef18ca0ba462f836d03ce0b8c6308bcb066a025c10580350df63c5c7828f0104ca136c2e18c00855b037403d8c7105da31741748c5f05c631845e582ef18ca04ac62b812f025a15fc2c88c69048a0cba03dc0dd0c36318416e82df18be31742e286fb00f615fc3d9881b048e2e3203dc5c50df6037430d8c6105be3174035812b18ae0b8463282dd18be0db40f3812d070e0cd404b820b14c61aec42e8c690b160ab440d8b8d00f626ea42ec035088517160958c5701ba186c63082e118ca0b7462f836d05be31740f3820b006a3c1413285c30b89176604384ef888a39c219ac0dd01c604ac62b820b004e00b406781b9038231646328fd110ce37041758c71171a318462e8243173231a4491856c81bb00b401380e901ba316485785d918e22e1446440dd81ba31ac2ec8c7110ba0cd453184ef0f4315743d043358256315c0dc833501ba31ac2ec8c71005a009c07480eb10ba31740358097041600d4360879b0c1e170c2514335866a31a406e870d98d615fc94443358bb231c419a802d004e03a4075885d18ba04ac62b820b0b16137c38640dd8bb231c419a802d004e03a4075885d18ba04ac62b820b09ba0374634858b0e1b253462c81b90e1925360758867215e21842b68b8c81bb176463880dd102f205c632470d812e1f7c36ec32d02b1176606e85318d12319219ac02d10ba097c62e4177a00e318a06ec97d17f204ac62b839710ba3174097812d005a00cc06e857f0b2231a412f832f02ee317a197c1c1041600d40f3836d09721ecc26d86fb18d63c1425185c304c9097e122824718c224e45c64177929a176460140dd92fa2fe40958c5710ba3174097812d006a256406e8c6b1816128a06ec03512fa2fe40958c57012e082c0e0885d18ba01ac096812f12b21b0438680dd0e921b741cb811700662d94603894d18be1a0c0f3836d1bbe097c322870902ee0cd4197854d0bde14c2603c06b0b861a0c32285d9180d302e03585c30bb6301e7a58c5e980b110c6344959888631a460284db18d503764be8bf90256315c0e0885d18ba01ac04b812f025a082c06e895909ae13546348c6b0b224a224acc035025a04bc4be86a70256315c0e080970416217462e806b17f20374016802701d2)) (q (ReplayFast.packedGroup 6 0x31540e1883c829f155c2bd4147978a31b407a854718b1034e5c680f518b22f2c6308bc518da034c03582e305be0b746388c5d18be160c12387b3028e31a422c8bdf02aa053a0a3cb8d028e05460358154828f03d462c8bc518da31540a3814f8a9242ca0a3cbcb18c20b7c62e82e118ca0ccc12382e318e2160c16e8c5f0f663b7435086ff1cee033c0a58005010a04ce2228465087a319a08bc2df09dd01f601287cd16c501ee62c8b8d02c201ec03e8c6102ee034c06d807318ba318c07380e106662e3c62d83090562378203dc02500f6037617186f880fb01cc03e8c5c80f731645c68c6100f603a403e8c5d0d121d2c5c6807b02c21c8a03ec7c10a6101ee17682ef18ba1f04632406b806a0374634807b18ae04c4099806b09be136c6388c6b0bae128a035c07b18ae01ac62a820b022e009c01681e102a201f4638814701d2053c63690af1efe043462c8c61171a0584366414f829e087c62c414f81ba31a4430807d18e2053c4338b8d00d63154105806903c205445fc8147089a3ee20a7c07d18e2053c62e8027005a087c62c8867249a2e341218c60843f054403e8c71028e2fe40f0814f18ba0374634806b18aa01a41058117003e06ec3e48eef1e022e340b18efd074d01f60a88bf903c201ec62b80dd18d201ac62a801f004e01f46308f7f18da087c62c87c91d162e3210fc15100fa31840f0806b18aa053c62e8bf904160374634858b087101f606e8c69029e31742c5815117f207840358c550416009c016824500fa06ec62c8867206a2e344248c6c82a307840a78c5d01ba31a40358c550416054410f8c710b161b4463282e105ce318462f82450c3a1ecc63687030ede431c40885d882a307840a78c5d01ba31a40358c55022e033c5e28bcb18da318419a82e305ba05446388c5f0da6162c5eb421f83c2053c62e806b18aa082c08b82ef05d2319462f81c306663de20f0c0dd18d201ac62a851318de0b9406e8c6900d631542898c6f03c206ec15641e1829e317406e8c69045231940f082e105ce0bbc6308c5f18e202640f3858b048a444a0f0c1e1028e08ec63841e180d631540a78c5d0456318c196822918ca0374634807b18ae01a410586bb1e0a09940f0821f048a31841e89091077e317c1b58f3704fe0c1a0f0c14f18ba01ec62b806b18aa01a4105803309723a0462f81e106f6423c8488c5b217a09fc1e0871b18c109962c588dc845708a4632822b11b908a606e8c6900d631540a78c5d066608a41158c71028e1614105814f18ba00b412f87de845708a40a78c5d00f6315c06e8c6900d63154034820b004e162c11d8f010fbe3bf478b82450456318400b81e11efe10cc62d8c6d08a63e145c6423b81ba31a40a78c5d0b16182c01a8099013621f462f8c6b094617747b14229829e317406e8c69006a08a404c809b18be31ac17484a318e217742c58f6310f908a611d8c6101c6053c62e806b18aa01a4105801f1e023c5c1148c7105d2317c1328f7284530374634820b0b160914114423b829e317406e8c6900d63154034820b05c60b746388c5f0b16026413c8c86829f261403d8c57026604c40358c550416045c0198bf90c1e053c6388bfb028e08ec1968f11089b070c298414f8c1e113406e8c6900d6315408b8033029e2e342298bff0afe10dc3b58e7704660cb48048bbe8c1f113406e8c6900d631542898c6f0c1e1ae4638814f171a058415646b980f6315c099813100662ff2307c44d17f201ec62b8133026201ac62a820b022e00cc3078b8d10ce31640dd814f18e22fec0a3823b065a3baa0a7c06b006608cc0a788c88c1f01ac62a844d17f2082c08b80330c1e1af40e18c65006613ba307c0dd18d2114c01a809b000631ac040849d0d5612943a684ea889b2fe406e8c6900d63154013802d18da40d462c80e9037604345c68161089a144c490444d81ba31a40358c550416045c7778769013611342eccc6b1cb2319a25bc985046505de0bb8c6488731b446328c6307a23cb20a3c0350132026c62f814718d50e9e6378bd1011d0cbe2c5824500f9051e2ed84a280fb411c943843880f7051c03e8c7100f631740358c55037e025c06e8c690416045c013802d05c62fe40748939021e044c5c68c5918da058426b88a11dd5051e0358c5500f631740a38333065d051e6308147065f319403e88dc828f051c5e5807b18ba01ac62a81bf012e0374634806904160cbc36087d50e8e144c6378545074e0f0c62c432f81ba31a40358c55004e00b426b80e918da04348578b8d0f8231620a3cbcb00fa31c403d8c5d00d6315406e8c69006a0bbc1748c6518be0ccc19784db18d6184c251407d96c6051c06e8c6900f631742c5806b18aa0b741708c5f18ca12dc199851300fa31bc172cbc50a8631b20a3cbf916c601ac62a807b18ba01f4631833318ca037463484df037e082c04b80690d861dbc360879b0b1600d41e8860f0b8632745c68ffd18da128c7b08c6a80fb037463484df00d631540df820b012e01a4361876f0d823b2403d8c5d0b16045c77587df0456091400b81e118c210cc62d844500fa398c5c6407b8066051c03d8bcb0e16318203dc1470bb200cc35c82e505d60b7c62f8c6518c201ec19746b9828e2ffa2ecc0dd18d201ac62a8027005a00cc26f84d718e231b417690350df208ec074810d0e96) (ReplayFast.packedGroup 6 0x31940e1808301d609945c681e703df091c2cf41e7865a054462a8c650386020c0758265171a42cc0b08c59215e043c630824303ce319c81f8c6908a60a04001800f20022f920f3c04305de117c7af86a1001e3b74112417788d205b40434083855a0b94636817703ce31a404182d918ba0b2c1328b8d04862f2c1058c670086117c7af81ef01361c32105c32f18be02840bb81e718d201d404182d918ba0b2c1328b8d04862f2c03383f104163c0404d8c6b01d20ba463883350afe07bc1a0c4451f350cd616c8c5d0b0621f2105c1e718d2082c738432f85ca31b40bb81e718d2020c16c8c5d059609945c682431796019c04c84b91e0215fc35282ef18ce0fc421f820b84ca2e3404182d918ba090c1728c6d0d4a0bbc63381e718d21114238820a85df010c22f887285cb05dc0f38c6900ea020c16c8c5d059609945c682431796019c172802501d20ba462f8099055a3c0425c86a50afe40bc72f8c66855b0b940f38c6900ea009407482ef17cd07860dd8c5882ef079c634807501060b6462e82cb04ca2e341218bcb02a207840bb90b318ca429462f833518da0ab41978c711cbe319c021807f0d423b742c187b2866b020c16c8c5d05962f2c1328b8d048605440f0817718ca079c634807509b213546388c6b01463f42197c1e718d201d41568c7109ba31ac04182d918ba0b2c5e58265171a090c0a881e102ee31948528c5f0afe1ecc7cd8edd0d4222ba156c08305b231741658bcb04ca2e34121815103c205dc63281e718d201d40128fd083c32eb4638815118aa03640f38c6901062f2c132903f18ce0784636847500f615bc22041e184ca2e3406c81e718d2020c16c8c5d09aa117c63581e12511079e03582ad01b2079a156c265171a020c5e582d918ba0b2c12185850559079e0aa81e718da020c16c8c5d059609945c6824317963154197857f066a31c4156807b03ce151c636433584ca2e3404182d918ba079c63682cb04862f2c2b6845712410cbe62a808305b231741658265171a090c5e58067066a31c42c584df065e21f474087df0eb6001c0a4898e866b31540f38c6d01060b6462e8265171a090c2c284590eea151c03d41e781060b6462e82cb04ca2e341218bcb1092114c26b8c7103ce317c05082e901d201c462a844d0fca0a06033875b1e023d7c7dc86a11e2e001c04381490449079e16c8c5d04ca2e34041884918e214c416c8c5d03ce026426b8265171a020c16582431796019c03588d91e023c5c140822485b30b6417682e598e2186c04142d980e60094074408381063182140c32d0666229a11dc21f18b1051e2298872826725a462c408384ca2e3401280830afe08ec04180250b0616146388c6901a70b8c8f4408384ca2e34041807318ba091c43d8c630106034c0738f4481a709945c6807318ba091c03a8c6900e2051c62a806b18ca498416b817703860ab42cf84d712d231b42a48c58810700941328b8d0106091c4914083850231c40128265171a020c1728c5d0b360b647b880e918be034c17087b318ca3b743508133010e054462a90b303860ccc5d685c4826709940998b8c85cb00947b74083804a09945c68083047708ec62e42df83e608d2041c28118e200941328b8d05b23dc40748c5f01a61ecc76e86a1010631a426f82ac810709945c68b6104ca2e3404380830086054463390b307e211c421f42ad88b21a3a140c02505bd099649f828118d20ab462e858504ca31c4012806f00d60b946308621048a31b472d80e918ce0ba4177844b18be319480a8c6f10de2fa2172c26518e2009403782df85c603a202bc0571cd50ab61328c71004a01bc176893f01d10a061328c7117c63184140810d10850a061328c7117c63184012886718b201bc07482c705da0ba41778c5d18be319412281e7050215fc1138f170e3e348c62d8621110e1afa140c26518e22f8c630828110850996132857f0b0231a45b98281821a123a132c2650c3231b472d901518de0a0462e82ad18b6090420942ad8c3231b41328c6909be396c633844b07d210cc3b68ec905023174086861b18c20ab462f881b0f650ab616e8b9c85030b9443e826518d2137c30c8c6d1cb6319c22583e908661dbc086806d10ce316486b8c5f05aa0a041a586c31796318416f90d3046a0ab481583088503435c62f8d8b1b06318415d8c5b04960a0451142e584ca31a426f861918da396c633844b07d210cc77e806d0c1600944338c5900de01ac2cd82e500aa07a401c855f0b2e0d3c3318c550f6e4a2c76081bb18c2317c6328bcb12110b9630582650b3618646368e5b238e0ab45c48b6285630b3c78042ad8c3231b472d85a7021a00947b7889284cb0094037806b04ca0ab463082450496317462d805503d200e41f883fd25210ab6132802502163dbc40d8c5c84cb00941328c5d0c3631840858f6e84cb219c62c8265037a205a132cb63004a2f6c037810b1ee224e462f82e118ca0ab41998264855b1ecc37f874900d61bf41d48c5706d61cda115c22b02fd09e626b84471f4d09960a88c548453099416f82291ac509966308443006e45a4440423b84523dba115c36b206108a66c5810f18b2044c636821f98c60cb41a0833d18aa1ec4632420b84860b2c5e5806b0d4a3c5c04386fb21660cb40ab41e189c2090c1658bcb0afe20fc2c68c6a82ef))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295c2d88a74801f32b4007422786f631e2112c033003e0852047c055011d087e3258e54841704e473a41ef9a9a0dfa0f3c0350046050a0f0c0a300e60bb407441d389da134a0bbc3191bd9054e9228153198205ac5e1415382ca057c5d741518722245a0a5c65d1b460d520a2c60709e904ce1d18808822f0a4408acf910649036e2f491b081a318142bd40838c763ad203ec72922f501ee300826d0bc501e607d82b080d70e441f1403b80a63ffa007cc7d165d001e02e8c98800b17fc8164003800a0cb403c8c5d02a231540018083000e1edc62d86910f69001e002832d00f231740a88c5504ca2e340078c5902c2000c06d808301d6318408a82cf0592001c6388c5f18d2389c068857f0b2631ac8139115108d001603c8c5d02a231541328b8d001e31640b08003010603ac035800518c20b24166800718be319463481f108b2054c03d86a11f02315a002c07918ba000c0a88c55010601f4632800518be1a4462d81e9022d001603e8c6500f23174002815118aa09945c6800f18b2058404180eb00d607c403d8c571eae00ec0208c5b0536084203ec083022631b403c8c5d000a054462a8265171a003c62c81610006036c06b80eb05b61b54638807f0d4205148ac407ba1862034847407998c6054462a8265171a003c62c8161010603ac03c8c5b0082000c16b8c65059631841e882d118be00140358307053a0d7c1968f5718ae06dc861407980060b5c63282cb18c20f44168892e800b000c1328b8d000a317416582d705a208fc6308c6518be316c63183d1125500160078c590006020c06f8265171a001463282cd11ea3184636821f00f1003e0018083021e31841668c65059e2372003c003059a31941648c5f059e31c41658c5d10b238da001c08301c2000c00388ff215d001e001826500f6020c08a800f18d2054462a80e300fa001a03dc00301b2054462a808301d6038c06f8265171a044c087881d18da3164638807b02c231743448c6504be167a03dc00f18d209945c684d918e21654114400f82a23154041826509ae137c63690af000f01ec6384003801e001c62e8003000b21641328b8d1d822ef2001c00718ba003c0a88c5504ca2e34001816118c6316419e8fa48007054462a800503c2003c0038c5d000605dc630808311be42ba002c00f000e3174001815118aa020c0758265171a019c772800500823bac62d832d0449000e0a88c55010603ac0718265171a01ac04c809701aa000c0068c5f18ae01fc0f8837b21861a848478e430d9618040a5880d24f63f1a003c08302a231541328b8d000e058462c90af021e21e2003c00f02a2315404180eb03a60f0400386a703de1bbc5d08c58800f079c04180eb04ca2e3403f81330006001a0f7c3d318c5074e0e98c6103ce003c0f780070106054462a81bb18b242bc46f800e8267020c0a88c550376316485780eb04ca2e34706808718ce21842348132800f074c63081e702a2315404180eb04ca2e34033875b1e023b9462286a11e2e001c0438227088a10bc2bf844118d107be0a88c55010603ac1328b8d0132025c06a8c5f18ae1b1438041d383ce003c0a88c55010603ac1328b8d021e31640dd870118c60cb41e881770132025c425417782a23154041810f18b206ec0898c6d01d609945c680670eb63b943508043010e05dc0e98c6683cf020c07180df04bd074e229813398de40fc634400f82a2315404180eb04ca2e3463281c3001e31840878c5902c204cc0f78c5c8267054462a8265171a020c0078c61021e31640e987b718b61f6c03cc265171a1edc5de400f83a609945c6800f0492090c1058c5b03d23172007c08301d609945c6806702a2315463281c3001e3c0478b8ef10eb61ba435081d30266319c0f38c5d0666167c3ef86fb048e15fc03c81471f6231a20f3c1d304ca2e340f3804118b608960f484b683cf074c0a88c5518ca070c1328b8d00ce020c075800f0eb61a84071806b1dca25a462c90af127a0a0462d413384ca2e340218132801f074c632815118aa020c07180e100d6026404d8003001e317c63581e718b607ac9418c67041604cc3508edd044a24f462e422586660892105c08301c609945c6824304663172099c08301d609945c6806b05de01fc857813283cf074c0a88c5518ca09945c6824903ce3174199885e83cf2e7c0e9c15118aa31940e1808301d603841328b8d00d60cb40f38c5d0476026404d800d18be31ac0f8822b18ce4a0c62d820b18da42bc0898c5918c205840e9420b80d6026462f81f1013631ac04180e12506316c006832d02a231540e180eb04ca2e34270820b18c204540e9854521650a061328b8d0492020c075901683a7052c76781d2845708ec0068003065a054462a81c3010603ac1328b8d04563184089810f18da316422f816121aa0202115c23b012e315c006832d02a231540e1808304ca2e340358621215e31640b083c302963cc436981830e8e08aa11dc32d02a231540e1808301d609945c680670eb63c0435086e91de2091c105823b129a3182123c15118aa070c04180eb04ca2e34033806b18da42bc0898c5918c23bec1e1902518ae24643f9423b82a231540e18265171a020c07580e101be01ac1058c6118c60cec1a1823b18b60104124846b1ebd08ee0f488f88417020c1328b8d021e08ea0f3c15118aa) (ReplayFast.packedGroup 6 0x5c4055819a81cf157430885e481c3041c27a40cb8196330c02d814e80e31844938406f8cea01c432c8b2d0cbe01ba03ac3bb00e7184c34540718cea01c47498b2c80e319d43398b2b0b5e16a45938b290bfa1844290882880df16a4594402b8a7e4872014c6751c95009e001809d007238ac6f8401b951e0552001c003228614a4001c003005601c40378027003600a403987ef0a4e0a8c0a940738052000c44183650a4e01d40378487083621d42d2887b00e64982059c41b029d01ce1d9802a805345b4001c0030b7a3fd2001c331005639f40158003060a181401483d124c20ada014c02900e601bc0c5402980560e3c00d80292289000e1978003106600ac0ec807100de0d943fd85270265000e2968365047e000c40a85b71041000e198852d0056085c11f801b004e060c0a1807100de02cc001824319722eac1ee816119b502ce09c8a2c8007006c015818301c2000c79c80c4800700ac013818300e601bc1868601000605fc6b382a10315000e00d802b004e060c0a1800301ce01cc037802920be09f405982ba861b39f401540b387ba02ca11fc01b004e060c18640b3885a08fc05942178036009c0c18143005202a410b452d865e14b43fd818300e201bc013801b0286149c0a9452da23600aa198c07300de039c07083091926062a121c07300de33ac5d5824319dd0cbe93783058a4e16f4182430d828602a2182c8210056006c038806f02a6009c151c13303b2050a015c02900360a8c015807300de038407383050422062a151c07300de00ac07380e1061a14b419787cd00e20bf438283690fb60cc429482a28fb7038424481dc8e0b00ac039806f01ce0384186911d031514b619787e7065e40348dd402b805621a438287db0a5a220a3edd14311061c16382832e8fab06c463981ae8fa719d492c47cb8726030430382c489130e4c83d432f865e01d40378527090e20d4244882124ea0cba244c32f00e201bc2938133065e01d4037854709110cbe45a832f106a3fd48dd87d5026e00ac038806f02661464492864f17a632ec4738313224e2352197c8351fea00ac3e681c523761f6c46a88b5065e38b43e5875920460f240fe82f10fa51f6e038807306a20e5c0158f2912491f56038806f19be46ea3e9c07300de48623e6c7cd122a16b443147cd920a1f347ce891c8f9b16a448a865f00ea01cc2d7911f121d1f26139838486fb01848ed42198c8a0df410c433387120ebc8d48332874b190431e86430b3a478c1d247c18c221fb23dbc60308423b523dac41923411ece11b87b18ab607a42bb47ab82e2387a3cdcb31201e2d723bdc09f01d11dd63ba85af16651dd66418b330b66296a290cf9b20590046290801117b907be04a809b18f505de0bb81ef0e6d1dbe04c80950136325a3b6c5270a211da6715850e8e9f17cc436474b944a0bec52647498a7a154c30680308e8f19fc2f383b922fa48043454729871609b47b441ef83de0e1a391c0a110151c7e1d7838906fd1c6e2a2850a80ff00fc07a816700fd0b2604c82c91e011c361d7806a8e1709b4929440ba4062a9c2f78b5c85af102c1c982d7141a27d41c589ff062a19dc2f9870b1412149c288920f14291c2e1c9870b0b62285a385c3930cfe27bc2df84cf1411102e1c989ef0b66285c20d840a887f17cc3e842d787260b5c21f8a168e0713fc0a1443f872616cc4f742d7872619fc21089ef05ae3e2c0e9840b8b7e282216bc39313de1084508838f08163c8450c863f0ab21f4c4a2843f13220da416b8ead14111bf60b786fc83f709ac2b281fa8e03184481646ff940204e44e046fda4d60f1a37dc9fd027226ca37ac16317491b762f483de8dab07f46cd46d382e247fc39c43719aaa0dc2368c0ed21cd1b361cc83f68d8b190418e91d885af19fc7eb9243202a134a05fc0bf02850b4e16b82d31b891b0e09681568d8318446b4456f837215ba1a7c55d069d103e1c5840e852717bc14946938a7a1a4a1b1c56906c51afe29390b68d7b044c7f346b981da3a5a2b3c03d0acd08ee0d3823a8987120426146918bfa3fa2347c107131918b61dd92508c1f01bc8b945db8cea216a2ecc38d1b75175e325862c8b8b17d486f45c18bee1dea2d3c64b0f55167e2fc893082bf057c5fa459587123a8a2c9c10320791636323864b1591019608180648b17017c3a7456f81de2f3a179c1bf05e515b614185c08abf01741f984bf085114c617485db209913be31d8d4a8973180c276841909950ff6175823887bf0ff41ef8ace87fb3af41fe44b7873211c2247c60721ed11d638a829888e30c5c759444d8a52142a225c391210a054221cc53f02e24872209c13723f1102e2aa8f2087fb2afc2df8a3087bf16f451843a98a3e487a1d3c5f523850e8e4f185ad140d0d5e05585411c7a0a621a7c611205a1794300891a8697198490d42df86aa0d5c17582de8687363c698816118110cf66e2836d1ba10cee2498e0b0b910cd62ff90f686670ebc16c414f8bfa053a197c51f12490bbe0dd81cc85cb05a485342d987c20f7c168d24d0d150b2e8058e7085630bac1df42ad81c60772126c24d0ad602148a4840a853b046c7d04281836601640d8426580be016c0da425f84b2036a124c26d17622264819424791f6310211dc10304670164062422b8bc6440c16142298452168c2d58a548453)) (q (ReplayFast.packedGroup 6 0x24cc1a5806f0c8e1f4433e914f0e621cbc28c88610cbe246410e86fb10960cdc37f873886af16ec1178025109246041518933069601bc3238add150a2b4c4fb887315ae18ac17d89cd01561efc1cb83570a321c540fe8861052a366c213841504a6096433f881715a118ae0378a8504462b4a151c62b0b7608bc33288050cbe21ac1c886810cbe49241178665109246040ec8555108608743628397054614644308ea510b6109c36a42a38ca2199c34e87c313462aec1518aae90d70d94199462b8b7621248c0886f0b762014328822f109215541a5806f004a197c3158843229e146443084151ce2165c30a868901d2076c2a5886b10fe0f8a430c555238e14442848f3d1d7e485a402c5bb07791da655c853d15791b5609f88608d3b1a748e046c586ca0542315c3890cbe0ebc2ca87690d15162e509853d1415156629f8b3c89df1b54811442982de029412a43bd845e47821a9cea5184648921a5c5e90bea2a5216fc6650ee908be2148661045e17f4348841b0c5508be2148665004a08bc20d834b0c0a40ac427857d0aea1b14107863f103a0d4c1d982de86a718fc2878123122d0d2e214822f083619941a9834b0ab20ecc1de90cd0cc2410c75f836902aa13bc2c5455986a6106c33090431d7e20142b885590c86162a402c3532086106c47b434b8cca10a4117835308361984821891d100a0ecc321836906963cf4054491d909e0d4c012891d00be02a21a9c41b238e0d4c2bc83b30c7e0b7e1b482df0a1d08be3308429045e1814315c8fb11f908be2148661124623f447d90430aaa3afc8c38f3d0cfe21548be822f0422016c43388130c5616ec437462b8852198447e88fb0cfe248c2b985551d7e461c79e85112086201432182cb1956182c42a917d0a32204c54d81fd0c5523ee2aa8025247223ec2ba4923924610a2492c605205623e42ba4923904223f22acc6610ab1248640a81db071e0f8a097c12f06a92476330860520863afc10887f3045e445a0dbc05b00be06da315c6470bae0f7c559914f0c56193c8708ab104b22a022acc01b122d0d4e6c086610af215f432085590cfe21e4345891701c60b8c176815506a6007c1b48e6b07c615146ac49198aaa447c1f8918691ff16f447f49178cc221e434582ed06b523e620a88f8900b15548e38575100a162a48ac1fd12091ede30187b70d2e04fc47b44b9883213b425c86911d0e120a487c5bb132d24162bc863f0a1123fe2d48a2e85bf18e4320863f1e920b7a47ec5bb194d20862aa8663004a471c2138415231220822c5c0250b1523ee8c3822f11f31554213882091ef48e401285750c7e18e42c548f5884e207246ec66122fa215446e4215806e008c10a48e7803e031a46fc281018e0952410c335104122be20e848b00a61442453c3bd01d10ede1db80e88d3f1a7c285458b8b16143a214c5af08511b4e17180e88c5317ec1ab461f8a7e1b4a214c2ff0b7a10a4332861f1b2a18444538a67133228b453688af0c51187e2de8429114e299c52589990c9e072428f8a6d0cea14fc30f48dd86320ee41ad8da302aa0e1c019910e8c3f3d0430f914e8853199421482b691b317cc3e944298cca00943ba84290a4e23561a7830c91930c641c6917f077223066d1835a917708bc89a48b58c2a03a2457c5bd0bd229da453c5bd13d522961c588f690e727dc2a08ad690df21cc4378a0491470bc445147f78fee205a451c39711411c860ad87208003065c000819a87c305c427c837086fb0df406083e091430764035444b83b21ff422548838a7e09644414893932e052452848879e060d6a441c49309f205c47e985388f231e4429c488184b2457a43dc65f22c121e630b868a90eb197c906863f0c8613f48c382cb043a20a48e083971c5e2fda314c1390a3e14fc314486d89f22a6237dc06f10da2abc56886fb239d21ce29f8541163921be29e8a028f9f18443e7486d93fa14fc57947cf8f9e39c441447478cc21d1a1f0c50b09fe219a1ead01d07c10b461ea82d090d30f4c41a40b98ffa02e407488112492498c0a848678e6e06d21bec50b0a2213fc27e873706f9218e035927707cd218683b885f8e6e095242ec3b50fdd216e45d80e90a5a3dec18648598c963922425cac11346147c55d428586320ee48bf8da3050921263ba88478cb23a4a214c3bd24a90df61be842882ff0e4c0bf48438b3a461c5db82ca8ed338bc0bd8321125910b6216830c8007000c3b4472380061c8a3bdc0030ef50cce00183328b17000c2c542d180060b42362c0030d89112e001844a85b3000c16c483f80063bca003c003000d20f6001928281bb000c06e48338006272a410c0032425207600188a29037000c94c4817800646ba40ac00324b52046001924a9017000c92645d9800617623fbc0030fed202600191648ff7000c90a47f380063db23f7c0031e651f9e0018dcc8fcb000c5d147df80062292208c00308211f6e0018f708f9b000c86047058006429237cc003208914b600190688a43000c7e844e380063f62216c0030df103a600180e8869f000c7194039800600e219ac0031c550cc60e483c8865f0ee48be85d31d610c360018a1e860b419419a836285471cc4238427d878a094c178841e848709f427182e70d1508fe2ae9240842f17fc460417f8c0e0304161416190521e84744834e8267) (ReplayFast.packedGroup 6 0x1ea47bd0f7075623dc6b3493d85f20a6249dcbb720e924e61c6915691830e348be4381863223041c045dfa442177a425c5271095162e31f858b0a1d1a7e285869f200524ce1c888dc90cf007c0a0886691cf239c42f48df83b20e4446f493186320e241d58d6710aa0d42497cfaf2365217e0ec82418482217a495c66506c90346068858b24bd248e20d91c6923b1814727447588ea1caa115c38b04da08aa48bc54120e1221e443910a922b435c8ea4913a33a0f441bf487f9b02020a3a5c87f0e951bee5a68b5516ba1a4c5a1427b80a61bea039c07304f52416301919e890b121482040e7a442039a481c61124a523fe5b6837291fb276c24989d491ef0a8445048eb93de29940558a2490ff0bf443f48db8f420bfa1b9c61301d10c5e18b8372915f16cc532430f8b6629fa121c05b061d07e60fc824291270ed492a487f85f22a3243ac48d1f9d21ce52285b3160119363268a150a7a2832326c5410a7e2cfa15ec527057910ee21d864c8aa7154c0b8833a90c305c427c833a90970d3c2a546558caa2b9c3298aea8cab195432b8b4e8f6717f43d946fb9e9a1bec73548438d22020a40ec5f50be62a72158c2b10f41205e33a8677136d20162f48e1c8fef3a9c71242478a7e091a3f2ca190a822d122edc4930bb51f562f185df0c2642ea1aac66102aa0d523e2d12d2261086e33b86731609051e722821b0d1501ce13a8e9900e5010602081468f871a0c24e85de86a30d441c042b18c22197c158868a8b33197c2cc47b780c2016436147698a8202ac47545998aba428c48d85988dff088c4e246fb89e6152a36ac8ad04b2240a361c4ed0d3b17fc26946798be617c45a146678b76335a327c49b1fdd19362ae8d6885770aec1628601179918ae24d8fce8b0b3f8c2a545838156448a1a8cda306a113462ff84d088a7114c60441659bb6059469845818b02160c2c28e108b0337542c08ddc88a737542298dd885370a6c8e545d981ea0742001cbb502e610843018db1233e016c00189e70186041c2518e948a9b153477c45d783fa0a5a278cec3018613c42a545a5976a10844f3820f000515b633f925c890b4a2424242bda1023ae420b856d09da1a0427e854b057a3f122cdc0911fae35148f64597976a3c842c5c141027e20722b6c4ed128a4084820449781da125a19bc02d066d15663258bb2865f19fc197450181da15b2241c0fd090507be04b81ee86930d2436144ef89fa482a21cc64b0cf10d7633b843882970d740a542478cee091a267c0671dc90936020824c892f01247f9433b8bda0cea14ec16b0539124607d891287ff0ffc5ca43cb81f60f2a018c53d0061122e32590c48907135c93c43cf8cee236a1d4c5fd23150d2e8d4881684830764912812504a907ce29383650895020e04181f30b7a09042d4834b045e106c29384cf120a289c4ca8603147228ec0fe8a370a3e14f42eb4241810616f42d7822f1479020e0f98527010616f42d7822f048219944cc83650752299a1a5c5e914f63c2c24b40bf8cbe0d2a041c0bf03e60f3c2aa8527083602a4041889d120a3cf42cc84158a4e0094175861506190f3e2de85a903e608bc332852706ca09044cd83a914d10c3e157830e8483055c76984ff0a1502fe05f88ff017e09040f98665145a155429380a9010622bc24840bf848207cc3328527090602fc0f98527048222bc1e785bd0b5e165c27743cf8a4e105c840848b1e9a152a1abc58b0a82156205fc1f3045e19942d485bd017e0adc53d8a3f083619cc2f48500817f16bc2de81f30a4e0904457822f0b2e266405f8a67079e147c1ab43cf93f226bc20a83ce89070adc054841b03ce110c24140bf968202fc55245978a4e02a42aa808309210d5e328903b139a19d4538434b8c2a1662120c1f3069613b417585a90b7a09021a5c1f305d623fc1ab81f309da2a6c175822f0b5216f41a5841b147e29ec33985008a0b14144f2853d13d114162a0853f14b91406323867d20760c4c3978519122a0c92277c9eb0a82297a213c53f239d1056571851f135d0ef6279881124aa0d3a1abc1f306961814267434b83e60bfc175c025069e185492a82eb0696166c31f927d128902fe20b86071d72420427e84ff017e467a1a5c59b1c42166493e8e14866f0e2c01a801f102e099c07443238b4a275a116c64d04590b7e1c487f6854705bc830424193da1504530422d8c9e194457241f383e623f210ec4210f6d07ce0f982df045e1554815802513e20cd430292390cbe191473883a483e708742dd8849230208b4402865f03e60e343b482410c860a8c8cd88610a0a216a120c555004a464c322832104821464430869f082a1f92120c0250f8a090409b83971b62143c21385d883e7197c402822d0b760874117884923021554012884303e6190c27f82cb0e6e1da42cb82ed0a5a0a8c430830d084e14143ea42a38a3214048e4902283e716ec11788490aaa197c4218805045a08748c080250c8a07cc5db8323003e454409888090a1e1da484c85190cfe13ba120c3130ca2408c34e8ce10482224a116c5bb0cca08741a5884900de00941de8651229e14644308427082a2024425865f241a2464282822d0f6219fc42d421d8b7621248c0886f043a0d5c2dd834b00de191c3e8873110ea46b210ec5bb1092460443783570b7608bc33288490546))) (q (q (ReplayFast.packedGroup 6 0x2c0c0b88317168a02ac214c77d13bd0c5e5ab847514320c5c5af8b4f0a7e2724566431796ae07d45758acd08ea286455486c5160605c418b84290e791b163628aa887c745ec100872b0e2a24f2190cb57169e13e40fa8aeb159a0c4c5548475143219fc2fe860316be2d1424980ab11062c0c1908595038a05bc3c84321a34a16541d7817b07c600cc19089128d8b17bc3398acd0c9611d40fa8aeb07123e643f2879e88eb2b3455484750d8a1c947868fed15522d7c46d892516051b164938b5b03ea427c575447588ea2d3c5ad81f515d60c4c55489df213e1c943988eb3072e1b1223acb4503ea2bac18981d907222aa44658b5f13be254c3c989e5026e0c9c3928731169e07d457583131d660e5c4f1847493cb06c45a789e382de43b45ab49d78bf6273632587ba92a707d42148aea8f3f1eec214ce9f22f629f21a8c3150402463417c85f5085107d63cf82b712a6232c4a98acd16be07d448e8aa883eb254c1a88b030e7207d4492479f826e27345ab8953072207640d8816f169e48945668351160613e429a867b0a7a2d140608fa315522d7c493879f16b5273609b895307220764912835116062b3418a87930f323a7c3a18413072e0f8c53e918d1fba2aa24a2c945079d254e1a88b03159a0c544a987e5168a286433b85f30417082c4ef49cb96ae1a4c5a749bb96b616cc53e495393760e3c7d1895293772b344dd8b5b15521eb42fc8b5706a22c0c50c853f079d26ee4a985ff1cfa26ea4e4c4211432053c0fe8b571e3605c427c87251d763a9c43ac25310ea14e24ddc35112a62aa453e8a1916062b3410089bb04a63aec4e0c17116ad26ee53e8aa9159a46fc3928ea71f9e12345ab853f02e2456c29c43a784020e9a4a9c35116062d7c79c8aa9159a19ac53e4945840229f21a8c6611ace0eac86b8350924f2b341c88fa316be46145818315124a1cf474f918d14f9249618a825912fe0dbc0b7839708e9236e8c2836316b511d645081d9072206c409b81b3020a029414082f111b62aa406385f51f322d6c10484750655236e45081d90722236c0d949198c96436247ac0f51dad20ce5328ac304022a72028c051057e1a0463984ed1fad0ffe4d285a3134d0ec604c8fde86a30ffc419433f842625a41c48fa284e70cfc1d842118712359c13983190ff223d41d583510cc20ffa0dbc1b704210d461d5838906320d4219fc915067e4574541491594f20cfc553489187223e623dbcf770e7108ae30285570456053a1ffc38907fd1c2e44c840e85830724160466d83fa360219dc33b164216b452843ff863224541c043a58ad2212219dc84915760e943318555067618441ff866d06320ee41658f230b3a21545fb88c11c5d19b6548833b0c222c8c5788a510cd70be415443ff874a15544938924874b1c2c5488a5107fe2c943368b071576080456c917b0e561c541d382530cb619ac17c85550676184459182a915e21c7c1d28e71207e3afc2bc466d8cb60f04336470b94a218142aa833b0aea40ac2de8b250cb6474448c43ff8b7a294219dca5110921fb42de8b24866b191413488e6855308041498f91237d07864a281e083f714f419d41e194960be454541038a4e105c75c84ed0a960af48408fa30d86190c3db904103520e540818f8b05520cd41ff81e103f5083e107820d0071158e07a8086869701b404d84db1e0109e613c85a308110cee2a885e91c720cec3ca87790c3212c2136c38b0aae1c2c13684250ac60d2c3f389531c5e22424d7c1fd079d26562fa90b11c7d263e3258ce48f3f082418a855102de31e44bf879f0e79263629390808de30b5c71d42b9934209644df405b80b631cc37882b90d01261e0fe887e9003135425387d88deb010c040898901ea364a0afcd2710021bd40af816917711bd640086f51751261667e8c2102ba34d24bec3fd1af63ac24bdcce717e60574692492f8cc20ecc497496d930e2682404c63b10111b5636a897a92d7192c8f7494585fa0bec510455b8ab6239c4a248f5a1ae46f41bf455b8c0a156c106857a91cf18fc4f88334825f04bc32248cb8bfa393a208d04308211a5e210869686ab23d42c5423f8c2208fa18dc03306360d52214c72b0e4a1c547868299085249a20a5c3190756052c82f44ef83ce13ba416c67f07cd202631f86431059108e7098809084605042884867a222142242ec3190772414a05dc0bb10cd20ce1d588ca8e073ae438190808e771c9c39d841283a7105c0e9449b893600e240ac391075e466c4194729902a1ca2386c70d060210b2386c1d90ffa2284386885c88271ce4209926891bf237c47387369247084c4b4454f92d64a2c3d0448b8a9e122a2ccc6110b31229e27684170a4e25143b6854b20423b0c2664887872e21ea327c373114e43fa30bc38b110e442c31686171c5e2fea101c203052d085e2ae821687ff18fc1ff45638ac6193a47dc84f11f500ae33a802a9243037c490437d87260df23c8c53f0f21009e02c8026851f19ec147482192462082464c661119110b63fe842c8d831574360424d88ca09324b4c87f01cd1fbe3fe87ee92b3217c46dc2b51c9d20c63008e4e81cf19941178083056e236c32f861125161a2c073883092a3365433083b3071e27246b3831920be099c717861717f60e02435c65f10d500c627c8030929b0294912493f893a) (ReplayFast.packedGroup 6 0x7d68808dd682db1ae4351875f007a12b489e4113872e0f0c24883e5120d04466c7816d1811043e03f8dd9022640fc6e9807f1bb212b40888dc7021e042c60481f50c323774232868323cd11966e9807f1bb212b4052810701d6164423283959bae135427541f59b1e1e0c3c086a50d5e0e540fa4465a4421a74810445d821e0e7a127c6a5049d116e7a48d308853042c1cf42b380ee071408382b2884b141c6e942b38d4a0aca020cc09047a01046d4441f99220f8e082839f8222371a1cac077020e1ae47a48342849f093c2b342c3820e01fc6ec80eb09d612a4089cc91020a18846e3411180fe18846ec410780fe376422281071bb6043622d844f1ba610f46ea410780fe3764083845d207e374a083c44500fe37642298dd5088e490c6e9407f8226041c0868dc719223024161807f049e1b4203fc2c300fe37740868c090222363c0838c9101d60e54194846d1bb60e7c678841f24fa0f8a20fc50711a50f8e2328dd2872b01fc6ee81111b1e0ca42a1810d072a0f8c20f8e59090d107e089810d1b120b0c4cb441382f635721f7c633016209fc1418da90a6237121f1c4f31f350e566eb839507c637521cac6a100fe37740868c0900ce041c64880950222363c0898dc709b60e521f1cdd70d4e1bbc35186af0586043460481111b1e041c64881131b8e176417d9029075b49f46e9439f8d4e1bbc0c681cc865306f4194439589220ca63448dd085870434604811102da363a03fc07f0a86376a159c6b902db0d0c0b382ac80ff03ac089810d020e32440888d8f00fe374c604803d08c62f8415986a30d5e05b46e380e3058635740c384970a0202b414e8dd71b8a09fc678904d00be17742ea8575188d0b0e35186af0d42044c6e382cf021a30240338107192202540888d8f01d60b0c248875b1ba206ec6988f030302060c280837b1b890b0e07180df09be13746ea8dd70ff63a22159c6a30d5e371c6d485b51f0609f66788183030e33346ae407fa4fa375426f81131b8e0b3c0868c0900ce041c648803d012a04446c780eb04fa3814352824f099e01fc1a182ad9e9233c2145c50719e109f60888d8f037206ec107cd5d1b4634c20fac66919e107963d891d082ff0a4c4588712826b0ab43bd8fe50269012e0418b1b15da0e64582401982fe2c0c025838b00322864566864b16ae19d429f868120ca4a3c83d85e7169e2d145af8b5b0fa61f4427c85510f0a169c3a38aea8097006450c86c5009506d674f875706560a2c1e4404b94fa2aa400c8a1903ea2c6417b804b0662277a025caa9159a192c3a88727231a18bc65f4019959a2d5c33a864b02fe2c0c1c68b4f09f2012c00c917f02de14d43cb91fb0fad012e0bf8b03071a14f41f1820e803306d40fa8b1915d60e7c32a8b57169e13e40bf8b03071a060c4ba887d0d02179c00c853d041e181c5a24019862619d432582b30cfa1f4473a802907de1cbc75383250a6a07940258018836b2d5c33a81f5163206d413e8b4505862d6c2fb821f05fa29f2161c67503ea2c64325817f16060e34111907b155109f60da864b02fe2c0c0fa8b1904462aa413e85e90be22d7c44c8b5a84fb192c1fb821f0cfa0714178872f210e3a343e541b5836a083e268817f16060e347d188da836b05fc581838d08ea0f8a0bfc1f516322b341ca817f15d60e641d68393036a2d1423a820b8c9619dc2f9843f07ee19f478681c5082505fe1078a190d8a083c50c817f16be2b3418a867704fa2d142f6820a84fb083c0bf8b5f159a0c5433b85e91cea04dc00189ba841f0e547298b4508ea19dc0bf8b5f168a17b4566864b0fa23a9c4e5417f8b8205fa0dac1b5026e1ce439287271e1a1d4413e8fca836b03041c99087036a071437e417f943205fc1cb820e82ff43fc0bf85c1159a28643be82c31382413a161cacd0c9619dc39e87431e1a3a7c33e843f0e723c6c2f88b45026e07f4214420f959a2d3c5ab84f90a7e05c4194853482ff094c30983950c022b344bb877d075a0e4c0bf83cf03fa0b0c05b864e82ff0e541c9866103ea25dc2f885f316b62d142ab862b02fe107c21287f3041e19147968e34875b28645668b57169e13e41d6861e8efb170450c86c58a7e2d5a2e0c8f1072b2b340fa8b1906d625dc554839516b617e43d68f1b0e561c9c38a869b0ea20bec1e78e65078a2bac1cb90ff0c16188c00784af02062d121cac39515522b342fa8944872b0e54268cb4508eb14f45ab439583ea0dac301821d072a1a02214cbb516b5104e397841287c738ec5a241f583ea43bc4dd43299d5249a2190c4f90b4d0c5e2fa83e283eb0c8418b81f5114e32b459a41f5862e2d6c1908b5f0aa219cc3d681f515d62b34189864b155211d450c8b450fca02ac5ab84930b82100c2028b35169e19543b684f9026e3eaa190cb5708ea2aa450c8acd03ea2bac1948b4501561f941908b0302e210a2194c32116060c5c5ad87ad03ea2bac566831308ea28645ab817109a2456c19444d1875a2862194c53f06521c943968ea70dca14e40cd8001091a0294268432187120c847d18b4486432b3423a8a1906420eb609c89de864311d45548a19159a07d45758313062e2d6c3d680ab0a820e244bb83290e561cb438a86e50b3e066c0ce825302de07141c183ad1096003a18bc32120aa2d5c23a8a190a7e07d45758acd1552)) (q (ReplayFast.packedGroup 6 0x1bac35781cf015d04860248403014a060c00b8121094a02bc35986ef05de363c0d485471f463a1c26641219aba04840df844b0092060c00b8b7916f6061c05786b10d5a1acc77886d70dde3b7c0ba90a905de363c74481a91bae1a044e1852f0bce1b3206cc519089601240c1816b0ed61acc06c80af1baa073e2528187895605de7448dd682d7060c00b8e770dde0bcc1778d5d033e363a06cc3e90892012400b9109086a10c493f8dd90afe036426f8dd70a8e37746c78e1904fe1af46e382831a0e37120b2c6b901da3fc20a6cc09002e021435c8d890a2e3c2464840158eca1b2c2188015029904b607e8017007a1ae435186af015e42b425281f4801310ac60480171dfa1a9435c8081010e32440048d890a2e1ef42c082e31e4d049e00384a5095a08cc64841139e4e145a088d2571811043e289845a81cb3e6c6eb40d7800e3c3a020c989094e0fac89d401d8646276200bc0411812005c00e40638a8a363a00bc0631b1e005c2a48dd8819f49f46ea4041802e376480a804080ff3d346c7404180c6363c0208f4d19e1015e0a181290a11010600b8dd91cb6310a00bc07f002e018c6c78007021e3024088800700fe018c6c781dd01ca033c06b83c1002e043c02b8dd504fe1ad47c582b51b8e08f4354804081cb01fc00b80631b1e001c0878c0901ca044676190cb19e2007c0ae81551a61039600380631b1e005c03f810f181203e41e080571baa135c0368f8b0d6a36a415582b501c9043e6258f8f0d31041e1e08c0901f2025c083927b07b637446e382cd1b122e5a083c05d000e3d742648da921a2423415580e59b8e08f494a8dc480ff005c0318d8f034e33c40728f87002d015e00b8f87002e018c6c7805719e23b0c11d8f390fc1015e604815d1a62055401a8443181205746988159025a20242c88054802f015c03f8d31002e374c0f68c0880af005c6e9800700ad01fe0318d8f1e9233c403f80e5981205ac058c5451bb5015630c8ddc803b376c0b2816b0559005e0038017088a117c0488c08802f3244256840309c2018c6c78017003a02c40728fe100aa3cb2058c0631b1e03ac60484ad016209fc80c86b70e9a1f62058c0631b1e3f846e880eb1812019c0798095000e02c40c18dcb0d5a0c2416382dd0eb6070c0e08d311aba04ac0bb90928163018c6c78fe11ba203ac6048067095a03cc04a80070fb21dfc18482c70eb6070c0e08d3101433c0c6ae40559ba2027c05080a3177635746e284cd06da23b200ec0171812371c648801d095a1ac43b987b90162187413f82831b5237746e281eb0a620ba413b8dd70b862df200ecdc7049e302200bcc91095a0124080801d00aa36a42b581071b8e12f405882570d62005c3b04107895a01240318d8f01d6103425680f30f0613aa075c4d910163772031c00700c630240758d3102b63c3c6784101800e39aa075c063181201fe0038feb02a901e6003809080c701dc0e28110808f12b47958dca800f043c083807f01d611746c780df000e374c2148c0904ea1bd435386ef039a018c648845d1b1e01e46ae818519e201640878127008e050a03cc047249e043a031c45d008e363c0878187249e3572023c0071ba6043c22e8d8f01be01fc6ec80eb0306011c0c180071ba6043c22e8d8f01be041c03f80eb181209d47e686f4808f042c0808dc71922372c35986ef0c3a37743448dd10786073a003c10f08ba363c06f810700fe376407580071812042c0808dc7192202540238ddb207e11fc6ea806d09ae018c03c816d19e206bc0228219015a1ab4089875b1ba20b3c204416d88fe351203cc45d1b1e001c60481011922011c6ed806308fe40fc08786410c7a041c2ce83a280c706341454047800e30240808c9108ba363c0b68079000e30240808c91021e11746c780df00fe376494686f30e9a018c02383f107e637546eb84a90905018e03f8dd900f211746c7810f01be4a3437586af000e30240808c910216371c0758e19015e018c25483f31bad037e0de81bb1ba20d24698404782023244087863d0c86037c02380451b5233c4093860e80f311746c7810f0c8218f40b1801b1a61001e22e8d8f00ee09d41448d310376001c6ed83e30d4e1aac377874d1c0201e46eb816d220632420b6c18d04f901e603f8dd909aa0b0a003c45d1b1e0a2469881bb00ee09d4033810f00fe3764075903f1baa135c0b681051b8e0d0c35282c91b8a07dc03c809b012e375c6ae8131000d01e603b845d1b1e40fc6ea816d020a371c03382891a6206ec03f8dd909ae09d41a186a50566374403c84098d1237721a1c07707c50ace03b845d1b1e40fc6ea816d020a371c03f8dd909ae09d403384910d420f8a144c10f025b04b40aa427588ba043c320863d00360d0a0f6c2b302c9018e08780e301be09fc14482831b5237140f680630fce09d210cc10f0c8218f432180e304fe0a0c10c8dc487c7302408386b90ac632440828d8885670574145410f883e037c07182b30852302401e810f1bb6041c03f8dd917c21a8c35783e31ba61194075866904fa02ba1f1c4291812043c6ed803d020e2f8435186af00fe37642568dcb0cd209f2087c429021d0e7e1d28408821f0f8c0878dd501c6037c0b682b39b1e1f341cf416d9922302403f8dd909ae041c07581c5056604443c1816d1ba613ac232c4a50952) (ReplayFast.packedGroup 6 0x18616380e88023151400840538022005467880531922016c046818d00c5016e2a1801080a7004400a8cf1002e001c25f805d018a060c0298c09007e016c222847b1bb203e404086a31d96024202dc05d000e12fc06290d10912157a029c05d000e399c008c015002232448b19221002a142a01ec737018e0dcc82e4011802a33c405280450022363c077818d007a357402987211a61014e0308f02807b00446c7801519e20634046803d0d8e016a01ec6ed00a500466ed801519e201e460480ed002235740c4829d007a0232008c54700f230246ed80871baa115c0768dd9011a060c008408780f2001c41f8c09014600541fc80871aba3a1c2a3808d030638bc0bd817d003e04c413882df0269021e00a8cf103120d04043407980f2029c0528f9b1d121b0c74340a7800e214a03cc079002a11140538e590a21029e6ea8ddb002a33c46ec808d01e6060c0c48d5d00233c0c698851309ae005c003883f02f605f416380350022127425181c31f460dd46e8408d802a33c404680a7015e034c252910081a73764079801519e2011400b8f66815f3764079801519e2011400b8dd709523d9a053cdd9002a33c402280171ba6372c35886c7012304f400a8cf1011b046408d820e810f00546788045002e05942528e8880ef15246ed4061904e060202dc01519e2061408d8017214e00f2029c007107e005467886db1f2a014c6e387db05c20cf2029c1b9002e03ec0e6404381f63df201ece591ba500ee01280070c4218646e380d31bb900b623c8090804f26247ac8800803b4a243d08e86802b00b46ea801d1ba6005400b8007004e00d40928d5d007a035c6048043007637640a686a70dde39c427685470466363c2b78c908077035c6048027005a375400e8dd3007613648088ddc807b00746e9803d08c2376a013c01d1ba600f46ed8007004e11142318110804f005402d8d5d004e01846048053028501866c7801d1ba600f46ed8015002e013c35386ef0ade3bd46484027803a374c01e8015000e151c6ec81271e9a302403b803b192213648b882331bba3e2c3918867004d016e00e803d002a38bc284404f80862f82016c01d1ba600f46ed8015002e11242848129005a34c42898c8d0f161b2c1798412805b007401e85090252055200ec01d1bb200b46ea803d1bb6396c6048457003a376472d8c09002a1a3c648802d1baa005c35c86a70f1e00f46ed8017191a116a00ec02d1baa00f46ed844f09ae005c087833b0a4619c420d878b0eca007421b402d80c2001c016804f181100b6016927d1bb100b602d8c91005a01dc25284a902ed01de00b803d1bb611a435c86ab0e9a1a9c37786a30d5e03b400a84eb09b213546ee8dd702f6028c1f78d5d1b8e15bc0758d8e80b700f46ed8015002e1a3c6ec8077181203e4234805b0f061a9405380871b523c246c4407780c2001c027c473011900b61f88015000e048c0928d311aba01a404b81bf005a3244119868f1bb2013c738405b802a1a3c6ec8007046600f46ed80f908d2011a027c4bf1bae135400b844508e6302407c80470f061dfc352875b010e0b1c0898d88805b048c69881251aba06fc04b8069005a0fc400b80071ce21114239846f1812376407686b90d4240440748ddd058e3f6a01ec425009e149c01e80071e1e302401d84d501c9013e2a18dd8807b001c7878c091baa150c6ec84d7084a00ee00a8017024e26247ac87d8802b005c0c1803b192201640d381a31b1e35740dc80151ba600f46ec80fd039a1bb435289890202302201ec03b192206b47c680151ba600ec64881a71b1e068c6ae81b9035a01640c18007018e01dc13f80171b8e03ec0e686ed0dee016c3408da90556013c6e284bd03c63ed200ac03b1922069c6c781a31aba06e40d680590306005401e807f9cb6302201ec01701ea073437686a5007a36a45e08dc700ef0afc340403d898a016a00ac03b1922069c6c781a31aba06e404b8183002e376407e81cd0dda1bcc352874d007a375403684d71dae005460484530ac6029c02382f51b52090c6e340159bb200f46ea84d7007632440d38d8f002e060c07e800702da376c2278014807b001c01e8853181100f601d8c91034e363c0d18d5d0372005c0c18dd901fa0734379874d0dda1a9403b803d0ac6029c6d4804704863622023c4a5097e0e5201ec0af1bb100ee0c1803b1ba6011c604807f1b1e00f46ec812d015f11a406c403d807a357403f8d8f008e302401d8dd3015e03662838dda815f027c0768183002e001c93e8dd508ae1ae435186a70d5e1bbc0e681bd1ba21c142718dc50a02371a01ec07f1b1e011c604803d01da00ec6e98183002e001c2b786ed0dd61a9435786b9015e111425284f50a9640fc229407f808e00ec6e981830a8e302403f8dd8811306fc00b86cb0dae1d6c76f90a9058e0e84196836b077e374203fc03d002e11ac2328164808f01fc06c8dd90076374c023800702da376c0c180170242375422784d7002b00540448d30802b06ec1778513002a1ba2090c4730879036601d80499cb6374a023c0f31cb6376201dc03b01da03bc03f8c088077060c00380491bb63d2469880d9098600ec92b8dd91baa111426b804681b3060c00b8c091b5637642a48d8f05de1bb43528ed08093116c28c80490306005c06c85131baa04840cf8d8f05de)))) (q (q (q (ReplayFast.packedGroup 6 0x37fa008c30704261d2c13983691b65002633f83d51059001e0038dd3003a004c237803b1bb1001e0098445002a33c400f8c09007e00246c780111bae005c1f580411bb209346d480070d461ae4042814d192236240d58f8d0485001e00a8cf1002e007c60480111bae0fac009803f088a09346d480091b1e001c3af8ecb080e12942558c9120ae060c0d08027214d004e009803d1bb200b46e9801f181200246c7846300ed004e01e8dd9003a39c4011801519e2007c60480091b1e005c003804323ee1ae407b8c911b8e004c80287452195010e0088dd7008600b46e983eb002a33c400f8c09007e1a8c3af839e808700f46ec80071ee900f60088dd7005a374c1f5801f1812005c07c845f094e0e948a5402d887a007200fc01d014e007c00a8510803f0074003802c803b00246c78545003a00540ac88090a1500766ea80091b1e34c400f8dd50022375c698801d007a49fc0048d8f0a8e15146ec844f1bb500f600a8cf10022375c1f684db002e001c3b3876b0ee239dc24c82f31316170c6ae8dd1013e148445f822706f61a1c0fc401f8a2602c200ecd310012363c00e85471bb10076252801519e204640088dd71baa0fb403680091b1e026c00b80070952129c6488dd300ba164c8688065030635740df801d01f203fc6048dc71cd20a7c1578ddb1b8a36a42898e7b03c63ef200ec1bf1baa00246c780111bae0074778834b058e1be200ec1bf09c2005467880111bae375426d806d0012363c04d80172446144c6ed8e691812114c01f8081020e02243504013898e051483b400b807e2f8478a8e00801300446eb800909b613546ea8dd9003e0eb2004c0090016004c00e8dd8802700246ed800b08da302402480091bb61184005c0451bba004c6e881bd0012376c0088dd70136005467880070016302401f80f5007a013a005c0451bba004c6e88007008e002c021803d8e460b4a005c0090022375c034800b00da34c46ea80511bb204846e984a7007901460368dd5002a49f423b850d1ce1011e07e80ef01f6376464880511b8d010e0228ddd002637440de80111bae026c00b80070d761d6c35786e90086324404e80e905c6371c1e181d0808706f400a8cf1002e06340298dbf0086072c13f8dc707821af2022c0131ba206f40048ddb0022375c04d801519e20b6c00f8dd3008e324402280ef00a6015403f804f80ce013a02ac0471922014c00f8dd30012376c93e84551ba9011e00f8dd30012001c0238445003a3e4c6ec40478026374416d81bd0012376c0088dd70136005467880471812019c01f80f5009f3b145f04047803e374c0098dd105b6001c0908dd500da011c6ec8c230d1e11f41c981450d01011e0de80111bae026c00b800701fa149476b874d0306011c81e403d8022375c1f5801519e2013400b84070ec61b2409e8183030a028200fc009002a4822009c0091bb600446eb801519e2001c3828dc50026374c02683eb003e3024033846301ea013c35186a50ebe101c2558c91013a14846ee83b1037206ec6ae8d31030204ac1db8156803f005467880131ba600446eb8017000e007c6ee8c530a42324404f84ab1aa6009e08d8d5c803f005467880131ba60134003801f0e0a37140e280111bae0b5401384e3013e02746ae81af079a32443f184ab0fb9009e30d8dc68027007c03f801f0012376c0098457019d004e07a801519e200fc003801f0e0a37140048ddb17c21a8c357801319220634056850104fe371c170901280271a8c76586a10e0e1a9407a801519e200fc03380070e0a37141cb80111bae005c04e8c230d1e148407484e304fe060c6ee88bf058e371c13083b104c6425c00981b90275007e6ec800700a6324404e852100a900766ed84450219002600e8009004e150c029801f08a5009e2a18017002a33c402d8c09007e03d404086a1003a37540298c91004e34c40dd803c804f009c0298c9100ba0274004833b003a37540088dd709b60fb400b801519e2016c604803f01ea020435087650866194c03685190136001c5bc8b7b007a06e406f81bd1aba374409590930a420d346ee83f50b0e00e40ef868d023a047c31b84fa807b02740088dd709b601b404d80070079016e0138009000e0a32029c01519e2063404640279ba600240088dd7003a375426d801519e2005c2a18dd901fa129c01384eb18121e043578669003f3f5c6484009803e11140088dd7003a37541f684db00da00546788017000e11ec23f8dd9181203f401f8081004a00243508765086616042908dd1037a24243918dc4803f00446eb801d1baa136c036809b002e001c6e9801f0902302407a90271da200942c086a1065200f6030875a803f376401280070c4218646e386d31bb900760088dd7002e40fc6e985431bb2007423c80271811007673883fb002a40fc2874011803a32440088d8f002a33c40c6805b0119007600f801d1ba9007e00a8cf10022363c00f8d5d0372025c01e84bb1bb212940298dd30146001c030844709ae0fa403680fd009a1d6c780875d1dfa09e200fc03d0982007c0d28680803f001c05180e902f605f400f80c307760cda01ec03d1d12375201ec03d1812312c38e8393251e127a01ec01700b6376426b806d0022363c051801519e2001c07482c700c6357424e849f006a008c200803c80c7025c0dc818511e9) (ReplayFast.packedGroup 6 0x4d445b40938a52024c34085d101761a0404a8099027603147cc85fd227221f40a1890b1286029c4b980da828714f42d58928818b0314488894f012e026c04a8099014e1c3c4ad8ea720cd031604a8099018a167c18287131d3e050c4a1909f065e235a0a1c53d125216e4438413b8286227c182813a82873e6409dc8950a7a226a05dc529027602ec47481358b5604d209ec0950132029a09ad13910f9024e1c68093027602ec09a88ef0a3a23a209dc0970136225c446884d0e821e5c833889a826b02ec89c838d11d223bc04b809510fa11042178caf034a361a05dc097012a02644268ebb0e7e080438a80a710c9024e04a809910061fd43ff884d0e7e1c540534015908e0054428813d1156024c4bc813512de17a409d80970136025404c9055119e24044bf873f0e2a1de43d380bb052e15342e7413d827639f2091c1230a7104d609d809312f204d473e88aa826b41cc3d787190bd604d4442413b812625e400a88510cfe233c2e88541129238ec7cc88ab018a25ba09ac0950132080a049c8cf002a214433788ab012a0264049868107122404426873f0e2a1de42cf896f0176053c2fa85d6812717442ff85411291005604980150cde25e200ac8cf002a04ec4b790730f5e1d0c426813482772474049c0151156024c4bc8885119e17bc04a8099040204ec38782968277025c786897f026b0ebc48040c5812a026483989730b3d024e44288cb0b6625ba00ac8cf11420bc404b809b012a02644b1895709f20054480884d0e7e1d0438a87970a7219ec29e829512923ce4455401582a222841c88093026a238433088c10632005410881f1102a031209ad26f02a104c642688ce824713e44ab40d992ce213205dc4030136025404c859f12de03642108948807318fc27f84fd024624fc05d8038817b01c415b40a38bfe132c26980bd014504b64d78968825707648d24129808e1ce407a41278f8a25ea092cf470589048e01b86010aca09ac09140a38146126a091c49d0bc501e603c868a8243199c076411f8cfa39d43978315065629141008a88823b2014244917482370d9416c41199c5e1a7a089c47102231cec399410f8cea109a086c53d239d041e1cb80470f6e03d2080d2431a8a144207fc5f5002503f617c858280a3168c00c404f8e1a013c02840fb9a422fbc0ae8ce281a704dc06940f9857a105c7d1851109da09ec24240f581de3af403385bf01d903be4df804701de26e411789b7102e191c4d580f3136a03c407a89830a7e1eec2f480e5137903d64db89ab01e608744da40f38c8e2364078c87f1d3e412a077c5af137d03b603380ed0b7a274a076c0ed13a221243e080f500cd03b607680f923fa019c42480f9135a03bc079899f05f217a4078804704020aa48bd89b30e56415438a869b0c06188c25789c681df03bc42440f984ba03b2077c0ed0c16183407740f381e603de877884881e7019c07980f58b5a273a079c849100e181481587a301e623e41af40f3906a03b2078c5ef00ce03b40379147008e004c4d640ef8fda273a076c5c30106274a075cea503b2308c12a406781d6019c4cc85a313363e742d8809081d7019c4cc85af1339019e033884700922672033c84700cd03962ab881281bf106c2ad40bb872602ea06ec211126102b629e80ac81b317ec48b40d78ac222ea069c1730b49033e1168654818f016427840c587ae244a061c6390f8502c633188fa815f17cc8f240ad8bda12c2053c5f512bd02861d58d67042223dc450919d04de24ca04fc5fd21ed02464238027804e020c52d402794b6009c0fe803f90fe2122013ca2914b608bc51a908920461c9439387310ea21dd452d822f004e290c43f85570bfa00fc65180711e86240a013ca5b146a19440138a47073247141e38163132d009e4248027194619bc00b40279452296c048896903fa009c5218f1b1d3e293c3238a590bda1f4c529402794b6020c0138848813b1084421409194b6328c3e78082811b0874424408996160bec54b40878bea122454b4085871a0dfa040c55716da01ec44c883d04da2ec203fc3af0e1501f6244826c802f184432f8d99002d01e61dc8319125a38bc8bf4077892605c439c92070e4901b603685f904120bec14c864b00ee0cac0c6819323e901de39787270cfa1d440c8851a80db08242fc864b0e261c6438a8e9f0eaa0cac192851b0c5e063c33e404d841215442f7831504b23c6c75d913f0e561c9402687150f4e3c342cf82930b96173c7e580f1031212ac16d84dd03823ba2035c8810b4248b2034c361000d019e487899c80cb00b41de854a808b2b240228ac680c748145aa40618cc20e2c1424045808a2b0a02ec439033900a627c802880b708144ce405588361a42028cea520ee217a027c391075e076403591a91d4a10b406e858505ba44bc75881f2808f011c4d2805113520ffc2d8804e808f011c4d48ebd00a6268c2d589a680a7196c74940518b6e264a027cf9d1345011e02380498836210a023c5bb1345011634983de80872fc40ad8bc8808323f44f0403fa45615da01ec5410bf61eea01dc9d518ee2642016c1db112603a2013c5fd20a9005e4498016803f016409281a3028500761108006802f15542fe8903217615da00ac3b90701004e325807c802300443ba822f06c20c1c2de85af03c22664533851f0a4e)) (q (ReplayFast.packedGroup 6 0x15e002813700062634090403d80b62714033838f1c7607f4023803d0f4a1cbc05f803d0f4a1cbc02d89c500ce07f40238e7d054e359c84489b0807b00f44ee800513c207f46d2840300ce016c4e289d5080a274c028852700be1c3402b4067807a084a028c403080a1db44e9404d809a03d201ec1fd00b62714028813700ce1cac3928e9f0e2a3c3406e80ef071203147cc89a1007a2534066403d93aa268400289e10ce6011c325803c81bb00144f085e900b627148778047062a0dac00289e100b627144d082b9052625fc916829705e20e5c0c488a11321019e0fe8047017e011c06281fd000a016c4e283891f3203842b98571064a422418889b10756359c06e91d7053607ac450929100ce0a9401d846681c3016c82a89c480a307f40238ef700b627148778050818b016c87789c480a31e4c0fe800513c2016c4e289a100a203bc1c48f9913aa031472781d9019a02943c6816f13b6036e87689d8819b016c4e281d90e2600144f085e905320bc489440c593aa268438986e300b627144c8803b0a82160c0ce82f1038a44a2028c9a10e2600144f081fd05260be44ce400581b607f4023805101ea0c5441c800513ba17f406289d5019a17cc023805101ea19dc4e640db800a36044ee4051800a277402d89c500fe005c070400580b62714023856901b6045c4d8800501de0e241d7840f12da448437187131f4615a44b689a100b627141d783891322011c4ea803b0a820c2c2c1825305e20e0c1519128800b045c4d880db13220144308865f0d160e5c002812313a90016028865f0c221a2c1cb80db1322011c10b800504a6276c2468fcb0a7e05c482d41238a82276c1f089d8822f016c4e287f900a1036e06d80e1803216b44ce40db81c2268406d80f500b6271441286110cbe1a2c1cb8811008e07541a8806681c3016c41889c481b7016c4e283af0b4621ec00c40d3875e1ca445280b706e5033602d89c50a82393c4c840bf9e3603d202dc05b010b02fc4ee405b80b627842f489db0cea011c3258085019a12244c8853f0f763a7c0698129010a03663029062819b0214302805b13c2276c33a80470c9627544638041087e1e14688801900ce16fc42789d2810b016c4f080471342021407a866b133902164d082fb00b627842f489db0cea011c1e0864b010a275406680db0cfa1bfc4c78e3f0eb21c64397839704a6146c14c8325031a036206dc9db0a7e46144c840cd8136011a042c9a1008e026c02383c10c96276c33a853d0dfe0e5c02d89e10bd219f438c88d91d3e0bec1928e230c52036a02dc9db0cea011c1e0864b018a2754463805b01de17cc46c867d1d3e1c6407080cd1b0207f419283110492268417d86ff1c4618a41cb8253010a2642066c0cd00310386062805b01de011c32588c713b619d44ea85f30cfa1c6405f89dd01c2236474f88251b021a440fe8067064a42242df83111362274c12480d7082103862ae8e891b023f3c03d81fd04a6388c4d040db84a603664c880d58622021202dc0c5118e275402380d513ba17dc02d83ce81ab031446389d5008e36040fe85f3079d0316062801901ca03362d189dc818b02fc8c089dc817f16cc4ce409b8402267201ec03d1321026656189f501562a0a04bc319118238bc1c340958aaa08c405f400b801616bc2de88770b76012404840158bfa020a006c8e71e45002e00a800b0136200c00681391165003604d80150016025c04a800d0e2e1b940cd853f1219003600a809b10ca00344478095013217d417c82948137003404d88890136002c0068097012a1fd40e48139032a1b943ab914110ad026e005809b018a07243f840c585f6002c8bb8097012a02643708711033219ec14a409b8016025c04a809905ee026c06282950cf6066437287571e69026e04d820101b6002a04dc2f70016025404c8291018a072404d8046818b1c543aa8f348137192c17d80950132029c38a875507921c4c74f8117065618bc0c780c480170054005883b001a20ac04b809b012a0264053870f1d4e21148338840801b002c00680cd117a14fc41740cd801a002c06680d50716419483d83570b66141206ac8370a7e23ca066c0cd0016025c04d884d01b21d0409b8797089a13dc29d80d510890036005809701361744831800d0f3214dc42288bd11e6036406ac139101d00362e890630016005404b80950dce1d0c00680d5109a20bc0cc80db8392011a06ac097012a20dc0cc81c901e903360058851002a247c04b809512c614fc06681990392208a066c00b10a214fc04b809b0dbe3a9c091400b801603543878ea712c63c340988901071a03344558015123e036c29e89491f320c144b740db8cea025c04d80c50c4e14e206ac00b019a22ac00a813d123d0336005848912de16cc44240c5812a02642fa91f0812738246cf83c31bf90036472884d1165002e0c18015019a003406a80970136026404983931ca61a0407082ab01b635ac0d181a119f2365c29480c51bf2152c22281690016073460f86ed08fa1b1c1728df281c323c472980e1093e1dba070c0950136036c0f783930d020a9c64482a1193e09fc0c180e11952092c1e58c8503ae151c3918cb10c3a32ca070c22705ce42441bd865d0575036e4788e53093d024e00a8092818b0684070854a81273af404940bb8bfe229a049c5290126) (ReplayFast.packedGroup 6 0x359c12983a7012102b64d78d80813b02744658848814319ac013409d966e013c57a8ac1109243bc048866b152d026e0098026810f021c424407d926e17a42f98849166e01f458f4097863e1f22033c067225101ce31c863d00e5025603391a480e7414c342905c80cf0ebc5dd838903b2076c033862d01d1019e0ec863b0c7a2584666871a807700ec30886cf005900ee01d8067056d00ee03391430cb201cc0a583af177625f434582d106e600ec0848213031614ac1144073a28e01cc45c81db06e501ce4348eb080cf076c47f85fd24f61a2c91c80c2801f003c877800f10fe01cc00780671122410c7a98002812719d4942407380ce0394007406780ce003c43f8093045e020c2fe85570faa488449d8e7300e62e9a049c067066600144954067801e21fc75f800f00ce21fc31e863b2256024c04a8ba701050256007806710fe48a42fe80c281273d0c38f408183ce36c2033c00f0c0618e42ba8421001f020c00783911f46039a007c0830cde020c033800f1246020429380f880cf019c00780930b2a248c666898c81270cfc033c3af081e020a007c0670cca003a042c893075e2eec49080e880cf08bc03380830c02153a033c067075e020c040c59902c1019e32f868b0c22020a031c39110c5017e249809280b713e401e405780ce2c4402b805b16962b1402f801910fe07f41068a6900c62b940418d8306c2001c42182450102399457c406380be018a02bca9f00be015c00c406780be006403385af1695019e00c805721de2a7a031c22f0031017e75e833b0b7e29a202dc5b314d1015e332822f15ca17d400c8ac50c9625542d78b4b01e22d2433a80f30f762ce429f8057141e07f42cb4057a04616ec28c84b9067501562fa8201079d01462aa86630632191402883b9012a413404b40518c2217f42aa83190bbe3c8a023c09104022b02020ccdf000100fe6b68de306da37ea01ec53f1e1a3a9c0b88875209d00de550803d169a00fc2ab85f50c9619f43ac851b038a1efc38a82fb0f6a360459d81fd0c5200da01fc33b0b7e29aa01ecaa10bea192c33e87590a3607143df871505f601b4104803794220f3c4c7829915f604dc0528826802b080407e400b908e00540058049007d002e0058015007a00dc42485af00822bf40238b3d0be601441ab812c80a323c4041404792ba040a020c38b251e020a01ec66f010500ee1d780d3081d00564238b2d0016018c4b280de801700dc423858d002a00ec01e896515462cb458a8041008e01548d1800b1e16477c1cb83bb04460d3c32685270619011e023800b80160062026c1151c45011e58a8aa31e1618445ac8b3f0c2a259445a8047038a075c28d8a150ab21d42023c965109501064238010807b0054423803d007f16f4013403d8022020c42183a90832440201dc847006e00ec008803d10fe00f45518aff162a0bec8e9817f01662d6201ec1fd00922a8c57f8b151e360bec395817f0e2a2d64711825314e6240c020403b908e00dc5968a9316122bcc17d803b03fa39941178ada8077211c01f8b2c802b00dc423803b165a212454985f5007a2bcc00a8987079e0274437401590920e4400a8680807b00dc54985f51092211c596806f0b1a0ebc1c4800515b603c43dd86810c0621fc026886e807700ec023803c809b0e2446588a103b20a6c3c481b6808f020c2de85a9002e29ba01ecaa314e600f40028aff0cd62d6400b80418b5a006201eca7315460be40058019002e2d64154886b15fd00ee03185af010616a45a9865f0c221e84414868b08760ebc48d4037908e2b242de8a2a806b381c7c3838f005e023c41682c480472d6450d8b0510da2d42010c5ad13dd002e2d68a72800b36541d986610712359c108831923361c8c49088dc800302140058001004600ec002804113b627544c8854113c217b44ec84f9004202a407684e709661ddc753853280430004002800b0042008c01d89a1008200f4023881901363222011c0050002276c4ea805b138a278441290ef0242149c4ec84f900ca1d2400c4021894200dc01a802309fa1f7a005c00500020104463800b00b627140ec839113aa0084201841b01da02bc3bb8ea7009a05bc0d88507091203aa010c00b000200f400289e100b6271441280d10b1615ec010850f026e050402782b910be423408388a0809f04ac0508364804307641c8863b0c8649240278021050209dc38f8c78809f13fc0ec8391009e140c91281b10e6e4234894400b80b6271400089d513ba002c0a08051080a274c293804e80a300144f0805b138a07641c8800113aa17b44ed88c7008201440d980a5096a1ddc7538e2513b1014600280010082276c4ee89d513c205bc02687950ef21e9c05686191b790136002800113b6275406d89e08017277402d89c5072207640d8816f244a029400089d500a2276400289e113aa17b44ed88c7008213e425a90511c710006005800513c2011c40f80011ca6268402f89dd00ae0d8c026405f80b62714448800080af011c02d89c5000a000472989a113c227744b68363065603d415c872b0e4a0c5438a8f0d0526228c1b74001800203bc8328005000203bc02d89c507123e6445381208003015c02f89a109de011c4c8800513c2016c4e289db02e214fc4bf873d0e823a7c372832b033600044b680a51209017e02d8f391389))) (q (q (ReplayFast.packedGroup 6 0xc6433086168007003c57680a30006011c2f390630815011e0078aed000600e4005804b143614fc8d183df0c9619f43978eec8007003c005804b143614fc8d183df0626028c0019247008d000e007800320ca04dc8ba91ce8147003c05980b5001607f45a884f901461a5c92340b5801e2c141ef8f1b0e4a3a9c02580228167003c0058b5109f22014051c00f0096286c0058b0507be192c1ae404b801e02cc0258b1b1122393c05d80c10146228442f88df016a4232051c00f018200045a8804b16360e440618b0507be0e5c1d9811315d9012e00780b3023a02ec555800b07be0304582864b07820bec0518aed0096399444583c503fa14f43a88b470e4e3f245da40c3801e02cc05d8aab01822c140e281d900022c6c28d80a30ea62bb439a84b716a102ce00780c1160a0f7c05d8aab0072082478d8e9f0816003c1ef80c10436192c05987ba818302ec0078aab009e2c6c1ef91a300160e3405c8f9901462d1c576853d01fe29fa05dc4890173003c01c800f061d028e051800f160a086c059800f07be192c244800b22ea2aac17d82231eca1e74057867d026e1d4475387190a3602540e2816f06da460c0d740b3801e02cc005853d043a2d1a059c00f001614f45a3801f0f35028e007838d001602cc051853d168e3e6418280388167003c08e40a3801e468c005838d22fe05bc1ef80af1d4e025600786d916a101d61c688d500ea09c449a4091a51608dc1fe8788801f16f4007407b8c8a488403d407d86320ee41ac926d02f20d5403e83691271021e1c6808480930e341328e90801f08bc00780490b5e021c51e40858d0245f41dc88c910aa174c87f4063a1de021442481d91d7a018a042c30106061ff4074405d839204e402e40838782004201cc08500022b2c01c8a170272020c58b81c91ff602ec00582470cea14fc0608b00810b00045658039142e04e457480bb021e002a01cc00b0306020c56580390022020e0418085142e0e44340809103b202e478e4085969a002c27c809116022b2c00081390c3d020e04a8f390106021450b4095810a285c00083c101662ba45a6815902920d9448a82131a5902165a18001159604e40428aa701560254574831714f102565a185410cf22b2c00280a2810b00045658139168615040c18095010a254458040858cf2021204acacb15d20c4c00081391686150433c8365012a1fa458040c18c960fdc8b78397032e06740b78439221a2a9a04bc01f0ee900e601c8527001a16fc53c403985ae285c4b880970a1600e4303801f0182108c843837d024a09a47f08788807319e401c40978de22d0c29e81370cea19e48e7809715d2018458040398cea2d0c01c853d10b102ee4ee8a17027219ec2f380bb1602415458b81c901862a9c147819d0dc61b940da40c38bce418a05dc00b027219ec2f3873902e23a84392872d03923c343728b17209e066c1438e7d154d020e04183c101662ba4565831303b20e445808959169a2774450865702920e5c088833881672c5c0598b171c9e2c5c5538391159602ec7d18b5d20b22c043358a7881772a9c565800b1686182429e82111602015453c40b3872223dc340866124921fba057c64b0fa100e64b880390df5028e7b28b00812f04dc042cf651595020e0428082812325c40418389000a0ebc32f811a810700642d68a7880b30fd48a6405794920244589822f00b2015c58740598cca016202bc0af010619942fe887f14920d9c56a884f0166015a02cc5af1625007e00f86070175007e4c681d300b2149c381801f082e149c35f84ed1d4a17fc91f8102803f030c1c684170d7e263427686c3027e028c00f80968187105c293898d057a3e8c361838b018d02fe5638139142102ce6c1801c815f16ec00640a1802a0032013c5fd03ca009a044c5ab0019002e42380890b76002a04ec84f00190226044800a81370d9404a409389ce0032048cebd011b16fc00640898b7e29ca024c5bb00920032043c32d01060bfc012865f0c221e8441480870bfe180434589690562089410a81e910361b0475583770a22149c1654087865a020c2a782fe80fb0e2c18c8661066a45f2037c3070e960d8464d4027a516178200ac5ab0b760062006c847004e16f45608849002a18140068e511411005600a8089152e02340068a09010e0054585864b00de01f433e83cf044638fc3978af5072e094c06a832480fb01f458f853d16590236100802680fb00340468a08801b0034325806f109202bc03e8b370aae2cb419d84f9007a1c9421f8f1b0fd62c7a03ec00d062a01bc2f480af008f39d409c8000801b2bd40488adf008e2a5c1c5885d077219848be826710f22bd4424809115be011c54b838b22fa09a418c89370019011e0488adf030609fc02380798772198403c40478cfe01f400a8b0b00de212432582fb008e15f43148421163d01f60fe806f00fa00543258b0b05f60cec596853f012613e44c787511cde00aa048c0151616024404482c10001024606c884880fb01f42fa8a96802b212405085570166026c57a80f7152e17d45608015135e3c8200ac09b15ea03dc54b809d14122b0458f8091237e3e4400a40a19582026c57a80f7152e028459b40b3813a02bc504409b813a282404d80af8a7e2cb204dc0f7152e17d4560806f20f21c54057809b15bd02be07b8a971582) (ReplayFast.packedGroup 6 0xd402b4023803e17fc0114041809e007c1c68041143a3e64008404180820064252801f0172013c06c80d505fa17cc1838043017600441b08b83009205bc005853d015e087c7538397013e025492a852d093e017a024c38d0092014c18f84bd004e2154850838280a70e1494584bc80870c6400f804f0082006405d80110c963c8c27b800b013e39340014041803e010404380cc808315fc00f80b9009e0cb4110809100d100de00f8010806b00dc07b401f891e007c1c6917f001605bc33083b9006a00e402085510085007e7298053077600d401c80410bd619cc014838d003e002c2a2852d10b603f408481370219007e02983af006a0eec1b38159000200a43438039071a094442580e9016e20340d9837900b2166c3248cdf0f8e04dc09d80f3003e03ba029c09b091e014c1338bd900ca477c296884b0032389c22083670b0101960298253006a00e402085510bd619cc01486490c16172c3d487850016019429e843e80cb03cc19080ee80a70e341bf863d0706002c0b78035007201042a890f70c0e010e345860b1302003a020c035017a000a01ac38d20f500ce2d68018805f033405580f2805b018c03280b4803f002c27c86750626231432b87250e62122c34a8eb30032154400f40258b6600e200fc887000500261c881d906ca002200dc09301e100261f38681020a0ad4004400d801a007c4238137003600040ac80250a8a337c921808f006a00bc1f3856d00a5009608081528037003409b83b31b2a19844238001125e0c6c17682350b1e006c012802d01d20f940858cde801b007c4238137001a076c0ec83d307b20f740458001017e050c2a287230a22142c08c8383051a18ec31f8643003626141b2835b05da03a46b18b910ff204a2006c847003e00340ac8345003602243ba85550031003609b8847000200cc2a1801f0082143c31d86430596010c09380a101f605440068bf08143059c0ad8bc7001a2f22021c01f026e0104287863f108e023c2bc87748083007c9218137003e10f442380010066150c093814f02ba010a019c5110a96396c0e3815e803f04dc3b68527003e00cc2a5401f908e04dc05480390082028433780030aa21db4293813d1ff60584005801f0116000430580bf027200c40724041826e171c31f863b108e1db4293841d0082076c00d80011cd6054a020c5c709fe149c3b688470a9611f40aa8040814304dc2e384ff0a4e1db442380a10a960554000847d02bd028600f813701520f64340803b0c11022e1e9884721fe0d92032c00b108e3ce40324053908e00e441683e520aa0ed41d9808b10960e92019c03300a60282019c0d7083602c41b280328163028405885731041035e01c80a105d60e92019c03302890286050841b108e0ada050c847014100ce41a80250a92141c72d800119be022400c927d00661dd447c8158806700cc06b8156828b396c0a28c37029a49f470741459cb605140a4927d1861058e380810792761272032c02901ba05c407881070cde43bc1ef80390aa203dc43084f90c1a07ec00c813b0a4e01920b0c02901ba02d40a0800b01ee13e41ae400d888e00320aec4510019054622f800c829f11ac006414d88b200320a4c45500190516236800c82871474006413d80c60d4a013c0270f6504be18e812e823b197c11f4029871638ec09e8003028203c409f811d1ff6002c249802901ed047608e80190166027630285bf013904f6038813c82831b742f880390aae17cc40980f0827f14f4005413d803204762d680b2810b184432f8d9880eb14f42ed4045871a037c07880bb0bf6041c042800b0002056407b80db06ce146c33a853d09f2052432b83c5038a2dbc69b83970fa61f443c38ea7008a145428c80750b09005608e801f001a04f400a80390b72039a04bc015012d04f629f800a802b007c0069181002904ee202800c826b18fc2ef4131943a034c078806b84123c6c39587250f4e3c3418a806a825b3954076400f801e22ba01cc00f007101be007806e817f003c05f4099801e026201bc00f006d008600780208083003c0204001801e000208fc00f023d011600780448033003c00c412b801e20ca094c00f0da9049600788ea8247003c8cc4121801e21ca08ec00f0c99046e007821a822f003c40e4115801e19e2089c00f0e95044600782d6821f003c4544109801e252a083c00f11a1040e00788cc81fb003c47140f9801e2b9a07bc00f158d03d60078aee81e7003c57040f1801e2b0a077c00f167503b60078b0c81d7003c4a340e7801e27ba072c00f1419038600789f281bf003c55b40dd801e2ad206dc00f155903660078a8c81ab003c45640d3801e2bda068c00f151103360078a86818f003c52240c5801e2992061c00f154103060078a6a8177003c54140b9801e289205ac00f13e902ce0078a328147003c5264079801e2902036c00f1421012e00789fa808f003c9234023801e0d8c8c280388007003c1ef804b1436011c000813906561c947538023001e000c58d80b921de2aac000804b1436002c29f83df071200142ca8f9915da05bc8b58b46808f003c1ef8047239a2aaa023c00f0172000c8778b1a8007003c005800307be028c5a884f90096286c29f83b921fe468c18c864b008e2aac03c917505f601b433f802b007205bc1c38d8504a62652023c3b921fe)) (q (ReplayFast.packedGroup 6 0x11c7b240098912005400580010006007424980090032127c00981610c0a26bc6cd40138c96043c44e8b8700363f8c5c540098016124c00a80010cee00743068d110f4e36443df80b50c4e154a003c005000e00040018677001600243258013143a124c29e8035087d004e004800b0006004c000800b06d614f401b4013800209643258677003a364448c8e1f12d619f438a87a70ea20e5c39780111c82173407580ed092a0e6c053851b040e1f72004c0df0016000c078849300020dac091813f017619dc12d80db0cc2051c004849f16fd00264618223072e0042003c009000a001a008c60b0c1a017c34540078002000c00e800b000e096400880f1002602d40b880748027000c008800104b20dac00e81d901660be400987af0e320a5405282408027002c001801101e2124c000825906d6097c72080190c16197c8ef8147093e37bc1e88de88023000412c800d00160dac39c87b70e560e5c3d3825f0032477c3058e41006d001e006800b0002007405d8a1d000e1ce4249853d0e561c943d38ea70b9218c4299400980020dac002800300721824005800d056e393c32f80150262002405d807701c100260358064800b001430080090cbe184443d855d0e0204d4744834680130014947801911e2168c01c800106d602046c0849d1a51001600280090002003439c87250e5a1b940088019056e232c0058001002e0084009803d09f2030a00bc0e500b603ba009c015001a002c0998020802300341b5865f0c2221ec2ae87f9072e1edc12981070bc9002601d800106d603c409f800b00220adc32f887b0ff20e5c07b80db02c613e41b8867f02de05c405a800903650046006800b01e204fc00088cb016a02640b8819b01ee1b7c27c91dc800b001406f8069007200041b585fd0aae360434891010fa90016008800b0002001400980ed0a7a01540514013803a00440028557000202b418382fb0016000418a836b0a7a04ac0628e65009a36e41b480f304a60e5c330803f025e1cda002c00b0002007450e853d0159000600f8017000219d4005400180020314078812b004a001401380ed002603cc2d68fc100320e5c8ef84150119004e011805900f9001600080f10c962874062812b004a007400a8005002204b400985ad1c7e0e5c079801904a60c647918e2f220d001600080c501e2287400280ff01e500060008027800a026a000c025003a0c1c000804100b20e34001800b004e00a40158369170100ae005853d00b2000c339801d0cfa1d6402240298a7a19cc32589d704021f5c74f83251c7e1e5c31a831121b5009e059918f018100061838025003a0054013836117062e043eb86e5005202cc05c80a301ce01740004029860e0d845c1801d002a2e0433e872f0eb20044014806f013200ac844802e8057005403c8201239e0364070818d079100a634c80c9198642ac07191c7047208f2013c02500220c1c1dc8027005202ec06f80f70166040c05a809903fe010c00a801d001643fc27c860b005618945b38031006500ae89287690b8a00ac72684e909ca1c22014c027077200940088307003a192c01482010182039c09280430ed2094c005910709f205bc01540438ce62da4019c0cb000500a601381fd004a004400e80d9005219cc6c080028053038432580150cfa1d641988000804f009400a8011060e00740138b7716ea00a44c78137006602e4054808c80670c1c5bb8b75002a0ee418c80111c7e18a412980e706fe16b433f8042805302ec31480b4804f0044183802500a242ac00c8027017602d404c8b6700f5009e32585ad017201ec073402585e2019c0894017803e007406980c7006604fc06e80d1018e080417c864b004a18440909253002e094c07a804d0c5e38fa012c0c7004a0374063864b027e046c046811f026e02a200fc0270006007c06980dd0c9619cc005853d092610fc3c28d110032031c2d9809d0071007e001804b009e007c01480150ce600740248029003e192c00e80150ce619f439787d70f2e231407986930015012e001804f003e00a400a864b0ce600743dd801f071600a4339800b0d02181401c8551000202fc09c84f90b4e012a024d1cf01f1009e00580270c0243dc01480710032192c00a80730cea00742d1867d00721cbc0294027803a002c06980dd0c961f4c74f86010d0204440138039008e19b4195404782720002013c5b3018d007600581410be60074024806101ca011c08a80ef09f200f4392866d1e35007608b8047022a2174038807f01e60d840138019003a0312030c1170bce3942027c84700c2052c0278950805f00bc0254079819a080403c407b81560c1c0898b690c51001e005853d0c16001c006807b0032477c00b83970006124c18a87b7064e096439280358fee030a003c00b0a7a1294305864b06d6001c00184930c1a006432f91df028e127c1cb830702261d3c6f4825901b1001e2528117001614f430583150c960dac33b89410bfa494c01a8e891236020c27c811d019e00641b38589000d020e33090ff24422daa03dc60b0c1a000c9298253094a045c00588cb004214f43d540698ad2020a032c5b30165017e32f801880b3027c01140538aae01ec824822a809317cc06940439b36006201bca1d018a03c433580d28047007c1c6803700463a740088085056d00de7278036806b) (q (ReplayFast.packedGroup 2 0x25c004800721de001c004802d000a000c01c85b30002002c0068063018a039c00a80768013001c00280030002002401c8ffb001e004402b8003001200e47fd800b09f2003c726800a8023002c29e84930cee10fc1ce8ea700220e5c349853701ee05c4088820b00d90026000801d0912005400480f101ca) (ReplayFast.packedGroup 0 0x108e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30462 : (runProg 6 (evenMask 217) (s30462,get4 s30462 0) p30462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h76 h84 h90 h106 h107 h110 h111 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3996 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z875,Z4979,Z875,Z875⟩,⟨(R u65 Z1704 65),Z6800,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z7698,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z163,(R Z4176 u84 84),Z163,Z163⟩,⟨Z1077,(R (R Z5199 u90 90) u107 107),Z1077,Z1077⟩,⟨Z1862,Z6937,Z1862,Z1862⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4415,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z5575,Z1210,Z1210⟩,⟨(R u106 Z2164 106),(R Z7128 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3505⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4735 u76 76) u90 90),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1496 u125 125),(R Z6493 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u52 Z2619 52),Z7370,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨(R u106 Z1755 106),Z6825,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7829,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4232,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5283 u107 107),Z1106,Z1106⟩,⟨(R Z1922 u109 109),Z6988,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3351⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5675 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z7194,Z2262,Z2262⟩,Z3548⟩,⟨⟨Z680,(R Z4782 u76 76),Z680,Z680⟩,⟨Z1564,Z6725,Z1564,Z1564⟩,⟨Z2665,(R Z7449 u28 28),Z2665,Z2665⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4087 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z974 52),(R Z5100 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6852,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R u121 Z2962 121)⟩,⟨⟨Z293,(R Z4290 u90 90),Z293,Z293⟩,⟨Z1126,(R Z5361 u90 90),Z1126,Z1126⟩,⟨Z1960,(R Z7043 u28 28),Z1960,Z1960⟩,Z3388⟩,⟨⟨(R u106 Z484 106),Z4535,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1375,Z5739,Z1375,Z1375⟩,⟨(R u62 Z2368 62),(R Z7249 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R Z4826 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z6753,Z1606,Z1606⟩,⟨(R u52 Z2686 52),Z7548,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4136 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5143 u84 84),Z1046,Z1046⟩,⟨(R u52 Z1832 52),Z6890,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z319 71),Z4363,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5462,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z7073,Z2030,Z2030⟩,Z3452⟩,⟨⟨Z551,(R Z4635 u109 109),Z551,Z551⟩,⟨(R (R Z1442 u84 84) u90 90),Z5977,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z7326,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R Z4899 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1655 u128 128),Z6772,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2767 u125 125),Z7614,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4008 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5000,Z882,Z882⟩,⟨Z1735,(R Z6808 u28 28),Z1735,Z1735⟩,⟨(R Z2821 u120 120),(R Z7735 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4191 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨(R Z1869 u116 116),Z6953,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u71 Z365 71),Z4424,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5590 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7152,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3519⟩,⟨⟨Z657,(R (R Z4742 u76 76) u107 107),Z657,Z657⟩,⟨(R u126 Z1530 126),Z6577,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2626,(R Z7401 u28 28),Z2626,Z2626⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R (R Z5076 u84 84) u90 90),Z942,Z942⟩,⟨Z1761,Z6833,Z1761,Z1761⟩,(R u57 Z2938 57)⟩,⟨⟨Z265,Z4246,Z265,Z265⟩,⟨Z1110,Z5305,Z1110,Z1110⟩,⟨Z1928,Z7003,Z1928,Z1928⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R Z4483 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R Z5682 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7202,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3566⟩,⟨⟨Z690,(R (R Z4797 u76 76) u90 90),Z690,Z690⟩,⟨(R Z1579 u63 63),Z6733,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7491 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R (R Z5118 u84 84) u107 107),Z982,Z982⟩,⟨Z1820,Z6863,Z1820,Z1820⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z297,(R Z4296 u90 90),Z297,Z297⟩,⟨(R u7 Z1132 7),(R (R Z5395 u90 90) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,Z7049,Z1969,Z1969⟩,Z3417⟩,⟨⟨Z503,Z4547,Z503,Z503⟩,⟨Z1379,(R (R Z5791 u107 107) u109 109),Z1379,Z1379⟩,⟨(R u112 Z2498 112),Z7261,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3610⟩,⟨⟨Z770,(R (R Z4840 u76 76) u107 107),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6757,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7579,Z2740,Z2740⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z5160 u84 84) u107 107),Z1054,Z1054⟩,⟨Z1836,Z6894,Z1836,Z1836⟩,Z3107⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4375,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1171 71),Z5497,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2046 56),Z7078,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3469⟩,⟨⟨Z559,Z4676,Z559,Z559⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6059,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z7336,Z2560,Z2560⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R Z4913 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7637,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4020 u76 76) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5027 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1741,Z6813,Z1741,Z1741⟩,⟨(R u127 Z2862 127),(R Z7753 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4206,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R Z5249 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1876,(R Z6961 u28 28),Z1876,Z1876⟩,Z3319⟩,⟨⟨(R u71 Z369 71),Z4447,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R Z5620 u107 107),Z1235,Z1235⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7175,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3528⟩,⟨⟨Z667,(R Z4749 u76 76),Z667,Z667⟩,⟨(R u126 Z1542 126),Z6715,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,Z7416,Z2656,Z2656⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5084 u84 84) u90 90),Z961,Z961⟩,⟨Z1787,(R Z6841 u28 28),Z1787,Z1787⟩,(R u57 Z2945 57)⟩,⟨⟨Z270,(R Z4260 u90 90),Z270,Z270⟩,⟨Z1115,(R (R Z5331 u90 90) u107 107),Z1115,Z1115⟩,⟨Z1945,Z7022,Z1945,Z1945⟩,Z3375⟩,⟨⟨(R u65 Z430 65),Z4499,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,Z5694,Z1355,Z1355⟩,⟨Z2313,(R Z7217 u28 28),Z2313,Z2313⟩,Z3572⟩,⟨⟨(R Z701 u110 110),(R Z4811 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1584,Z6741,Z1584,Z1584⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7508,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z991 u28 28),(R (R Z5129 u84 84) u107 107),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u52 Z1824 52),Z6870,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z305 7),(R Z4308 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5419,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u110 110),Z7059,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3427⟩,⟨⟨Z519,(R Z4600 u107 107),Z519,Z519⟩,⟨Z1388,(R Z5812 u107 107),Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z7298,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨(R Z783 u48 48),(R Z4845 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1637,Z6763,Z1637,Z1637⟩,⟨Z2748,(R Z7588 u28 28),Z2748,Z2748⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4159 u84 84) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R (R Z5168 u84 84) u109 109),Z1064,Z1064⟩,⟨Z1846,Z6900,Z1846,Z1846⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4388 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5523 u107 107),Z1182,Z1182⟩,⟨(R u112 Z2071 112),(R Z7097 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3473⟩,⟨⟨Z609,Z4688,Z609,Z609⟩,⟨(R Z1470 u30 30),Z6245,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2593,Z7346,Z2593,Z2593⟩,Z3663⟩,⟨⟨(R u65 Z849 65),(R Z4928 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7648 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z5049,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1750,(R Z6819 u28 28),Z1750,Z1750⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7778,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z5263,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1894,Z6978,Z1894,Z1894⟩,Z3328⟩,⟨⟨(R u1 Z389 1),Z4452,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5645,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z7179,Z2242,Z2242⟩,Z3534⟩,⟨⟨(R Z676 u30 30),(R (R Z4762 u76 76) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1554,Z6719,Z1554,Z1554⟩,⟨(R Z2661 u116 116),Z7437,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z5093 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,(R Z6847 u28 28),Z1791,Z1791⟩,(R u121 Z2955 121)⟩,⟨⟨Z288,(R Z4268 u90 90),Z288,Z288⟩,⟨Z1121,(R Z5352 u90 90),Z1121,Z1121⟩,⟨Z1953,Z7039,Z1953,Z1953⟩,Z3382⟩,⟨⟨Z452,(R Z4520 u107 107),Z452,Z452⟩,⟨(R Z1364 u28 28),(R Z5720 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,Z7239,Z2320,Z2320⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R Z4820 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),Z6749,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u52 Z2682 52),Z7516,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5134 u84 84),Z1032,Z1032⟩,⟨(R u52 Z1828 52),Z6886,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z315 7),Z4328,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5445 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z7064,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3443⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4616 u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1392,(R Z5833 u109 109),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z7310 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨(R u112 Z800 112),(R (R Z4874 u76 76) u107 107),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1644,Z6767,Z1644,Z1644⟩,⟨Z2758,(R Z7592 u28 28),Z2758,Z2758⟩,Z3877⟩⟩,⟨⟨⟨Z156,(R Z4168 u84 84),Z156,Z156⟩,⟨Z1073,(R Z5181 u84 84),Z1073,Z1073⟩,⟨Z1853,Z6925,Z1853,Z1853⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z341 7),Z4400,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1195 56),(R Z5554 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2095 57),Z7112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498⟩,⟨⟨Z631,Z4715,Z631,Z631⟩,⟨Z1485,(R Z6409 u28 28),Z1485,Z1485⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7356 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3675⟩,⟨⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z6794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2790 62),Z7674,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3999 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,Z4991,Z877,Z877⟩,⟨Z1712,Z6802,Z1712,Z1712⟩,⟨(R u126 Z2815 126),Z7699,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z164,(R Z4182 u84 84),Z164,Z164⟩,⟨Z1079,(R Z5206 u90 90),Z1079,Z1079⟩,⟨(R Z1865 u116 116),Z6939,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u71 Z362 71),Z4416,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,Z5579,Z1222,Z1222⟩,⟨(R u106 Z2166 106),(R Z7131 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3506⟩,⟨⟨Z652,(R Z4737 u76 76),Z652,Z652⟩,⟨(R Z1497 u125 125),(R Z6495 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u52 Z2620 52),Z7377,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4043 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨(R u106 Z1756 106),(R Z6829 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4235,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z5290 u109 109),Z1107,Z1107⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z6994 u28 28),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3352⟩,⟨⟨(R u65 Z415 65),Z4472,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),(R Z5676 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7195,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3550⟩,⟨⟨Z683,(R (R Z4787 u76 76) u90 90),Z683,Z683⟩,⟨Z1574,Z6727,Z1574,Z1574⟩,⟨(R u56 (R u52 Z2667 52) 56),Z7454,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4088 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5103 u84 84),Z976,Z976⟩,⟨(R (R Z1817 u103 103) u107 107),Z6856,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u121 Z2963 121)⟩,⟨⟨Z294,(R Z4291 u90 90),Z294,Z294⟩,⟨Z1127,(R Z5371 u90 90),Z1127,Z1127⟩,⟨Z1962,Z7044,Z1962,Z1962⟩,Z3390⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4539,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,Z5741,Z1376,Z1376⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7250 u28 28),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3596⟩,⟨⟨(R u7 Z722 7),(R Z4827 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z6754 u28 28),Z1614,Z1614⟩,⟨Z2719,Z7567,Z2719,Z2719⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R Z5144 u84 84),Z1047,Z1047⟩,⟨Z1833,(R Z6891 u28 28),Z1833,Z1833⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z321 71),Z4364,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5475 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2031,Z7074,Z2031,Z2031⟩,Z3454⟩,⟨⟨Z553,(R Z4643 u109 109),Z553,Z553⟩,⟨(R (R Z1443 u76 76) u90 90),Z6001,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2550 121),Z7328,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3637⟩,⟨⟨(R u1 Z817 1),(R Z4909 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1656 u128 128),Z6774,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2770 u125 125),(R Z7633 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4014 u76 76) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,Z5006,Z887,Z887⟩,⟨(R Z1736 u42 42),Z6809,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2825,(R Z7737 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z189 u76 76),Z4196,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1089,Z5241,Z1089,Z1089⟩,⟨(R Z1870 u116 116),Z6955,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4427,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),Z5596,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7153,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z661,(R (R Z4743 u76 76) u109 109),Z661,Z661⟩,⟨(R u126 Z1535 126),Z6653,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,Z7404,Z2632,Z2632⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z5080 u84 84) u90 90) u109 109),Z943,Z943⟩,⟨Z1765,Z6835,Z1765,Z1765⟩,(R u57 Z2939 57)⟩,⟨⟨Z267,Z4247,Z267,Z267⟩,⟨Z1112,Z5308,Z1112,Z1112⟩,⟨Z1931,Z7009,Z1931,Z1931⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R Z4484 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5683 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2282 106),Z7204,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3568⟩,⟨⟨Z692,(R Z4799 u76 76),Z692,Z692⟩,⟨Z1580,Z6734,Z1580,Z1580⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7494,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z983 52),(R Z5121 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1821 52),Z6864,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z298,(R Z4299 u90 90),Z298,Z298⟩,⟨(R u7 Z1135 7),(R Z5406 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u110 110),Z7055,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3422⟩,⟨⟨Z514,Z4548,Z514,Z514⟩,⟨Z1384,(R Z5802 u107 107),Z1384,Z1384⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7273,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3611⟩,⟨⟨Z779,(R (R Z4841 u76 76) u109 109),Z779,Z779⟩,⟨Z1633,Z6758,Z1633,Z1633⟩,⟨Z2741,Z7581,Z2741,Z2741⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z5163 u84 84) u107 107),Z1056,Z1056⟩,⟨(R u52 Z1837 52),Z6895,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z334,Z4379,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5501,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u48 48),Z7082,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3470⟩,⟨⟨Z561,Z4679,Z561,Z561⟩,⟨Z1447,Z6169,Z1447,Z1447⟩,⟨(R u52 Z2576 52),Z7337,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R Z4915 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6782,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2777 62),Z7638,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4025 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5030 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1743 106),Z6814,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u127 Z2866 127),(R Z7755 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨(R Z1098 u30 30),(R Z5250 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1879,Z6964,Z1879,Z1879⟩,Z3321⟩,⟨⟨(R u71 Z370 71),Z4448,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5623 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z7176,Z2198,Z2198⟩,Z3530⟩,⟨⟨Z670,(R (R (R Z4752 u76 76) u84 84) u90 90),Z670,Z670⟩,⟨(R u126 Z1546 126),Z6716,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z7418,Z2657,Z2657⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z5086 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,(R Z6842 u28 28),Z1788,Z1788⟩,(R u57 Z2946 57)⟩,⟨⟨Z271,(R Z4263 u90 90),Z271,Z271⟩,⟨Z1116,(R Z5336 u90 90),Z1116,Z1116⟩,⟨Z1948,Z7026,Z1948,Z1948⟩,Z3376⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨(R Z2316 u47 47),Z7220,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3574⟩,⟨⟨(R Z702 u110 110),(R Z4814 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1586 127),Z6743,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7512 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5130 u84 84) u109 109),Z1023,Z1023⟩,⟨Z1825,Z6874,Z1825,Z1825⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z306 7),Z4316,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u110 110),Z7061,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3428⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4603 u107 107),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1389,(R Z5823 u109 109),Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z7300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨(R Z784 u48 48),(R Z4847 u76 76),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1638,Z6764,Z1638,Z1638⟩,⟨Z2749,(R Z7589 u28 28),Z2749,Z2749⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4160 u84 84) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R (R Z5170 u84 84) u109 109),Z1067,Z1067⟩,⟨Z1848,Z6920,Z1848,Z1848⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z338 7),(R Z4391 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1186 56),(R Z5524 u109 109),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u112 Z2074 112),Z7107,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3475⟩,⟨⟨Z620,Z4695,Z620,Z620⟩,⟨(R Z1472 u30 30),Z6269,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2605,Z7349,Z2605,Z2605⟩,Z3665⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7661,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4032 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5052,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1752 106),Z6820,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7798,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4223 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5264,Z1103,Z1103⟩,⟨Z1903,(R Z6982 u28 28),Z1903,Z1903⟩,Z3335⟩,⟨⟨(R u1 Z392 1),Z4455,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5648,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z7181,Z2250,Z2250⟩,Z3545⟩,⟨⟨(R Z677 u30 30),(R (R Z4763 u76 76) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1555,Z6720,Z1555,Z1555⟩,⟨(R Z2662 u116 116),(R Z7445 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,⟨Z969,(R (R Z5094 u84 84) u109 109),Z969,Z969⟩,⟨Z1794,Z6849,Z1794,Z1794⟩,(R u121 Z2956 121)⟩,⟨⟨Z290,(R (R Z4280 u90 90) u107 107),Z290,Z290⟩,⟨Z1123,(R (R Z5354 u90 90) u107 107),Z1123,Z1123⟩,⟨Z1954,Z7040,Z1954,Z1954⟩,Z3384⟩,⟨⟨Z461,(R Z4524 u109 109),Z461,Z461⟩,⟨Z1369,(R Z5723 u107 107),Z1369,Z1369⟩,⟨(R Z2321 u47 47),Z7241,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R Z4821 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),Z6750,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7518,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4127 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R Z5136 u84 84),Z1038,Z1038⟩,⟨Z1829,Z6887,Z1829,Z1829⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),(R Z4340 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5446 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z7068,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3445⟩,⟨⟨Z547,(R Z4627 u109 109),Z547,Z547⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z7313,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u112 Z804 112),(R (R Z4881 u76 76) u109 109),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1646,Z6768,Z1646,Z1646⟩,⟨Z2761,(R Z7593 u28 28),Z2761,Z2761⟩,Z3878⟩⟩,⟨⟨⟨Z158,(R Z4170 u84 84),Z158,Z158⟩,⟨Z1074,(R Z5183 u84 84),Z1074,Z1074⟩,⟨Z1855,Z6926,Z1855,Z1855⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z342 7),Z4403,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R Z5557 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2099 57),Z7113,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3500⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4716,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1487,(R Z6411 u28 28),Z1487,Z1487⟩,⟨(R Z2611 u122 122),(R Z7358 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3677⟩,⟨⟨Z859,Z4964,Z859,Z859⟩,⟨(R u65 Z1700 65),Z6795,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2792 62),(R Z7688 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R Z4994 u109 109),Z879,Z879⟩,⟨Z1724,Z6806,Z1724,Z1724⟩,⟨(R u126 Z2816 126),Z7713,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z165,(R Z4183 u84 84),Z165,Z165⟩,⟨Z1082,Z5210,Z1082,Z1082⟩,⟨Z1866,Z6940,Z1866,Z1866⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z363 71),Z4422,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5582,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2171 106),(R Z7133 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3512⟩,⟨⟨Z653,(R Z4739 u76 76),Z653,Z653⟩,⟨(R Z1498 u125 125),Z6497,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u52 Z2623 52),Z7378,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4044 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨Z1757,Z6830,Z1757,Z1757⟩,(R u57 Z2935 57)⟩,⟨⟨Z247,Z4239,Z247,Z247⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨Z1924,(R Z6997 u28 28),Z1924,Z1924⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z4478 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5678 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7197,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3563⟩,⟨⟨Z686,(R (R Z4793 u76 76) u90 90),Z686,Z686⟩,⟨(R Z1577 u63 63),Z6731,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u52 Z2668 52),Z7470,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4091 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z977 52),(R Z5113 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1818,Z6858,Z1818,Z1818⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z295,(R Z4292 u90 90),Z295,Z295⟩,⟨Z1128,(R (R Z5385 u90 90) u107 107),Z1128,Z1128⟩,⟨Z1963,Z7046,Z1963,Z1963⟩,Z3413⟩,⟨⟨Z493,Z4540,Z493,Z493⟩,⟨Z1377,Z5745,Z1377,Z1377⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7252 u28 28),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3608⟩,⟨⟨Z758,(R Z4836 u76 76),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6755,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7568 u28 28),Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨Z88,(R Z4139 u84 84),Z88,Z88⟩,⟨Z1049,(R Z5146 u84 84),Z1049,Z1049⟩,⟨(R u52 Z1834 52),Z6892,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3071⟩,⟨⟨(R u71 Z325 71),Z4371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5476 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2033 56),Z7075,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3456⟩,⟨⟨Z555,(R Z4644 u109 109),Z555,Z555⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6029,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z7332,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R u1 Z821 1),(R Z4910 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1657 u128 128),Z6775,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2771 u125 125),Z7634,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4016 u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5010,Z897,Z897⟩,⟨(R Z1738 u42 42),Z6811,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u56 Z2826 56),(R Z7749 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4199,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1092,Z5245,Z1092,Z1092⟩,⟨Z1871,Z6959,Z1871,Z1871⟩,Z3317⟩,⟨⟨(R u71 Z367 71),(R Z4439 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5606,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7154,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3524⟩,⟨⟨Z663,(R Z4745 u76 76),Z663,Z663⟩,⟨(R u126 Z1536 126),Z6713,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2651,Z7412,Z2651,Z2651⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z5082 u84 84) u90 90),Z956,Z956⟩,⟨Z1770,(R Z6839 u28 28),Z1770,Z1770⟩,(R u57 Z2941 57)⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨Z1113,(R Z5325 u90 90),Z1113,Z1113⟩,⟨Z1937,Z7017,Z1937,Z1937⟩,Z3372⟩,⟨⟨(R u65 Z427 65),Z4491,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5685 u109 109),Z1341,Z1341⟩,⟨(R u112 Z2285 112),(R Z7205 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3569⟩,⟨⟨Z695,(R Z4801 u76 76),Z695,Z695⟩,⟨Z1581,Z6736,Z1581,Z1581⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7505,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u52 Z986 52),(R Z5125 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1822,Z6865,Z1822,Z1822⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z302 7),(R Z4305 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5410 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1972 u110 110),Z7057,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3424⟩,⟨⟨Z515,(R (R Z4592 u107 107) u109 109),Z515,Z515⟩,⟨Z1386,(R Z5805 u107 107),Z1386,Z1386⟩,⟨Z2507,Z7274,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R Z780 u48 48),(R Z4843 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1634,Z6759,Z1634,Z1634⟩,⟨Z2743,Z7582,Z2743,Z2743⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R (R Z5166 u84 84) u109 109),Z1058,Z1058⟩,⟨(R u52 Z1838 52),Z6896,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4380,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5504,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2067 112),Z7083,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3471⟩,⟨⟨Z564,Z4680,Z564,Z564⟩,⟨Z1461,Z6171,Z1461,Z1461⟩,⟨Z2585,(R Z7343 u28 28),Z2585,Z2585⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R Z4916 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z6783 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2780 62),Z7639,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z5034 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1746 106),Z6817,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u127 Z2869 127),(R Z7765 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),Z5254,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1885,Z6971,Z1885,Z1885⟩,Z3323⟩,⟨⟨Z386,Z4450,Z386,Z386⟩,⟨(R u57 Z1242 57),(R Z5630 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u47 47),Z7177,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3531⟩,⟨⟨(R Z673 u30 30),(R (R Z4753 u76 76) u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1547 u90 90),Z6717,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2658,Z7427,Z2658,Z2658⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5090 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1789,(R Z6843 u28 28),Z1789,Z1789⟩,(R u57 Z2947 57)⟩,⟨⟨Z284,(R Z4266 u90 90),Z284,Z284⟩,⟨Z1118,(R Z5338 u90 90),Z1118,Z1118⟩,⟨Z1949,Z7037,Z1949,Z1949⟩,Z3378⟩,⟨⟨Z436,Z4507,Z436,Z436⟩,⟨Z1359,Z5700,Z1359,Z1359⟩,⟨(R Z2318 u47 47),Z7234,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3575⟩,⟨⟨(R Z703 u110 110),(R Z4815 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1588 127),Z6744,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u52 Z2680 52),Z7513,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4122 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R Z5132 u84 84),Z1024,Z1024⟩,⟨(R u52 Z1826 52),Z6884,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z308 7),Z4322,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5434 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z7062,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3430⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4604 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1390,(R Z5826 u109 109),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z7303,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3617⟩,⟨⟨Z798,(R Z4857 u76 76),Z798,Z798⟩,⟨Z1640,Z6765,Z1640,Z1640⟩,⟨Z2755,(R Z7590 u28 28),Z2755,Z2755⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R Z5178 u84 84),Z1070,Z1070⟩,⟨Z1849,(R Z6922 u28 28),Z1849,Z1849⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z339 7),(R Z4392 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),Z5530,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7108 u28 28),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3489⟩,⟨⟨Z621,Z4701,Z621,Z621⟩,⟨Z1476,Z6357,Z1476,Z1476⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7353 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3670⟩,⟨⟨(R u65 Z853 65),(R Z4950 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z6789,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7668,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨(R u106 Z1753 106),Z6822,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2888 56),Z7799,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨(R (R Z1919 u103 103) u109 109),Z6985,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3339⟩,⟨⟨(R u1 Z395 1),Z4462,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R Z5655 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,Z7184,Z2251,Z2251⟩,Z3546⟩,⟨⟨(R Z678 u30 30),(R (R Z4766 u76 76) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1556,Z6722,Z1556,Z1556⟩,⟨(R Z2663 u116 116),(R Z7446 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5096 u84 84),Z971,Z971⟩,⟨(R (R Z1813 u103 103) u107 107),Z6850,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u121 Z2957 121)⟩,⟨⟨Z291,(R (R Z4283 u90 90) u109 109),Z291,Z291⟩,⟨Z1124,(R (R Z5355 u90 90) u109 109),Z1124,Z1124⟩,⟨Z1956,Z7041,Z1956,Z1956⟩,Z3385⟩,⟨⟨(R Z462 u42 42),Z4531,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1372,(R Z5726 u109 109),Z1372,Z1372⟩,⟨(R u62 Z2356 62),Z7242,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R Z4822 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),Z6751,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z7522 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4128 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R (R Z5140 u84 84) u109 109),Z1041,Z1041⟩,⟨(R u52 Z1830 52),Z6888,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z317 7),Z4352,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5450,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z7069,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3446⟩,⟨⟨Z548,(R Z4628 u109 109),Z548,Z548⟩,⟨Z1427,Z5858,Z1427,Z1427⟩,⟨(R u121 Z2544 121),(R Z7322 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4892 u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1649,(R Z6769 u28 28),Z1649,Z1649⟩,⟨Z2764,(R Z7596 u28 28),Z2764,Z2764⟩,Z3879⟩⟩,⟨⟨⟨Z161,(R Z4171 u84 84),Z161,Z161⟩,⟨Z1075,(R Z5185 u84 84),Z1075,Z1075⟩,⟨Z1857,Z6928,Z1857,Z1857⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4404,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1200 56),(R Z5560 u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7114,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3501⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4733 u76 76) u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1490,Z6449,Z1490,Z1490⟩,⟨(R (R Z2612 u116 116) u122 122),Z7364,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3679⟩,⟨⟨Z864,Z4967,Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z6796 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2803 126),(R Z7691 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4004 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,Z4997,Z881,Z881⟩,⟨(R Z1734 u42 42),Z6807,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2818 126),Z7714,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z166,(R Z4184 u84 84),Z166,Z166⟩,⟨Z1086,Z5220,Z1086,Z1086⟩,⟨(R Z1868 u116 116),Z6942,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R u71 Z364 71),Z4423,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5589 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2177 106),Z7145,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3517⟩,⟨⟨Z654,(R Z4740 u76 76),Z654,Z654⟩,⟨(R Z1499 u125 125),Z6509,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2625,Z7379,Z2625,Z2625⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4052 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5073 u84 84) u90 90),Z940,Z940⟩,⟨(R u106 Z1758 106),Z6832,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2936 57)⟩,⟨⟨Z264,Z4240,Z264,Z264⟩,⟨Z1109,Z5301,Z1109,Z1109⟩,⟨Z1925,Z7002,Z1925,Z1925⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R Z4480 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5681 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7198,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3564⟩,⟨⟨Z689,(R (R Z4794 u76 76) u90 90),Z689,Z689⟩,⟨(R Z1578 u63 63),Z6732,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u52 Z2669 52),Z7490,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z980 52),(R Z5115 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1819,Z6859,Z1819,Z1819⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z296,(R Z4295 u90 90),Z296,Z296⟩,⟨Z1129,(R (R Z5388 u90 90) u107 107),Z1129,Z1129⟩,⟨Z1966,Z7048,Z1966,Z1966⟩,Z3415⟩,⟨⟨Z499,Z4545,Z499,Z499⟩,⟨Z1378,Z5748,Z1378,Z1378⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7253 u28 28),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3609⟩,⟨⟨Z759,(R Z4838 u76 76),Z759,Z759⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6756,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2738,(R Z7578 u28 28),Z2738,Z2738⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4140 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z5159 u84 84) u107 107),Z1051,Z1051⟩,⟨(R u52 Z1835 52),Z6893,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4374,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5479 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),Z7077,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3458⟩,⟨⟨Z557,Z4675,Z557,Z557⟩,⟨(R (R Z1445 u76 76) u84 84),Z6057,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2556,(R Z7333 u28 28),Z2556,Z2556⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R (R Z4912 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1658 u128 128),Z6779,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2772,Z7636,Z2772,Z2772⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4019 u76 76) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5024 u107 107),Z909,Z909⟩,⟨(R u106 Z1740 106),Z6812,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2851 u63 63),(R Z7750 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4203,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1873,Z6960,Z1873,Z1873⟩,Z3318⟩,⟨⟨(R u71 Z368 71),Z4446,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5619 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7158,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3527⟩,⟨⟨Z665,(R Z4747 u76 76),Z665,Z665⟩,⟨(R u126 Z1541 126),Z6714,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,(R Z7413 u28 28),Z2652,Z2652⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4059 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5083 u84 84) u90 90),Z958,Z958⟩,⟨Z1773,(R Z6840 u28 28),Z1773,Z1773⟩,(R u57 Z2944 57)⟩,⟨⟨Z269,(R Z4256 u90 90),Z269,Z269⟩,⟨Z1114,(R Z5328 u90 90),Z1114,Z1114⟩,⟨Z1939,Z7018,Z1939,Z1939⟩,Z3373⟩,⟨⟨(R u65 Z428 65),Z4492,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,Z5693,Z1352,Z1352⟩,⟨Z2304,Z7211,Z2304,Z2304⟩,Z3570⟩,⟨⟨(R Z700 u110 110),(R Z4807 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1583 127),(R Z6738 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7506,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 Z989 52),(R Z5127 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1823,Z6868,Z1823,Z1823⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z304 7),(R Z4307 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5413 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u110 110),(R Z7058 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3425⟩,⟨⟨Z518,(R Z4599 u107 107),Z518,Z518⟩,⟨Z1387,(R Z5809 u107 107),Z1387,Z1387⟩,⟨(R u57 Z2509 57),(R Z7297 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨(R Z782 u48 48),(R Z4844 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1635,Z6760,Z1635,Z1635⟩,⟨Z2744,Z7584,Z2744,Z2744⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R (R Z5167 u84 84) u109 109),Z1060,Z1060⟩,⟨Z1845,Z6897,Z1845,Z1845⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z336 7),(R Z4387 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5519,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,Z7084,Z2069,Z2069⟩,Z3472⟩,⟨⟨Z599,Z4687,Z599,Z599⟩,⟨(R Z1469 u30 30),(R Z6193 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2592,Z7344,Z2592,Z2592⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1678 1),Z6785,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),(R Z7646 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4028 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5045,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1749 106),Z6818,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2874 u103 103) u120 120),Z7777,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z5256,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1893,Z6976,Z1893,Z1893⟩,Z3326⟩,⟨⟨Z387,Z4451,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5641,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2215 u47 47),(R Z7178 u28 28),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3533⟩,⟨⟨(R Z675 u30 30),(R (R Z4756 u76 76) u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1553,Z6718,Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z7428,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5091 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,(R Z6844 u28 28),Z1790,Z1790⟩,(R u57 Z2948 57)⟩,⟨⟨Z287,(R Z4267 u90 90),Z287,Z287⟩,⟨Z1119,(R Z5350 u90 90),Z1119,Z1119⟩,⟨Z1951,Z7038,Z1951,Z1951⟩,Z3380⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨(R Z1363 u28 28),Z5703,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2319 u47 47),(R Z7238 u28 28),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3579⟩,⟨⟨(R Z704 u110 110),(R (R Z4818 u76 76) u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1590,Z6748,Z1590,Z1590⟩,⟨(R u52 Z2681 52),Z7515,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4123 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z5133 u84 84),Z1025,Z1025⟩,⟨Z1827,Z6885,Z1827,Z1827⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z314 7),Z4327,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5443,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z7063,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3441⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4615 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1391,(R Z5830 u109 109),Z1391,Z1391⟩,⟨(R u121 Z2538 121),Z7309,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3618⟩,⟨⟨(R u112 Z799 112),(R (R Z4870 u76 76) u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1643,Z6766,Z1643,Z1643⟩,⟨Z2757,(R Z7591 u28 28),Z2757,Z2757⟩,Z3876⟩⟩,⟨⟨⟨Z141,(R Z4167 u84 84),Z141,Z141⟩,⟨Z1072,(R Z5179 u84 84),Z1072,Z1072⟩,⟨Z1851,Z6923,Z1851,Z1851⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,Z5540,Z1193,Z1193⟩,⟨Z2083,Z7111,Z2083,Z2083⟩,Z3491⟩,⟨⟨Z625,Z4704,Z625,Z625⟩,⟨Z1484,Z6359,Z1484,Z1484⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7355 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3671⟩,⟨⟨(R u65 Z854 65),Z4954,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6793,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2789 62),Z7669,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4041 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R (R Z5065 u84 84) u109 109),Z919,Z919⟩,⟨Z1754,Z6823,Z1754,Z1754⟩,⟨(R u56 (R u52 Z2891 52) 56),Z7823,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4231,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5280 u107 107),Z1105,Z1105⟩,⟨(R (R Z1921 u103 103) u109 109),Z6986,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3341⟩,⟨⟨(R u1 Z396 1),Z4463,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R Z7192 u28 28),Z2252,Z2252⟩,Z3547⟩,⟨⟨Z679,(R Z4772 u76 76),Z679,Z679⟩,⟨Z1559,Z6724,Z1559,Z1559⟩,⟨(R Z2664 u116 116),(R Z7447 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5097 u84 84),Z973,Z973⟩,⟨(R Z1814 u103 103),Z6851,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2961 121)⟩,⟨⟨Z292,(R (R Z4284 u90 90) u109 109),Z292,Z292⟩,⟨Z1125,(R Z5359 u90 90),Z1125,Z1125⟩,⟨Z1957,Z7042,Z1957,Z1957⟩,Z3386⟩,⟨⟨(R u106 Z473 106),Z4532,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1373,(R Z5730 u109 109),Z1373,Z1373⟩,⟨(R u62 Z2358 62),Z7244,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3594⟩,⟨⟨(R u7 Z716 7),(R Z4824 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u79 79),Z6752,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7547,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4131 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5142 u84 84),Z1044,Z1044⟩,⟨Z1831,Z6889,Z1831,Z1831⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z318 71),Z4356,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5452,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R Z7072 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3451⟩,⟨⟨Z550,(R Z4631 u109 109),Z550,Z550⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5864,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z7325,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨Z811,(R Z4896 u76 76),Z811,Z811⟩,⟨(R Z1654 u128 128),Z6770,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2766 u125 125),Z7613,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨Z162,(R Z4172 u84 84),Z162,Z162⟩,⟨Z1076,(R Z5188 u84 84),Z1076,Z1076⟩,⟨Z1859,(R Z6936 u28 28),Z1859,Z1859⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z344 7),Z4408,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R Z5564 u109 109),Z1203,Z1203⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7118 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3503⟩,⟨⟨(R Z650 u109 109),(R Z4734 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1495 u125 125),Z6469,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2613,Z7366,Z2613,Z2613⟩,Z3689⟩,⟨⟨Z865,Z4977,Z865,Z865⟩,⟨(R u65 Z1703 65),Z6799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2806 126),(R Z7693 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z3995 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30462 ok30462)
