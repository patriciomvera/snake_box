import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976279532273688) (lf 57349) (lf 57349)) (node (lf 56628003282983) (lf 954857684640038952) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 134702523777060) (lf 13490512009) (lf 13490512009)) (node (lf 1007667) (lf 7305658340891777351716) (lf 1007667) (lf 1007667))) (node (node (lf 84122371432581) (lf 126452897726516) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449468967) (lf 7527091331768779194412) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 7305604282303086018568) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 107758045757508) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 900803493189976088) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 1144037459110920244) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 6493947545257412608012) (lf 6241869909) (lf 6241869909)) (lf 3195179)) (node (node (lf 2214846491) (lf 14227767348) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 7453367392674450538516) (lf 15369789605) (lf 15369789605)) (lf 3277151))) (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 954863182198259752) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1103492970520854566) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 891802891542118436) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 918844280247222279) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879528) (lf 8265060173910305767468) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 117112149942421) (lf 828753600028393480) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 10182981044251920580612) (lf 8412535036313332006936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855787295844221082) (lf 9150503894947532996662) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357382577569822) (lf 792710506137124876) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359031)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1103473177297993736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 999889283538255894) (lf 135805189808295) (lf 135805189808295)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 9060122664) (lf 4630585349) (lf 4630585349)) (node (lf 12550758563) (lf 981896874993221672) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 134703462613062) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 7305793449980110340134) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 1035944471588290644) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 981884780365135924) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 855758701360300040) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 13745439023113) (lf 8412724187497681911832) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 693635712381304852) (lf 53332690018385) (lf 53332690018385)) (lf 3342661)) (node (node (lf 2886000675) (lf 116561923440716) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1103472078591655956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15235375275) (lf 6272631660065350516762) (lf 15235375275) (lf 15235375275)) (lf 3539321))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1117015860944044072) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 7010429355525432049672) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 909834889216999492) (lf 1007725) (lf 1007725))) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 981896874993221684) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 6493920523659648335884) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326235)) (node (node (lf 101165338624136) (lf 11543150636) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685090993) (lf 9372062992111659581512) (lf 12685090993) (lf 12685090993)) (node (lf 6913024035) (lf 738671708118220820) (lf 6913024035) (lf 6913024035)) (lf 3293521)) (node (node (lf 29140078370853) (lf 139652607492186) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 134703730999318) (lf 15503843527) (lf 15503843527)) (node (lf 2089199) (lf 747685504979615776) (lf 2089199) (lf 2089199)) (lf 9060024331)))) (node (node (node (node (lf 548869) (lf 1138728) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1144008871808172072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1103490771363348516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 7010528450110397169700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7379382255801213173892) (lf 900819990092513334) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 9371765739143089799212) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 828750301493461000) (lf 1728707) (lf 1728707)) (lf 140203706269886)) (node (node (lf 1812111379) (lf 7379472332187444281368) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1144040757645852724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 6493974566855176880140) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 2080595991) (lf 15435874356) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9150612004428334268512) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 891794095449096212) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 1597575) (lf 14228217940) (lf 1597575) (lf 1597575)) (node (lf 1333088032240467976) (lf 1144014369366392872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 51132727140365) (lf 1103489672657010736) (lf 51132727140365) (lf 51132727140365)) (node (lf 2040053) (lf 828755801064947750) (lf 2040053) (lf 2040053))) (node (node (lf 95117487743109) (lf 1008916276754251848) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 8412670155297269645356) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 747672310840082440) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 116558434312338) (lf 8265042148516679974936) (lf 116558434312338) (lf 116558434312338)) (node (lf 1548475) (lf 9371900852629469298742) (lf 1548475) (lf 1548475)) (node (lf 15101321423) (lf 891789697402585100) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 10625756950164884619280) (lf 123157785346106) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023753) (lf 792726996127137814) (lf 15504023753) (lf 15504023753)) (lf 3342703))) (node (node (node (lf 4630683653) (lf 100064886702120) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1144026463994478632) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 134705073340504) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 891803991590617126) (lf 2023655) (lf 2023655))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 900822184887795764) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 882780299661443080) (lf 66526426865689) (lf 66526426865689)) (lf 3277077)) (node (node (lf 48929945346057) (lf 11543085096) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325167) (lf 8486421118188385828936) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517664) (lf 828750302298767380) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260743)) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1103489670777962516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15168258218) (lf 891797394520850458) (lf 15168258218) (lf 15168258218)) (lf 3391869))) (node (node (node (lf 581639) (lf 109960223064116) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 819749693805723692) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 101553310987325458780586000) (lf 666607517010395144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 108863999901766) (lf 2007261) (lf 2007261))) (node (node (lf 5435957261) (lf 109961363914776) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 1117004865827602484) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 7305577262904345001996) (lf 121510733373595) (lf 121510733373595)) (lf 3277089)) (node (node (lf 10404224882845061103626) (lf 112161729380396) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466222612656) (lf 8412697194487219961932) (lf 104466222612656) (lf 104466222612656)) (node (lf 15369789603) (lf 6494001592850987663380) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 55528894341157) (lf 139653010145376) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1103486372645683226) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718415) (lf 792721501253402656) (lf 17114718415) (lf 17114718415)) (lf 10201686040)))) (node (node (node (node (lf 548875) (lf 425995) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 112155286732840) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 1103512761596231716) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219))) (node (node (lf 106507) (lf 1008906381149601846) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 8412553061706957799468) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 720650713075810312) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 14161191059) (lf 900803493190074392) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559963) (lf 7527172402059630149686) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 738667310608580620) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 6375596055) (lf 112162400469046) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9372063005305799114848) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 747682203089190934) (lf 15504007367) (lf 15504007367)) (lf 3424613))) (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1116994970222805032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 134703329247300) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 1117002668079775816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 8412724198492798189612) (lf 11879686289) (lf 11879686289)) (node (lf 16577716423) (lf 792708306576998408) (lf 16577716423) (lf 16577716423)) (lf 3244301)) (node (node (lf 30238650343447) (lf 9371846792941266337816) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705591) (lf 9371972910223507357750) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 738671705165316116) (lf 17114587355) (lf 17114587355)) (lf 3309887)) (node (node (lf 10805780625) (lf 112163608428616) (lf 10805780625) (lf 10805780625)) (node (lf 125907840344261) (lf 134699301928968) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040037) (lf 96762929217558) (lf 2040037) (lf 2040037)) (lf 3473779))) (node (node (node (lf 11074084997) (lf 116553870016523) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 1035944469373550632) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 630578719991365640) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 101166881570864) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 1035953267949748324) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 918844280247222324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426767385) (lf 999873890375893000) (lf 66526426767385) (lf 66526426767385)) (lf 3277079)) (node (node (lf 48930482233353) (lf 13422362664) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866527) (lf 9150539933640156676168) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101313244) (lf 6125057704176870785044) (lf 15101313244) (lf 15101313244)) (lf 3162443)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 134700509380630) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315497005) (lf 7231862355198526914592) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 1122313) (lf 116553870114827) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 954857684640104492) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632368042000) (lf 747672307484508168) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089087) (lf 7305793463174249873470) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 123155503644696) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685277862) (lf 1035944469373550644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 120409073901723) (lf 125355869110316) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442483872) (lf 9371972922318135263308) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859747) (lf 7305658332095684329492) (lf 1859747) (lf 1859747)) (lf 3227993)) (node (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 1103489671583268896) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958065) (lf 882793493264105504) (lf 1958065) (lf 1958065)) (lf 837753102634795032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214951990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 125351036878888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 101166210834470) (lf 14698537163) (lf 14698537163)) (node (lf 1859795) (lf 8191210142822503530532) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 7231862342004387381256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 1220629) (lf 1026904284635496472) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 8486403093894271664182) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 134699301388296) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 87966836064278) (lf 16577781959) (lf 16577781959)) (lf 3359079))) (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1008916274136809512) (lf 11745468587) (lf 11745468587)) (node (lf 112713499443340) (lf 134702925807678) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800631) (lf 101166210482214) (lf 8523800631) (lf 8523800631))) (node (node (lf 385041) (lf 1117004865827602439) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 16510501062) (lf 101164197216264) (lf 16510501062) (lf 16510501062)) (lf 3211535)) (node (node (lf 10256632915856673923078) (lf 8412670144302153367576) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251522628260181950494) (lf 7822338323837052616762) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587343) (lf 101165002047508) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 1008894837821472912) (lf 125357748158536) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 1103469879031496716) (lf 125908377247941) (lf 125908377247941)) (node (lf 136354878750920) (lf 108857020432406) (lf 136354878750920) (lf 136354878750920)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1026940568519524392) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 6124985639985762959368) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 891809488611885104) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1035937872303685684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 5903624713299868942348) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 101715094446217) (lf 15033172008) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819341473) (lf 9150593976835685220424) (lf 12819341473) (lf 12819341473)) (node (lf 15101296800) (lf 7010501419716539875348) (lf 15101296800) (lf 15101296800)) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 123159932829786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 134701583253526) (lf 13490512067) (lf 13490512067)) (node (lf 1648378493358686254) (lf 6494001599448057430048) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 123154631229492) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1035922479140732972) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 855758700152012808) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544902398014) (lf 891817185730150462) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805715085) (lf 139648178307096) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1035947767908483124) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 792710503452557324) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326247)) (node (node (lf 981886983952621706) (lf 12214255668) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5570601027) (lf 8412724220483030745172) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426148) (lf 792714904183635988) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391835)) (node (node (lf 125355399856260) (lf 819749693805658152) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852041) (lf 1103503965234642976) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 87966836457504) (lf 974931) (lf 974931)) (lf 981868290710913048))))) (node (node (node (node (node (lf 90117) (lf 1143997877296545816) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 1008900880973791272) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 1103486373316771876) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 747687703466000420) (lf 811091) (lf 811091))) (node (node (lf 110511187370117) (lf 136348502523956) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449600047) (lf 7822239236948668891180) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 6051252706886319079432) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271902) (lf 108857557385286) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 792721505079361672) (lf 954846689523728408) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638576115755) (lf 1035953265466703924) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 7305604284502109274124) (lf 6241869901) (lf 6241869901)) (lf 3244331)) (node (node (lf 2214846487) (lf 14630469684) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9371981933915436531796) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 882786896194338836) (lf 15369543845) (lf 15369543845)) (lf 3318163))) (node (node (node (lf 1597573) (lf 13422911560) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1008906378532012072) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 134701315129382) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 891802892078989348) (lf 958565) (lf 958565))) (node (node (lf 9887652990688889487364) (lf 918844284206678088) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 9150503889449974857772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 7231871349203642138632) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 117108257235091) (lf 7379535382582227583000) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844155546) (lf 8265096208204882935862) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 882806691430170636) (lf 15101321435) (lf 15101321435)) (lf 3408183)) (node (node (lf 1297054836638023696) (lf 112162668904506) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112713432342723) (lf 1103478674856214536) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 1071946878649925654) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244399))) (node (node (node (lf 1409392645) (lf 9328558120) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 1008918473160097832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 134703462678598) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 882796791798988838) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 1008906378532012084) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 855758701897170952) (lf 53332287332377) (lf 53332287332377)) (lf 3178773)) (node (node (lf 48929945346069) (lf 8486511163792654336024) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292335) (lf 7822338331533634011208) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 6051252713483388846100) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 3422904355) (lf 123158993305676) (lf 3422904355) (lf 3422904355)) (node (lf 7822338331541218279556) (lf 1103473178103300116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15973761226) (lf 6493992588950267789338) (lf 15973761226) (lf 15973761226)) (lf 3187075))) (node (node (node (lf 73735) (lf 954857684640038919) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 1117018059967332392) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 7231790284410349322248) (lf 53331750412361) (lf 53331750412361)) (node (lf 958573) (lf 107764488208452) (lf 958573) (lf 958573))) (node (node (lf 1140957193) (lf 10200973336) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 1008918473160097844) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 828743704692031500) (lf 122610379350219) (lf 122610379350219)) (lf 3178785)) (node (node (lf 101165808427144) (lf 100067101294636) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685090977) (lf 8412670172889455689804) (lf 12685090977) (lf 12685090977)) (node (lf 15504023779) (lf 738671708655091732) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 16442327062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958095) (lf 7231916398394055458848) (lf 1958095) (lf 1958095)) (lf 100064618266635)))) (node (node (node (node (lf 155655) (lf 11543085067) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 100059182432296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 134701180911652) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 765702102512386084) (lf 2023669) (lf 2023669))) (node (node (lf 900799099506311300) (lf 918834388602028086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 7379535393577343860780) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 7231844327605877866504) (lf 1728659) (lf 1728659)) (lf 3187075)) (node (node (lf 1812127763) (lf 7822194189957278826520) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1144050653250650164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 7305631306099873546252) (lf 15101305051) (lf 15101305051)) (lf 3522861)) (node (node (lf 4228112411) (lf 16643981364) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9371972933313251541088) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 891794095985967124) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145))) (node (node (node (lf 1204363) (lf 14630871130) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508168) (lf 918836583665713192) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 59928820162573) (lf 1103492971191943216) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007269) (lf 828759099599880230) (lf 2007269) (lf 2007269))) (node (node (lf 112709673787525) (lf 1026930675263766600) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450159) (lf 8486457131592242069548) (lf 1450159) (lf 1450159)) (node (lf 9003002017000365523092) (lf 828759097586614280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 954846693886673028) (lf 8412616101106624823320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 8412724203990356328502) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 891789697939456012) (lf 17114603743) (lf 17114603743)) (lf 3391803)) (node (node (lf 10805829785) (lf 125356808634426) (lf 10805829785) (lf 10805829785)) (node (lf 125907840311491) (lf 1103490769484300296) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040039) (lf 882802288551657494) (lf 2040039) (lf 2040039)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 109960223064104) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 981901273039798312) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 134706147213400) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 91265371340838) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 1144037459715145824) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 981886979388424244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 891787498379329544) (lf 66526963769417) (lf 66526963769417)) (lf 3162391)) (node (node (lf 18143619751945) (lf 426024) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325151) (lf 9150503904843137646664) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738332016672) (lf 7010483405318030360596) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293511)) (node (node (lf 12013838499) (lf 139651667968076) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 882786899080019988) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857051963562) (lf 6125057710773940551712) (lf 130857051963562) (lf 130857051963562)) (lf 3416479))) (node (node (node (lf 1122439) (lf 112159246352436) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 837764092583641132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396576851988690042896) (lf 666607517547266056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 111063023091786) (lf 2007229) (lf 2007229))) (node (node (lf 2214731785) (lf 112160387203096) (lf 2214731785) (lf 2214731785)) (node (lf 855785096552530086) (lf 981901273039798324) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (lf 3326241)) (node (node (lf 10404368998033136959498) (lf 116559775957036) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466222612640) (lf 9150566957436944203852) (lf 104466222612640) (lf 104466222612640)) (node (lf 1892579) (lf 828753600833699860) (lf 1892579) (lf 1892579)) (lf 3539285)) (node (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1103472079396962336) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 891813892027105312) (lf 17114718383) (lf 17114718383)) (lf 83571943735320)))) (node (node (node (node (lf 286739) (lf 1138740) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 116553870114856) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 1103478676869480486) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 792723700276658212) (lf 2023651) (lf 2023651))) (node (node (lf 221195) (lf 1026920779659116598) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 6125057697579801018376) (lf 48933972369429) (lf 48933972369429)) (lf 3260675)) (node (node (lf 12013756563) (lf 954846689523826712) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 7822320307239519846454) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 8781388846397831544844) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 9371981942711529554020) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007335) (lf 747685501624123414) (lf 15504007335) (lf 15504007335)) (lf 3457381))) (node (node (node (lf 1597587) (lf 15301959780) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 1144016568389681192) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 134703463465030) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 1144024265575612488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450129) (lf 8486511174787770613804) (lf 1450129) (lf 1450129)) (node (lf 135254830104774) (lf 792708307113869320) (lf 135254830104774) (lf 135254830104774)) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 7822338305145354944536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672815) (lf 9371981917422762115126) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070879) (lf 747678904554274836) (lf 14967070879) (lf 14967070879)) (lf 3326271)) (node (node (lf 123705863905425) (lf 116561655005256) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342661) (lf 1103512759717183496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876169) (lf 12348751894) (lf 1876169) (lf 1876169)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 123154362794024) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 1117009263874179112) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 666607513118081032) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 101166881636400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695883) (lf 1117018060974129252) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 954873077803057204) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 1071931485487562760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293463)) (node (node (lf 10330320810210796666888) (lf 13690830888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9371806279240076607646) (lf 9371900862525073948744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709958095008) (lf 6272631656766815633428) (lf 123709958095008) (lf 123709958095008)) (lf 3195211)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 134700912082966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7305649331493499338784) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 40134925950981) (lf 119855827861556) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288719399) (lf 981879282806980652) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 765686706262425608) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 882809985938522174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287311014) (lf 1117009263874179124) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999920078253867210) (lf 8781316788803793485836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943)) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 9372062994310682837068) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 747678907372978196) (lf 1876069) (lf 1876069)) (lf 3277145)) (node (node (lf 94569074278532) (lf 139653412798566) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 1103490771094913056) (lf 48933703852101) (lf 48933703852101)) (node (lf 1949872) (lf 882793493800976416) (lf 1949872) (lf 1949872)) (lf 900803497418096664)))) (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 136347495333928) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 1103486373450989606) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 7305793448880598712356) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 1116992772206690358) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 8486403088396713525292) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632852) (lf 7305649318299359805448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 46732801122323) (lf 1035911484024455192) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 765688908372852748) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 12819095707) (lf 126456051843126) (lf 12819095707) (lf 12819095707)) (node (lf 55530236715013) (lf 1103466580228128776) (lf 55530236715013) (lf 55530236715013)) (node (lf 15503777959) (lf 765702099425329174) (lf 15503777959) (lf 15503777959)) (lf 3408231))) (node (node (node (lf 872488965) (lf 16644104312) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 1026930672914726952) (lf 11611234467) (lf 11611234467)) (node (lf 120960038027404) (lf 1103492972534120516) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798647) (lf 101166210547750) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 1117004866834595916) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 9371972904725949218860) (lf 3959873587) (lf 3959873587)) (node (lf 16510599366) (lf 101164197281800) (lf 16510599366) (lf 16510599366)) (lf 3244303)) (node (node (lf 10256632915856606773254) (lf 8486457120597125791768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325111) (lf 8412634134196832010298) (lf 12819325111) (lf 12819325111)) (node (lf 17114587295) (lf 855765297221779476) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1103472078054785036) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040878283) (lf 108857557303318) (lf 16040878283) (lf 16040878283)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1117012562409111592) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 6272559592575707807752) (lf 16040714443) (lf 16040714443)) (node (lf 1040507) (lf 891809489148756016) (lf 1040507) (lf 1040507))) (node (node (lf 1695903) (lf 1144040758250029158) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1117002666804314164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 6051198665889813790732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195163)) (node (node (lf 101715631349897) (lf 15301640232) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819308721) (lf 9371954905720602493000) (lf 12819308721) (lf 12819308721)) (node (lf 1859683) (lf 7231862348601457147924) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 1351717) (lf 125358956118106) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 134701985955862) (lf 13893181639) (lf 13893181639)) (node (lf 1648386740299874350) (lf 828753601639006240) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1116987273641361452) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 891787497707847688) (lf 6107586627) (lf 6107586627)) (node (lf 115457101795695841518534718) (lf 104459510874174) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11879456909) (lf 774702701744554008) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 1026943867054456884) (lf 136901614297241) (lf 136901614297241)) (node (lf 999919527894007962) (lf 6051225687487578062860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408169)) (node (node (lf 981886983751221386) (lf 12482723892) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 101165002588180) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 837764092583575592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 1103473179177041956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974899) (lf 6272640672762163413028) (lf 974899) (lf 974899)) (lf 1008889888475185176))))) (node (node (node (node (node (lf 155653) (lf 327687) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1026915279751708712) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514207752328) (lf 855774097408770084) (lf 110514207752328) (lf 110514207752328)) (node (lf 811059) (lf 747687704002871332) (lf 811059) (lf 811059))) (node (node (lf 110511187435657) (lf 136348770959412) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702699) (lf 8264961094718503436332) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 6125039683181291503624) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271870) (lf 999907975236354118) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1204243) (lf 1026904284635398168) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 1117018059967332404) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 7453178237092054122508) (lf 6510321749) (lf 6510321749)) (lf 3260715)) (node (node (lf 4228128799) (lf 15033172020) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9372062998708729348180) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 882786896731209748) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342687))) (node (node (node (lf 1204359) (lf 13691347020) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1026920777309929512) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 134701315194918) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 90165859713060) (lf 958549) (lf 958549))) (node (node (lf 9887797105876965343236) (lf 954873081225707592) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369121227842879504) (lf 9371864818334892130348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098999269653364932) (lf 7305658325498614562824) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227913)) (node (node (lf 117108257235077) (lf 7822257240352062128152) (lf 117108257235077) (lf 117108257235077)) (node (lf 846779546229620890) (lf 8486457137089800208438) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 909828289194442764) (lf 123710025195727) (lf 123710025195727)) (lf 3424567)) (node (node (lf 10625756950164884619280) (lf 116560715481146) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111478853827) (lf 134702523547656) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892581) (lf 101166210138134) (lf 1892581) (lf 1892581)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1026932871938015272) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 134703731114058) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 882796792335859750) (lf 2089207) (lf 2089207))) (node (node (lf 1187979) (lf 1117009265149542484) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 1026920777309929524) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 18143619768329) (lf 9150593950447406153752) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292319) (lf 8043699260418551283784) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 6125039689778361270292) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 87650737709102135901454371) (lf 125358016593996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412634141899923931268) (lf 1103478675661520916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15973761194) (lf 828753601236353050) (lf 15973761194) (lf 15973761194)) (lf 3219847))) (node (node (node (lf 188423) (lf 1026915282100977708) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 1144039658134208552) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 7305577260705321746440) (lf 53331750395977) (lf 53331750395977)) (node (lf 893021) (lf 107764488273988) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 100065759117336) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 1026932871938015284) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 7010429357724455305228) (lf 122610379350171) (lf 122610379350171)) (lf 3211553)) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (node (lf 12685025441) (lf 9150539935839179931724) (lf 12685025441) (lf 12685025441)) (node (lf 1876195) (lf 8191093040436098662420) (lf 1876195) (lf 1876195)) (lf 3391829)) (node (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 16442392598) (lf 1646665) (lf 1646665)) (node (lf 1958063) (lf 7305703374689027883040) (lf 1958063) (lf 1958063)) (lf 126452897726475)))) (node (node (node (node (lf 155659) (lf 11543863340) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 102258474123304) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175256455500754599946) (lf 134701180977188) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 828759099465662500) (lf 2007267) (lf 2007267))) (node (node (lf 900803497552822404) (lf 954863185621057590) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 7527109346167288709164) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 7305631303900850290696) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 10403094675) (lf 8412490000317058220056) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 7527109351664846848054) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853205) (lf 6125057699778824273932) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 6375596059) (lf 17046683700) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 909808493958610964) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795))) (node (node (node (lf 1335435) (lf 15033491552) (lf 1335435) (lf 1335435)) (node (lf 1333091880732491784) (lf 1008908577555300392) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114897932) (lf 134701986218032) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007253) (lf 7305703377987562766374) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653250196) (lf 7231916385199915925512) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 116558232961156) (lf 8486403077401597247512) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 8486511180285328752694) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 693635708220522516) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182403) (lf 1103492968507588616) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892553) (lf 891809487940616214) (lf 1892553) (lf 1892553)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 116553870016519) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 1008922871206674472) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 5460866824533992112136) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 792726998811541546) (lf 2023607) (lf 2023607))) (node (node (lf 1695889) (lf 1144037459983581280) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 1008908577555300404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287234073) (lf 891787498916200456) (lf 53332287234073) (lf 53332287234073)) (lf 3211543)) (node (node (lf 48930482233365) (lf 12214255656) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551866551) (lf 8265096218100487585864) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944727638820388896) (lf 7305631310497920057364) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342663)) (node (node (lf 15235063971) (lf 119860995244116) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 134700107169812) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 6493992592248802672672) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 1368199) (lf 112155286732811) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 900814488306352172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502292496) (lf 720650709317632008) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 12348751952) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1008922871206674484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 666609716033650700) (lf 122610245066907) (lf 122610245066907)) (lf 3359011)) (node (node (lf 85232590957989897410068490) (lf 119858310889516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466222547104) (lf 8486511192379956658252) (lf 104466222547104) (lf 104466222547104)) (node (lf 15504007331) (lf 7010510426915794632724) (lf 15504007331) (lf 15504007331)) (lf 3178841)) (node (node (lf 88255274378863047984037892) (lf 136354743648356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 1103473178908606496) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911055) (lf 101165807894560) (lf 16040911055) (lf 16040911055)) (lf 83571943833624)))) (node (node (node (node (lf 548883) (lf 12214919222) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 119852807651368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980291) (lf 101166210785318) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635))) (node (node (lf 352267) (lf 1026920777309929483) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 6272631650169745866760) (lf 51133264076821) (lf 51133264076821)) (lf 3293443)) (node (node (lf 14161240211) (lf 981868287690702872) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 8043681236124437119030) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 828753600296828940) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 10805829787) (lf 119858981978166) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1103458883646619656) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 101165807435798) (lf 16040911047) (lf 16040911047)) (lf 3506533))) (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833034) (lf 918844280247222312) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793800333) (lf 16443179088) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 891813892429758502) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828891648401546) (lf 1144024265844047944) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 14899888326) (lf 882806691161735176) (lf 14899888326) (lf 14899888326)) (lf 3326221)) (node (node (lf 10256524826167014998022) (lf 9150503878454858579992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672799) (lf 9372062982216054931510) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 765693303332192276) (lf 140202699612367) (lf 140202699612367)) (lf 3350935)) (node (node (lf 15100813465) (lf 119860189937736) (lf 15100813465) (lf 15100813465)) (node (lf 125908377215173) (lf 1103463281961631756) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711983305) (lf 104459510726678) (lf 16711983305) (lf 16711983305)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 125353386082344) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 1144030862041055272) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 5903624711100845686792) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 882802289357127728) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302663) (lf 1144039658134208523) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 981894675969933364) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987383320) (lf 666609712141336588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326231)) (node (node (lf 88520954912905) (lf 14227767336) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341497) (lf 9150566955237920948296) (lf 12819341497) (lf 12819341497)) (node (lf 123709958095008) (lf 6493992585651732906004) (lf 123709958095008) (lf 123709958095008)) (lf 3342667)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 134701180551190) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291535) (lf 738678305724858400) (lf 69826438291535) (lf 69826438291535)) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 119852807651339) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259887) (lf 1008900880973856812) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 792708304429301768) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 882809986475393086) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161190) (lf 1144030862041055284) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920078253867162) (lf 738667307118805004) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 136350985551916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 8412697198885266473044) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520133) (lf 747678907909849108) (lf 59930162520133) (lf 59930162520133)) (lf 3342681)) (node (node (lf 125355869642914) (lf 139654620758136) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 134700912476192) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 891800692518862880) (lf 1007735) (lf 1007735)) (lf 918817895927611416)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 139646432870440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1103489671985922086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 882795692287361060) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 1026922976333217803) (lf 1400971) (lf 1400971)) (node (lf 26941055115281) (lf 9150485875051465343020) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726246480931749908) (lf 738665111048454152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3547567)) (node (node (lf 46732801155093) (lf 1116976278525083672) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 8265060179407863906358) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 828759097855049740) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506485)) (node (node (lf 14966579355) (lf 136351656640566) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1103469878763061256) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 792723697592205334) (lf 127008828350631) (lf 127008828350631)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 1117002666804314152) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 134703328395332) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114800375) (lf 999900283486847014) (lf 17114800375) (lf 17114800375))) (node (node (lf 385055) (lf 1117004867103031372) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 9371981911925203976236) (lf 12550856883) (lf 12550856883)) (node (lf 135254830104774) (lf 7231979435594699227144) (lf 135254830104774) (lf 135254830104774)) (lf 3260687)) (node (node (lf 1253401) (lf 9150539907251877609496) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 8412670162993851039802) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 81369766215700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227973)) (node (node (lf 2617548835) (lf 136352864600136) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 134699570364428) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040878251) (lf 5906235414) (lf 16040878251) (lf 16040878251)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 139646432772107) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1144034160575987752) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 6493920521460625080328) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 96762929479728) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 1144050653854679160) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 1144024264971190324) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961242) (lf 6124985642184786214924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244315)) (node (node (lf 87971199090824) (lf 16643981352) (lf 87971199090824) (lf 87971199090824)) (node (lf 12819308705) (lf 9150611991234194735176) (lf 12819308705) (lf 12819308705)) (node (lf 6913040483) (lf 7305649324896429572116) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 24741763391523) (lf 126458467762266) (lf 24741763391523) (lf 24741763391523)) (node (lf 15503794375) (lf 134702925594646) (lf 15503794375) (lf 15503794375)) (node (lf 13503584176538181550126) (lf 7305658338692754096160) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 125351036878859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 1144008871808237612) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 74772159578120) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388959) (lf 891820483728162884) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715081) (lf 83566373699608) (lf 10805715081) (lf 10805715081)) (node (lf 16711622809) (lf 1035951066443415604) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 6125012663782550487052) (lf 1810525) (lf 1810525)) (lf 3457321)) (node (node (lf 8043618172539877081226) (lf 13422362676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 9371954912317672259668) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 855765298966937620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162463)) (node (node (lf 125355869642884) (lf 900814488306286632) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 747687706351681572) (lf 13490512069) (lf 13490512069)) (node (lf 1007715) (lf 6494001601647080685604) (lf 1007715) (lf 1007715)) (lf 1026904286984699928))))) (node (node (node (node (node (lf 286725) (lf 1105960) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 1116987273641295912) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1103489671851704356) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 6494019616045590200356) (lf 679987) (lf 679987))) (node (node (lf 684626317392527492) (lf 139646432870411) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 6493974564656153624584) (lf 1794259) (lf 1794259)) (lf 140204243140798)) (node (node (lf 1543675923) (lf 774702702281457688) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1144039658134208564) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 8781343810401557757964) (lf 6510321741) (lf 6510321741)) (lf 3309867)) (node (node (lf 6375612447) (lf 15301640244) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8191237155624174780436) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 1035927976698888232) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388872717) (lf 1103486374122078256) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 999889283538616356) (lf 958517) (lf 958517))) (node (node (lf 81000834017446539126980612) (lf 981894678989979720) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842846736) (lf 8265096202707324796972) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269653364884) (lf 747672310303211528) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 83572884127876) (lf 7822320290746845429784) (lf 83572884127876) (lf 83572884127876)) (node (lf 855786745484361882) (lf 9150539923744552026166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 101164465651724) (lf 140202833862875) (lf 140202833862875)) (lf 3522871)) (node (node (lf 1297089471455674384) (lf 119859250413626) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907571876035) (lf 1103486371437723656) (lf 125907571876035) (lf 125907571876035)) (node (lf 16711999717) (lf 91265370996758) (lf 16711999717) (lf 16711999717)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1117004865827602472) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 16442392656) (lf 6376005711) (lf 6376005711)) (node (lf 17114783927) (lf 891803991053746214) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 1144014369366392884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972287513) (lf 882780299124572168) (lf 48933972287513) (lf 48933972287513)) (lf 3227925)) (node (node (lf 48930482233367) (lf 9371954879332323426328) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114325175) (lf 8412634141893413404744) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 6493974571253223391252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 11208532131) (lf 126457528238156) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 134702523645972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973564586) (lf 101165405241370) (lf 15973564586) (lf 15973564586)) (lf 3375485))) (node (node (node (lf 319495) (lf 100064618266676) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1144050653250650152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 7453151213295266594824) (lf 53331750363153) (lf 53331750363153)) (node (lf 1711434936395595868) (lf 108863999836230) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 1035940071326974004) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733439179) (lf 7231790286609372577804) (lf 121510733439179) (lf 121510733439179)) (lf 3244321)) (node (node (lf 50031738740763) (lf 109962706092076) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416589985) (lf 9371900864724097204300) (lf 12416589985) (lf 12416589985)) (node (lf 15369789635) (lf 8781388850795878055956) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 29140078338053) (lf 136354475212896) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 1103472078994309146) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 792721500716531744) (lf 17114718439) (lf 17114718439)) (lf 10201653272)))) (node (node (node (node (lf 286731) (lf 1105972) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 109955995041832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1103503965503078436) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 7010555471708161441828) (lf 2007251) (lf 2007251))) (node (node (lf 900803498022609030) (lf 981884780365135883) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226795) (lf 8043618180232095678508) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 720650712538939400) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 12013707411) (lf 837753097467363352) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 8412553067204515938358) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853197) (lf 7010501415318493364236) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 9371981940512506298464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 81369766690836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391845))) (node (node (node (lf 1597579) (lf 15033524320) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1026922976333217832) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 134701986283568) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 792724799788285990) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 1117002667811340360) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450157) (lf 9371900847131911159852) (lf 1450157) (lf 1450157)) (node (lf 14967005383) (lf 7305703361494888349704) (lf 14967005383) (lf 14967005383)) (lf 3195149)) (node (node (lf 116558434312324) (lf 9150485864056349065240) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 720657306387398676) (lf 14967070927) (lf 14967070927)) (lf 3277119)) (node (node (lf 15100813471) (lf 139650460008506) (lf 15100813471) (lf 15100813471)) (node (lf 117111747322053) (lf 134699301863432) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999689) (lf 96762392346646) (lf 16711999689) (lf 16711999689)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 116557292929064) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1026937269984591912) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 7305541231908302716936) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 891806190613872682) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 1035953267681312868) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 1026922976333217844) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769369) (lf 74772696924168) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 48929945329673) (lf 12482723880) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866543) (lf 8412670170690432434248) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212065) (lf 720657310145576980) (lf 123710025212065) (lf 123710025212065)) (lf 3457353)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 134700107235348) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693613) (lf 7010501426313609642016) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 1630343) (lf 116557292929076) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 918828887084269612) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 738665108095549448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16376365244) (lf 130854232637528) (lf 16376365244) (lf 16376365244))) (node (node (lf 5435957257) (lf 119856968712216) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287311026) (lf 1026937269984591924) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 666609716570521612) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 120407194820755) (lf 123156845821996) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954111648) (lf 9150611993433217990732) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859779) (lf 7231871355800711905300) (lf 1859779) (lf 1859779)) (lf 3211609)) (node (node (lf 125905692565667) (lf 139653278580836) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1103478676466827296) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718415) (lf 7305793446681575456800) (lf 17114718415) (lf 17114718415)) (lf 819738704125280280)))) (node (node (node (node (lf 548899) (lf 12214255627) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 123151745187880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 134702523793446) (lf 14698520779) (lf 14698520779)) (node (lf 2023603) (lf 855774094523088932) (lf 2023603) (lf 2023603))) (node (node (lf 614411) (lf 1026920779927552054) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 8043681230626878980140) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 828752500516749320) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 945853788618653843) (lf 1008889885857579032) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008927827197329612) (lf 747674509863337996) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391797)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1103463281693196296) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 891800691847462934) (lf 16040911015) (lf 16040911015)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 15436177510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 954873077803057192) (lf 102816082665643) (lf 102816082665643)) (node (lf 120960038027460) (lf 16443179096) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800679) (lf 909828290939273254) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891447050372) (lf 1035940073541779532) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 9371954890327439704108) (lf 3691421747) (lf 3691421747)) (node (lf 16510599378) (lf 891813890416492552) (lf 16510599378) (lf 16510599378)) (lf 3162383)) (node (node (lf 10256632912558071889926) (lf 8265096191712208519192) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11732412989545260630046) (lf 9371846811632964010042) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612319) (lf 792714901499068436) (lf 140202699612319) (lf 140202699612319)) (lf 3547567)) (node (node (lf 15100813457) (lf 123158724870216) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 134699569823756) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 107758045659158) (lf 2040009) (lf 2040009)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 125353654517800) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 1008926169741606952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 6051198663690790535176) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 882802289893998640) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695879) (lf 1144039659006836836) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1008916274136809524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 101715631349909) (lf 14630469672) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819341489) (lf 8412724213885960978504) (lf 12819341489) (lf 12819341489)) (node (lf 15101313184) (lf 828752501322055700) (lf 15101313184) (lf 15101313184)) (lf 3391821)) (node (node (lf 15235113123) (lf 139652204838996) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 134701314785302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291503) (lf 8781388857392947822624) (lf 69826438291503) (lf 69826438291503)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 123154362794036) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 1026915279751774252) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 101164196741128) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529086) (lf 891817185193279550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 12416639129) (lf 1008926169741606964) (lf 12416639129) (lf 12416639129)) (node (lf 999920078253801626) (lf 765688905285681164) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309863)) (node (node (lf 981871590588432522) (lf 139649520484396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 6494019607249497178132) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 94561490010152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 134700912541728) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 891800693055733792) (lf 974947) (lf 974947)) (lf 954846692946640920)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 900819985864507432) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 882796794684669990) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 882795692824231972) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1663115) (lf 1144016568389681163) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 9371846803936382615596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 738665111585325064) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3383707)) (node (node (lf 46732801122309) (lf 1143997876691959832) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844221098) (lf 8412634131997808754742) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913288357932668928030) (lf 7010555458514021908492) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522869)) (node (node (lf 14966841503) (lf 139650191573046) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1103472077786349576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 90165859352598) (lf 131407143297191) (lf 131407143297191)) (lf 3539303))) (node (node (node (lf 2483101701) (lf 16644137080) (lf 2483101701) (lf 2483101701)) (node (lf 12550791339) (lf 954875276826345512) (lf 12550791339) (lf 12550791339)) (node (lf 120960037978252) (lf 134703328460868) (lf 120960037978252) (lf 120960037978252)) (node (lf 2040055) (lf 1071957877524906022) (lf 2040055) (lf 2040055))) (node (node (lf 647199) (lf 1008922873824018516) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 918834384642424884) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 7305766411889671651336) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 18143619768341) (lf 9371900836136794882072) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325087) (lf 9371927876426256826426) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 6051225691885624573972) (lf 1843297) (lf 1843297)) (lf 3260741)) (node (node (lf 2885984291) (lf 139651399532616) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 134700106694676) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040681643) (lf 6125039693076896153626) (lf 16040681643) (lf 16040681643)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 94567060111404) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 1026943867054456872) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 891820490707484740) (lf 1007675) (lf 1007675))) (node (node (lf 7600842271574581133446) (lf 10200875032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 6272559594774731063308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277083)) (node (node (lf 101165808427156) (lf 17046683688) (lf 101165808427156) (lf 101165808427156)) (node (lf 12819243169) (lf 9371981927318366765128) (lf 12819243169) (lf 12819243169)) (node (lf 6913024067) (lf 7453223277486374420500) (lf 6913024067) (lf 6913024067)) (lf 3260753)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (node (lf 15503777987) (lf 134703328296982) (lf 15503777987) (lf 15503777987)) (node (lf 1958119) (lf 747685504442744864) (lf 1958119) (lf 1958119)) (lf 83571943604235))) (node (node (node (lf 79791760605869320014209030) (lf 125353654517812) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 7379517379178834346028) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 74772696449032) (lf 1745107) (lf 1745107)) (node (lf 140204310257855) (lf 891820484265033796) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879456905) (lf 837753097467265048) (lf 11879456905) (lf 11879456905)) (node (lf 136351858475160) (lf 1117015860944044084) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321755) (lf 6272586616372495335436) (lf 6510321755) (lf 6510321755)) (lf 3162411)) (node (node (lf 1302559) (lf 13690830900) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8486529211176512684116) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 7305793440084505690132) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3244383)) (node (node (lf 1368103) (lf 918828887084204072) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1103478676735262756) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 828753601907441700) (lf 1007699) (lf 1007699)) (lf 1035911486239457304))))))
set_option maxRecDepth 524288 in
private def p29310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c205ac099016916163158584895b18b425644a98c5a12a2252c62d094912ae31684aa811701ac04546598c521962745c09b1d1505de04d817682eb026c0ba417b813605ea751c0511d453a1e0368e869ebb3d7403c4fc1812604240b44fbf8ade00da352c6a50f661c3c1534e9781da3a5a7dec32d04c93eee337860d0b910a7e13a80f1053d3ee602a81269f6f14f47dac48709f11cc63c187309f6719b41b447558e6a1d5236cc7c30db13ec6083813f02653ebe0cc85509f5b071c7d5c2951f5301b42cb82169f4f071c0fc46bd87ba12e2061c0c30d7a1e943c0851c9f4b01ac028808a9f4711742d14fa1809a3e7e2d6808a9f3b1af40614f9b80a23a927ccc02700421d1e200808a8d931e9436446bb81861aec3d987471ef13dee79186a08d6f030c7bd86b68d2f018c04b86971ef93e5e7aa81a89f2b05440d24f938e8a1d4e3e287529f23027414280de9f1f0ac406f4f8d81861adc35d87c30f661a843a3807b00120f423a1c7430f861d642374f8b80da0a1c06f4f8987ea11a279fcf3f03513e160c580931f093e1e07c85588def0b5437b4f8582160b543484f838076029a35fc0c30d7e3e063c187a70bb93df6221806306f63df27bfc0631efb0fbc1e94f779eee030a7bdc7c30eb211aa7bcc06307de0f52787cf0f01853dde35d8f3d00f91b0636080c28a4319cc29043398ce60ce209ac063028a04d27afc5431ebd3dd679e875c9ee71adc0614f718b4a07d27b7c245054507f60fe820a8f5f1f2c3d786089edb09cc1534f6b80c6088401f80789ed33cf43874f358a8611ba78cc6730bb91bde0318f350f061bdc1048013000e3c6279ac0630d521b4c79a4f6780c6051409c472f8f4a1cba78fc0c31e3e06a2383c7830e0d1cf63d9873c9ecb0724134474d8e6a1d327b1c05704ba3d860e481f28d731ae40614e9d81863a742344f5f818611bc74ece9d0d6d3d7679f81a29eb70abc1344f29838e3ca27accf3d0d6108c618382309e0301b47804f57812a08c27a5c6211e951cae3e5872a9eab1b3c3734f538ec61cd435a4f51850e08527a7c6531e9b199c3db87cb0f911bf63d586fc9e030a1c7804f4b8c62194a3bcc7cb0ef11ee63dd87b89e931afc06147658f961d927a3c62705720b327a2c2b905953d0e0cd835286170aec198830a8fab1f5c3ea8ef08d8b1b143e286a29e83118429e46ff8f861bfa379c7b30de53cfe3738f3d8f661a9274bc06704463a5a79bc06502691a4603286908e531f5c3944f2f8c4e0b2c77786529d7b013c75e4e97807a01e2357c7c50d5d1a7e30486671d2e1eb233cc69f0cf11c063e287008de3019c79b46998302030c05286b70f861ab234bc74d01861a64360468b8de21bdc34586970d421d2c7974f3b8d76030a797cf2f00f93ce63d987469e6f07041054f3580f200140994f339e66030a798cf3101851b3e3d986ce9e671b3c3d986ba9e631af475c81328d23030c35d86910d9e04ea389c6970e253cbe00483d29e0f026478346cb8f861b2a78ec0651e393cb6032803f01d60514795c0791e13030c78486a09e530a4c03682e104291b7e3d286de9e2b3c543784f27831204ca792c7c30de1021e03580868db71f1436d4f238f861d0a790c0c30d761a443a383d09e1f3c3c35f4f1f9e121b8a78ec10b1e37030c35d86910d9e04d2368c6d10f4a1bd278cc13300f23c5e3658f158f861a82789c6e51e231f143624f0f84123c3634b86f683fb1bdc06186970d7d07d60fa802103f905e604d81789e17030c3868f098f861ada783c05501613c1606480cb06a53c0e03682931e03071c10a408d80d6023277fc6310cee3bf674786509df7008c01a81f28d3f1f5434f87c78f8e199a0bec09b02f93be61e684b89d2318c47484ef78bce1a12393c64d05ee0afc17743af8c5a0ebc28a84a48d3b1a743934ee19dc21ca277ac1d103a6187a779c6330ca13bc63188ee29ddf1edc38bc7cb0e2d3bb6320862905f21962775ceaf006d3ba60e4805703ed3b9e31c86788e431f5c3904ee58a8e1d943e587869dc7196c33c4ee18fae1c52758c2cd0e33199c75887188ecf1eec3b346d78226187a34dc69b0dad1dde3bb87d70f693b7e3dd87189dbb0acc15580de9db70a3c1214ed98a2a0ee421b4ed78a1e105c21b4ed58a8e3b4e3dc87bb0f113b4600f803307853b3e0e581c906493b361a083209d9701ac07f8086951b0cb41948a8c9d370e1474d4ec9824e00c40fc4ec785461bc43e1870c9d8b0cac1924ec3865a19ba760c0cd01b606e275bceb709713afe037864907c53af603580fd02aa0222000c009000a000422283ed07a204d475dc7491d731e94368459987c616442cc861e9d6f0664322853c9d6b188c2bf8eb38cce1e44758c7bb0f993abe0e581cd0c3d12d632484b500de115c1f14ead88c2037a755c51308753aa63098619096d3a9e221846c9d4b03f4035815b010d1df63e1877c9d4701ac07f808a9d4301ac201808a9d3f11a43a18e9d8f861d6274dc09f08ae107225dc4bb0c2a12d274cc1990372153c3374e978fae1f1a74ac6210ca615e43db878f8f961e3a384c65d0a06174412ac2550cce1c243d587ce9d27144c3374e918ca619dc747c7b51d1b1f5c3ea4e8b822a05da744c6210996195a32ac6210c6a1952242c483090a00da743c1cf051a0872328c6210ca1) (ReplayFast.packedGroup 6 0x1b140904f1b80ca3c6a857c05f0b0607e2856c05f006d42ae156832d015a09a2854c271037e091c11950a781ba033410b802101150f2e22b83ca9e67060c7998138a14b0c6c76d47898a0a1e242a350a386760af418f4e8f866219547478ee2a14306d484fc5110ab142762ae8578a137144433750998a221292097c10d02e904a6097801f0251425e24084a487970e141f143c18782008c1e55095856e1c7c16547c98ed21f22849c51b09fe1522848c50d0902129a847c7650f1e15dc3018498a11b1204255508b8c9a12f2844c47f0951421e23f84a6a10b0ee42c25083882e40ca177c64d05dd420611e8ec4a0ff15942e1507d865e0c8283dc50f082e13ca3c3c7870a8d41e632684b6a0ef146c26f50758ed21efc32850738c621942838c7b70ca11e263c387890eca1ee424d85f90ca141be1c88576a0db15a42b38036a0d7121c27a4f8f85523e3a834c32b0cdd41662809058a0cf17ac06f5065847a1712831c6670bea1942830c23d063d417e2f08684a0bb0ae4186505b9e9a194282cc47509c13d0e147831b1e85415e033874b1e723c3479d800f0415415604c80f901bd414e00f81f28dcb143c27c46098f3a18220d1c1a30dca028a828c0590165413e02d81f89ef70f4c7bd807c8d5b1b2c356504d84ea0cda825c62b03f141262b585c2a08f01041f583d3208b3dec03d50438a16144c0bb801f0165410602680b2a07f00940bb503d8a5e121c279503b89da3a2a81cc6450d0940de07f8ea180a63a8281ac18f05aa04ca819c4870a16148c2795031821a40be0ca8174a05b03a40228427014d3efe2b88fbea0570e241c3861e86cb0d94337502988fe129278ac1bd1ed63c54104502787fa0f8a812c4470f19408e1b0866ea04319142958686a03f3d64052501d87f201ec80dc6ab0ec611ba80cc5ef0d05405e2f085c6a02b1ba40d146b788921ada809c5150cdd4046183818b02d1403e19f80de9d5b067c756500d8ad61722805c47f075d40262a28468a00f0dd41e850058bc6037a801c05f078540062c383e28dcb1abc3724fff87020f1a756c2971d593ff62b285c89ff71b1c3584ff99e2204827fbc2b906113fd67a28ee106113fce21380a49fe31a847f7c6cb1fa91f1e2a281a48d273ae4349426384c619ba394c7290f8d3fae3c686c10d421d347f54fed87f201fa7f5c07d1fd300241e84f559eaa3cda7f3c49702413dfe7a487830bb51b0e7bf86c29fcb009c0f94fe3860205a20fdceaf03f53f8679e807c9fbf117c7eec37d07c53e2607683f91f113f6e02880869fb30dd41e94fd7848a02c27eac18902163cda7e9c1f3039a17227e8c37d07fa0f1a7e7c75908d13f3675c8f369f973acc2be4fc98212062479b4fc78b060f1a7e2c3fd0b313ec61be83c687030e0c1c0861e9f4306343c64f9f80f23c5c7934f89889211aa7c2c6450a561a0a7c1c0790d423dfe3658f369ee71c8438a4f3581fa3cb60aa8f19809e021a77fc6f51d7204ea773c1451e4d3b2632682f485e71b3c09d42eb85d6185c1794e91821604ea382c7050e5e0cda3ebc4551e3107f603381fc8cf3196c33c469981ca1a622ccc06f0b311a5e22586968d1701a434547d383063cb225ac4b5096d08c604a82308fa303bc7c447cf888e3cd2290c4550a411f3613f8f848f97196c74847c580b63b223e1c1831f611eee0358fa08f6701ac7cf474780de1d1a09ac18302691ec62228f7e8f5702447c1430b8cbe0c2a3d4c05b03e51e9e32d8efe8f4b196c773407d80c601f203cc06300f101ee031807a80ff018c03f44df8cba137a26dc65d09b515ee311857a8afb188c2be4169812605a2104c0670411029e04880a684670254119416b812605aa0b6c09302d90f4e03483d281470244051440b812e102a1e8c06907a10f5e03483d687ab01a41ea420f80ce083a105c06704150836033820c8277019409d413780ca04da09cc065027104ce03281328813025c20440a581220292167c627059d0b3631382cc85a3189c168449f8c4a127a24ec6250939126e312849a8597189c165440d812e1032329c6210ca519d632d86748613197c18444e18cba138226ec65d09b90c3632f830c8caf188432b44998c4a126233bc65b0ced19ee32d867a846b025411a457f8c4615fa2bbc6230aed15e631185788e4b1eec39247918f761e423d0c7cb0f611d5e3e587568d1f1ecc34747718f661dc2363c7b30d8d1e363e18f728ea31f0c3d047378f861d4238fc7370e3d1c2e39b870a8f171e343c547698f1a1da23cec7ab0f391d3e3d5874e8f271eac3c946958fae1a520e2c7d703891e663eb87988e6b1cd43d447858e6a1e123bac7350ee91d8e39a87628e831cd43a047838f061e9a3c0c7a50f011dce3d287728dd31e94374468d8f8a1a3239dc7c50e751bbe3e286ee8ccf1f4c33347c98fa2199a3d8c7c90ccd1eb63e786668ddb1f3433346098f62182234ac7ad0c11071637681c480331a5400c46938d260062347c68f00311a3634680189ebb03ac0318f5c9e4f042c0328f269f8306047e04fc381ee01340434f5180da3d427a2c6271e893b6e04e8eda883b027c20e40b7813202da10ac06d04290876036821c843301b410c421780da085a10dc06d0435090e04e8242894f18b425343e380de0f8a044c06b0111023e035808e8167026405940b18132)) (q (ReplayFast.packedGroup 6 0x317c035813f18ed352669c806b191134e66a48145029634e26a4cd490282365277fceff041d455606a80c70371454e10187fea22f0d0488ac32906d9219688b87e690bf445442f81e103ca21928a8cdc11e8d383611182211c19453e425914d9112080c456514b84461faa8a4c01b004e07e28a3c4e9083944463359110a28b1a9c3a483ef07a2002403d504d830a4132345c68b0415450e1ba83e907a145060de913f8502082a89ec4691fc33f843ae513b809a03dc044513988be0f8a89bc59b21bd44d6218913386fe1072898c0cb0a620d4a897c6470d0913b6276817c82db13640b6433983260a0c19c4e9183123a427a4c06503223d22896c35d06c60c7a895c0f9016144a62778e9aa24f09e41075125831e04ea207c50f081e40f2891c0f701151ca639485d8a2430efc02d8584a23f16ec30f511d8a561542851c3292145446e4c388f3023a274288cc06b036a057288bc80f023a209a88ad11510aa078443d511583d2078c420510580da085c01680dea01b1edc3c785769f8b0ca43374f5b8bce3bde32186829c1f11fc704c64d0c3d381e027808c9bf717e42fd91169a97121c27983cb097934d60cb90b2992b105c21e482f8aca08e42e2482b89fe146c26d482980b202da412c09f013a403240fc6271a952066424815382a6207a126c6431ded054e1268153107d20360f1857e82a7054c876424d849a206234fc5131a8d0936406824d0d3e1a6c417882b0a22325431a86210cbe351c41285031e9d204e0da83708d3f203434f88291026351c4124813992a188432f850910251a7e406824d105e142c27e82bb0c6a188432f809f013a3254414882b08ea17242ad869e9a5b1da424c424d901a093434d86210cbe20ac27f8c951027199c38f8d191066204c0f48f449a33027c04e8ffc992b027c04e85cf1ffa20ca126c153103218d4310865f0132027441485050982204c32887b70e2e1e847a28253049a34620a9c1531929347e1668cfb8e3e1f043284c959092203246bc099003a027401681f904d5234604c809d04d1225e2bc88578f261c6a424c32d1eb5210e15b82cc82a7054c40f46bd8c921af241bc511210d1ca63c18f4882a733ec0a98809005a091400e81f3106e03440168215018a007404e8dfb1086381c11187291929210e04e80d1005a08541ad8e0e906f078440947298b66022a0a9c153013a027c2e34153848a00b400e81f719f634d40a9883f0c420344067809d0ba61ca442188370f960d4c46b81e31c1120de122802d003a07dc0688215013a21240f18dfb1032179c10188369093225c31a82bb06121cb439282d70406179c4684843848a00b400e81f7065e210c068802d042a02747074729848a00b400e81f701a2085432f809d1092215c15d85cf0e520c2419788431a591ca627e86210e51343e31083310f9533ee04f809d19f617c42e34cfb9a6a19b406880cf19f60db4880835299f7091404c801d005a0d7467d83071a3e07cc6874fbb8a1606e267dc245003a00b467d4d1f8496091c68f4d4b8e323d1269acd4b1a69383e69688189a031edc38b8f4499f734040f98cfa9a03026404d824b048e34026a5c35506c2091400e802d03e6034410a8099013a2064404881303c233ec69683071a1f343c1248e0e9087210c0f081e910ad210e42181e310fd351e04f8099087534d604f809d1f7534b67048d9b05aa37ea3f4c4c3058f11d424d4153805a00ac16382fd02a600ac00e812701a600bc314847f0c7e42247e284b88d37027c04d850d2229054e17e82d902a6206216cc7e9102604744144153813e20a40a985010a0a20ac819882e82a700ac17e801d024e03440168215018a021c067809d0136207c3f4881310120aec16687150e3a1c843b481530d360b6462c8c5305aa051c630849b06a611d4882882a85b30aec0a281511a5a0b642fc849a8d37351462a8d2f05aa088c6a5835b1a8d054e15d8813059a1c7434d82fd0fd200ac00e8127018a021c04e809b03420d740a991191a6a052416a8d7482a7054c63082d518b144666968d3a9a6b31840a48d7c9a5b34d41838d2ca22f126c6e1c2cd1b831c7c3b54cfb8132027404d8cfb1b8209246e15115890213e2889c03b00f14446825826aa21f0bf4876510d8f5a1e4c2bb510b8ac6187a884c01d005a07e2883d0ff0ca53d6e04c809d1eb5441604f809b090e14c427d51038cbe1e82880c09f013a405a87fc69d0f8143f67518370a1f7027c04d8fb4a1f30b34875c71f21d543de01d807b1eb21eaa87ac32d055e0dc23e4c7c9093143ce2f085f2a1e3188432887b721df1e3c3d085fd0af143b631f8658a1d71f0432950e9851a073c10b50e79e2e04ca872c28721bd28de5278a3f072e28da871c1d503ae187a870c09504e23d2286fc1c7042d409e1be9026a1bb16241ea50db812e11343c650d9829204e286bc19b063605d286ac6370ced434e08090d1832e037a867c101219b066406f4e659cca0fd473650cb850a0964864c1c90485431e07e8fdaa18b014404447d58faa1ed27ffc05f1ffd430e211842119cd411682283d0a18333bc0a48cd4a17f05040a78db0a17b01bc25d50bb88be1a0a85cc0f919d942de01d8423014936de1fc83f51b6d42d602d812a9fcf01247f350b3813a0a3c06f46c587ee125c362807aa163041c0858cd68d8b) (ReplayFast.packedGroup 6 0xfbc6c74d4d80d635340358c6a9a9b0fb46344cd18e923ce475c8f3b001a3cda231c53f08c51e2630c86130971118e3c484630fda01ac6a68cce8d33024c34c478999a2118c0138dbf07e237dc3c486570f6e1efc38b878b0a96151c27e84ff1e1e076c72782d110e6425c4374f0f80da372475bcdbd1c4a05140c1803f1eb939e613f86f69bef36fc1f883eb19a2118c3f6806d004e3a046fb8e4f8b06413a6fbc85b1b9338941108e4a9b7f1fb46a6846300de3a0a6a6c4cb107534f638b82d099a3118c0378cd11b11334e28a908699a3118c1f88d8e9183060c6df48a587d6398a422c02900363f1a323c025003604b2231c06f00d6191c2318cb707f239a23ffcfd705451ff62c191488ff71b2c09944638ff60fe4231813d22aa22923fcc62b0cdd1fd60a28d3c8b4701bc6cb81411a99118e3fd83f507f2191c23383e500de00a400d884508c61fd42d183c71cfd1fd606b806f00d611fc668815d21223ada2d1c5a307ea0fe40378e7e8b470fe42c1806f00da01ac6dd8e491b16057471181071ed61a84365903506ba39e2231c3f507f2191c231846508ce1fb403788010fea195c3db87bd0f6a1efc3c7879d1d1a1e2c3fc85490b461ff44608e7e8b47334c3ff85a30ba6179c4018d9f8c6219d2669c6330aba163c2bd87eb84421faa2d1c06f00da19242b585a28ff3199427e850509fe1fdc3fc847f09560ee43fe85770ab615743ff85df191b105c2e148458ff60fd41fc864708c6119c1f287ed108a1f9a46cc2d504fe3cca422c06f0052006c0ab8e7f1bee23041e38845078923060378dbb030601b472480270ae6160c7118221007e3dac0de86a10d461b2c3778135027207b4006810b05aa09143e98dc91cf209e48528e4e908b231c1dc86490b711fee32384650fda01bc03587fb099612fc26685451176230c4008c8d0a2a055c84347fb8c8e01ac0378ccc8c8f0f9c1f783ed00d6191c66447e5804a006c09346bf86f6102233fc1891e3919f606a903e8c8f00a400d83e50cfe0f1c2c185a50c560f0c1f783ed08c6119c3f680d701aa01b40358cd118fe32a465d8c9f0c8e34e429e864d0a1e19bc1aa8cc305aa22644229161043e17c4659464780d601b46548c7f0ce2191c35f868122c223043f288d90cfa195c0c187bf0f16367a35fc06d00d632a40de8c7f00c2330c342818f05aa09fc2f88cb3043e1f84787467f87de0fb4231846700d6334465d90bf1ff519f6036806b19520184669916105021afa323c06d00d632a463f86470cfa190c33f91610ff6330a85fc645118d3fee036806b195231fc31680d701aa009400d8d390a7a1934848850d0cde049c09e815719223fec1aa8cc29ff7018416a827f0fc63cca7bdc7b71cbf1c5c1654de1814a3fec0904dd590aa32da6cfc5050a9135fe00b80071ef520362e7880c911b04ac0dc888c9a930fbc1fa8d7e98bf31941f38c62911b01ac62f484f911a213a42ac3ef07ea397a420c6a11e460f423fdc2d511311fb66ea88550fda1fcc2d888408fdb3bb442a87fb0b6a16bc4208d490fd9210685f88410ff601b400d802721da07e46cf8de11c0a0d9c1128e2e9b3f08841118d9f06ce384a85fcdd510953a1608e849e9083375442a87fb21da18fc035802500363a143f58841118e04ac427811d18d53a16776806d00d632a463f801b004e45a40fc8c9f043e32cc1ad8cc305aa219c0f288929bab215403587fb217e01bc1f290ed0c7e3754776806f00da0fbc7428dbb1c920d748ac8e7900ee0b544224dd58052006c66683e7199216c46ea4e8580de01b41f788a522b23922668c06f00d633441f78e84914b01bc1f78dbb028a37da42ac7fb217e18fc46390ed05f6229442785b110aa212c037806b0052006c1f28399078e33241f78e7e914b01bc036801b004e22948a683ef1c9216c411081f91c454536036806b0036009c65485b103f2327c2d59166914b16c4036801b004e07e48a68e050b6e21a40f288aa8ff7443c31f8eed0ff6456c452516f8b5622b2823c5b1078d38b61ba90469c0338041128e2ca2db01bc036806b07da0fe4652516b80de12e2425c5b7109545362d585b7229945a62d385b52299459e8b381e51126080c467516790ce080c4405165843e0884659516390ae0b2a8b0c06f00d6334c2c48ccca2bf3da41514dd5918e0f1a69cc0d701aa01bc69c853c9b3f01ac6cf8c9f028a37528aec223029e355263acc75028631728adc63f118d3786036806b1952369c0a28de0a17f18fc876806d00d6009400d82fd217e1fec6548da70b621fb40a08d75118e04aa3f6c7ed0fd601b400d802703f21ff40f28e048ff7009400d88c70256455c3fd87f7097e16dc3f9515780da01ac8ab8c71029e34ca8abc06d00d605240a18c58a17f18fc87682f905fa42fc45288c780de22a623f84b8914b231c2d788a50ff61fdc25f87f2914b229426384c31151229645f84cd1149231e6a49157118e130c446c8c104062232463c8910406231a8abc8530986213a85fc06b199e43b48ab82f905fa01bc012801b0c7e12e423f812b1a7a42fc8acc5ab1a9142fe0a58d9906ce42fc1118841023a213a8abc2f905fa0354063806f004a006c2d58d490282051431f84b908fe04ac0dc8d4ea2a71cec1cf4d498fd6454c3f74d39890e12e263bccbb028e31da62fcd391a92))) (q (q (ReplayFast.packedGroup 6 0x8a484e878f0df54106018801f03f13e367c6800300224112806c3c719a60f127fcc2df04313f960e382189faf00441e84fbb8c3a0bc26bfcf1700f50a7e123829e8d1735fc3454f6b88c2067c340853c838307048934f55890e14c42594efd80b604b275bc64d05e128d61ce8399146913b608a84ec9cb70fe42a2846e8da31b4409c4e59837a09fc1044e0181ee41026fbc66d047609aa6fac2591bdf160c0e481f6825f06740974deb8c3e0e042b680368fff18c43ff440986ee10842044ddd86a60ca41924dd38b2a44e265bce01044632da6dfc56f082a170a6ddcdbb1b7e25840f289709b7f07840f189869b7725244ad81e9129536e67dd81769b2f008c0934d8b847a09926a6c6130c1a186477a8d2b850e085a12dc25b1a1701640584c8187e6109c02280e9088a0dd48a187451e721cec3ae839f098611a25f9c375088a40b435888c99e720f42461c0530806022245fc5cd0aed216e319855d201a194a429c55d0ca61edc3c787af0cc215da0f6c589227d01860f6806110a60fc41f78dbc90a701ac63f83ed18f9211628a84aa9003140423a84988fff3bf433a47ed823220da3efc4ef02ed191e0c187de8a9707cc2c24463834a060c0838f54834703940d1406188c604642a5911907ca152c0f6806107de0fc41f58e81229a118c6a685590c8e0d9c72e464780da392c0a0914a8a9707b42a5806107e2118c0a083ef1a9a046403587ed100205740368e4b06ce3974111885a8a97118c03081ed07de0fac1f8811907ca01bc74084bb0a321fac42286470cae1efc3c5854a8fd701bc25d80d701aa1ffa323c06d1c962114323454b80da392c71282211d6e152a3f1cff90d9901860f68463023201ac03083ed07d2331c3f583e501ae03540378029003612ec3f183c30fff424485f853c8fd707b403083e907da01ac663846302320f943f5883b0052006c41b90468fd7018423181430232131441b91190fed1f8e66987ed117e12fc26288c880c31fac0358463023201846df47df81e23c6a030cd4d03da118c08387eb00d6333c222806d00d632a4030836706ba32cc661827301ea0b540c78f310fbe0bdc3f147eb80d607b43f58cc907ce333a3f5c06b08c604fc648813d01aa031c3f581b88ffb185430e82f48fd70f942318d4d00d604fc6488bb1229a230a346c1830cfb041c79b45a3830e06921c9c1911e6d07b633e806f0fd60e4c33e806f06ce07b472d83f91cb107b62d184630cfa03b4346814103da37dc11182731d2e1aa438987fe8ddf42441e141ed8d1a0504076803d07ca01bc6fb82231d2e1a8c35786ef0ffa362c0f68d2907f234aa0f6c1bd0052006c052824f083e07b42b983c48d1b01bc6dd83f91b71168e33e806f0b460fe41fb8e7c8b4739fc1fa8e82872719f4231806f190237ac4298de5072642940378bf3204610d46fa439380de365c083806d1bba04642d1803d07ca0184014801b1a1602440718fd70d62028c0528245083e31ec6e98f6b037a1a8c3468f11072604846f7849107853f5e0378d0b01c6365c083806d1bba04642d1803d07ca3cf43638f6b0242374c24888451beb37bc1fa8df490a7118c64088530cf91ffe063801b0ffd214e0378d97020e04642d1806d1bba3a5c35186ef1e221abc01e8121092237d4036806f1bba088c07683e5018e00a400d83f510a621141e183c71ba6107c2b981bd014a07b47eb8d0a9c23143c21d4cb784423842640c67d08c6052c08c806b1b7d31ee00d8fe48cfb01ac03784630cfa32da361c04301ca029233ec06f00d63334035806f07ca03540638029003619f424884bf092e131466283c30d8631ec28981b905fa232263dc06b00de2eac461c3630cdd19f6035806f18f6050c08c88c30cfa313c063801b0166334c41346c380d601bc63d8143023236fa33ec06b00de31ec083867d19020624361917c918701bc84884bb0a461fb445fc8bf0996230a8bec04302410c4606a8025062205d28a6c029003614448a64de1808603946f0517b8c3212aa8bcc515095912f632484bca2ef1f0432b51758d821d8c2365173837a08228b8c71f05a145b630b84bc88c7118c8b4c5192179456677782cca2ab03b4111827322931e3478d86a1000a01e26a6c06f22921fae3f583f107de39b23f5ce6907f2399a231c3e51a9a118c8b487eb07de0fac1f8915922aa3a028acd1690fd60fc41f78d4d08c645647365161838207f2727c5cf03d20b4442bc8570afd1fae6a6846322d20f9403780271bee45841fb83f91cfa399c6dc91551c9e05242ac8e2102ae1faa8b0c06f07ca39a474183f522c239fa378c2790de13c561108f14a2d3118c6a683e500de01ac8a49169199a332c1f99161198945a68a4806b07ca45a466783e722c233228b4d14900d60f941f683e922c2331a8b3c7d51e9545868aa91598ab2055c3f251558052006c251914d8a260f0a8a4c06f00d632dc65d83ed19714296063801b016540fe23f90989ff7051c7e3c18303513c76875884291970af419042c78a020b1a448ccfb1e8d214e6f783ef1be1191e4298e2488c73534231864690ef1454814446388c61fb446490bf118e21dc465864d1e962244787c7b70e2e210a6fbc06f00da39248b68e469b17388c1fc8e209a9b3534037806b18ca36241fc8d8a9b7f05743f348538442214a6a6cd4d07e2) (ReplayFast.packedGroup 6 0x1bc1e48404a44307a49105279922613445694909a4f213142648908a4f32a54268890a90af215c165524783d2491a1a6c34d049917ae1ce85eaa4ef14ac7ad51f586824082385d1f514e1095e385825696971d4c3ad45eb87322d2a1a7c34f0bd61a12939c2b724e549d676e8370a4e7129c08c8eb0a2c7458c2bc523b875212aa3c8c5cf0f2141f63db87b50ef23a3483e84dc8fab1ed43df8e8d0f163bc42a4832f034248ea3cbc6310fa91e4631181e90dda1e4476f82d1059604643028797095549c607a846aa403370424e476783d2480453e449b898604743768eb10ece126a937c1411b611e5e1c8857c8cb31ae43a9840885f70bec32c46798c6e19e2385c70b0f2d23f60f188fc8b1b080c2c6526d81fa023a935c4b70972117429e5269856e1fa2933c4cd16a149962638ad687b312241ec838ea30318848c0478789fe1e1c26d52638912187a772cee51001370e303924c8fd304746e187e8a4970adc0f0924aa4c30adc7584dfb899237ea92fc2f705dd442e3229252a0eb13141ca907510013b5676a8650a0c7008401a83c2a0b718ac88545fba0c61c7c16586010bf6416a5accb59125d497626084c5099224a28bfc6350c662c925acc4c3098e2d625becb7d09962d4a591cb2f097e2c6a56dc2b70c6a0b5a4a2c94515b62bfc25f8af2928b25148bf84cb15a5251656b84c515d924f659184c5162d24be4a2892f097e24f23f9c0610fe5496e92a831e966718c431a863316652b8628384ff15c149661908323013a495292bc09b013a0c8a8dbc47f236d495616182c5006d07662b481d89d63189c75850638f82418a929c3410d0d49463188d1ea49f18ac16185690c3d49360f082caa497397c3ec524983c247626f5c037058637aa923cf4b248b3a543db86051cbd458e2fd9162a487196c31885cd1e9d49068cf8656a47f04648435127a24e424284ac5cf212948f60f481e51405425e2869096a4770bfc1b5509583d242522b6c64b0ada187a91cc515094948de0f481e5140d48d64f384ff13bd48ce571850315ed3d363108f4ca463261427f8982a45f18b428a8fc4a45b11942a34f4f8c423d3a915c62120b548a630d831ea44f143424084a521220dfc02e83c4a44b18c431989f2a447078452f5221912e0b4290fcf7b133148764e4850713cd486e4f185071389486631a8f4ea42f2614283897ea42b1434240805f00b612aa83ecef102ca41f284ac6272129484e06d8176a42307a490249cd939a13fc4e74d2d8b9e1e823cacd2d0f292da6280850916d1483e280850915c148361af8556a417017c1e35209873a423a4ecc5010a0a27626fdc11d1bf5481e2898550a40b07845275203856e36ec165520183ca28228ffc0211ea147f62828996a3f715743198e94a3f30adc31d8694a3ef130457e51f583c6284a8f9c4c523e313044db51ef8c960bc28f6c4872115442e326910a8f9318943e451eb823a23a27bdcf7b0ca947a62828984a3cf04a45e051e58c920f7425951e3912e47628f0c63d0d05477e3198652a3bb0a648edc5d30be5476615b82caa3af45c4333438d806a008c1c65095a12a199a2a5c329057a0cec190438d871a0dfc2a551d58b0a474e2d983c29387270c4e08507139d270e28485051385474602b80b2a39b0adc8e651cf8f2a1e5c38f8769239e0b3a8c1c4c11bf737ec8c151cf8c0e12728e6c1db0595472e22d85f2a393079484e51c78b9a216a8e2cec5063e066c0bb4eb39d6615e27bdc2b71ef5470e89f881c99fb024c048883521d2162467e51c18c92187a8dfcf47059a0adc58751bda33e19428ddc51507721292495c92b16ae13444a0492b8996133c49551b98a923b4c32851b78c8a187a8dac32d232540c68188552915f018445751b38c42189c44147878ef21e1a8d8c033004604aa8d7c489006d46b630382caa35718d432951a99f1e17ca8d3c1b50aa946967a38eef1e95463e8c787daa30719443db87170eca460a24dc6070935462632d9188a3471edc32b51a1823a23e28cfcd3d0f6d467630c861309651dde23a882b0c621dda8cdc037058a4666245861ea32f146c8b35195804607e23bbc7770ca5464e314866ea0bb3b4c32b4ee1a0ba3b847a251919f1e09b23eac7d50ca13c3e7878654a31f1ee47a5518d832a037a8c5c2af0be546263d087b71e953cce0328f3291e30474478486980c221a28c3c4bf098226f28c2c4bf09822d72410c06110412fe6086812c97ef2fdc2a0854517f1460e24d86070599460632d863120b53d367a686569893100425d4bf797ee150c624517f897e130456d491d8982130c48e513d81de44f2747c6391d1d396e0778e5aa28b03bc8a2514d890e41e28a5c0f5054d3e560758f948d2f03bc34b4db9832a36e23f4c5010fd105b60c6816c992b143c64a4e0f8c5a383a86ec45321b93fce0748ff2a1a70a24869507789fe41da118c27b04611f3e07987ce8a43064c29047cb8c421f2a7fcc1d11ff137d602f8df48813110c20447df833a1f7a12dc0fb04b51fae41b87ea8f7703dc3dd47c380ca1f0a3a3c0ff0e8d1eae07187aa9d9b0ca476644ed833a13b26a6c5931a99448e0269122a077067481d468b8b121a2a89fc093012a4172897c4610522037a893c11905a144660e38214a17f0d1c89750a583c6173c84e5047850e086a37dc1e30b9e)) (q (ReplayFast.packedGroup 6 0x262a97dc50b02ed4be6336826894d72a4453581e513f54bde23f9078a5eb20dc28892f380ba1292184c33105760c22978c56b252d3b1e12780e71d8d4bbe2ef9048841b09fc106468b88a61a2a976c0e300f94bae0c280f30d81281e5318a1b03d2281a582c1e103c62c12974d2e9158a078454352e983ca078c53452cd807e4b32973c03f00f531de63b8151028a36ca972c031024d028e01d80a2a5c749fc09352e180ba049a96fd0e304854b7622c84ef22654b6e22c9132a5b3073c7d452d78a3a041496ac4d702ed0e0e1c183c4a5a7438c76d52d184ea3c7a967c5930c3d4b361128078a5971a9c3b984d2a58f00ec03d52c1803e4b02961c19d02e93c2e04a809319fd276613b8f0b13b14b0601983c49f2f060c7cb52a5830649cc7cbcf97026549ce09f8ce28e831d0435a525181e61f1a922c99712b2080c4f251b3839e0a3410a41fd8022005c0fe516388fe12da804c3ed2011151e22a84490a8d1a4e16d88dd00ca1a4a8acc4170dc913d6285852709e943c614a821aa17b42f42fb9162a17b49143294f7781da457c03e4f57888611aa6bfc62321e217dc2fa8eb291bb0b5c16d818f1e6d236e32286830a62234e22c841c9177187430b84b68c1318242c548b7a396178c2e148b383560d141b747058ba6462a181c48b0971070e18181c30e0a3d5a457c32d055e0db2456c05f1c1522ae0318f76914f166c81348a3807a0424075816b254a01ea44dc4452285222e04e828d01bd2226225837b07a1075e12181d70b851b1601e86c490f70d64337486b832204ea434c37507d21f0e24b839e8d5b1b0c35687c290c315942e2485b8bc21712401c0ed00f91fde07587c3007a35fa3f8c6a700f51fbe15c92508fd7141c3d047d5880e170a06bc2bb05ad00a631f87d50052220c31f864d11360adc416864511ba196c06b80d5115e402c85e87eb117614f408c8507212e0ed446985cd1d6100a63ea86450c92193430a882d01ae03543f780610052236c44c88ad0cb6402c85e88b70a7a141c84b850d076a233c2e692728053185432486450faa1fbc01492390faa18fc32486450fde46cc03087f1116620b430588a30a0e1fdc430832d231619bc2e9850d231e146c45347f78ba24622014c0610c8a1fc4459865b0c9a2224416860b0c2a1fdc4518507005249cc25187ea8053228c014801b078a031c2e88861065a02cc2c1928e8fef0e4403083b90a2a22ac42d85cf1d8621823f8c6450c9a035c06a900b217a1fac29e8119212e0e441da87f1056e45648ef47f19116471c44947ef81ae035444090bd0a7a425c1c8886920160ed443591c710f51f5641692c1258642f428c86450c9a18fc31792c70fde1fdc401850509821e5c32883310fe20ca43ea52c7a58e01ac012801b259304b40ae52c7a17a068428c862f258b209c8dcc505098246e2961c82d25820354063806b004a006c09e84cf025606e43fa52c18c7e20ea7aac64500de3d5295fc61b0c260bc2830c32b20c1452e8bd8584a28b187425c506b888a45124ecc27722951a3609f868c939b27644e64d8b8656362a59fc50b20d5190632d8b3e85f7190417d47d785061f5a429c62310a5236603388d89e6301947984cd180ca33428aec22122b94af61fa804100f54aee37a86a700f2001c1055045828a45141f78eb9026a00540029044a573024c33f52b780a23baa696c6231a5943be31190eea56b140c37650678a2244722f4c5e920cd4ace14590ce86930d2c1a480dea563146c3d252af80a60232956c099013e10f2955c4b9250e12da8aacb7b22a94aa6171861ea467185430b811695c32b8491952a78c9a12e2952c6db0d452c8e23a849c927b24f45914d4f8ad2353a951c5650b09498e3269262a54307cc0e38eb6a41f179494e85f2a0d7148c8354aeba41e2bac2818ade967f197432f8b3ea52f177c2e251998c924662726c09b013a0c92705c09f252d34860cf83209a37346c7268d210496384a68dce0b048e093c68d4e0b9a2209247054dc99b920fea94fcb7b1c13121c7044fb79f6e13da94ec2850516171294dc28504854a662f8907e9fe701147f950538062414a94bc37f006d4a561bf91cb0839366620e84590975353e010803523a91fd66cc8d4f0fea31aa949c5db0e6a1cca948cf37001a1e32947c2af04d936669468c7f02963662946c13f028232421c5c38b08392c6e22f84ba927b24f42658b1a94871744521528b9d6e0bbc944c293042d4a1e22e83e2a50b159483f85c903923e32941c413086d23fe18388fe96372c4c58b84c1163529262e88a48a50328f452984bf14c136d66da8d7c9c1b192c5bd861e99573e3483f4c979956325c7068dfea4cf07847a24a5594aa200452e51558c9a46627c6c5c90bca090a54aca9909822a525bdc2bf16f52a7654e8ab5097e2ab2655cf8d19552dee1608036969b0a5410b49299252249c2678b4c92531324260892896b3019c8aa454d8a0e11942a6492f96b224bc9338b7a9f1b089410f8ca09723193424582c10c3d2df628c918e96c32d847c68b7c96472c8c5934b6196c22e1425f8b909f1b13142608b5a9b6b36d40a08cc2995738ac7068caa8fb701a47c647258e4a1f6a93fc10f0222187a1c7c489071d49f66808f4a8f0f146c3c34b8d94c2080c5c6518fa31e367a807c33d201d49ee00d802900d6) (ReplayFast.packedGroup 6 0x3c6c6688e97802a0f4272fc1ad0aad393647a89d3023a2622613d1a11319306e30f83170b912fd6282895497df14f406780de97db044c0ba4be981fe2f76029808a97b303fc0474bd7885e138c96d4bd388fe47025e8c51507724ab2067c0d3019e027c04d8fb69777092c1248d5497730ca47264bb7868e40825cacf3911112d9e04f809d0b912bee79c83d28647027404d832906452ac624384fa934b07948cf8f4a928714541dc917b210924ee4d48505134924ce019848d0dca4b0c279492d93aa14144f349258cca4c1a491c50513a1247601b817324b10b162b28033047a0b148328ffd1d8a116c0b9841c923708f41958d8b122b09ac07d80b292173d643d5430581fa4312164c6110cd6027404c8e4d04d2054a0ddc6110cd600b404e801d013239348888152808f45ac16481190c16183c1828047092a0582023c04706ce06ea3f1c78f1cbe18142bd41bb860a182c30781bb0dff0f6c25c42318b9a42f20ddc0470592056c182813d0c16183c98f84b9096e0ff42f981bb264e2e6424b8049020e08c45d387e30cf908c65d785190cd218a4316832f052e1a0482a8b95087e109c5b2916716cd06ee182860f0c1612e41ee85f307fa011c98f8915059204f401e891f00f61a8437f86cb1246242c16981bb05c20a5c82a891d0cd210fc3168be317ae2f7c5db8223092e109c51f41bb808e0b2409e860b0c2219ac17a829521d2085c86f9055063e00c40dd8175123619f45ec8bd5176e2f44125823092372f747e48be89217011c164813d21e20d7448d890a9247011c164813d17b619f41ae8c26923f03bc0768c2c92371a8435486cb0e2619f45f18bd717b603bc1118f6c9217309c60d80ed04463a5c13986a4860b2454485862d060a26ca48ac2c9008e0f940308629121618b44a2931f0c16183c25b84b908ba245431585b90b36246c1fc8c2307ca0b2402380610c52242c3168945263e182c30784b70972117448a891b07f20bdc1ae8367127a0c1448f822314a6132c526491f984e0b545f1491d820e04da48dc60f0c16242c31484b90c5616e42cd80470592056c5cc8ba102b618a431682f706ba24f416a8ba6922b0464335816101fa448c477808b180200740298c31092e464416c490f8c6a43ac8ec490b808e06d4164490988624142481ca1715f6078c53a4901a47a488c55844938c0a0b2a023c2c90232011c0ae42d9892618ac31682d91401124e315862d2421011e023860b0c1e124c24ac4010971124e3348559060b18a48c389e7098a26da023c6690c56182c314862d0c1e0c1402384b90802448c2dc8bb90b362fb4249903717e22fd421f83f3084e2d0a249cbb903b619ac3168bef04da093c10f8a00808f4cdc18284950a8a2f8c02382c9027a041c3f1868c860b0b2409e8493060a2f54083868d0d9a1b5478887751202448c8be8bba92030f94269854518150c16315805103f207240fa83050f7523be315805103f207240fa866b22463a8c13447bb8c16183c25c44938c56182c3078beb03ea01440fc81c909720c1633584010e8e448c13442d983ca2aa2164c2c9028605345e982c9060a13248b584cf05b219ac3dd8fc3218e03f42498495263e4c7406e919110a718ac6dd44958c5618b45bc8a4d03ca2bb2249c0fd011e124c24a47bb8592053c0a18b98892b021c8638053180d124e7e190c7177610046058c8118110c1698b931a85930b2431488f6859318ac308866b0c5218b41648913123a246448b849709261254262932f1222247c99986310a32148c48a85ad12363d2c8b388530f6e41f43bc890f060a1372164d33511de18b448181e50cd20b241c88901127616b4493839707ee0fcc499843f0f762eba480c60d0c2219ac316863323be47ec79787b50b9e0ae4746890b124a419411e85d30bc20c7c49f832f21a90b26316890303ca240449d86330592181c79749018c5a240c30685ad124e132c49b932f127e4c4492389251286242a477c4c50926125c99a860d0c5a23bc998890105924c44923892d124624244a1c23d252d23be99a88ef0926125c16485ad128523be24a8493266a1844335932f2666146429188df11f223bc9888f4b20fa239a99bc6690ab14cd6315862d22354cce3348550a66318b4494932f1261423e2e7908ea65f19a488e532d847a428a164c55d0c66194c42987b705921e3c2bd531d8cd24c7406f53178c52132498b532b87ee0fe461e420b84e6082a361c6af0d854ca679187389d3f3a7c444532787fa2ea233ec18f0cf94c9607792bca03314e480c5185970246145c45323898a4c8a5abcb57230a2d3a991c4cb16f14c86315862d1f614c7e305860f033212da98ec5290aa14c6e314862d13a9250e26084c912854c664ea9317823a262a16cc62d05b145ae305860f22d521a6024886893b303d44ec53158c960bd2989c56b0b894c460f2927c8b1b18ec2c6530f821a1f7a7fac2b91fe94c36372930b825e13ca847c1e9217941c68479070a61332741f88e20a5e74bcc843530783ca42f272bc3f51cad45568aa8036a5671184959453b8c8a14ec34350ff866218d406b90ff1e9534860ce8d20a60b121c1c540d78406035a981c0ed01e203d464741a78a86069a827c1c7209d4b36966822522bd491e31885cf248d4c0623f92a6a5ff18b4286866e9b3f146c6cf52fd8c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x33cc67483d30e93051c67743d381923a8467382d30e023364676845306ea03cc1f3936d07a633943a4819b033e3ae4858886b19e13e0e06480d9042e086c010803505a6021c09e8dec9e67114c6794ded8e02336475090a719de339c6748ced22f63aec44d407582fe0364626807521be085c874821b1e66337c1698cf3012a09f466a8ce305c237b46768cd926b603bc0ca90b11e6101d666a859719e6166c6748453189a01d406c8215038e336c6268ce3044a33841b3835b1bda336203acce919e6161c0bf82d302721b543a683d507ae01d400880151e620a0c13e933319c923fe06c8fa8853f31340bf81c719b600fc799829f19ca065c0cd8cd919aa42c40758f82853f31340e38f33039e337c0e8832f053e33640ca8cd7064e23fa14fc1cf19be31340e38f3319b600fc07580790d521c4c14f935c9e67336c112935c8fa70b4c8d98cdf04fa025406c8215038e336c010821b02fe03243e9808b1d4a0f9467484531c5b3a8c0798cec8fa731343e9845326c537b662680eb19ca05fc06c80631c5a0b4c88c91b30436336c66f859b0b2e33a46798453269e3cf46f692e69c5b31340758ce501b22ed47168cdb044a33842f88cf305064db4674859b042e43a466f8d95012a33c422a8f32a6db05fc141845319a23ccc04a936b8022337c1eb858721d138b662680eb01b2071c89b90df19d2161c2cb8cf308a638b48578ce69dcf3b9c66b5369a366025466f536785a608529b2c0ef11554d8e2cd8ce89cf309f4679827119c2165c73c5333a666337a7bcc5871ef14d868d98cdea67f46843b186d4a287110c1bb840a911711143ae8f3922851c0699f8ce90e0233cc445935ca6bf1114676488b9116335299fc401267d4d762f88ce0a67f03f499f50e199e6112407a858704de3354032818f1ff633741468cdf263a43827fdc18f00ca0b5477f8f3b0d221bcc009820e9dff00340078efe854709c412382a29cf303fc626810119b233b407080cb1cf233747fd935b042d3d9e78b8f669ff7038407f8c4d0202336473c8cdd01964d746748ffb042d4d760808cd901fe313467680e120893fee07080ff189a33b40808cd9006a051406683e307ca33bc97385450d4e1ba47fd535b976a11142238ce91b2a33c273cc1450306088473c8ce326b30d6c67252cd828a33527afc271048e4b323e3c4471ebd13b603784ec8daf338c7948cda89db0c6c276819f176a1f1c67584ef096205f42e086d68f8f11740cf90b319de03840328443012e3e7437481470f8d4d5e0288cdb043e338467180ff011e056c66c806700a6339c0118dd319e60a046768cd50306023c09e8cef01e64d5c1f98545089233ac22b83cb0c924ae466b929108d2107c8949305096d4a463ae87590d9e4a429abc443012e03cc2008ea10116339c86180231ba633cc8538cdd00ce0a046778cd50a8a0fcc0c18e9ca14f10042cd90a707c54d5600e809f018a33ac0458ced08024d34674535380d603fc06f5351830a09d43c6534f812a09ec79d50ad870242b29a6d33901e62e543ae91a119dd4d2e2f88cf2a5b309bc138827304ee337c66e92d919e54d2613980f508c2116c6788ceb012e11140349347a672222479c8f3b268b064466a533d99c2089407a827721d20a8c1238cdea15303f485c8c4d2672089401f93409f370d6c6714f99889233ca752cf99019a100401a859b07c5222e4458cdd04e603f47508cef19ce338c7cd8cdb037a087c676889b0e963c3410482d5199f0d74672488b8e0233cc14a8597042e00847524701a686338499e80fd010e03f44618ce708a601ac0288cdb199e33740478cef07ca450c67687451e7203d4380875d08d611bc6c6854119e2066422c888b2152337a667c21f199e16243a58f0d22814d0e1b38ce2a68303bc03e533f811e4cf60ad8ce29d4b3a94671533b81ea11ba99cc3ed19dd1e8e77a8cdd01ea1e8c79c878308a601a499b858721d2437c66f8293255a438299bc3ef266b114c1ea51ffa3fe022a999d1b326630b84671532f87fe2f728b0c09522c14c9e10f8cdb19da3bd62c4845301ea4c846268ce31f3633bc66c91a107da3bd43ae532181ea0a04111868b87de1a2a98fc18319a94c763c185d8a6371e0c3b0531799b2040c0c28ead19c91bde66a90c10ded497692e92ad99ca4a5e0c78cd4a4bb2ed443d5259844a336a77acf3907a93a0667783ed19d937b61f88cee999f16241ba845307ad33261fe8dd2926f17a42f9492f925e33241f78e80925f0f9c1f58cce925324bc494925d09a2132c49b4aa58b9e17345524b798992133c5bc4d95895e12c477a4c899bda32240a48d94a47b19545984d9d8aba163a697c149029e05446974cf5890e12da639c4471f91316e62d814318e5092e67a824b048e33e267accf504923672911c8e112d604744b05211a186360a6c6d2111b1a10946765211884e10846754fe181de3f8483e51c18a663a6a346c6cf0d192f1e5e38c36a34311142a283ed08dd464601183e2a30f30340238bc0a2fb11247e4517b830604e287bc0e321ed45ae97885b8a2cf0ddc888c42120fa43ae3ad90d58ea6102a863c05d0259431602a812ca0fb10847ab501d87ea311a7e4c0ef20392f1e0238bc694c307945304f6d82ae3db27dbcbb11edb011c5cb45a38dd2168a797cf5308d53b1602c93209d47) (ReplayFast.packedGroup 6 0xac03a8bb501be4d4c0708101189a33640a2818302663cc475c809300061a9c66b807b022604541e945a1a2f633cc2cf82168b3b02e408280310d220b4c10c440d88020f8a1e9c3e50b310ab61008cec82db16742d0861e822f2ed432492ce817302e41378031042a02e408b8cf305060f4a08bc0b904de00c47d440b999ba09e466f827f19ca02e418d80330056009400f92550916045a05cccdd04e6338403a802b04de02e413f8ce5004a037c13c8cdf00620ab476d40b999ba33b41398ce104fe33941408cf3017209bc082807508c233c498f816d06a60d7c1698cd906b6150c9528cd482db0a04679845b19d6117c674837b08c233c413c8cdf04fe3394060810506020c6c66b84d902da1b843aa840ca63f0a042f78cf2a62f1a0c30985c2a5af0f942a084470ec64cea639c54118e547060318541088e08043c687590fa23a0420f8e9b09ae030a0e9c1d3039e1712875c44919d63634740837721d545f60c387c6a2f711246765131831e3cf40328201269e337c350800d0f1a09fc66e859721d13d9e0c78145206a3d9c86cc201048e01ea81ac18f00ca08040018009000a00fc0998cdb0daa1b3c872874d0b0e1ec4674859f19e6404622482831e75401e0338cdf012a1a84956878c9f07088c4014f1799d20f94677888b0f9d2bee6738ce906ea1114034809f07ca080403a84590be233cc78b8cd9080a01ac07f93531f163e441448cdd19be33942c4818515f64d3a78bc7010809226e3c2874d19ce3c5c44d8ce89e2f0f942a282011e2e33c422381871ef311a420f8f2787aa3a6a78bcce70a8a100478b8c4d19e601040a8917c9e2f0f942a281a10402117c0378299080216548138c4d19ce054495e86a70d561ba43b18e81013e4c5c0d44e81840233ac6c6844308d11d1e22f807505164d4c00e87468cff051c0338097030e111c2a2820100ea09cc360867f1e361e1496b8cd687ab135c28e41ed99ba06f467481ed0df21d3422985891d020f52773c0eb02a201ea35dd34507de0804229806904fa02547ce86c11d721d3477386bb0b12337482382d319aa3a5c43546bb812a09f4229806904021aea773c06904021b043a68f7899a333441e8420d841a2286011874719c24b643808cd901e20e14675809706fa339c67684391b1a110c677854507e611a44508759263e1e32106d287041a166c66e4e2d80ea09bc13b8ee6841b117466a84af250e161c3808cd900d601d45da8ced1c5a08042c885950b3233cc14092b91ff6083466b8ce526ae026c18c811301163834898817c9dcf4d4c670420da50e161c66a8183041a339410091612572337c2768cd69c5b33b42248e2c8da3020417f420d85aa1b441064e2d9ba633ca366c7010e92336203ac6cd189a01d41f28ced019233bc5ee83f319cd1b3603a8ced048f0fe467741d1a57a339a03accef00ea337467681d1088e33c40cf8ce519aa066466c819d2162091c674844319d608042a28147206a1b543b18471083e47020e8cced02fe1b3466c81d119ca066c0cf8cd5216233c43a48f370daa37b63b187ce83a333b410081d119aa01d466e8ced04021f5e13f8ffa8d9b33b4100807519ba05fc3808195032e313466a8cd721623394049827f05aa43047984387a6963382100c0ef01e61b320e8c587048e33a40e88c4d08021c0466c824719d233b403a8cdd01b603241f183cb00460df41c38ceb0872022404b90c3027a335446c8ce50336067c66b84fb19e213645a241d18fae01d466e827f040e08046728ded1c5a07423ebc587048e33a406d87d7204e339a3ebd0c119da01d466e806702fe010495e87d70d42080c365878d001a04cc66a47d387ce401a123ccd519de33b4222807519ba091c66c8701032a065c6268cd719ca03bc3e6424799da03cc99f814700ea33748bd82470fa53a9609e808e9c5b3c5c03f4ded832e23fe9668cd88faf430403a8cdd00ce05fc795809319ae066c37b8ce48fa70b5467246db81e203b4366ccd90e023132123c17f03361b6c66a41d1832e066c66c8ee719a903662238cec80eb01d466a81d119e60364626824721821f4c3eb40d999aa1c0466c874901b10f4e9988ce481b338b416981d119e6335406480d90d9a33a41e98587042e00d46f646cd81b23a9414fc59b042d091e66a807502fe036462690c10fae03ac67790d91d721a9c03f807907e200fc674913719b5074647f80c900420744366808683a307446268cd5034205140ae829e83a3071c0e78cdf03a201d466c8195032e335c1938ce5060e17c466f8cdb19c2099c12389fa8faf33640cb8ce5033233c40ca8cd701b23e0c10b821511fe161c1698cf31e4e1b4c3c187d69f0733640cb8ce5032a335c03a81d1039e3e0c66f46dba1623cda366ce2d0e022ed40af82df05ca1b3481590a68d9b1c040af813d19aa38b41698cd922f61b3436d84bb19d238b4170819d216240440e790e911fe161c1e98cf2a023067466b8ce52022337a716c07501b208548d981d119be38b40cf819d19ca335c7c1c327060e253a716c0d9042a3a9425d407599aa38b47c18c4d218201d2716c0c901b208540108e2d027a021c999d0c1189938b606c821b0b36036410d859719d2036410a8021019201d404591b319be02540bf8cf308a609f41f287011c5a33627c1cf830b0e1c0466c85970b36)) (q (ReplayFast.packedGroup 6 0x51c1f682e900223a8a0e9c20d19c24b6467682010e02336466a818300ca11240e98ce919de051c94891a085d3051c1f684bc83a733b422485d3041a338496c82010e02336466a81830802338c0e98cdd0712025404b809319be33ac66b83cb0b0e3bfc7fd8ce509da0b4c1744389880233541c48cf107a633ba1c4cced0402112466a8065041a338496c870119b2060c36087850ba6338c0e98cdd0a8645d420f83891e4e33aa1c4c20d19c233b466a870119b219fc67741d3976a166c8538ff903a60e249318218841b1c0466c93550b3a0834679459d99da1c0466c80750e8e1674674934d19d5083681b8ce701fe1c0466c935519da1bdc0458ea5004633bc2a283f30d2233a410690a70aae1682348cced19de0fcc22482010e02336466a8183079a4d341ba8cd10d2212ea37bd03719ce33b43808cd9080233a478b934d19e22bec675469199d6116471645a194724d5c66e459d88b60a2c9a944bd83063342206c44507ce3f620f6cce919ba103466d934903da33ca206c27300d208042208ef519e6116c2308ceb19e2025c9a343d799e6116c675846119e24ce41bd809700d2080422081cf19be09c49a28f20855b0ab422f82f383a60a7a156c2ad00ea4412142c07508ba0a1414382ad22090a1622e8bb519c2365466a90c1050a1a843658219042e0b4c1498139031e3392170c30120990ab6823810119b233b410ecce303fb0b4c1708cd51ece33920e8c2230db63cf4860807e82db339c02083f904463f8467586ab0ec61a8436583f90446001c22b83cb204e339c96b8cf119aa43040b68f370fbe42c20b6c0bf0312074466b413b99aa063c37b413199de0fc47948ce519aa43040c78ea2822f0a542cb9104822b0df466440bba686336205cc2870175001e0038ce926be33b405c81fd19b102e610e811719e610340b68cf1055a045466e800719d2335403280b9004a00ac38092b3267231346708feb02761d2c3a68f0d0d560bcc098807e8277001c6749339022e33cc0b68cf1043a1c046268cd501720194156840d1fd6118409d8cd7006622241e88ceb06ea13bc20e8ce7085e497210ec11719e6045466e816d19e2009401581fd19b21c049598c4d044633820fec11719e610341568cd5017204140c185a0822f33b408a8cdd0172001c67485892672437498e874a822b07f409d8cd7022a044c08b41fd83fa0a1c67086db19aa0a4c672818f051a337c04a859c83fb04ec66b81150066007c012802b00622ed410a82170b2638320b6c03102da33740fe829326ce0872174cef71e8508760b68cdd03fa0a4c66a8191000e33a409d8cd7022a044c05c810500622ed443586d50e9a0ab43488095012e004466f8ceb07ae161c10e85c105d2187a0fecce5000e33a40828cd503fa21ac36a874d0d9e05b466e819100ca02e41568691269e4daa0fec16d19ba0b4c00385190276335c08a8031097a08620b6ccd503fa0b540b68ce483fb001c67481fd19e6162466a8191017204141568eff0d2105b60b686cd9f3633820fec16d19c233540c880b9020a0ab4206869103fa0b5466c835f19c907f60b68ce1055a33540c880b9020a3c6c348927305aa4d620b6ccd5032202e408286db03fa31343808cd902da33cc20685a18e923c6a0b6c6db19aa06440038ce901721624993816c83fb1b6c66a8191000e33a405c822302da162467981fd081b025404b8cdf0b7e33aa0feccd50172064408290c11e3505b682b81fd07ad04ee0b29233000e0c0a05dd3310429001e0038cd50276337416a8ce519c602ec0c1813786ba336205dccd5000e04ec66e8ce305aa339405d835b19c102ee66a800719c60b546728137189a02ec2c380b9020a1b6c111835d19b205147e692ba8277166c05d413781760f7409b8033003e083404580cd1d7e122c25b41378d9a335205dcced006602ec1f183e519aa080409d8cf102da31348608137017e062466b83fd19ce4af4355876308d6107c8948d8c83a301041008fe108d633ac20f9128826f00cc0b68c4d2182080466a81051e6e04dc75c84490d4e33cc95e8cc919cd05b601980bb081904ee100803301760f8c1f28cd500ca02e40c88447026e313438086cd19b24a443e74137806602ec1f183e519aa02e408290c11e6e3c6c75c80030fe102ee66a80b9020a110422e845719e233ac6768191012e080478d8cd50d9a4cca003ccd501720414003844108ba115c6788ceb19da064404b82010d21001e676803301760f8c2c38cd50172080409d8cf119de0f4c626816d026e43041fc8ce10da63ae40e88f0d0d4e337403d8007041d0f4e380820d028e33620b6ccef017204dc3698eb921823c341fc86a7050a0bcc66e413b840200cc05d83e30b0e122c66a80b9020a2ed40c884470d22024c77f8cd719ba044c0b640bb82763ae435383d3189a02ec66e81d119c233b486082858db64af44538ce683a300c414282870b4102ee1e98c4d02763ae435386d31e1a0f9405c82f303a2338405d828487a704ec36a876307ca1c041ff8cd919da339c67785451d02226c67082850e8e3e620e8c3fd2182074467642f384463e0c00382088277335409d818319b21c04626813799aa0414860813682773354082813a850b335403280b9020a0f4c144828519ca337c0c7809505e60ab479d43d399aa02e40828033004a) (ReplayFast.packedGroup 6 0xb7c17281d119b607b685488a719d107460e390ac82db02ec0e98c4d020213b208bc1170f1a3cec79886a10de6001400992bd00f6083c67383ef0b0e409c6744117817633b466a80e103a6313404a800d19be04cc6fa8eb919ce1a9c95e40d9817633540ff8ce501c2001c03a864d0f9a0bd466b82bd02e903462a1851e8177045c67480d9017611749a28cf0817733b408b8ce900de074c62680bb01a2337411186db00ea074467290b319be05b42c386f11e4a1a8467790c11fd905b6676811719d2074c62680bb01a2337411186db19de43041fc807f204e05b20e8d29701b333b406c811719d201bc05d80d119ba09cc0e98c4d04461b6c03a81ed19be0744673804107ea04c445586a1012e003c7928ceb0412115c8598ce505aa33520e8c1ed19be027467680d9022e33a403780bb01a2337413981d3189a1b6c031807506fa074479d809719d6115c85980df19ca0a44870811719d2025c6758457204d07460f68cdf013a33b408b8ce900de02ec03a81d103ee0f8c85980df19ca0a4487041f783a6313403180bb0db6034466e8273022e33a422b8ceb0446117467890db0e1a0a9a0f6cced01b2045c67480bb01a2337413981d3189a088c36d8063012a458479d85871e7a04c4673837d03a244e44ec8cf283a3074c62680bb01a233741f281d0826301041fa934081b333b406c8cf10176034466e82730db6074c62682230276339408b8ce900de11242218cf319d6027c756411799da0f3405d80d119ba09cc0e98c4d04461b6c03a932103da0fbc2228cf3022e337c04e829101be33540fb87e1026107de0c781fd19c9045e0688cdd03a6313405d8223264233cc1e681ed022e33940fb8cd503fb0a5c0038075176a06240c88cd719e2026c06f83110cde13940bb41f781a2337404a844503a631341f780bb04e6088c36d813180c63faa08bc0d119ba025422281d3189a0fbc05d827304461b6c03192971fd503460e98c4d01761b6c08b826f052a33cc1468cdf19da034467483ef0402336c22480950262338a068c0d119da045c14a8cf301ba02ec36d81d3189a229c2cd8ce707960b8467540d1822e0a5467980bb19da0a3466f80950526339413780d10db6074c62683e50402336c0fe83e508921b6c0e98c4d03ee071c03681d3189a001c01c8041006e339c1d381f883fb02ec08b826f051a337c6768095051633a40fe82788517074c626859b07120a14678427983a60f342024201807e089403e86a90e260a8a0fec1d3189a089466d81c7215d07de94b88aa822f33b405d81d3189a045c674844503fa161c2cb8cf304ee08040fb822519b61e8c2ec41f78db6074c62683d300720024020803f0f62339c66d874b0b06071c3898f6f03ed08060e98c4d0d423c8c99b41fd822e33a405d829903a6313403a90df19b600fc11283d30d521c4c99e821707ae441208bc2f30b3601d422f91048177074c6268ce1022e02ec66e82870b360ab205dcced19c2045c0378075088202ec224844319e633ac145809f01bd02ee670934b19c202ec0fe8cdf04f233b410081d3189a018c2358ce319c20d6c956444183fa337c13c81d3189a33b41008ce1022e02ec031844108ba117c6788cf3268a11ae04a872883fb074c62681fd19c6088466d8ced0402338408b806f00c601d47c88df508ba115c22f836706b6339c6788ceb19e6336467283f5012e0a040c287c683fb33b41008ce1022e01bc05d807508d63e440fe844108ba115c22f8cdb19e233ac679809722820a0478685a088d733b41008ce1022e01bc05d807519be025413c86f10de63c342ce846b01be110422e8cf10b433d2466a446b813e11ac42c459d99be025410081d3189a018c145828919e63394956901088d716442ca85ca83fb33b4670811700de074c62680751f2237d422b8ce719d6070602083f51fc1045e0fe8ce90176074c626807519da08041f784450b4233ac7be8f390eba045c66f809d1f1633742f8846b19e6430c140859d1bea088466d411799d202ec676811719ba070466a4117845e16840fe80751a9a045c2e541c1888a074c626820100c6338c1ad8ce5255a0b549a786f3038116860fe8075013e3e2c66e8ced19d2074c62685f119e60a042ce822119b60abc63d8edc83fb07f4674459d83a63134100868a83fb0abc0fe44ed843a33620fec0bb0be233cc0e98c4d19da0fbc100844100c613b466e84bd19b6338c1b3835b19b233940fe818523664b3466f92e71e7a4d3a276c1d3189a0fbc220828119c60d9c1ad8cd919ca061434b8ceb08b233c43e786731f021d8225ecf7121c90f4e1f7934085d30fe42a0901b26810b8622783f522cd02ee1708cdd0b0e074c62680750be20aac6798ced05021624674806f05d20f941fe8cef19ce01041e98f9101be02ec04f90eb06be151466c43d388ba115c6788ceb012e0e22174c20100ea45ec0e98c4d00c60ba41e5845d19d633c404b8f9b19ca19cc0c98f7e8177074c62683e519da33bc1008449200e3b9c05d438987fa339c67783e503a631349a291c085d301bc06f802f07c50b86676858721d2337c03a85f119e60a1c88282e119d2074c6268d4d0d7633c422c85c885c30a1c0e982ad18990836170817483a7074c679820d19d210044508dd2841b083467092d919da08043808cd919aa33bc008c4450306))) (q (q (ReplayFast.packedGroup 6 0x8ae101822a8e8f04941db84a88e6340ec25c47298a12482238cc62123111c362ae858c8e03131c6c246f78c5a426a379c5130aa905b60b68e8283f748540fd41cf865a073a378c3c1078e016475546db83d2427236bc2bd022640ba369c21f1d8d1b3632484b88d8f061c0c287968a6f14dc98b453581be14d42f7931688bf188c3128b4e8497117c1258cf68d831204291903306fe12d235dd0531df905166ed8da5028a32821e2c47f210e129402e83c506fa12e2354c33b057a0bba352c6351e9d0dae1a0836b24a51a5e77d81ff16f64a8215dc65f05761eba348c531090e41ea345c4731df11a16022839f0e8202922bcc6270f5a199c3c9871f0af119fe2e781e90f1e1c5c2bcc4930af117f6060861922b1172e680907289371414313849a8b4307d47b281f88b3f3efc2e4459d8a0e48b22bbc4452089147e0a588a289e30ae442b44ed8902105c98684aa88d70d2429d85e88883165c878436b86d60da4959868482f705d40bd819d09e5103620684411489117e050824b1b36093c6d44441946e10341ca8a3a881b28d451b43d781f202d21d3c5e1217d0e2607e8d34870f05349288f131fcd0e0e37685fd0aed044608891ae86230cac11e82c523890bce19692fe85cb4c2c7da42e1821a06540bb42df81f20ab602a80b28547178481c42958b9209ac22d9134851b00d412182911b7d0a2e20b9016850b130491542798ae2030212bc25704f2321c1108dd884f3089410f8c8484af373464182231b95091e028808c843b095c2bc42158cbe48aa107c23d065609aa106c5e5200908261dd8844840317f474a41ff80b601440b041fd8366155a0fbc0331b2d07b604f84592199074e194836a83a32d342e241cf855e0da20b6c92f07ea333209dd07f0706170a09bcc77191104ce23f91ba82631b1c09041178e32492206cc23d0b91030620b85c88177111c0c9878c81730a5c8684075821a05da009c0f32049003e4948d7a801b10448244007800e0b4c03a8cdd19aa003405d800f1e02336c73c9360801f074c0078130800f074c00780bb020601d466e800d19aa02ec0608ce5000e337c73c8cdb038e02e2003c0c119ca01d466e801319aa074c626800f19b2051405d80e1000e073c86b8cd71f3e00e401f8cdb04b207ca060c0bb19da01d466e801319aa074c626800f19b2051400680c1017a0384141903519e601e435091310ff501d603a800c802700340098cdd00eb09cc14083868027003c66c800d0182074c626807519ca09d46708ced043a004a03ac00d01820362007c00d0176040496c8ce0801b02ec07081d3189a00340078133217201d466e813b199e338a007c11719c2074c6268223001e3372099c1d3022e04c608180ba801f045c670800d03a631340079258822f00348bd934a80eb4d7c67481d3189a111c2248cf119e6167c142400f838e02ec0658217226e165c7998ce8801b00340078cdd00ea03669988cd50176038406581d3189a086c7818cdb044a3384080859b19da33648228ce880eb003466a81d3189a01d40a2813719c501d605d80d919aa062466b800d001e337408b807519c203840e98c4d000e435c66f8f5f0dad0366006800f19ba045c66a80bb01c2074c62680631e56001401f8f3119b60b4c06c4117800e02540498116801f074c62690c1001d045e66b90d719bd003e00780bb01c2045c67086a5001e02ec07081d3189a01e40998003026104ce05d8cd50306336485c80e103a63134123807e8263045c6708cd503a62d6462641179f36003203accd50176040466c818301c2074c62680632291003e00681d3189a088c366400d99aa02ec07080cd03a631340318ce5031e003c670810119da33640a2800d19ba0b5478a811719b500360078ce1001a3394009c1d3189a3c0466d803f017633540808cd9028a33b40c780e100c646cc66f934f1e7a4362007c00d03a631340078225044604c466d81c719b9003e05d80e103a631340318cd519ca063c0078f3b0de61b3c03a8cdd05aa05b4009912480eb00340e98c4d00ea00fc66d80d9838e02ec065821480eb003466a8ce5031e074c626806301760384007878d0d4201d467380cb1e564b3466c91190266336a03ac1d3189a010406c400f801a339466a80bb0196031c0038095012e000c0078cdf19d601d466d81c9115a339c09880d90d423c940b6911919b905b616a8208826302ec06581d3189a088c10a8cdc81b302ec07081d3189a04c403c90b911fd01d60068cd519ca074c626822500ea337416a884680eb4da4006cce501b233740e8807519ce33b4003809519be073c04b8ceb0176031c4568cdb001a0b4c66a81d302da338408181330d421b2c8924133817603340f6407583a2003400182d319aa063c05d80e103a6313403a8ce1020233b466c83f5028a439c03d407583a2024c66b809719d6025466f800d05a633540c780bb03a63134003807503ee42e466c814502661b4c398820c83ef07f479181cf0176032c874829f03ed07f60e98c4d07ea02ec0668bb50eb243a467185930c960b7c30f927109e2107c1c541d199aa063c05d80e10196074c62680630f1a3cec3508f3919da05b40e88ce119ce04c41128cdb226e437c0fbcce90b0e10320e8ccd5031e074c6268063017603843c686a1019a031c0628007176a05b4670810319c6) (ReplayFast.packedGroup 6 0xc4c76b406b8a6201aa189c0c1077a0904189848e8b6b2d442f58b5c8a6b142c29386190c2613cc2dd8534861f142c29385e10d12216c29a830f0c1619ba2d7c61f0b53006c7df45358a4e1a0a1bac50f0cdd0be620c853480d719744da40618ade234a014c6451a95009e1d49238804b0c6c0bc401b80520184425802900c20dd48b783750fca16a400d8029221e00948ad812b21da0be4013806b0b5e16d44278881119e04740f28c571a6205246b143758fca00a487685870b6e0dd23f2c5a9003600a4887802522b604ac4328f308b5300a488787f286eb018401482f9229d009e0148027003607e42da882081ab0fac72140c786ea0e7a014c029100d01be30e8b5880db04744484029904201b469c8f5500da035406382f7005220b446385a9110621bc4338873098219543db876510020e44037806b080916a641d80c701aa0bdc40a91ab00da031c06a82f71a721edc38b87e510363d143f381e50c6a18cc44985a911311f9e3db871722d220b40358f47023205740d092c481ab1f9c0368029027a231c036880e818f01b401480d5018e009400d8c5d027a231c4464c5d80da00a44638c890fcd209e10f8ba0901f20b441d8865104e14148c1880e90bf0bfc1b747e581aa00947aa81770c8a01bc8a28ecc80db3c5c42f832d055e1bdc62e8f5f0fca21940364c5d8b660cb4063801b0a2602cc3a4485f90be144c2888f1280db01b40358f531eca316410f8c5c9ecb08841128d6890bf3d9400d8f17004a049c01381f30b66217c7b388651782408c6ab4f678c5a0d9484f4f6580363c5c0128127004e07cc2d9885f1ea6421c4324f5f865a006c013904b0cdd3d4e036806b1aa2315c1118d549e6735a462e82211aa93c5e0da8f169e6301b48ab8d749e53142c3374f278a1a4232638d26f1af131be638821f18dd34de0a781491a6d1fce2db87f29e4311141e84f17a13e3c5a78dc65d25693c5e3f88f129a7300a40378d3909753c567f888b28f4717343d14f138b6649ea786c6351e393c2e28885509e07323430c907a9e030894654431d8c3e0c7496f436b86520d0492b836a944f18cc31a8a269dff170c2e4829125bd3be6315924f233511ae7b982da869311ac1a490388f57108c3d54923809e022a481c92313c5240648089029ca3026c8c64d1d9ca2349c07a8d1c9ca3039c0748e509def115c9824ef5865a09b2682c091012e3412275c4eb08b20e2a2eecea92636112413b85dc9dd70cac18f4edb8c9a12e43c4861d1db53ba6221842308d23d4c0534ee38a2212b276dd26322a93b1e51c84a8891f187c246c48f091a00da75dc4bb090e14f2754c44908dd3a967d785589d473bf486385849d2b10d4828445b81b2116c8324e8380ae07e26c9c50712b1364632d865f1681230646081810312364a460c8c11b213a062b8823b0b8939fe195823d04d139f604e912e97db024c7d0431983360c645f64e798cda3ecc1b881b10171399e2b78571147138b631690129beb0ca418f4cc999923aa26ecc4c509822a626eac7671b9b28740f181e514f9372e02983c89b83275428489c897772eec0034dbf96f64aa2422c3a3108936a675d8fd49b3702541388f3a8d7f1afc7c988889b2f08f44304d958876342c21b4d7b9af62dbc2e88ab89af7173c2e68aa29a9b17c44304d3b88b644ca680d1bb0c32421267bc6370a363b8a679c5b712a1245e2d8911a9227370416344c39226130c9328aec9227244448b84bf122533c632e865f1595130e26684c315a533be26184bf11d133b623f8cec8a7319141be853907c533b6252930119d24bda641cc830f6d33ae4c885cd133123ce47585cd11e533a61be928699cf11fc843930114720df42524ce589820b1a671c0fd1f4933865bd80370ae2383a66fc9e90982275a66ec9db03ca255a66dc4c5139d0ec61d892a299b3116c20e4cd78e3e1f048d54cd598c2052469d4cd1828e314a667c27301ea4c94111915e999b275c26289be984f309c4eb4ccb8472171a644c01b004a01ac6444cc9a50e1e22663c37d2601084e10982ea85530aa42f94cc580be160c7e84c89825a0582643ced1218d3216071911299071d941634c7ba2a20b1a63bd31911ed28ee51d8836989b197c4d74bf3890e148c25b44b5890e12d25e9c3cb097112d625a84f28a63121c2984bb584fe09ec71444b5890e12d25acc61709712d3e59f8523205e1552298c5310c8a12da57dc3fd097528ee59f8523206114e629c90ba82f705ec27c4a398246049401b47af83021eba394c5cd0e51147e0c0851e802303cc0084a3781e64682499c62d17a5104e20989328d7f112c35f4a358842450a1c4c06b07111f4e22287d293b30974774492f81fe47fa47fc515247522ce07192c6915b0abc7de48a780764bb2451c2f711652286322901891370244785486b88fe4bd242cc06b256d215e1f38bf28bf7189c2fd484782864a32422c50f25051fee196928e8fe3144c2ac456d857e15b23f0c1f503f2072497c47cd81f241423e3c0f901651ec602d8eea8f5f03940d240a38492028a1abc3570cdd0fa630a8fba82db05b449783f107da0fa4663416d82da1ebc1fb83f319951ebe73e83f9198905b60b68e7e8f5b375473342938526086a3d1c507073a1304838474b8c7e14c46a540d78c76035a2f3c5e7217d1d2615785a1251d)) (q (ReplayFast.packedGroup 6 0x802068c44701a112f615784bc84f703cc13d41a781e6069a2bbc0eb0aed13d630b84f4804b066c01245eb865617aa7bec52d1cbd104e28784129a0b024c68248ff890623fa369c2730da50a5614a85c48707188c1c14f2b80c63caa7bbc4432221376631092fc878b18fc1e2421d8b9e0872142c505050933f6032929085d303bc17442018cc20802276c50f09d903c607893508027061c00940d1830e0342553c50f26192a7631391f884f7111480441a7830e069a0e1c27b03851b160a786c4903f197c40f45278a4e2a7244dccfd11352a560ca86548a4f2a546ec84cb154d13d630e852709e93dce1c0805d079124fe26284d1127d3dc61cc839716713dbe1ee864911513d9e243852323c93d9650b84c11425274e4e9850513c9348e69189d29ebf2604284897e971f09cc7bb4b7582e22dd427b861d1a412dd60b884f896d30cb46a54b6383620acc04281028a772da45b1850316e90d461a8853a97072e0c2608b8e96f347dc578494196f225027adc9d70a12272a7aad1fd1325364e6c989529ea7274428489c48bbb03d42ee468386521a0a76ac9910a0e265a733c9930a1226425face6712a9293676a8bf514993cc62918f0a8bf30e442fc4f1781f209a2343c5d31b3d0b9617290908a4f149c3434f138fda3c3a343c3190d0d3be62968f0a9de7231c8434edd93b6140c4e245ff8996278a2fcc5ff0bf128a65148f7b14393b6e57a8f7b165117fe2ff84989dab14144ac4ecd8a0a27a2763c35306d9352e6a582649a3f18d415b811d0992347a49cc4d1098a24e2756c8611ffa17bc20e4e63a1d2398a741c0ad087539f63e481b7065a0db273cd1e9130139ae28587f89ccf14244a94e63842e0a1c1324a49949228221aac3550cdd3946814850d1ca212da730c62b0aca2e420e8d0e903a139460cf926a9c1b085c5a6882e9c170d141754deb8c9a4aaa6dfc9670ba226c24e3c5d114d925ce4b985d1138d352e8e882689a730efc69ac8651c1d34962b38cc89a4714244e349419282130449c47eb8b9a1faa673d0e921be0992670c1b50ab132260eb85c685cb120428682e48a7b0324066853c8e930cb43a44c5d8c5a120430f44ada5e600da252c515095a129c25283a9118d12b628a8483069a231c1dd84ac97df09947418268922313242628910947718c427f851b1da907ee24081fa9163148c8f641d38676074a441c50113b507ee31681fa90330d1406f468390ce220a31ec50108ea48047a345318a2228ea1abd2b10577424c19781a1115d09360da87f080db11d415d4061899201b2014c24d1dda0934014863d0682417a014c815049a18f440c8029069614c4030434ba0be0d2c2f0862d0a2a126c1ab88b0849b09344de449b856617ca126c9b9049a173c40a8966849b09344dc8029093625f4847896689370bcc4da424d89360d1c126449b8d06126c4dc806b131e259c4db897d09fe4252341c0290c5a3b0c27e806b0d4a263a030c5e10c5a191423f82a30d064b4c03049fd87220464844483b936e141c4d8480f901e20ec21184211a4520ee73084271a49203e6938e6b084a398a3d1ca0f03d227f224dd0670051117e8fd8ad8849b09342dc434f85660d264508348856306dc06f41fd81f602d2014c9b303fa00a4450883b0c7a117c4dc849b0b9e0d3c2f0910120be0d4415880de89371e8c03586ed1dbe25f424d895105f607948ec898e83fb00a440781fc8037006c73e4b7b803639425aec01b1db5123e00d848e891b006c246436b80360daa5acc01b1d8d2d4600d8e789473006c733493780363be248ec01b19cd233e00d8ce08f63006c3d848c7803628e245fc01b1b7d1a5e00d86968b3f006c2cf41ed803607b2088c01b0221083600d820c8693006c1a440b9803602e2458c01b126d226600d8e0c9127006c836489180362fba446c01b2335220e00d925a8bd3006c2f4488180364aca439c01b1c1521be00d929e90cf006c807486580362dea42dc01b24e9213e00d92549097006c6f54821803634d240dc01b219d1fce00d90b28fcf006c86947c980363e3a32ac01b20a9184e00d8eac890b006c76e40df8036037a01bc01b006d0d3600d848483fb26f400d883b0c8a0d3c450802908be26e43d181fd0b9e1784880905f06a2037c158c5f30562259a0fec06b0dda1ee432a8ef3131e0d344dd4029805214ac4104029907600a430988b1003607f2309c9b90fce26c41ce91c7103500a64748029137a37ec4be402989fa1fcc2938f5b005107f629590211f0a0d440fe85e8893701ac4be89b7093623a229bc47524010be61ce89b0851f006c2f09101082e0be4147853723510a3e2f08417051632340eb8613051e417a17cc01b01ba033406d82f88f4714144db45f98f9217e491547958a120e743d185f70bf21e5445f472989921ca241dc01b074e20644508349105b0acc87948218bc2478240dd2771375205615790f2901f47c44de48078bc23e123f9c50113691f9e289911c85770aec2ba880080c3405c030885a8e531ca48d147e5865a0dc2189c62b0fca185418947e58036105c2b285c9048245643788ed7062a0ef41d5891c8de3006c8ac817320f6105c18d859f0b8e3ab40558e108bd708f491480d880d701ac32d89be89570efc89084aa816f02dc4148057254516ee3788ed68627006c68c856506ea) (ReplayFast.packedGroup 6 0x3d3c3db87b900d6132c3434a49888209445248ffb12d2292455f84650cae1ef43a78d11141d29261288a0f088217ec5244a5d8c6618d459645fb8cae3bbc2fd4a4984a211047fd844104a2283c31586210cae1edc3de87b90e9e1a1c48dcdc912fd1a1e90b8ae322063c6c5668af70a1a3f12128c5a5141e11045248251143a297454c8a7f1536159495186351e3a477c1d683bf02321ed48488e8d152e4a5448d85c30d0e2a7a52ec441099625ba128c5d1190a078452e84cb1692392405b8dfd04a2343252ecb1d16da492477791de949316945078a4914ba2a845498e711c9202dc68b842b1c952a8632b8a5d0f7a1d3c2d284411542384e4b486570f7a1d3c6e4c4651a234a8c7248dc895432a145508ab32546392405b82030722327c68b807108560fea55fc44112dd29760f080b71c2609446884a49941e392405b89610b4a17445738abf040638141298d16948725bc265806b10761a9453f4a1d94da132c53a45fb83c2492476a85fa941f11042d28a27042a364c50787191e9e197430090f9023242448798a5c941f16945138565254637cc32987b51d1a17cc87985d3149219d428c84ba9407290c50142159b26285c5088a0f09961c6410a8a1d141a288e1a082a2943f3d343528a230996287a220c5b3088218ac28883650ab1110685084409d0b1c644c644418c9e0bfc74290670c9e0bfc2f98f0b0ba6110428c8c97231e257a2f4c1af0bd13a962f985591d4a3ab60db820c9d0b4abc0478e0701fa3e4c1b84a338e323d3432f8a32990b2b8c2658ad096331a9459684cb163124de56c84cb15f9246e23f85651a3218ac32291b7126e3ab247cc8f9131a3a144eb4295865608f414a490b92163212107c91b00b2083a7fdc06b10763d327fcc98112d649244c941ad835a06cc1064fed92ae20044aa4feb9fd6254a508ca110ba227da7f5c5d112913f8632e89e09d5b18ac30e86170aca3bfc756841d01ba4b7a7ddcfbb10863e3a49fc5d320fd04ee831813a926324fc5a984c912613f662628800950317342e78a809adb17342e789fe96772cec2e88a909a9b18c432d8f4b1e9e1edc5028d2d0b9a27fa630d29b1a9929166b68c6104423562502ca050ba229127e8c86120fe090c06e91329c8316443c44caf84063902652ccb7194a087c65744118822037a759c4c100d914d64ad895912aa1e544a9430d861a416411784071ff913d6240853509e9140e4ef850313912a3e32e865f151d2dbe11e8eb2877b0ef42c2421d8aba08722dacb6f0b693f2e3118fca8223044425b43d3807e0f4a6a9cbbb1aa517be20e92db0bdd3f362ad906e96e308342e24aa5954a2dc27c6c0370836167a2d4c69b0b513da62fb8e7482f705ec72a4f419d9a275a780c96b0a0225b262ec39109d9059611781650bf90b9691382e496e32dc42e88aba8b5316a462e4eb3864a01d46fcc31f03360c926f9c3cb1fbe170a0bdc03102f512d628584b4992337cc6fc83f5192139ee2e889c49cef0f2c6448b81806a2e0217cc9b305f226e2146c56f051a10525c0c56f1ca92d5e5ab93232309245648a826496df39dc5b78b80996b32d44ea44b58a4612d25b7c39507322dba73bc39707322d92661c61916ce0d3265fccbf198539d63118eb299130f8c89c83cb01ba322272acf8d0b8504ee4398f8d02751a26019850d083605ea2f7c5ef0d11104e209850f019e00da20ac4150b91391620c903c9c4340ac25c42858c6a0a12658c19f06a50fae1f58e2099534bc41e54ca3994632a2656ce45195a0fdc1fc8e54995b32c41f98cac9c8b391465947d781e61f5a739c19d097539c654d820314fd3636473833111f132fe73d83f51ce932f665e8cbf07d60fd473b4cbd9ce632f41f78e7096932d2458848f5840623d26c4c3cb227241fa6a4cd491b060fac6c44c5f98be31a26c0cd8d24223602499c56b1265397662b821f18b1395e01983c69b7b06647a04db782be44ea63fcdbd1b6e31fa65fccbf07ce3302724d1b308822182723c5111d85390e71d81491b49349e9b288ab01c6349a651cca3194e0fdc7214ca387f20fcc6514e2fa5e221842dc4c9f9c5e459464f82231c2538be7178f011c09389664f8e239c4a0fbc7114da780ba0f1a2f4c1b70bd131c66d3822318e1369e6ba81411b4d0a9e13982a69c8b395c72e4ca9995239141fa8e4a9c83390465383ed194939061f883f91c8d2d261018b48997332a464ece4907de392a153c0ed044601e61538f6900f1229606a88a49933326c64e83e7193122966538ca307ce329206ac0d507ea0fbc72040d581aa391a42ac03d0076001a0d4c0eb03511eb63d68855114a32e265ac50113bd215642a83e719693efe0aa90fc97e719345f94893912634d2769c9830a022602441c88313a13a26265854d1da63a22174c44705d13eee4c8850313292f46847896292872f444a190850246049444943838ca61edc3dc878f070501b63b2806c9f5f197c3524fa9a24609b224ec60309393e8610186929f37027404c826a9f33448c65046c1a0161b0481f4dc9872237227c9c66d22953e46077807a9f1f25fc281898289eb190c27a861e9f1718d432987b70e2e48fc4214f8383ca47627c0d04721e217ca5c7c223171d3dfe8f5897c9a4b158c692479589821e52187c535061d3aa607a8ea88147038c05142018bea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6498392168b3b132c2ce454d80e627ba295d30712c1148690189868a13173c54085cd1f0629ba283cd6d140913de04d809f09ed127e8ec899e893303a477444798ba61f5223bcd192546398416d446588fe2d62216c51119d90fee2b285c91a7621821c0ccb7194a326a1a2c4cb09a2251a16dc3bf075a224a128c2f70d5108b61af82ea845711fc84381f71bd504ee17b881280e701cc68c92a30aca04ec1d68d3883bb18ac704413b8276077495180730c9e08ac81b85b31252321c17b8160845704ec0ee80730c9e4a8c68c85b31252321c17b88a3045a057a09dc5b300e60b6c2d292a31da2418c2b280730c5607441d3822b1f8a04ea116c1b1070108ae951906303ba15940398517045617c463085c309d2152a115c073074e1594951906303a208ac7688fb3067604ee09d8053045908ae03982db045505f6739817c84571694951807305ee4abc83185650c5607441d3822d04563f12116cc61193e08b2115c1dd0a2e01cc2b2862b057a38220eed2a300e60d140398565254616942d98d4f05b609446f981d103ba0ca41b088b104550e0610685f2868b15941df8d19075a34d2128c62b016e15949518d190b4a16cc6a781d11da207741288e5518c204ec8e5929500a60e041a18359068a040c06f438186de40bc59f42db8aca4a8c31587fb0f9a016487a88af23aa0b74171838084a33f142a581d3035e4bea116cbf51fd628ca0eec62b0aca3ca40ee8c6104574a5472a41dd857a071619d8ec880ef174438c407380e601dc951822d0b4a45fc32987b70e2e3fe44aa407380e6071426285b3131d071603b80730b4a353c10c81c5055e1fec7008c9f129907160e2807700e6399c2d281dd0b6626441ca898e83bb07743db865103bf18cc4cd41dd8e2e1d9424c894d1b86258a0e2c97900e701dc327863500e6077c32987b70f7a1ed43df87650f3a1e2c1fd822b0e423d7c2d28d4f04324a8c2b285b307223b44116849f093220045088251085a180c303847708f2080c2c682db0ba6170c4308873045e00e402981c5027a050417f8ca0838b1c8416b88dd0daa1e14290846514de21b434981dd038911962e8859d14e90fee31a81df0ca61edc3b2807700e63d7c95185b3072208b412884c5093e20041fd84418ba225fa216ca790ba22b9a1fdd22314e60d3e0da830f8a161562128c9c715a1077e03b80731ebe18d40ef822b0ca21edc3b285f9254508ae260898483bf01dc0398f5f1a9e4a8c2d9830f131a4604262871915b901ce31a85a5056e01cc3328dfb21f2194c08f811b0f6e1ed438b87650e42476411592a30b660e448f9849908ee08b44b98feb040649240ef880b0d2508b619682af041e1fec456823920a21f3406490f31d8d08ae31a80730ca61ed439087b70eca1c5c15b90f90236047c3328dfb00ee353c2d2862b254616cc1c8830f04a21264400822b08ee0d3c7f5822d065a39aa1a7d1d9056e18d492481df069e0cb41078f29134e43fc4ee434f92e6202c7d04251898a33344a88dbf1376083c87f89a080e701dc12889c3254615942d980730bc2170c1bf88da80e747cc8c089e9137e257c4e5887900e5094603b8d4f0b4a18ac951830f04a23d6c27e850917ea348c87f8fc51345094603b8d4f25460c3c2d985a504a24604115430f8aca17842a690f30b860abc94d838d061e0d042f742518e323332116c95312a20e547f6422b8c6a19443db87b50e421d944df895f13e6272c1ca820310f223e456d8977036a0cbc45742158a563e148fa81530bd2155a0f3c4c5093101ce1ca8072834718d47a78719189901de2d981e680e7141c32b87bf0f161ef43a787b70eae3a24232859d07f610b40c3807300ee068a0f3c21503ce0cb432787fb115a0abc89191b3192e0bfc3fc92a30f9a128c0ae4215842a2544265895303ce0bcc157821512a211944ab8a3b21e6257a10ac44112b1079e10a844103ce18ac2d2822b099608b46df8a42845b321450e89370ba229fa115c2510b4a411c159821503ce11043158a5d0ca61edc3dc87170456290c2b292a31be62f741168a850ba22c72116d249153232bc559422b8c42321450e85d10d0d085622081e70b4a289c6c986210ca61edc10a84cb12a108565018a0f0f41079e10a8963042a079c220822b1ff62afc4b484650c6a0d3c328422b842a079c12884410b4a411c1158e131b7d08ae2d286350ca21ef437e829915322acc101822b0aca4a8c6f98c9c842b08540f3887903c2094414c84410cae17ec3de85d10dfa2c442d2822d0aca4a8c6f98e2290f318d467d924883cf25240f3894c8a9b178443041e7888208542d28a270ca21edc43c8717108647640f387bf0f161ef43a78d93143e3fec32e865f25460e44507854d1482246c515454d88ca15342ce83fb030e052c7ae4a0f8cbe197452b8a2d12370ca497f48798ba2254a1a7c7bd0e9e344210ac441069e29d432b87bd0e9e29b453784651a2208521a7c9790882094410a834f0cae1ef43a7887912363fea43cc251042a17442d28565254639246f98ad115ce40dc1018cb8869f485c43c8ae30ba21c641a78b00842b11045058635042909462208a0f0b4a09445248a931487290c30085f50c6618d476a8b188c03194c3db87172492493476a86011e9d2a4e2208a4904a21694315893714ff18cc90b862123be) (ReplayFast.packedGroup 6 0xe0c1478767121d164e11881a30b2619141a04593870626320d1c3830346164c2fc83831446423c4bb45f99cf2288c5808af50982195c3db85f914fa198469645f99602130434441a38706164c0d1428fa11e2a22142c5e109360d220d1c28517a2068c4e686350c46423c3298a8f12ca25ac4b6896f0f6e3acc35241a384621bc414789d7133e3b340d1428592c225ec4bc8981130a173c32f82848b2708c41c1870d0b26173c40389768b27164c2b98dbb0bf11c1631187a121de33c40f48a8e8de3173c14789768bd71cdc7e74575815e0ecc64a44799b3e11e441544f5882e03642f586190de113b611e906108b642ac43343838706177c8c584ec87070e0c1188f4b0f6e196c31184ed065a38b43ca84f5139a1e8227ac23109da0cb43ca82af07063d2c3db872b0e2e13d42ba890f1f06076c4568d8b045e0c244a74575855e15d44ca458d8e0a367a2bacf4b0f6a3a34349899689eb08c419687951c5a0abc7a587b51d1a1ef43ce87c7101613d4349857515d913d67b284f516f115d67a587b70eca0abc3da8e8d0f7a1e74349880115fa285c2ba87050b19202e2b98af9142a157487f858d1596174c11e8e8117dd1f1e561869315811e561ba860f0c1a1f1a276c3831e961edc32d82310c4615cc3ca87a109da36ec85e44ed9e961edc3c792311cf2120624087c7245e3f34276438384620e0c3eac69f0a260abc75243838462144c7a587b70f1e196c31185730f2a1e841c1856b0bbe4bc43ea920f0936090c01080b1087e0e446dd857e8e1b144c20b8e111f0e36521c1c7950ae61c346dd924707051f5628983291f8a38b430785930f8f323483d85d316f9164e2c98ed28f2b15cc2e7870d92c625846dd890e8def06bc75646019092462c0e790f50bc606dc05c42318c0208c410a81db121e2642300c23112fd13d68c585d30e190e0e8fd898884630e0c10a81db04610e0e1c1898d12f218d42e68601042a076c10084f5242e3d3a27ac62d042a076c8fd85f9131213d47c746018c02201c4c24383842a076c2e68f4b0f6e1e3c2bf83910e2e19c485e90ef07061bdc90b47579e1a2caa354cc8320e517de2b58898870717347af87190d520e0a2fac4d71d350e0e31083830bee17d488646f79dc6425c08c8fba8d1346046e68d7e8c0326043ca897e8bdf244493c45e9a0660f2c4584593a11e3c02189cd190625120e2408688882b15bc20a40278906009a2a6c47f1ca114d60628e7c8a13142c5a7450781e645f21a8c3771eed0d2e1578b68868344041a542bba446173c88d4215857617848c582bb074e08541a082bb00e60c8c28483510a0e364c29a435186a24c1a284c2bb00e6085419192170a12141c5068faf1415142610a82bb242e01cc1a0832306a214240f185f88a1329a431a85088a6b423c4fd8faf13f114267a785f90cbe078c53543518a12335c540434185760e9c039859324360aec19183410a0e28bc7d78a24868301cc90d834106a218d458f8a8725d22c3c1b5c5d1103d0d46039921b06820d4490d8f4f0c0215321a8d21b0a6a0d0653b8ae5158a2b3c2e88fae8647193c1a0832306521914450834906a20dac24282ff03620db22c9c2bb176e085610a82ba8a9b197c54845359676194c15c87b70e2e49344b842bb857614d42f489cb12be1734983453585761532295cbb1185e0894606452581b2116c20e42bb8a4a17a429580730c9e22b43fd822f0b261f1c17f86f7057614d417985ef0b9a204c4a94535901614d215dcf4b0f7e1e2c3db872b24361d5c179871913c623cc4d589db099e0aec7fb46f7846e1bda3e3d0f5039e3b0407c88208def0cec2a588af1d822a522c9c52b0a4a17a43e385930faa0bcc2f7c7190bde364a2c9c7c70dee14ac3fd8e011e961edc38b85cd12a617342f4852b2622164c7c182f7161914d629a8813a622268a3e3c6f70a4a3d2c3db872b00e6486c38c80730bd214ac3fd8e01115a08bc40982f70f8d204e456822f039e164c1978ff7145d1f1e4d5830919d51bde29582af1b1514962f4852b115a1fec37b85250f8e204c343863111d621b4264811d00c246f40f28a2a90db2ce49888a3e90271f1c29585e90d0e202e2e687d5a60e2fd438c47c78a5617a445687fb0dee149403986870eaf446c8d289aa8a4b0abc32782370eae0bfc19d854b115e1f1c0ca81b70caa007c82191cb02ee41a4292860f09e51d5e0e7832f0e0a1f2a37bc2af036a22bc19791db0f951aa61ce8af48bd317a44c641d385ee074a343c62d1c8d17a629586870bd11a4e8ed8d9e8d0f1a4c90b86868d270cb437b8f5f0d0f490c4bf45fb8ba6343a2c9c7fb115a0abc0e790f5192e03e441090e90b2622da2f4c073130d14ae03986870a5617a4552908f260e28222fcc2011ed23d3a2f4c98d0a571a1c03985fb0d2614ac92385f912d217342f4452b8a22491c316852b13fe4c44546866e8a57491c4a485cd248e14aa349c6870bf61aa47a587b70f1e196c4a5880d07221a4a354ca6f0b9a14ac4fb45fb8d0e01cc35485fb248e14ac2e689688bf717ec7a587b70cb634b44b0468780e627bc03989710d0e3d2c3db87170c62196c73d8f4f12b6261c76e81e1224d1a1e03986868e9f423c4c646a997ea3532349d0971f1e34b2343cf531cf61c622fdc9251ebd17e66c98d4c8bdf1c649838ae08bd3)) (q (ReplayFast.packedGroup 6 0x142c90385571e16106422880871d3617c41eb85b30252085429f85b7080231dc3f980071b02355c6aa8d611aca315c6af8d5b0122257445c8aa306ba03b447f829b1ab202ec3ac40878bc616cc09482150cda16dc2028c7701fa380404385f1003e008c1368db9083a1fcc69f8d811aca357c26c8b6a88a3481c2a8850b1a76155c3e68f0b0252106410a83e50cda14fc2f885b304da16dc4a6811518ee1fcc6ae8d551ac2359462b8d5f08a203b43a188888833155c2d991090ded0cee01e8fc8867313bc469431f8a1e1d2a15dc82b1aa5095601092e4847f06c45bd41c58a96428c11f8241057a2ee4996833b06520e9c0ee81f5038a16fc20c84550be60acc2428b7b02e2074c12a82151c5a1bcc4e68dbb025207d41698339063e356461382bb0e310ce620f8c111bae368c6b3866f0d5a10cc68942558832428c11f854b06520cec0e285bf0be60acc5bd81d3057a11542e0932d03ba07d4120822f1dda1fcc12a831f1c1e04a463b8d6684ab0a646018e15180a19bc27e84e906ce0ce4749825486730e2c74d908a863f0c041698339063d11565dc83291a4212142f943398506115419c867325250c7e141830105a636840c783370e661cd418f84491c4d0c7e14182bd0bb2161c18f8ec8883307142a580db08ae116420c899e84ab373c70c8e170a862bfc55a82551711071619490a304820af4977831f0389077615e854b06760ca431585650936170c2f8836d032a07745c881768937428c2df932d06521fe42a584e90936090415e8bb9067627cc0ce83290ff2152c274932d071a428c2df8241057a2ee419d89f301b610742d9842f0b4a4a8c6c485f3067612f43fe908a93e7159415e8e8b0822416c18f87088fe7281c3f98b05246e29ea3f9ca63160a2ae23d2ce111d5614f214ac19f0fe503062b2823d25460a54060820e8e4b18e416b87250f4911ae15b820308d6492206bc33101ad13b6194823d055e22b473f8bef2082103c02b81cd05863b3c2cf845b09da451a2ddc3ef0b7527a6712930907f20fb464d49dd81fa3a824ddcadd1e8a2cda465c6531e96232a4bdc6170c3a16cc2d28bd2919718cc5af47098546027c1c6841d0aca037406680db16e2232c4bd87092191232e151838d11a6107406d85b30b4a0f2c4658709133f3a2c84548cb871a107406682a30aca027c06d8b7101ba090c15f8e0f1a9d1c2619488ca85470a8c2d985a50796027c38485830b0226ec4cf8efb083a037406680db1f4a2dc4864862b1f8a13f40b689c79b7e1c644df499f8b62073c4e3899e93af17c412c8860937716c44dd80cd083a0e344e5c1cf138f0bfc0d888ae93771c242c185b10b6616941e58fa5137a22944ce89f1040625724cfc34b055e266e2df85f28e134a8c89980cd20a21fec95185b107f608bc039913323960a644ae89df1bb2262c4ba89c903c21c224c8cc9712b926261958d97047a17c4134497b9df6414c909841c90ab07c40f780368b77215403d45558a1613bc2dd855480ff03ac03f49739b1a23924b4c8af065a22c2369c0f923a1082e2d285b3079506f60de86d3043e082a4b1c4b90976121c29e494d88064aba3d1caa9240a2bba0f1c1e30f4521ce4398fd08b3312bc2cc4947a102186c06c49378c4e475a48ec4b1095e3aba48dc8ff16961022488c7b70f6a1de47468478920f34942c240e781ce366a47fc44308421f421c9c6cb1e46114474b839291fb010403d932501d6377a47dc14f22ba211e0a48d328feb1fd469788fb108e053463648fb9a5e334462a48f991f236b46d78cf9190236aa47cc1471bce34246f18c811bc909ae11c826a91eb23d447248f39b6a33540a7814318f123ae04780fd0ab1099e8d9904704cd12a600f8e56869b0d34254446188c23e8a46ec65504d90c7e8749289063d236e196835f116115a62b481ef0b0922c678b8d4a9143448c21c48998a1e46d2409c64d1025224e315836491230ed484c4879a1922dc2439c5bd0b7e32aa436c5651c1107462b28c8c838f071c0e8465f838e197a433d1cf0afd1fae31187ea83c707940f18a6c8a0b14144b7456d88fe15b448e482b800e2eec1278d768de31bc447d81e5120d204e16082f09017352462f47c783ee23fa3cac39915bd1d9e32d8e748adf15bc664470d9c3638741f78c988e0b0cac5b7441196e2083411f84110b851bc60f488fc8a0b14144b540c7a652031a352c1631246057a344c489006d1a0e805851519d9197e5a690e50be5190e8208efc8c8308348c545f9a62617242f6838a8b7704045bd4593882e16ea20ac7b1081f00d48ca43af83ea08521c1c32d075d095631185cf03d20952130c4c50996273a067c4170a1e033c243840f1f6a41ec0ce843b015a22441068cca84bf177c8c542318aba2a720b7c69f0a26105c1d78ed708760164056826104be17cc2fe859f02de08320d1c5191e0501b6036862d034608c428a8ec280db068c40a823110920abc036823d1cfe105485580af0d060d062f1918a80db08c41a0832d10920ebc3208383139a267c31a86a50706194c3db8cdf0c4626bc4eb899f00da27821d7c50f082e0dd4307860d09e61b94646819d1d0608321a0c81510920cb4289866f2316184430686f70bca13b44578cb10de50a3e91887048347068c2c982310c9e15cc14783410c2a190c1d785b8851f) (ReplayFast.packedGroup 6 0x1acc35a86e90ec611a405f925108af051c6d24181830238d400980cd182e0df41ff8598830303dc68a80fd1bb638ec0098e3908ae38cc24d841f084638dc1bf92db0672135c6e28181093a05ac0858da4893b1b843b18a36893738e422280fd1bb638ec1e1827b0eba1d6c79c86af1fd203dc68a849981c2029222bc0fd1bb603dc68a8e39084e222c13d43d59b8a0f4e96e8e3685d33c8c3e940139c7238f4009829b8a8238ea073c245049e09246ff8e2900be37ba009ce391c7a111c1e184571c6a004c68a83d51bb603f40808ca11c5600ec00b8e37084602ec24c829b2279005e1e981011c56024471c8447078603842df8e2904e2005c3838f491b49005e124827100d208cc00b88c905d2039a1eac09100d238e41e1850707a638e422383c307aa328407f8e2b04e238a422a875d1e7216fc4448e3687ab061c71c844707860384066849b0eba1dfc234841f0846109c71b8e3307aa44ca24dc03b07863cf425e43d39c7e0f4c71581011bb601a41e18e3909361f3c3ae8759093a1df42eb80d0893b0f0c79c93348937376c0488e390786141a1e9c09100d238e422383c301c209dc75487590f1a0ba60c88da48027115c71a8e3d002638dc07b8ca11c7238f41e982e91c650f4e47f875b0ea628d2174ce3706f603e46ed818701f638ac0348e39088e0f0c07082e91c5223246cd42e980b238dc07d80f71c720ba41e9825d1bdd0f4e6508c9707a637fa174c37b1c72111c1e18840802738e422383c301c211bc07c8ddb00d238e422383c30eba1d6479c82e91fae004a22bce3d08ae126c71b849d1a2a0ba607d82e8893b38f422b849b1c6e127465080ff05d30ba4715449d893638dc1748e2b02021272174c27704e20ba471f449d893638dc05e8e39088e0f0c070849d0d421aac3be87631ef112766ed803b078612f224dce39088e0f0c24d875d0eb63cf43a9849d1c5603ec08080ff1a2a376c650803b097b3b9c71d449d9c7209d413b82711c6238fc714830b0812135c26c80251b89126e1e18e3901c211a42118d1501f64cec71544579c7238f422380c31a2a03dc07c84551942376c71c83c301c2115c0a88e3a88af018c3ae87591e7a004c001807a88ab0f0c71c80e108dd030e71c8e3d088e0f0c07080911b4a01940c880c28617045471940bb994200ec0318e2b012238e422383c301c2032c211849908d244f412282490eb2325c7148bed017643246e2831b1c61030e3c680c30eb2135c234841f08460c2a1ebc0651b490f0e71c8e3b07f2328407f8e2b07da38d41f98e33022a38fc13b844901fa376c2a280f71a2a02440708da500ca051c0c18f1e86173a6c71b430987ee0fc47198305822a38d217cd0f704920ba62df8e2883a31d6472d416589fa0be40b2890300da24b48c982e91cf2293417c8165120601b44968f551f061c6c3c990a50b56274a0b2c2f91eaa0c147a08639139a270c27e862b1f8a24ec19881d10cee1f64395830902ca0c2a0e8c9c3139a174c0e8430593861a444e642f98786240c27e82f9232624b41828e78878713f417c87f8860b249452642f985f20cb41948e791276293415c850513a6493438d871f0f261f0485291df120616c449642f9865a0ca473c82f90bce3d0217cc93b0a0a0be448185a7125a49f40f08a4c85f324ec28289c3139a07a47a2871b0f26293440683911dad0ba61968504859f3dfc4d941eb8282242a0d9c1731f1905ee2b2850f082e121c189817a835b0b3c8e7871d0afa1da424e40878ba2189c376402f8c7618dc59a401da40e155c04381eb042a1b4c01782e905f206cc003801d1b0a363c21389b0803b17c401782e90aa2481c0f5821503b6021c78585570bc2177c00e81ad0bde467c465401d8cda027400e809f11a23f4a0d9c557240e07ac10a8f0b02523bf472f81b30056083217cd20703d608540438f0b08a100be2ab920703d6021c10a8ce31e161bdc00e802f0786374c0b642e9810e208c785808707ae155a0f5c0871e16481c2ab81eb05d2338c18285b122120be41ebc9b3035a3dfa17cc08703d60ba42ab92071e16154467183050cda0f5c56882f916850c1618284518b060f0217cc5570aa2021c0f582e90cda3c2c90382f907af16c42f883c1208207d44588efd13b216fc6c042f98aae154404381eb19c60ba428584fd1e16481c17c83d70b620f021ebc3050b622d1a182c45502d90be62b9830507320be2182c57307820c1488481ac860b076c09483051b0a360c63183f9168a14dc16842e993163c2c04392070aae0f5c1748c7708a227241ca89bc88a323140d642e99e16275404389bd240e3c2c2a8850b010e0f5c22881eb0aae0e5445e82e90ed60b1c26381ad126911465bb8b6b072a2d521ebc5510a16277c78581eb0aa2155c22883d718ed114627e82e90ed62c8c4ea42e983b645c20f5c45108ae27b42ab845703d6221437b41eba40e3c2c043845108ae16d41e08f0b0aae06d40db812918ee023c6ad8d871b06361463181e503d60ba222bc087097611566e9863f091212da228c5b1240e169404385510cda155c2f889bd08a21f347ef89dd04da262c4ae89e903c225d2228c0870b0a159c6e9919c883317c413640878aae021c9038419042a16dc1ebc83f0359021e2ab92070aa210642f1866d010e17c413688b1052206bc32a40878aa2))) (q (q (ReplayFast.packedGroup 6 0x1fc7199097264a1a84365814f0a8a031a0a7c07f25964c920a2c045026b000c49140c580060fcc1fc8e33194201740454011818a11fc71d8e3907da0f340228da5097612e428c864d0c8a03c46508ebd1bb615140088ad716b62c5c19982b70e4903c603f906b0aee3ae4063cddb1faa0b846e240c59c7638e41f68445079a011403f80030d36369425d85330a5e037c13780111bb63af465080ef0fb64ae40c78dc51c620cf4097404581e238d480583e51c7638e4248807f00060ab468a80451c660e942018ca120d6031475c87731c6e134c2a08e3d067237147ea8da4808b1f4c0228427018d03c680583e51c72124403f800308020ff46508e33212e01049928e9b055a1a8c71b880f0e7603c2080d32508420ddc8a986a281ef0b7c68a40f186ee0e7a073cfd51b8903161f880c386f6112c42088b280ff38e403f813d1f860c1a05fc4231d3d02f6884841480ff000c09e807f1c66230c18340bb81d23cbc052407f860e01fc68a40a785d21ce203fc13d0006023c2008e3b190238d200bc449088e38fc4408e3c8027109c3424003814e005c68a80f7028a005c68a80f7194203ec71580031c7a029c6ed8e39078602ec714801304ba325c03f8ded0d5502ee031809504e2141a009c0171a2a03dc650806301f638ac0018e3d014e376c0c38e390a86111c009861b0c2e187407080cb182e0754121831d062e3714718809325a1005e0018e3d014e376c71c8543088e0f0c070801708d21d7c37481a6802f38e42138e33002e38e4066841f084644cc71b40a7800638f400980cd0192032c32a81011a2a38ac05d8d6b017a1b740538245049202fc7148dc5031a075412181091fc5029e05e86b10192032c06686551a2a03f4650803b002e38e4070902d0f56029c7198e37083e44ca05ec0bb1ad6032406580cd0caa345407e8ca107863cf4459814f1c7502ee06480cb019a195468a80fd194200ec00b80031c7a004c30b861d078638e40628c17021e0b846e2818d017602f40e587b106e607e40f985730b0609147198427205a1d041d040bd8192032c06686551a2a024407e8ca1007604047158e39000638f422383c3192e37fc4538d27049e1a8c13b82710d5e38fc71487ab0b7e38da05dc1011c56032406580cd0caa345407e8ca1078638e402d805d192e37fc71988a7049e3d64816401789ae38e40018e3d053603c46ed810101fa039c68a80031c7a04d405e80c3017638d400b8e36826b038471c83c3000638f4223851d0f021d7c23740f19c72000c71e844701c2150c0c38da50a3a1e1437581a5028e38ea073ce39000638f407c8ddb0a8603ec71580f719420f0c07080cd1b4a05147e386e70dc61bac79e83930ec623f471a8ea91c66409c2ca8e3e817f004c30d86170c3a032c60b82450492039a001c0131c72000c71980f1026a328499286a10d561b2c39b87631c76369405f8fd51c62371433e81131ad606046ed81a985c2135c27784091c6d06062a288ff0fbe38da09ac0f1000638cc1e18e3901c203dc07e8d151bb638ec6d285450306118c6b5804f093a1ac436787711faa134c6e2849117f103c618380fd1bb6115c71d40039c72000c2248445060a38fa073c31d1c51000e71d800301e2328472180e681e3004c30b861d078638e406280ff01fa014c7158ddb0a8a12e41be83ff109e21949438f050b0e19c434085dd1c7d039e0018ca11b4a38e40738ddb017e1b543b18e5a817f039c6ed8183078638e40708135000a02fa073c0130786033406480cb0caa345445986a10d9636947ea83191b89000e06680cb018a38c40018d1501ce376c07e881b1c5609d4078818f1b4903c6650803b0122004c1e180e11156325c0e590ae81cf38c40d080e7194203fc1b740e7830a000c68a83c31c72038401d80bf1c75000e1e18e3901c203dc07d80f9194238ac6ed81851c7602fc00180f0817f15140a88f3f1dcd004e71c8013017e305c2248445088638fc71a8e37095e12c488f40bf81ce345471d8181194203e46ed81511c7215147e480e71a2a03e46ed8181194238e40d48e3f017e38d42bb8da4817f02fc18541a9800a000c71d81811942039c68a80f91bb6054407d8e2b04ee191c6d240f180c603c40e840bf9c76060465080e71a2a03e46ed81511c7215141e188fd0d4e1aac374876308aa02fc0d440e78302328472180e71c6608d406280cd0026032c1e98ddb103638ac0c08ca11c760f0c71c88b321ee1a8435582490e6e1d8c7148f891c7e16fc51a8e3681cf08d406280cd0026032c1e98ddb103638ac0c08ca10786126407390f68853110c71b4235818a033400980cb07a6376c40d8e2b0302328404880630a320f0c71c80e1182a107c21184290856109c71b8e3306fe0ce46e282351c7e112413b849911661a843a8878d0bb617640c5867889330604183ce43194108d620f80131c72108c71b84271c660dfc19c8dc517ae031406680cb07a6376c40d8e2b030232841e185bf1c5209c41248307046a1c0c79e8e4311650c1e60b830710f638c21e9c181194200ec71d8013078638e42a28ee702a21a8c35386af0dd21ebc6e284bd1c66126420f842307a512f60c08ca11c7600ec1e18ee70d461abc24ecff31c71126e71b84d7088617ac204418181ee345471c81811c66109c71d80fd1bb615141e180e11fe6) (ReplayFast.packedGroup 6 0x2f740784075800235ac08486a10d461b64357816b000606340c58e3d1c62116441087e70145013e03f81991b4a3f1c6ed4017a64a3dd447f4009812e110c2108e9c8003369471c80011942005c0868dc5001238cc03f8ff12649000600b80030002002478c81551bb638e40798e33018e013c0868dc50a7e053a027c0091c6638ec1f98e38802f00247198e3b0006005c1f283f70289005e0048001002e371403a809b1942013c81f812c8137376c0048e331c76000429f807f00e200ec0b186a70dd21ebc7dc8d1480eb005c6e28e3b000214fc03f80031faa1b5475c87750d4e134c24880751e5a328203ac07f021d005e0048e33002e38f403a82e1212e04a40aa8ca11c72111c09c4075802e155c00040178136019400b8e35001238cc000800308ba06743ef903b00ea037c71b909909ae09bc04b8129017e376c0c18e39088603cc32c40bf801238cc000853f02aa38e448d8ca08077010477340179b4a0f340048e33000201fc25d85230a5a01d46e281351c71002671c80091c6a38ec03f8003088a0fb400b875d0eb23cf401d8e37017e34544598ca11e3205546d28ddb0306069a05fc4310559005e0048e35002e02fc71d83ed088a0174000853f00fe031465080ef039611a468a841f11660f2435387730b06085426a40c5801238d471d80031e32055451b8dda817f38ec1f6844500060dfc8d88e3700761d7405f8ca117ba05541d18ddb20a206a413d40bf800214fc07781cb035211a201dce3b07da2e5200bce351c760fb422280010a7e000c00b837f004e38dc8288d1501d202fa00bc4911c6a38ec1f68445000214fc03f84d30eda1dc4791875d111238dc25d852308b2234c89a841f1a2a03a4234400980ba38ec000853f00fe000c082800919420ffc0448ebd218e12446d28e390aae0314269876d1efa148c365807501cd002671c80091a2a00ec0828e3b000214fc03f8017083e108c71b8e9b1f92111c2918e3c802f01fc71d83f911661aac3b186a70dd2038c000853f08d2111c22484431c7a38fc71b87df013e0be46e28e2b0f5e005c6ed40099c7601fc00182ad0862107c71c8e370886062465080ef07f2072c3ae875b1e7a1d4c004807a8313017400183ff0115041603f8003020a04346d28dc50312064468a83fd1e6e1b543b181cb17ba32820e5ce3900060ab471d80010a7e03bc1fc812e832336940868dc500fe06441f283ff1e2a32820c8cda5021a37140c481051c76000429f807f1e6e1b3c75c86e70d4e1ebc6ed8ebd194222cc0c0c3f91c7104e6000853f00fe04e20bbd32f194104be20f8431085211a207bc0e300fe22cc0c086a70b4638f2051ce29014638aa078ce3919420fe471d40d183063f1c0d386e2818722cc071901e808b107c2128e011a2900066d28e391c7600042a28ddb02ee38f40688e33008a0f9403f81911c6a100c65080f120d6135c75c8fd51b8a13bc71b86bf0186107c07b400181a238cc71c80451b4a0004222801187fa38d2000c0d11c66017400881911c6a00040c4812e8353108c68a419181a238cc1fe8044800338ec71c804507ca01fc00081a70d4206447c88ca083233cd40688e331c7638e402283e500fe376c0c883ff1c6a36942228183034e1d6451b41a79e461b2c1e880151e6d064671c8ddb02ee38f40688e331c7601141f28ca10322060468a419181e6000c156841f086238dc22184690eba1d6c79e87531dce0026004840a830303cc03f803b11661a8c35386af0dd2029485b87af083e0f520bbc51901a238cc57d804481a338ec71c804507ca060471e81911bb603446d24139a64a1aac3b180c70fa103460c380f3088e150403f81a901a2147426b81391b8a3f5436a8763034d04e603f810d018e05dc234819b0eba33f471886cf066604e20d4c0f30f021d7c0d3c0c708d1064671c81811c7a111c71d854100fe000c6d281a703223714170819509ae06e428e81550efe328479e9324834f38e46d2804500fe3f5409a8eb91c6a1a9c9928401194106060c08ddb1e6a06046ed8da51c7201fc65093250d421b2c39b81a901cd06066d28e391c761514079804507ca031c0c08dc5021a06743ef849b02ed060671c80c7008a38ec2a280f307ca053e03f8fd50daa1d8c23841359b521f4a063c003083e109c1568d14808b031c7198e3b026a32841fb8045002243b45ab8041125201fc0018945029e0b4c35288131d6e0bac36b90c51dfa0d7c6d28dc51a3a325c7cf414f80da28f40f286431bfd011600890ed1c76251408c801121da38ec60c814f008a149c00186bb1e0e37fc1298d14808b031c7198e3b026a32841fb8041002201fc1578e2b01da3694692807b008a1a847f78dc4829f05947589261056a3adc49e414592463282063c0c70022431a097cbf91b89043e45990c51a29031e0638e35002201fc0868ed11b4a371420f8fd50daa3ae43b18e3b021e328475e8ddb04f638e2087c07f20d638e2063c05d0022305c7d890c7021e031c2b19198818f0df46c44045821a3a8a008ce391c76011406289b7002238d4063837d0946128471c8145194203bc71d80451b4a031403f8003182e15142a08ddb1c7a11740cc92871d7e04bc6e28fd51d721a9c45992e71a2a37fc04c891d1de606e2097c05d01360434425812e818f05146508e391c7601146d280c50922)) (q (ReplayFast.packedGroup 6 0xee2b280d903de07c4162841b006d00be23a8910804718b481f886b08fe402c1d485f70859005e2899192802b189c08b4013921a24640f089048023144c10a400b8c6600ba001c02b00622d72000c00b1bb6000420f80111c6638e400a80131c6d000603f80231942000c1f280011ad600f471c80ef00f61aac3b180151eae38da008ce3b00060f940008d6b0046328401e80151c6e01fc24b81011c71000e0118ca1000638cc00883f71c75004603f8001000642246b58e331c76125c493802302c1000e71c80151c6e004408a8e3f089e008c6508e3b07f2000c71e8541002d000e011803b0016376c0008003033205840dc403b8a7e008c6508e39002a38dc00881151c7e113c0008d6b007a01fc7e48e3a804700440218011080200046b58e33002a38dc71c84211c76125c1f9802311422d0a011c0012111005e0058ddb002a38dc0008d6b00fe00f4077801700f638cc355876308d2107c009c4230f9a3452008ce35002a38dc00880131112012471c4013802a38dc1bd844b21aa1d12008ce39083e005471b800b1bb6108c2108d150f9a38ca005c003002634540118e330016107c828400b80263454008800b00c63e62005c00b1c72150c07980151c6e11340c3809700fe3c7c0098d15004638cc01d8045022a38fc13b827d1c56096c71440459c7238d4022804987da38ea022c0151c6e0dec79c8f211c7100ee0058e390a8603cc00a8e370eba3a9a011c011002634540058e390a86005471b807f002e3e62008c00b1c72150c07980151c6e11340008d6b07ca0044719804906ee1084234875d0e7a1f0c71d401180220f940098d15001638e42a180f3002a38dc001837b007638cc7908f39004500ee00a8e3706f6002c71c854301e6113421084690eba3ce479040238eba0112005c0151c6e002c2218e38801738ec0d0800b1c7e008c1848ca10026013468a4023801638fc0118e31030a38ec71e80151c6e025c0008d6b000600ec650803d01d63b9c03486a7176a1ba400d804f0a8a38e201dc0011ad638f40058e3f0006008c718808907ae01d45da801b033a37140848da5030a38ec0d0807f1c72004c2a283871a2a0344719803b1c6901d60118e311c76061400a8e37012e1e34371807f24a238e2005c00b00263452034c06300d1002e71d81a1001606040268ca08017008c7188283030a38ec00a8e37012e00046b5800b1942018c01e80eb00d33c24773400b801638cc0118e31050638ec0d08001007638d40348e39002a38dc04b800301e615149758763008b04bc828403b87fe36da005c0231c620a0c0c28e3b002a38dc04b80011ad601fc24b803b1942011400580a31a2a026c03a80151c6e0ddc0008d6b009201fc1cf873f0d920482051c4251bc1011600a8e37012e38ec0118e31030a0a0c01d8ca1000235ac022809b1a2a039421286c30d71026e1f29122808b38ec0118e31008a02260798e38808b005471b8097030a0a0c01d8ca106ee00046b5849700923cec39e8045073d00ee03183f701d63c2401d4075883e3802011ce3b000235ac03f8e390a8a008c19d8ca08047004c68a8e3b1c7215140798e3d0342005471b80011ad6013403a8e35004638cc21080890135008e20180228137108443440238026008a03ac0030132184c71f819f002a38dc22e80df04de0a247158ea90ec20d443c18e330bb20df41ff9000809b00041f28db68047448c68a40158026345400a804d004638f403a8dc51c7600046b5807f000602cc2188e391c660fcc2a0849709a600046b5810900fe1dbc7888fe6802b008c00a8e3c804700046b580751b8a04240098d151c76008c2188e391c66026c65080ef0d89026e01180131a2a10c47198e39083e38ec0008d6b0146026c71a40a38046004c68a80011ad638ec2188e33092e38e41f99179080226ca011c0131a2a000c05a80011ad6028c719845900ea37140098d151c7601fc0018245014a008c0268057083a32846ff84d707ee147c6ed81ed04de08e471481bf04661c0c79e93251c7102960098d15000602ca051c0130146345204dc0a710d101d60098d15013e000c03a8e3d08b213bc0ce80df0fbe05e4018801f022602c483082370656184c144882f17dd022639e875d04f501d60098d151c72005471d85410a3200046b58e01086238cc8bc8497240e273a021c003265d005671d80011ad6328401e807f18e638e2009ce3901d200046b5804300fe38ec03a8e3307e6125c7f980130d62005409840759c7638e407480011ad6010c00180bf06fa01d471b84230886029405d86b507ca0fe43b18ca108da014c3d98541250e38f203ac0bf06fa38ec71c80011ad6010c03f809b00ea38f42a0844701763f2420f8ca11d36014c1ff86ee80eb02fc04d8e3b1c72000400180751bb6151407b8ca100a60ffc0af808880eb02fc04d837d000605dc04f80011ad6010c03f88b30186107c74d833909ae01d46e240bf9c7638e407480011ad6010c050807f1c6a0fb422280bb083e108c71b809f06fe02fc6ed80c517ae0ce427592db1b8a129c26b80c7194201d42dd40c786fe014c8e98dca818b38e471a84451c760fb403f8e3d0a8211bc3ac83931b4902fe22280011ad6010c1f680bb084638dc20f80e900fe151451b875f0dd206943d781871b8a0ce471e40a38006242204dc3e50006) (ReplayFast.packedGroup 6 0xd412a80cb01ba02341f184bb016203c415d88e1031a1fd2058cfbd0161044631f90ed05fa3bb40a88111033604e40a78191097218fc314861d08fe060487682fd0c7e066c31484bb101623a43fa80f90319064677690ed05fa18fc0cd8139032205120a7ceed21da0bf431f819b0272053c0c8c3670321053e77690ed05fa18fc0cd81390c52053a0ced0ed05fa18a40c684ba83231fd447a418d86c63a620a7c19b028a001c25c861d08fe060447a814f0446318c6328c6b190231a20c0c5831ffd04e65ec92af2276023c12380fd11ea04e410f8d431ac6051c69841118c7e43b417e8175032204420bac1f702524a1c8b14111822242240a890ed05fa3bb431481750fea0d741b388f3028a053c1118c6b18a60b540c7818100ae44ac3698f63048a098c44c8c5b0a26070c08b84c3162e2c4c3f48b1483030f2c6338c63000e109421c8c6907e62c420bac15121da0bf477688f4822318fc87682fd1dda14e481380d301b6117408884b7117633d423f8e8b198a05141b0836706b60c843fa89731489044612a805d0221054631f90ed05fa18a40a8818d06fa06040ba92e0830343b417e92af18b235d46b983f90301063687682fd255e18fc0cd8c591aea35c41f88181908e23a20a8c63f21da0bf40c68181114a23a40a8819b915204a20a8d0ed05fa18a46b78c591aea35cc6b88151190235140038363097603e474c418197b244ec70382471ad2001c0c0824f1aa106360c68191811e02340669190831b328c4748191250e06348b18128832307dc0c6cc59108e35d20c5c5cd073a06b20c4c4871dee36620a0c141193d061e31d8799153a1a2c2c741819ae6001c6b888571add05de7e18fdb04d905d6664927e82e709b402887e082e3410485a416b8c260db20aacf471351053e0a78c751965053e69b8c708283051447d8141028631ba0a2cf331cba08941118d50828323ec63a413f879a367209cc8f91bd236c409f8d78826b324464783f71be104c63338fcb0e3e124a097cf45135101a604c90c500d20ab2096c55d1f06079444b41219a0201ca08bc4cd098e273a089c955023a252a087d11b072e0e644e0410d826e325c46f4109824a048c24188650b51041648988428077346401d410182821fda001c01f000503de880828481e33f9413340eb8ad615ba074c8490705039e2808b22801b17b400640e3852e0aa206cc4891c4103460ac8fbe818f40fc2a640c5971a2cba05fc5b1017e279a061c5831d2a1fea05fc5a513ca18cc4c280bf065e265c922910715b502fe2d980c3017e0abc0e788af02b6256492289b7018a01cc4a18cdb193d03162d989b70b06328a05fc64f05fe169492280be81873f9474388ac817f073c149800081771594942838d083a037406680db10f100ee01d80c0816b44ec957843e81671c5c7c140aba10a01ca053c5110789028e0e2806c80ff2c945288af124922aaa02cc5670b0900f668c8059007a1bdc2f9403d80b200f4289889280b31fc401ec07f2532159403f929d007a142c59f8e450aa900f603f8059007a1594051845b0a5216947c0920d0e11028e2b2841d22660e344eb858480ff028c03f8565116e016401e85b1061e10748998033071a161481f86011dfa262417f8e0102b9028e03f8565116e4c1401e81b70b4a16cc1e58565116e34642f985e50b7e02e45bd81ed22da0c9a040c33f222901fe83f8d1900fe083401e856501b202dc2d280590b923a1c45b85b30b623df417f808f010201cc4c840818b66020203fc03d065201fa040c5831df6203c1f187ad136101fe3158d190aca201c2d8803d00b222dc2e4824120fe19bc05380d9016e040c03f80c90ba6445442d832f18360bfc3178081003a3d8428c807312ea26744fa898b12ba492c33d407f81921854244888d0da2216a02cc1c5007b159402c8585007a218486585f2807b16cc2d2803d0aca346431585f100fe362473b9263065a028a053c54f0039028e37b836d05ba180203fc56500b2178c01e8e610c9a18ac03f930512f6187a03fc5650b0a3464942838f10a900f62b280590b0a01fc2858509007a414a03fc565241e01642c285b100fe036c0d78f7d05fe43d49428efb083901fe2b280590b0a16940e388071a320d4c151907f250a178c29a820c80b3159468c920f00b23c2c2888ef90a520ac42ac40598aca160c03f920f07f616942d98df3100e16c468c862b1a9e21cc19680a30a5a14a43e480df04da01645ae80a586a6272a051c5650b6616946f984ba80ff160c2d885b30b4a18ac28585e90a4614c47948b3f1a9e3b44196902f02ea31848d3819b10bd013603f804d062607d203fc313009f013c03f409ba5d2282c4fc81e9144902266ea8a651576078458340138de2004a03fc50f082e43ec2fe8279051617242e381b302e2186410684f301561e92013c0270959013e20b850f009e19bc18a8fb4809f0134287860f0c5a1b940b9804f087a431c6dd918680eb011c606404f8c1e1b940b9804d0a1e18a404e8d9501564bbc120804f006d0136287832b009a105c5ba82af00ea09b413280ad003617ca03ac4170a1e0cac33787f9009a01d412e8e1080eb0abc308832b11ae09a477580ad0c2617ca034c4a50f8d013e42285b8809b143c27b84f480931a3437340458ef61cb41864043876201ca01ec62b1d85)))) (q (q (q (ReplayFast.packedGroup 6 0x3c141b740b386862062050c1551309027e04f81f88103020464883f3026902060408c8a813b0abc45890f480ab0cb4316866f00aa02841db83a52016143405980c7013a00da059c03301660284015900b065a0abc13687cd0179031e01880a1076a0edc0fc405581420edc1da832d00a902f617f83708167028423f863f07fa12e2050c5b32112028401587c481430abc196900b211200cc0158f6f04ca09b47438e0105be005c17f810c805700ac844900b212e027c2d9832d11ae28e423283d9055e266c5f7409f806a02762b8809c80d30cb4316866e80570cb4316866f00d20e941da847f0e8e402c019832d0a1a128c0158055805a0152015c02b0f9a065c1af88db036239fc11c834906a500ae196809f122a08ec012803702ba48cc0154069915e0e9423f874720160cb431687cd00d2421c1b2812311a209a413681c9006d01a60d881ab20161f341d283b508fe1d1c196850d0946027c7cd8068813f07e40e6809d8476029a034c32d04d6083c6fb80df02f200dc1ed9233097101761578968803f017400f405b8e1a32641fa83ea803f007c093405583f23e6a019c033057e0b0402a805b013e00dc1c2930080b700cc30d82bf0582015423f85c9013a00dc02d837d254d016e02a8033057e0b0430d85c9013a00dc2e180a1057a193423f862d207e0e3c1ef805b25ee04247b580690166383417b82ea8167193405e406980b600cc30d85c9013a015415f82c1006e193405082bd02124bdc81f85c3065a178429e80690831016e01982c10142049c02ac0a100b60152050c32d25fe4c0401980a10c3611fc1048e9b21120edc9778df2814f171466c85c8814300cc15f82c1065a02847cd8037198e00cc15f832d01423e6c1a640a18066186c5b38033057e0b0405082db03f1028601982bf069900ce0198e0f0aca15c4326832d08fe18b484480eb01420edc0fc8f9b0b5d020664883f9026900ce019864d1c1e1594196847f0c5a02f47cd85af00ab01543fd40339c1e15942b889330c9a0cb400f80330c9a0d1c063403385ea413c731402b87fe0c0a00fc0a10102122c019801f0056029c6d392c10c5a14542fb822a814f18ac040801f0c9a349497140a18c9a0ff41814081806200ac01988c70c9a0c0c1fe8e61095101c60978984809f051452d8a53146218f450d404987b60c0c34484b8803323a41678c7118d5005e02480810b6243b417e88df01423bb40538cd3022601c42d5804f14a2288452788430e361c543c980171402173c36d401799a643b47768a21149e29442ae8851109a18fc17e88df048a0cb444c8a4b0cba2a740c3837908fa081410385b712a20e6c1578019002e1c4c08b82a11af1013e2d5807121da0bf446f80a11dda029c6698113009e0cb444c80b3144a2964934801714bd02ce1cc8cf2809f16dc87681f505fa237c776862912a2131c1cc8d63144a041452c850f063e013c1aa8089145e0cc46be4071a1da0bf405080a711be334c08980711b0a02cc2638cf28167334c5278e4f14020cb400b811719e501c62d590ed05fa18fc4a6839111be02840538cd302261fd41ae8363016601c425c861d090e25544ab83210c7a253a059c37d07fa0f8c94392071d81029e31f86290252066c23f900b24720eec053859125c5028687682fd11be028405984cd19e502ce2d585b121da18fc17e80b30b6e029a059c63f0b6e237c0598113078210346c240b3829e029e0ba819a814316c405089590b6e43b417e88df1dda029c094811317ea288451f8a4f078210342e68bcb24c1028687682fd11be124408e81290b6216dc4a883c1081a1c02040c94b009316ac02440718e6212ea024c5b721da0bf477680f1023204440248247010201c4047c58300be1d240fa40818092046402b80810b06103c8064081a1da012417e8247022204647768071a112393416780710406328a038c8e5132604744bc404980e20abc038832d0c7e43b417e80491f86044408c8eed029e050472688e311ca080c15b863b01021e6c3cf80b30d3a446c16b8d250ff20cbc2c2836d086a1f32040d0ed05fa18fc08c814f1c9a3bb40248fc30222050447188e50c760adc1018071065a02041b6832f05ae1c8c0598916810318fc87682fd009204640a78e4d01f243b417e85b1033a04fc88d4071a1da0bf40248fc3022204647768081011e488c0a08070811f42246698828811b18ec2354081a1da0bf47e180a102320a641b380fb03fa342c6698e4d0232334c91187f5120e004c10e911a8093046431f90ed05fa3bb4024836717b21fec0a787f501b101263fd8111023218fc87682fd1dda02040a780d90282023c046926d01960084024824281b3488c038c8e302721c6c92488e4809343b417e863f0232053c16792231c9a02040888eed0c52445488b831b062e309c06c8637009201c4957808f019a0f8c4b192a311d6144c88d8dbb021e1bec6e88e1f029a23d2024ce4d0232327c0a0825711c623d447688e503c2324c4608cef08d601247ca4081823218fc87682fd029e488c68d824b0286238c0c088e701020ad40a8924c810318fc8768629065244b4040832501b2332430f84871d15060693381518e3604e63c98138829f11fc84484b919d212da09cce4d214a245a088ceed1f0103c687682fd1dda18a40888e8704323f9410d90470042) (ReplayFast.packedGroup 6 0x50c0a6c00f12cd050e4de80f7029a263c31a803d0aca01ac2d289510ca6050c3db85d10e2e49244c28ad315ba2b4456c802f21fe2b540268ac8829b263c2b280ab03b6243c4be41438c42059490c40cfa106033a083c32f1d91038e32782cb121e1c7c49e917681c33c04769908f1105037e0368986819b18d40ef40c3a0ba1522047c939106e24aa040c6510f6e1c5c6dd8f451ef62c3a01dc0b70be500964c680199e8a26ba007c0250032003c196803d0c5619bc0198516804b0abc2f98025215602b42df87fb0b0610e2012c62b065a19bc00c884906820abc2f98815001e00f405980c3115e15a46de8fab0ffa41e200dca67099628a200cd18b065a18ac33780190b061fec40a85b1018610d44e5820f1e0900662d985b1004a0bfc00c85bf001e0cb4424803d0c5615a400d815922461fec21c81f10cde0d3428b401b8b62009417f813d00760abc40a80190b4a0a44874803d001e091400d835d047a0d4c0bf8ca3010232b49818273054a40543884025902a00642df8291001e073c87a8025032e251c1a9403b8ba600642d290e90b6216cc40a8951131e00ec0e78001065e080c4f887cb16bd00ee2d8881500320a442e9800f007a006c19785b3102a263c2d88019065a18ac2b2823d0cde3c14061858503b626f43e5890f15b9006e17f8849115e272c6de81ab01bd006601e85b3001e2054157832d115a09a400c91d112d2033429e8f051ffa0c44654838b22d9006619682af04d218ac33784331ff9003e2d9862b065a00640718375102a212400788ad013a0d2c0f881ef0b020324246803b1ffa0d4c20d88be801f462c00d862b065a19bc17985b121ea00641ba82af109200f42f1838916a204a4007401b8c56006400d82dd10d9006e8c58487102a00647a1862b065a038c1ba801b0b7e13ea00dc19f00760d4a00cc32d0c560dd402e80190522462a00cc32d0c560dd402e88af055e17cc00c8533032a16fc5584019855e00f4179832d0c560dd445785b300ba169487485b10cde09140a1852f09ca006c32a80e1139606c407e87fb011e0b4c49481290032328c65f8cad18fe09fc152870f0d9e449474881071a810066094801882870abc2f985b1090e212406f90791395037e58d80de82830cb431582150ff619bc21a92a2827f174400a40f183d203c200cc01912a101661d68058826b0ef40394121801a1edc31087a10e323f82006c1350ca6489409092ef0ad6177c412813f0286062490387f1001a05020a1cbf3104a177c2b592ef254e41e474d83e10fe205062f9920f103504fe2448385254d04e69128652826b201c090c3a70cae3d2c09a813f0066050409c8121068a23a42678b5a828304fc32986331e960f942d685b316bd04fe09a80330cae194c3198f4b027e132c0a085ad157a031c5c941419372031c54f413f9716031c55b4139919a132c45a41358cae194c3198f4b0c9e2d842d68b8282430bdc34b81208123024435b412f81223caa093c0912021048e04892ea823b0244323411781222362088c0911f39043e0488f3a821b0244347400f9252003c65d8c77059e08542288e64802325f400881e512a100464be908f021e18b40868011022e20940118214821f04f42b98029021e2b7456985ef0e522b4416786a915aa05bc20b804d1702164a087c13d021e3d2c3db82cf1a79043e09e857300522d4c498811d2481043608681db021e0444288862d0246045e2b980291196045c3db4123806629b208bc7171e8a26848348966822729b44dd927d1515044684785cf08bd043e086813d059e076c2b9802911961edc69e897c821b15cc97885df03ea09642f94109930a3fd44d440b9a1ea02e48c54105872e1e52078c5cf0af103062e781e923c502fe32987b70e2e3d144d340b78b7e10e204bcb8714be080c5954095979e2e5c0a48bbe8127076c0904003800605f2048c097012203c40498095016e01b40518f4b074e02fa05bc0b7012203c40608f4b11a9030605b80970126025443e8ee11446227204bc0b701e2030404880f11e9604240828097110d042607880911e9602dc46a80978bce025a082c1e501e202447a583a710b902de04880b701e103060368091112a18d432980f0817f221c770889e816f169404bd1df106902463db80911062025c0868810812f028c0784091820a1edc0ee8091012e013401d40978f6e1de43158fc509fa00f404880bf012e03c419480b71c5a01cc0ed80c0812f024c04b887509be146c28c910b110d03063bc87170126025c8ec888f235a138205bc7b701221de438b8109102e473406040918c563f1419487790e2e03c4327810f0aca02440268e2d0212205c8ec81db0b0a10d42178110812315943158fc50126024404a80b702260e3408b80a709d233fa08bc113016e043c3158fc50b7e46cc2d2820b022e3d0c2748708822f024c0488d031136341a089c0f10c9e02dc2b2810f0223170c7fe8d050bca178c7a183290be20da488a823f05fd043e19180f0820b20743db872b0209042604980970211043639591c2821321c482c8874820b44fc40840fb83aa4a6a078c0171079031e06c80c70e9d036606c8215048a15cc0fa40d99e961edc3c780d90b9e12049238f4b0f6e03642e78245245e0a3a06cc165018e173c8478e84818f0e9c036401b855e17cc00d834a817b)) (q (ReplayFast.packedGroup 6 0xfcc0084005800a1eea004c0010be5001604080610a320004315866b0c5200142d685f30ba600247d690e9173e09943f980f700b50026000866b007e0db4002808117622ebc01f8b9d0a8a19a42ac800117462e84139806700c617cc0168ba907ca01843088681052e067c7b58b991dae051c0c18009175a44a42df8b9b1bba042c1698f96807f00fc002835d174900fe305861105ea00145d880010cd618a41b48f6d05fd00b61fe8080800b02041fe8005187e311c020802d181a01a40e0806b188900b60008c2f010216b41f2862b03ea197c1228b8f1849001604083fd0c5618b40238005008200b43218bc8800b011c040800107fa16b448f862b0c5a00fc35086cb000a07d4820865f048a024477e8001012a2f145e68ccf17850016002804b00d700042f985d300c21464315866b0c5217842df82650fe6016e8c7808880970014023806117822f540a48fd5261e2f9a01fc08107ca0004315862d00f604f40a4809517b605c4025803e800b02041fe8079008e0004040891f07ca18ac316806b0eba3cf4002807b00fa04f404a817100b50016002802c80f302042d6860d21d21722035c0010102247c1f2862b00d607d41228005012201e404083e5000230b483e8c2a812302041f28001012100163348437008e0004315866b0072001402085a1185230f460e8c3b17be2f2416f844304e6052408e8bf0812330a45c78c1c80f32e3c610907d184501ae016805b00f201ac0488be1184205241534079800200b402d8c29183a01e45ef409181020f94000891f00b601f4355876300d641f46118be300f309cc0a480788103025c040801101220fc41fc8c40812f02040088091000217cc08a932a8123020400880010be62ebc1f683f3175604545d4408197620184000862b0c5a025c22e80d7185e30fc1e08ec506fa3f7420f8bbd1b4e482c5f28bcf0122020460640d7a03a004204bcc4300220fbc62340918b36016a03cc0ed00f1020612781ea80d700046168ba3038230aa034c0010a55018e000891f01ea2e8a030c60b0c1e12da02dc05b00c22e7c1118bfa80c30894413405b80022e8c5ff82211825012e1128802807f00045ff80ed00f605245ea402d805a2ea40258b9e805b010401f8c068003016c01680010c161844178835b2629016e000860f0b361b32014c367005100b600085870c560abc15981f503760d242d685f1005a0d6c1b3805b10a62fac6058bd5180630445fd84490fad016e1ad80110c5607d400086110c5218b48d98f51125e166c6fa8021006a0f1c02d8cbd0fe6026c044833100da2a4451781e1159d00b600085ad002218ac15781f50c5218b460087f300da1e8c2628c3680030004315860b0c52183c24a85b880271fcc5e040018c1a0acc0008b670691000631480690c560abc0fa862d000223dc3f98b9f18020d9c5f5814b23cd0006157802d0c5218ac0fa83af083e00045cf8bfb1816300403185f10b7203bc1b3835b18220f945f58c0305020202000c2af005a01a4035862b0c5a022406b800105b21c2a000c0d7055e18ac034801305a600b430586110992024404b82ed0002382c1af8060812f00b43058611012d0186157862b0026132431883af044203fc8c787a70a32064c13f8e590de61bd406c872f13ee018419b40ff844200fc14091730df23c943a686a10cd218ac31485b91a8e0f9424290dd26820f6c62040918c560abc1d7841f0c522e845d2806706ce0d6c2f885b9173a2e9c5d78bb307ca03cc363827f0121035e157862b00d2004c31687a3099200b43058611186e025e1ad82f481030614048406b8c5218ac0fa862d05fe2e9460080010fe6026c009822100da293c68f8a1880d318ac31485b90c560abc0fa806903760acc1a482ab005a19a43148ce10be201ac4f887f317f6302c6088c0d018a16242a2854118122fac60783db103501ae2f8866919c218ac15781f503760acc09e862d00da0ebc035808101fe040404b80d71201025e3158bfb17d6151404b41018c1a06ac20840ff8c5607d43168c231816025c06bc4c10f45020631581f5188e30dc6068c251762312c077844906b6026c1108089007e0a040978335187101ae599862b0ca61ed439087b70e2e01ac8df8047010101ae3158b03158a286458380d7159d01a6016861105ee3ada016c069050e182c3078d2b01fe0084016808b1d96086c39386ff016501a68728287055e18ac305862d0c1e086c10b82d3004200c401a806906ce12dc25c928707ca01ac09587f51f6e004c5f58bd502022f02035c62d00d20d9c96440698c2218b45e3812b02c600a61af82ee8023005c0a189b9137a01b44de8143029a26e40148011022601a403589be80d313f4034816480d726f40a180291372053400889b7028626e44de8621001a1ee403586ed0b9a044c15781430066053c17b85b9039e43d497792f10362472c410414f82260abc4de8143137200343da8e8d059e1a4c4a885b9134a177c2b58ad1191a2b52089c9bd028600a44dc814d014600343db871702250046051800d0f6e1c5c00888e905ee06d487a811383c6044a0a6c00d0f6e26e433f897c828726f40a1814d048a03dc01e897d029e20ec4e3414f81ee26f400687b70e2e2544933803d029e01344d0414f937a00343db871712a249343038565137e26d448889b68287) (ReplayFast.packedGroup 6 0x3dc003864d00664bdc23f819924d61a6c05d81fb0d060852003c1b500b6001c015900b075d016e003806d034203dc02d80df15de2b1458386352372146428d8009090e479458184870a3203dc583887f143243fc567907b007e0eba06fc06d133201b402d8833000e068406f80e301db16b400340e3949e03dc4f78b7f21fe243c59e803f0f45037e41980f713de18c426091b90ca2146428d895b0f6e002438b84870a4247944f590ff007e26aa06cc1a30011035e07b826100221af41ee8eba81ab0e5400840cd821229844c240bb8a1a02ea05fc04d001100762a7801d2315000e0b68405002100060008002817700042b640b580023dca04dc0011e51025e0008354812b000477f40918002123a047c001117d02260008e92810b000442c40818002498a03fc0011c1101f6000886e80f7000493f40798002212a03ac001204501ae0008fc480d30004871406780020d92031c0011d5d0186000866e80a7000430f4047926e498404d403996160ae45a040258a1e002200dc007001e001c2d2806125463bec6c4864f008e03dc0ed8011007a098406686510f7a1bf43db87171c92014c012801b093e2c24563820301aa08a2012c007008e00940308ed70012004401e82610b4a03343288565005e00e2029c98523b2265a01cc053000e169403092a31df636243278047004a3b5c0048011007a098406686510f7e1e2c3da8e8d0f7a1e743db87790e2e107c2b28165139e01fc6cf85471476244484985d70ba60f9c1fa86031c5e41fc2c78f611ec6101c033803900a2313c34c907680a7001c2d2806125463bec6c4864f008e009476b8011007a098406686510f6a3a343db876500a6174c0318e2e80c30044003803d008e09842d280f7019a19443df878b0f6a3a343db87790eca1c5c1c88069001220044e7806b00c201d403c8af523b22ca203cc007008e004401e82610aca169406686510f7e1e2c1c880690f6e1d940048801139e1de43da8e8d00d6018403a89110c0e038c4c0406181ee2a0c538886300c22aba03ac1e1130101ae004880101ee29544268a13144201860308f0e80d3001c0bd802480a703dc0048801139e367c0298a55155e078457a405381ee20044e78d9f1db50096003804700e61144000800700e63464023803d001e009428b8fc5017500960038073001e00947b080510b4a3bec6c4816d00210096000800710c2174c7fe8011007a011c13080f70b4a033432887b70e2e01cc0078efb1b12076c25d851909c6463c7e28024808f001c00880470b4a15940558efb0b063624029806922423d8484b80a680d3160c77d85651e4e029c031cf6100a205b2029c0070aca02ac2c18876808f003c00340419772054a003c01101be0104003806d127203dc02387b70e2e446c4218998800f010406f806d0022001c268808f12420464786400780a6037c789800680c3146c74784ff0a364ac46cf8a3b2126167419a83330a8e119c09181110eaa1b7c7e0907709ba11ec2054047a0e648f2020c06d008e018402040478082018c036804701be0044265909102321b043ab406380820044031834f04c1018e020806d00c3011c07b800700c201344d58e8f13dd018628c8007008201b402380f7009a3c0c4d585fb13dd010600880f700da018403189ef04c2016c004851b0c9e1ffc2e98041080e41242dc4063849a011a030c047049a014e023851501be0044843806d0bfe48bc08c806d01ee3c3c59887ef161d011e1d780df00da00440238053042a076c03084cb121e2caa030c06d042a076c90f405b80da278a029c0f700da011c06f801100a6145402d8f8b1661016e008805b008e014c03082f30011018626590730f6a3a342c6405b8022037c02380530a2a01b47c58b2a80a701b44f1826101ee01b44f790730f7e1e2c3da8e8d065a266402583570011012e0008374808f0004196806d01ee0044343866f1e52144c00489ef0c62274483a89c4808327bc3bb89d0807f00042768fc4805b0e6400840139a3200fa004c0411306004c0e2802d13be03dc4f08631001202fa020c9830026071401689df01ee278431880bf03b6050466e403f9cc2159423f85150956233a016ceed0027005c4ef801300da276a009c01713be260c0078995121e00264b681e112ad001e0368998800b0e747e54001801200fc00280010cd6004c7d48006802723bc0024007800a448c002802d002605640208047000e01d4020862b0c521fca003c00117822f141278006808f18a44ba4013808200b400280010c5619ac314862d048e44ec1368c770096004a020c02d000a01040ad80fd000219a4315866b02ee3f0c461843f075d010631680f70ba6010428c8053231e309c020804700b60bdc016405b800a0214000866b059205aa023c053008e0014000862b0c5230bc2dc912311de161c2cb8bbd181a06f46124053805a0014334862d007e00440298159179e15641304053800a19a412380b50429010602080050c16183c20084b280970014316815902510106020862d000a18ac305860f002209840258c3f00a63ec4259404b8c5a09843158c4717ee273c1cc89e2808319a42a9402d805a00fe00284010f7500b661a803f186600b461b403f986a004401f83e7186100fe00286690c5618b402983c1078e0dfc891843a805b001408a84011862))) (q (q (ReplayFast.packedGroup 6 0x2a8a040c00115d101fe000895c80fb00044e440778002279a039c00112e901c60008af280cf0004593405b8002299a028c001155901260008b728087000459a403f80022e12017c001161500ae00089ac805300044fa40238002291a00dc00113150066000899c80270004529400d80022752003c2bd00a5000600d80010026001c07b89ef00ce0cb446b802313d600fc03b400780260cb446b802900020034019864d0f6e1c5c00c802f042a00ac0ed9041081e0b4488d800701060214243809e805f004c0198001005e446c00687b70eca00cc07b832d0002033c044800912820b1c4e8402f803200343db8717002603dc196802f000e10040678089254e1e24004847300b500be00988d70052000408c80991e8e0b3415a8705135500a6000801b130d001e003815c8037003c009c0010026261c00980290086004403992a30aca019c1c880ab01ee04e43db876500362bd47ec807c8037004c01480430036346403992a30756159409a8865007a019c07b8139130a15940bd864d0012014c23989108053004c4b08013007a2614014856500ce071c07b802f00a20af44c681070091014600980f700ce00f409c87b51d1a26144c69285082e00242b28d9f0ba6218490790c8805f004c07b803d242e263422087188027008c00981f5005e01440f080710002193c094911b05a2355c38f82ff0f820032038c02300a2078407b80130002019c0038139121e1edc38b82d10232266417b815e80a3004c0008970805f004c0fa82152016006632780670b71004e0178023002607842b280f7007a0144014800d0f6e1c5c16580710c0e05ec0048911003100be0ee80288027014401481c5051a004c07b8029001a00f42b2897712de25ac017807d82f60022028c21503b615940338efb01ee04e43db871705960ad403e85b32006362403f80a71ec20144001407f8aca01fc00d407d83b6019c07b81390f6e1c5c16582b50aca16cc707801a80ef00044cc90ff135501b6289806a80cf019c2d280ec80cf019c15f82bd04be4bc42ef929b0be5016e07b87b51d1a1edc3bc800100b5019e03b856b0b4a01fc325805308e601f403685130bbe17cc033855880fb15ac00480f7001a1694000891113dd01de2b5807f0102192c02980770a4a17e410a90cb25de472c1c540778b4a0eba036c00113c5008e057806d001e01f403b80bf00ee008c04980a30996004480589548147024c011851b09fe01dc036807d060241cc51d87970ffe1edc3df844905061de43c5909301e60614051840709b6137c23e81690dbe201408840a39db22552049c0230a3601b426087770ffe101c49f4077804614fc6c9894900ee254a03ec00112b6252c2d9807d003600343db8717129e024c7a2407d8b66028c4a58023129e02bc2e5907303b601cc00d8955101215949518135005e0eac03e8008815f03dc4af40a38046132c2d980108047008c036c00112b500a62d9801a804700f44ac400180da02bc0368001042a008c196800d0f6e1c5c000857303b602c405185cd016a026c01440b5801a1edc38b81db0162028c10087eb139d028e0008adf01463d1459c40b183b6000400687b70162004405a839d014625fc00687b70e2e00047a289a2816b1e3c3f1857b0afe15742e685ad15cd02c6011832d001a1edc3b287170f1e000410a81db00c2028c27e80b50af602c430181e6816b04147a28f7081631e3c3f1857f0b9a2b7a057c0330045000600080230ae6193c050c25f0b7102662ba84f5082e02bc2468aa68003008c157806d004600040588099015a02842f940b18002008c0368849055e17cc5b180a191460832000d00b01ee0004036800d0f6a3a343db8717004602c405180e9055e17cc00485d3016a34f405081e51b3e257a05ac0f7001a1ed47468c271b3e23c44e740b18faa008a057c23b04f1000603680230faa2614196800d0f6a3a3415780e91c5a0024349898501ee00343db87650ae62bd46728119184e0bdc000815e809300343da8e8d0f963bc48cb85d301b1008e03680f70ae602bc2e780c7075e1a7c0119083009102be2b98dbb12c2028c036800d0f6e1c5c7a2896480df13cc004404981c20482015c643042900a607b8009001a1ee43108f1b024214ec5758501124a28fa003c1b50003001c12880af005200ac07b80070c9a06840d881ab016201bc1af8359000247bc1f492bf0dae22ec35e926b0a3207b423080110dca20846a580ba80030d7c0d580290056001c09e82e7009236cc7298e410b36165c03f8e69000239bc6e3827708a639b407a92b880930844173864d04c2035c00880d307c20124041840502c20ecc05a406f8162497c393806f05d502c61a1821280df0a7c03740af85ee001a02dc9ef08f2278a01bc1970fce2372014c05b000e0bdc0d8803700420afc75b802921d23e9c0588ef4806f001c17b805b006e07fc17b832d042a02bc731822d04d900de00382f7006e0b0494540378356001c12880c301ee193401b848903f20854209926a8187016c19688d680b703dc00380c30a324534004805b13de146c4f1405b818e016c28d8976818700ac003800d0f7e1e2c0d080c3018e037a061c165001a1efc3c587b70e2e25c44f180c315de293c93381c51679037e0b2896b12de030e26085488177059413080c313c6016e063896e8057) (ReplayFast.packedGroup 6 0x4f431c851b01ae169403f80c703c24924101808d0e361c543928065031e1bf474683330cfa089c33a86cf053a175408740138652018401280030036071400c80f7003e014401f89cf0b9e18e428d80d70b4a01c400980c705a2080c38d87150dfa3a3411391dd0ce9007e1948061004a006c0e28019108611d432e80030e361c5438e86fd0ed2039c163801f0b66035c11880d8803f00b4293806901a601ec06b81e104521694062401d803a035a008c5ad0b4a035c061802d0afd000e0088017000600bc2dc800122d624cc2ef80fb0be5004691780170006000407b801101ae00bc013801f0046012200fc02701ee035c010865d016a015c03540118006005c003c001015d000e003802f0b4a3e0400780170006160c039801900fe031c101801b03c2492438d86fd0452381403c8e028007422400880030b0640a2008c02f0062003c23f80590b4a4aac30b80032052001c0358041118e004475f8fdf079603747c081d703b1004600b802f0062003c6808003205201fc41485a5024a04f406380070066055c0ac8075012e3e0412b8c9f0702007c048808f0022039463e8ca7022e3302019c06b01ee00cc75e8be9017a022a019c5a502c6224c7c08c9680631694001802f002e001c0678e0705fe04dc4498f81192e01fa001c02f1a4a128c2c280570cda003c00187a900620b0c76781c91bf24b52001c4a30b0a003c33687a9006a095406885a51912000a017c5b30b5a005c07b80c7000e402c02a80af01ae030c013802f0086196c03789fd008d00be06180d70aba402c05780f70ece00ba010c0c31d69007e00f8c4f00f234a200fc091011e3142003c01f000e1934019847f08ee018c0f9401f800e007c00383bf006600843d49088803f0efc9514007800e007c32685b708fe00cc28a8057007203ac02940398c9a186c15e92a70bea025200fc0070a2a00cc05780d7003601cc0f480570cba13f449b89fd00dd001e843800720520bec00f4007800e00cc23f803900e5001e00d803308fe001c2ad9087023201cc06b85cf244100e6013801b01ee02d401c4043808604b402d404f809e01aa025c0170fda00343f6801700fe02ac0da808103a6006402580730036492476f87f100fa17443128ce11e36013a040c7ed002e01fc05581b50fe2012c0398027003601f401581e106d501c6038805103c2004a037c6230261017606b81e50035012604080830092196c078400980ba009472a800900de00c49614087809a16c4063856501ee001c00785b300d6015c012807f1c92026c95181db0036009c043807d01aa00fc03380510cb604fa043c0270032080c8ec8c1f1dbe01cc043807c8137160c04d807303c2006a04dc0270032080c5fe80730036492403e8edf010d001e326800680230f3c008409388ce0042048c3ed0021023e1f8801080f70fdc008407987f20042034c4bf0021017e26b8516801313e4004405d882e002202bc50d0011013e2858008809b121c004404b802e000201dc843010100e63c880d6804f00ec01c804d0126012c324847f106e13f42b5807b004e01a4978404d809a012c324803b007240fc23f886b106e02fc34d8f672066106c2b5807b00f20b92026c03b007240fc23f83b911220eb425a80be809700ec01c804b1e6202fa025c03b026600ec805804b018e00e406b855d00e610b400d80c10031012e01d8687007100ee0588039210602ea01cc039014e028c0b283b91dad00e605180a7009a035c0518165014e1994015807f0036079462e84f0806f03dc0144023872e004200ec5cf00e5002e32d80288003000400780a0800300ec011804f0472015c06d85ad065a01841578001115e073c5bd801d035606642f98ce705fe05dc2df87fd09f6024480581290156051403f4001a316013c2e9805d004608e402b80db10920cb405c85ad018e2054059803b006e0a54197823d0ff608bc00780d70aba018431182ff0002002c74a80b51892000c0ae83cd055a162c20f804b0f3a00243ee80cd19ee11d401c860880bb00ec011804f0472015c06d8849065a00dc14a85568077205401d40579092190201dc00f0b5a0cb403084fd03b6015c157804f04ba017c01d80c7047a035c05a855d1cea173403e4057809e09740078748809f008c196806110920abc007826904ca352c02b84332082167a011c82d015a008c157832d04d202a404e805d04ca0184424800f09da2fbc207809f20823c142b8808f09ce167a011c0cb019220b411e80a5001e0abc1968061109216b487485f30b7a08ec0568023009e1fec5b187c5001e0abc1968061109216b4056823b0be616f48748023009e1fec3a4805f16c616fc04882f30156360403e409180aa145a027c32d01f202a43f2836d05c60b7402980911986145a011c23d055e17cc1968061001e035c424809b0a2204ec37b80ab0252008c70081728047040c12e8145009e008c1ce8012815b0abc2f9800f215602b405b83b30e9103662d680c6819b01f428a800c8003000406640d7800227b201cc0010071034e0009280819f000447b404f8002013a062c0010189031e00089f0818700043f940bf8002140a05dc001196902d60008d90816300046e040af800235ea055c00118ed029e00092348147000490e4099800220e2049c001107d02260008b64810b000459040838002)) (q (ReplayFast.packedGroup 3 0x1ca008c51b08ea18dc33086630e2a3b7c7468695008a33dc33a85610abe059c086812680131594004400b8aca199428d84750f0e3b942038391250a1612004c04d00110016005806d001600f405780d7038a006c001804b009e19740028085011200ec23a871b0e2a1e4c1188011018d001601e80730cba02bc06b8027000607a40098605056e0014033401381ae07a402580270006062c006400b8026000c00580af00d6017c2d280868017006c07b81c50032002c00a40138036071400c801306520184012865d002b009c039801500fd004e1948061004a006c00181c500320adc07b801300e602ac01480770b9e) (q (ReplayFast.packedGroup 2 0x140b28007103e00aa004c07f007a0174006801b000e00f406b804b05a21c6c3c991c9018e16b4013802d10cd001e00380090ba201ca004c00900f9001e004800f000d0026000801d001e00140048005005600dc00285b3003600f42d280c7001a0ae403b809900fe01a4005809318f6047c08d801124ce) (ReplayFast.packedGroup 0 0xb8003003601fc000800503c201ca002c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29310 : (runProg 6 (evenMask 217) (s29310,get4 s29310 0) p29310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R Z5063 u84 84),Z924,Z924⟩,⟨(R u116 Z1854 116),(R Z6362 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2944 57),Z7494,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z178,(R Z4294 u90 90),Z178,Z178⟩,⟨(R u7 Z1148 7),Z5211,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,(R (R Z7808 u104 104) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),(R Z4756 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5402 u90 90),Z1447,Z1447⟩,⟨(R u62 Z2354 62),Z6921,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3519⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z7146,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4074 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5092 u84 84),Z973,Z973⟩,⟨Z1925,Z6426,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7547 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,Z4469,Z247,Z247⟩,⟨(R (R Z1204 u32 32) u56 56),Z5261,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2171,(R Z6808 u28 28),Z2171,Z2171⟩,Z3351⟩,⟨⟨(R Z462 u14 14),Z4807,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1496 u125 125),Z5462,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u43 43),(R Z6988 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3572⟩,⟨⟨Z758,(R (R Z4967 u14 14) u78 78),Z758,Z758⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨Z2659,(R Z7212 u75 75),Z2659,Z2659⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4126 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),(R Z5140 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z6634 u104 104),Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z7605,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4570,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5319 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z6851 u104 104),Z2254,Z2254⟩,Z3390⟩,⟨⟨Z548,Z4883,Z548,Z548⟩,⟨(R u96 Z1583 96),Z5586,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2459,(R Z7064 u108 108),Z2459,Z2459⟩,Z3641⟩,⟨⟨(R u1 Z823 1),(R (R Z5002 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z6114,Z1759,Z1759⟩,⟨(R u117 Z2764 117),Z7308,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3864⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨Z1116,(R Z5176 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z6739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),(R Z7742 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z334,(R (R Z4734 u14 14) u78 78),Z334,Z334⟩,⟨Z1372,(R Z5365 u90 90),Z1372,Z1372⟩,⟨Z2320,Z6890,Z2320,Z2320⟩,Z3449⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u96 Z1643 96),Z5707,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z2522 57),(R Z7090 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3694⟩,⟨⟨Z875,(R (R Z5035 u14 14) u78 78),Z875,Z875⟩,⟨(R u107 Z1808 107),(R Z6210 u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7419 u108 108),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5072 u84 84),Z938,Z938⟩,⟨Z1893,Z6374,Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z7503,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z189,Z4322,Z189,Z189⟩,⟨(R u71 Z1163 71),Z5221,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4772,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5411 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z6935,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5841,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7153 u104 104),Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4084 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5101 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1939,Z6502,Z1939,Z1939⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z285,Z4486,Z285,Z285⟩,⟨(R u120 Z1212 120),Z5271,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2186 u108 108),(R Z6814 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4842,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5472,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u107 Z2432 107),(R Z7017 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3589⟩,⟨⟨(R Z783 u32 32),(R (R Z4972 u14 14) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R u116 Z2695 116),(R Z7227 u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5147 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6690 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7614 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,(R Z5328 u90 90),Z1296,Z1296⟩,⟨Z2258,(R Z6859 u108 108),Z2258,Z2258⟩,Z3417⟩,⟨⟨Z555,(R (R (R Z4904 u14 14) u78 78) u84 84),Z555,Z555⟩,⟨(R u96 Z1588 96),Z5658,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2477 u64 64),(R Z7072 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R Z5010 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7379 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5193 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2052,(R Z6743 u104 104),Z2052,Z2052⟩,⟨(R u126 Z3205 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4739 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,(R Z5371 u90 90),Z1385,Z1385⟩,⟨Z2330,Z6894,Z2330,Z2330⟩,Z3472⟩,⟨⟨(R Z620 u14 14),(R (R Z4926 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5726,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2542 121),Z7096,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨Z882,(R (R Z5041 u14 14) u78 78),Z882,Z882⟩,⟨Z1820,Z6258,Z1820,Z1820⟩,⟨(R u120 Z2859 120),(R Z7440 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z5077 u84 84) u90 90),Z958,Z958⟩,⟨(R u117 Z1900 117),Z6398,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2953 121),Z7515,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4342,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5229,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6789 u108 108),Z2136,Z2136⟩,Z3322⟩,⟨⟨(R u65 Z422 65),(R Z4787 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1476,Z5443,Z1476,Z1476⟩,⟨(R u126 Z2386 126),(R Z6955 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨(R u7 Z723 7),(R (R Z4955 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z7175 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4099 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5113 u84 84),Z1044,Z1044⟩,⟨Z1957,(R Z6538 u28 28),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4508,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1224 120),Z5292,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2232 107),(R Z6834 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3375⟩,⟨⟨Z499,Z4848,Z499,Z499⟩,⟨Z1566,Z5498,Z1566,Z1566⟩,⟨(R u107 Z2439 107),(R Z7039 u75 75),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3611⟩,⟨⟨(R u96 Z801 96),(R (R Z4991 u14 14) u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1750,(R Z6014 u108 108),Z1750,Z1750⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7244 u75 75) u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4151 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1092,(R Z5152 u84 84),Z1092,Z1092⟩,⟨(R u7 Z1995 7),(R Z6726 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7692 u28 28) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4676,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5352 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2262,(R Z6878 u108 108),Z2262,Z2262⟩,Z3427⟩,⟨⟨Z564,(R (R (R Z4909 u14 14) u78 78) u84 84),Z564,Z564⟩,⟨Z1595,Z5670,Z1595,Z1595⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7082,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3661⟩,⟨⟨(R u65 Z851 65),(R (R Z5015 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z6170 u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2792 62),Z7403,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R Z4275 u90 90),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5198 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u56 56),(R Z6751 u75 75),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3211,Z7769,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4744 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u75 75),(R Z5377 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,Z3498⟩,⟨⟨Z641,(R (R Z4931 u14 14) u78 78),Z641,Z641⟩,⟨(R (R u96 Z1658 96) u128 128),Z5742,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7100,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3727⟩,⟨⟨Z909,(R (R Z5049 u14 14) u78 78),Z909,Z909⟩,⟨Z1827,Z6318,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7463 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4064 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z5082 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1911 117),(R Z6411 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2961 121),Z7536,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨Z2157,Z6798,Z2157,Z2157⟩,Z3328⟩,⟨⟨Z440,(R Z4793 u90 90),Z440,Z440⟩,⟨Z1485,Z5449,Z1485,Z1485⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u71 Z740 71),(R (R Z4960 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z5962 u75 75),Z1726,Z1726⟩,⟨(R u116 Z2647 116),(R (R Z7198 u75 75) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3784⟩⟩,⟨⟨⟨Z35,(R (R Z4113 u14 14) u78 78),Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5131 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6586 u108 108),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4545,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z6843 u28 28) u104 104),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3384⟩,⟨⟨(R Z518 u43 43),Z4862,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1579,Z5532,Z1579,Z1579⟩,⟨(R u107 Z2444 107),(R (R Z7043 u28 28) u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3632⟩,⟨⟨(R Z806 u78 78),(R (R Z4996 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1755,Z6042,Z1755,Z1755⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7273 u75 75) u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5166 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6735,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7713 u104 104),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5358 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6886,Z2310,Z2310⟩,Z3441⟩,⟨⟨Z586,(R (R (R Z4914 u14 14) u78 78) u84 84),Z586,Z586⟩,⟨(R u96 Z1635 96),Z5691,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7086,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3689⟩,⟨⟨Z859,(R (R Z5029 u14 14) u78 78),Z859,Z859⟩,⟨(R u107 Z1793 107),(R Z6186 u75 75),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7412,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3882⟩⟩,⟨⟨⟨Z162,(R Z4288 u90 90),Z162,Z162⟩,⟨(R u7 Z1141 7),(R Z5203 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z6755 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3234 u64 64),(R Z7778 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4750 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1427 96),(R Z5392 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2346 u125 125),(R Z6906 u75 75),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3506⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4937 u14 14) u78 78) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1668 1),Z5768,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u52 52),(R Z7124 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3735⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5058 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,Z6338,Z1836,Z1836⟩,⟨(R u57 Z2940 57),(R (R Z7479 u104 104) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4046,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R Z5066 u84 84),Z926,Z926⟩,⟨(R u116 Z1860 116),Z6366,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2945 57),(R Z7496 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z182,(R Z4306 u90 90),Z182,Z182⟩,⟨(R u7 Z1149 7),Z5212,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6779,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7823 u104 104) u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4758 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1458,(R Z5403 u90 90),Z1458,Z1458⟩,⟨(R u62 Z2356 62),Z6925,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3521⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5782,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),(R Z7147 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4076 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5095 u84 84),Z976,Z976⟩,⟨Z1928,(R Z6430 u104 104),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7548 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4470,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1205 u56 56),Z5266,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z6810,Z2180,Z2180⟩,Z3352⟩,⟨⟨Z470,Z4814,Z470,Z470⟩,⟨(R Z1497 u125 125),Z5466,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2428 107),(R Z6993 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3574⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4968 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1739,Z5986,Z1739,Z1739⟩,⟨Z2665,(R Z7214 u75 75),Z2665,Z2665⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4128 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R Z5141 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z6638 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),(R Z7607 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z5320 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z6852 u108 108),Z2255,Z2255⟩,Z3412⟩,⟨⟨Z550,Z4884,Z550,Z550⟩,⟨(R u96 Z1584 96),Z5653,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2463,Z7068,Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u1 Z828 1),(R (R Z5005 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1760,Z6118,Z1760,Z1760⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7309,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4213,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5181 u84 84),Z1119,Z1119⟩,⟨Z2035,Z6740,Z2035,Z2035⟩,⟨(R u62 Z3188 62),(R (R Z7743 u28 28) u104 104),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1374,(R Z5366 u90 90),Z1374,Z1374⟩,⟨Z2323,(R Z6891 u28 28),Z2323,Z2323⟩,Z3469⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4922 u14 14) u78 78),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u96 Z1644 96),Z5711,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2535 121),(R Z7091 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨Z877,(R (R Z5036 u14 14) u78 78),Z877,Z877⟩,⟨Z1814,(R (R Z6214 u75 75) u104 104),Z1814,Z1814⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7436,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4055 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R (R Z5073 u84 84) u90 90),Z940,Z940⟩,⟨(R Z1894 u53 53),(R Z6382 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2949 121),(R Z7508 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4326,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),Z5223,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6785,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3318⟩,⟨⟨(R u1 Z398 1),Z4774,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5417 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),Z6939,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5842,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z7154 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4092 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5104 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1940,Z6510,Z1940,Z1940⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z286,Z4490,Z286,Z286⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5272,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2187,(R Z6829 u28 28),Z2187,Z2187⟩,Z3359⟩,⟨⟨(R Z490 u90 90),Z4843,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),Z5488,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2433 107),(R Z7018 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3591⟩,⟨⟨(R u96 Z790 96),(R (R Z4973 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7240 u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5149 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6698 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R (R Z7623 u104 104) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,(R Z6864 u104 104),Z2259,Z2259⟩,Z3422⟩,⟨⟨Z557,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z557,Z557⟩,⟨(R u96 Z1589 96),Z5661,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2479 u64 64),Z7073,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R Z5011 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z6139,Z1764,Z1764⟩,⟨(R (R u117 Z2771 117) u125 125),Z7398,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4270 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5194 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2053 u56 56),(R Z6744 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4740 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1388 u75 75),(R Z5374 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,Z3475⟩,⟨⟨(R Z621 u14 14),(R (R Z4927 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5730,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7097 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3715⟩,⟨⟨Z884,(R (R Z5042 u14 14) u78 78),Z884,Z884⟩,⟨Z1822,Z6294,Z1822,Z1822⟩,⟨(R u120 Z2860 120),(R Z7446 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5078 u84 84) u90 90),Z961,Z961⟩,⟨Z1902,Z6406,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7518 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4346,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,Z6793,Z2140,Z2140⟩,Z3323⟩,⟨⟨(R u65 Z430 65),(R Z4789 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,Z5444,Z1478,Z1478⟩,⟨(R u126 Z2388 126),Z6958,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R (R Z4956 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z5856,Z1713,Z1713⟩,⟨(R u116 Z2643 116),(R Z7189 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4100 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u53 53),(R Z5114 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1959,(R Z6542 u28 28),Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4510,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5293,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6835 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3376⟩,⟨⟨Z514,Z4849,Z514,Z514⟩,⟨Z1571,Z5502,Z1571,Z1571⟩,⟨(R u107 Z2440 107),(R Z7040 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3612⟩,⟨⟨Z802,(R (R Z4992 u14 14) u78 78),Z802,Z802⟩,⟨Z1751,Z6026,Z1751,Z1751⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5155 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1996 7),(R Z6731 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7693 u28 28) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4686,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5353 u90 90),Z1341,Z1341⟩,⟨(R Z2264 u43 43),(R Z6880 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3428⟩,⟨⟨(R Z567 u28 28),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1605,Z5671,Z1605,Z1605⟩,⟨(R (R Z2503 u108 108) u128 128),Z7083,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3663⟩,⟨⟨(R u65 Z853 65),(R (R Z5016 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6174 u75 75),Z1788,Z1788⟩,⟨Z2825,Z7404,Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨Z157,(R Z4282 u90 90),Z157,Z157⟩,⟨(R u7 Z1135 7),(R Z5200 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6752 u75 75),Z2083,Z2083⟩,⟨Z3231,(R Z7771 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4745 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u75 75),(R Z5380 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2342 u125 125),Z6900,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩,⟨⟨Z644,(R (R Z4932 u14 14) u78 78),Z644,Z644⟩,⟨Z1659,Z5752,Z1659,Z1659⟩,⟨Z2560,(R Z7102 u104 104),Z2560,Z2560⟩,Z3729⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5050 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,Z6322,Z1829,Z1829⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7464 u108 108),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4066 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z5086 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1914 117),Z6414,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),Z7539,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4362,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1183,Z5253,Z1183,Z1183⟩,⟨Z2159,Z6799,Z2159,Z2159⟩,Z3337⟩,⟨⟨Z450,(R Z4794 u90 90),Z450,Z450⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨Z2404,(R Z6978 u108 108),Z2404,Z2404⟩,Z3568⟩,⟨⟨(R u71 Z745 71),(R (R Z4961 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1728,Z5966,Z1728,Z1728⟩,⟨(R u116 Z2649 116),(R Z7203 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4114 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R Z5132 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6606,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7593 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4546,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z6844 u28 28) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3385⟩,⟨⟨(R Z519 u43 43),Z4863,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1580 96),Z5536,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u107 Z2446 107),(R Z7044 u75 75),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3633⟩,⟨⟨Z811,(R (R Z4997 u14 14) u78 78),Z811,Z811⟩,⟨Z1756,Z6046,Z1756,Z1756⟩,⟨(R u117 Z2757 117),(R (R Z7274 u75 75) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5170 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7714 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4706,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5361 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2316,Z6887,Z2316,Z2316⟩,Z3443⟩,⟨⟨Z589,(R (R (R Z4915 u14 14) u78 78) u84 84),Z589,Z589⟩,⟨(R u96 Z1637 96),Z5692,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2507,Z7087,Z2507,Z2507⟩,Z3690⟩,⟨⟨Z864,(R (R Z5030 u14 14) u78 78),Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z6190 u75 75),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7413 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨Z163,(R Z4290 u90 90),Z163,Z163⟩,⟨(R u7 Z1143 7),(R Z5206 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),(R Z6757 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3237,(R (R Z7787 u104 104) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u71 Z363 71),(R Z4751 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,(R Z5397 u90 90),Z1430,Z1430⟩,⟨(R Z2347 u125 125),Z6918,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3509⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u52 52),(R (R Z7133 u28 28) u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3737⟩,⟨⟨(R Z915 u90 90),(R Z5059 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1844 u52 52),Z6350,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2941 57),Z7489,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4049 u14 14) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5067 u84 84),Z932,Z932⟩,⟨(R (R Z1866 u104 104) u108 108),Z6367,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u57 Z2946 57),(R Z7497 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z185,(R Z4308 u90 90),Z185,Z185⟩,⟨(R u71 Z1158 71),Z5215,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7827 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4762 u84 84),Z387,Z387⟩,⟨Z1459,(R Z5406 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2360 62),Z6926,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3522⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5788,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u118 118),(R Z7148 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4080 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z5096 u84 84),Z982,Z982⟩,⟨Z1931,(R Z6434 u108 108),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7557 u104 104) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z269 u14 14),Z4474,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5267,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2183 u108 108),Z6811,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3353⟩,⟨⟨Z481,Z4816,Z481,Z481⟩,⟨(R Z1498 u125 125),Z5468,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,(R Z6995 u28 28),Z2429,Z2429⟩,Z3575⟩,⟨⟨(R Z780 u14 14),(R (R Z4969 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1740,(R Z5990 u28 28),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7217 u28 28) u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5142 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6658 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7608 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4584,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z5321 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,Z3413⟩,⟨⟨Z551,Z4887,Z551,Z551⟩,⟨(R u96 Z1585 96),Z5655,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2472,Z7069,Z2472,Z2472⟩,Z3644⟩,⟨⟨Z833,(R (R Z5006 u14 14) u78 78),Z833,Z833⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7322 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4230,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5182 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,Z6741,Z2041,Z2041⟩,⟨(R u62 Z3191 62),(R (R Z7744 u28 28) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4736 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5367 u90 90),Z1376,Z1376⟩,⟨Z2325,Z6892,Z2325,Z2325⟩,Z3470⟩,⟨⟨Z599,(R (R Z4923 u14 14) u78 78),Z599,Z599⟩,⟨(R u96 Z1646 96),Z5715,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7092,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3708⟩,⟨⟨Z879,(R (R Z5037 u14 14) u78 78),Z879,Z879⟩,⟨Z1818,(R (R Z6218 u75 75) u108 108),Z1818,Z1818⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7437,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4056 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R (R Z5074 u84 84) u90 90),Z942,Z942⟩,⟨(R Z1897 u53 53),(R Z6386 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),(R Z7512 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4330,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1167 71),Z5224,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6786,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨(R u65 Z418 65),Z4778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),Z5420,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2380 126),Z6946,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z7158 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4094 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5108 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1950,(R Z6514 u104 104),Z1950,Z1950⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7581,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,Z4494,Z289,Z289⟩,⟨(R u96 Z1222 96),Z5275,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2188 u108 108),Z6831,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4844,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5489,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u107 Z2434 107),(R Z7037 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3593⟩,⟨⟨Z791,(R (R Z4977 u14 14) u78 78),Z791,Z791⟩,⟨Z1746,Z6006,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7241 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4149 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,(R Z5150 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1992 7),Z6713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7639 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4672,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5333 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2260,(R Z6865 u108 108),Z2260,Z2260⟩,Z3424⟩,⟨⟨Z559,(R (R (R Z4906 u14 14) u78 78) u84 84),Z559,Z559⟩,⟨Z1592,Z5665,Z1592,Z1592⟩,⟨(R Z2480 u64 64),Z7075,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R (R Z5013 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z6150 u104 104),Z1765,Z1765⟩,⟨(R u62 Z2789 62),Z7400,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5196 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2054 u56 56),(R Z6749 u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4741 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z5375 u90 90),Z1389,Z1389⟩,⟨Z2334,(R Z6896 u104 104),Z2334,Z2334⟩,Z3477⟩,⟨⟨Z625,(R (R Z4929 u14 14) u78 78),Z625,Z625⟩,⟨(R (R u96 Z1656 96) u128 128),Z5733,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2548 121),Z7098,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3725⟩,⟨⟨Z887,(R (R Z5045 u14 14) u78 78),Z887,Z887⟩,⟨Z1823,Z6298,Z1823,Z1823⟩,⟨(R u117 Z2863 117),(R (R Z7449 u28 28) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4062 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5080 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1903 117),(R Z6409 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4347,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2149,Z6794,Z2149,Z2149⟩,Z3325⟩,⟨⟨(R u65 Z431 65),(R Z4791 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z5446,Z1481,Z1481⟩,⟨(R u126 Z2391 126),(R Z6961 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563⟩,⟨⟨(R u71 Z733 71),(R (R Z4958 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z5954,Z1723,Z1723⟩,⟨(R u116 Z2645 116),(R (R Z7192 u28 28) u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4103 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1047 u53 53),(R Z5127 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1968,(R (R Z6550 u28 28) u104 104),Z1968,Z1968⟩,⟨(R u57 Z3022 57),(R Z7590 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4512,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6840 u28 28),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3380⟩,⟨⟨(R Z515 u43 43),Z4857,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨Z2441,(R Z7041 u75 75),Z2441,Z2441⟩,Z3613⟩,⟨⟨(R u96 Z803 96),(R (R Z4994 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1752,Z6030,Z1752,Z1752⟩,⟨(R u116 Z2706 116),(R (R Z7261 u75 75) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R Z5156 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),Z6733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7707 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4691,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5355 u90 90),Z1358,Z1358⟩,⟨(R Z2267 u43 43),(R Z6884 u75 75),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3430⟩,⟨⟨Z583,(R (R (R Z4911 u14 14) u78 78) u84 84),Z583,Z583⟩,⟨(R u96 Z1633 96),Z5685,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7084,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3670⟩,⟨⟨(R u65 Z854 65),(R (R Z5019 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z6178 u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2842,(R Z7407 u108 108),Z2842,Z2842⟩,Z3880⟩⟩,⟨⟨⟨Z160,(R Z4283 u90 90),Z160,Z160⟩,⟨(R u7 Z1137 7),(R Z5201 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z6753 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),(R Z7772 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4746 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1393 u75 75),(R Z5381 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2344 u125 125),(R Z6903 u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3503⟩,⟨⟨(R Z646 u78 78),(R (R Z4935 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),Z5762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2566,(R Z7103 u108 108),Z2566,Z2566⟩,Z3732⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5056 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R Z6330 u104 104),Z1831,Z1831⟩,⟨(R u57 Z2938 57),(R Z7469 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4067 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5087 u84 84) u90 90),Z969,Z969⟩,⟨Z1919,Z6418,Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z7541 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4399,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨Z2161,(R Z6801 u104 104),Z2161,Z2161⟩,Z3339⟩,⟨⟨Z456,(R Z4797 u90 90),Z456,Z456⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨(R Z2423 u43 43),(R Z6982 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3569⟩,⟨⟨(R u71 Z746 71),(R (R Z4964 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z5970,Z1729,Z1729⟩,⟨Z2655,(R Z7204 u75 75),Z2655,Z2655⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4115 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1058 117),(R Z5136 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u118 118),(R Z6610 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3045 121),(R Z7594 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4548,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5306,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6848,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3386⟩,⟨⟨Z546,Z4866,Z546,Z546⟩,⟨(R u96 Z1581 96),Z5545,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2451,(R (R Z7049 u75 75) u108 108),Z2451,Z2451⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5000 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z6086 u108 108),Z1757,Z1757⟩,⟨(R u117 Z2758 117),(R (R (R Z7283 u75 75) u104 104) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4187 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5171 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6737,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7723 u104 104) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4730,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R Z5362 u90 90),Z1368,Z1368⟩,⟨Z2318,Z6888,Z2318,Z2318⟩,Z3445⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R (R Z4919 u14 14) u78 78) u84 84),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u96 Z1638 96),Z5696,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2509 57),Z7088,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨Z865,(R (R Z5031 u14 14) u78 78),Z865,Z865⟩,⟨(R u107 Z1799 107),(R Z6198 u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2850 u56 56),Z7416,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨Z164,(R Z4291 u90 90),Z164,Z164⟩,⟨(R u7 Z1145 7),(R Z5207 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R (R Z6759 u75 75) u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3254,(R Z7798 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4752 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1439 96),(R Z5398 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,Z6919,Z2348,Z2348⟩,Z3512⟩,⟨⟨Z651,(R (R (R Z4940 u14 14) u78 78) u90 90),Z651,Z651⟩,⟨(R u65 Z1689 65),Z5773,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z7141 u108 108),Z2585,Z2585⟩,Z3750⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5061 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z6351,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2942 57),Z7490,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4050 u14 14) u78 78) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z5071 u84 84),Z935,Z935⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4311 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6782,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4768 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5407 u90 90),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z6931,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7149,Z2613,Z2613⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4082 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5097 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1937,Z6498,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7558 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z270,Z4482,Z270,Z270⟩,⟨(R (R Z1207 u32 32) u56 56),Z5270,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2185 u108 108),(R Z6813 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4839,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1499 u125 125),Z5471,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,(R (R Z6996 u28 28) u104 104),Z2430,Z2430⟩,Z3579⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4971 u14 14) u78 78),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1741,Z5994,Z1741,Z1741⟩,⟨(R u116 Z2694 116),(R (R Z7223 u75 75) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5146 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z6674 u104 104) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3057 121),(R Z7613 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R Z5326 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2257,(R Z6858 u104 104),Z2257,Z2257⟩,Z3415⟩,⟨⟨Z553,Z4888,Z553,Z553⟩,⟨(R u96 Z1586 96),Z5657,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2475 u64 64),Z7071,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R Z5007 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z6130 u28 28),Z1762,Z1762⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7358 u28 28) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5192 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2048,Z6742,Z2048,Z2048⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7749 u28 28) u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4737 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R Z5368 u90 90),Z1378,Z1378⟩,⟨Z2326,Z6893,Z2326,Z2326⟩,Z3471⟩,⟨⟨Z615,(R (R Z4925 u14 14) u78 78),Z615,Z615⟩,⟨(R u96 Z1649 96),Z5716,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2541 121),Z7094,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨Z881,(R (R Z5040 u14 14) u78 78),Z881,Z881⟩,⟨Z1819,Z6238,Z1819,Z1819⟩,⟨(R u120 Z2856 120),(R Z7439 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R Z5076 u84 84) u90 90),Z943,Z943⟩,⟨Z1899,Z6390,Z1899,Z1899⟩,⟨(R u121 Z2952 121),Z7513,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4339,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1169 71),Z5227,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z6788 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),(R Z4785 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1475,Z5425,Z1475,Z1475⟩,⟨(R u126 Z2382 126),Z6950,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R (R Z4954 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5846,Z1706,Z1706⟩,⟨(R Z2637 u52 52),(R (R Z7163 u104 104) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4096 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5109 u84 84),Z1023,Z1023⟩,⟨Z1955,(R Z6518 u108 108),Z1955,Z1955⟩,⟨Z3018,(R Z7584 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z292,Z4506,Z292,Z292⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5276,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u107 Z2226 107),Z6832,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3373⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4847,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨(R u107 Z2438 107),(R Z7038 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3610⟩,⟨⟨(R u96 Z794 96),(R (R Z4978 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1749,(R Z6010 u104 104),Z1749,Z1749⟩,⟨(R u116 Z2700 116),(R (R Z7243 u75 75) u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5151 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6724,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7669 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),Z4674,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z5334 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2261,(R (R Z6874 u104 104) u108 108),Z2261,Z2261⟩,Z3425⟩,⟨⟨Z561,(R (R (R Z4907 u14 14) u78 78) u84 84),Z561,Z561⟩,⟨Z1594,Z5666,Z1594,Z1594⟩,⟨Z2484,(R Z7078 u108 108),Z2484,Z2484⟩,Z3656⟩,⟨⟨(R u65 Z849 65),(R (R Z5014 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z6154 u108 108),Z1771,Z1771⟩,⟨(R u62 Z2790 62),Z7402,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5197 u90 90),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R Z6750 u75 75),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7765 u28 28) u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4743 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1390 u75 75),(R Z5376 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2336,(R Z6897 u108 108),Z2336,Z2336⟩,Z3489⟩,⟨⟨Z638,(R (R Z4930 u14 14) u78 78),Z638,Z638⟩,⟨(R (R u96 Z1657 96) u128 128),Z5741,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7099,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3726⟩,⟨⟨Z897,(R (R Z5046 u14 14) u78 78),Z897,Z897⟩,⟨Z1825,Z6306,Z1825,Z1825⟩,⟨(R u117 Z2865 117),Z7461,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4063 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5081 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1905 117),(R Z6410 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2957 121),(R Z7534 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4348,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z5250,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R Z6796 u28 28),Z2151,Z2151⟩,Z3326⟩,⟨⟨(R Z436 u75 75),(R Z4792 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1484,Z5447,Z1484,Z1484⟩,⟨(R Z2396 u78 78),(R Z6967 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3564⟩,⟨⟨(R u71 Z739 71),(R (R Z4959 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,Z5958,Z1724,Z1724⟩,⟨(R u116 Z2646 116),(R Z7195 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4104 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R Z5128 u84 84),Z1051,Z1051⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6554 u28 28) u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7591 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4534,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1239 57),Z5297,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6841 u28 28),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3382⟩,⟨⟨(R Z517 u43 43),Z4861,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1574 u32 32),Z5531,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2443,(R Z7042 u75 75),Z2443,Z2443⟩,Z3620⟩,⟨⟨(R u96 Z804 96),(R (R Z4995 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1753,(R Z6034 u75 75),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7268 u75 75) u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5165 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),Z6734,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7708 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4692,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5356 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3437⟩,⟨⟨Z584,(R (R (R Z4913 u14 14) u78 78) u84 84),Z584,Z584⟩,⟨(R u96 Z1634 96),Z5687,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7085 u28 28),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3672⟩,⟨⟨(R u65 Z856 65),(R (R Z5020 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z6182 u75 75),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2843,Z7410,Z2843,Z2843⟩,Z3881⟩⟩,⟨⟨⟨Z161,(R Z4286 u90 90),Z161,Z161⟩,⟨(R u7 Z1139 7),(R Z5202 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3233 u64 64),(R Z7777 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4749 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1426 96),(R Z5390 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2345 u125 125),(R Z6905 u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3505⟩,⟨⟨(R Z647 u78 78),(R (R Z4936 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),Z7107,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3733⟩,⟨⟨(R Z913 u84 84),(R (R Z5057 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z6334 u108 108),Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z7470 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5090 u84 84),Z971,Z971⟩,⟨Z1924,Z6419,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7542 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4419,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u32 32),Z5257,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,(R Z6802 u108 108),Z2162,Z2162⟩,Z3341⟩,⟨⟨Z460,(R Z4798 u90 90),Z460,Z460⟩,⟨(R Z1495 u125 125),Z5458,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u43 43),Z6983,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R (R Z4965 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨Z2658,(R (R Z7211 u75 75) u108 108),Z2658,Z2658⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4116 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1064 117),(R Z5138 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6614 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4562,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5316 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6849,Z2253,Z2253⟩,Z3388⟩,⟨⟨Z547,Z4867,Z547,Z547⟩,⟨(R u96 Z1582 96),Z5565,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2454,Z7054,Z2454,Z2454⟩,Z3637⟩,⟨⟨(R u1 Z817 1),(R (R Z5001 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z6102 u75 75),Z1758,Z1758⟩,⟨(R u117 Z2761 117),Z7294,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4190 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5172 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨Z2319,Z6889,Z2319,Z2319⟩,Z3446⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R (R Z4920 u14 14) u78 78) u84 84),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u96 Z1640 96),Z5701,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2521 57),Z7089,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3692⟩,⟨⟨Z866,(R (R Z5034 u14 14) u78 78),Z866,Z866⟩,⟨(R u107 Z1805 107),(R Z6202 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7418 u104 104),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3895⟩⟩,⟨⟨⟨Z166,(R Z4292 u90 90),Z166,Z166⟩,⟨(R u7 Z1146 7),Z5210,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6760 u75 75) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3256,(R Z7799 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z366 71),(R Z4754 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5401 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6920,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3517⟩,⟨⟨Z705,(R (R (R Z4941 u14 14) u78 78) u90 90),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5774,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),Z7145,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3753⟩,⟨⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨Z1848,Z6358,Z1848,Z1848⟩,⟨(R u57 Z2943 57),(R Z7491 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29310 ok29310)
