import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s41214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 747685504442744864) (lf 57349)) (node (lf 6375858207) (lf 1053954472319729740) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1117002666804314164) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 1103469879568367636) (lf 15101321435) (lf 15101321435))) (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553286) (lf 7379535382582227583000) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 8634103147273783115830) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 16443179096) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 102263909990407) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 1035927976698888232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1117012562409111616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 828759097586614280) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 837769595577647158) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 1026915279751872556) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899888278) (lf 8486529211176512684116) (lf 14899888278) (lf 14899888278)) (node (lf 1949918) (lf 855760900383555596) (lf 1949918) (lf 1949918)))) (node (node (node (lf 1597573) (lf 3424565) (lf 6494001601647080685604) (lf 1597573)) (node (lf 6509830161) (lf 1026940571136852058) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 1035947767908483124) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 134702523662358) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1269899) (lf 3244383) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 8633977029991542095896) (lf 3288670245) (lf 3288670245)) (node (lf 110514207752328) (lf 8412616119798322495546) (lf 110514207752328) (lf 110514207752328)) (node (lf 1621361843262521384) (lf 5682227753418909384712) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 3422724115) (lf 9328558120) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 136347495432232) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8265096218100487585864) (lf 14966972615) (lf 14966972615)) (node (lf 958515) (lf 891787498916200456) (lf 958515) (lf 958515))) (node (node (lf 84122774184073) (lf 954865384644313146) (lf 84122774184073) (lf 84122774184073)) (node (lf 16644513944) (lf 8265096202707324796972) (lf 16644513944) (lf 16644513944)) (node (lf 12691900407449987383320) (lf 8486529217773582450784) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227913) (lf 6125039689778361270292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 891813892429758502) (lf 4630585349)) (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8412553067204515938358) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 101165808181280) (lf 7181492323) (lf 7181492323))) (node (node (lf 139275) (lf 3359083) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 9150611964845915668504) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 8634058113476532584506) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071986469458690250) (lf 7010438362724686807048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3556974613) (lf 126452897726504) (lf 3556974613) (lf 3556974613)) (node (lf 11215841098488869093392) (lf 1008922871206674472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12470404363979179180050) (lf 9150611991234194735176) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 3959676955) (lf 116553870213131) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 9150638997438796218412) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 747672312786239496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7453178242589612261398) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 111063023091786) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 7379472332187444281368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512067) (lf 9150503894947532996662) (lf 13490512067) (lf 13490512067)) (node (lf 125909316706469) (lf 134701180977188) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786292772) (lf 4295393320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 1053952271081603136) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 6125057697579801018376) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 9060220980) (lf 30238650343447) (lf 30238650343447)) (node (lf 837769598262853778) (lf 1053968763756265512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 9150593979034708475980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712106168) (lf 7305631306099873546252) (lf 16712106168) (lf 16712106168))) (node (node (lf 2214764557) (lf 1008916274136809479) (lf 2214764557) (lf 2214764557)) (node (lf 11732412989545260630046) (lf 1035930175722176564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 761941) (lf 1103466580496564236) (lf 761941) (lf 761941)) (node (lf 3440925) (lf 7453232287984164061210) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548869) (lf 3375405) (lf 909828290536620064) (lf 548869)) (node (lf 14966595743) (lf 1008922873824018516) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1026932871938015284) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 1103475377126588436) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187435657) (lf 3178841) (lf 110511187435657) (lf 110511187435657)) (node (lf 819750800901554310) (lf 9150422813661565763608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416069) (lf 900822184887844922) (lf 5436416069) (lf 5436416069)) (node (lf 130857387475110) (lf 134702925807678) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 5436088337) (lf 83566373568523) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 954865381221548072) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1053967664244621376) (lf 5436465223) (lf 5436465223)) (node (lf 1958095) (lf 891813890416492552) (lf 1958095) (lf 1958095))) (node (node (lf 48929945346069) (lf 954863182198259719) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 8043681230626878980140) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 9150621005030519259220) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 828744804740546580) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3359031) (lf 7453250307880231714852) (lf 1597575)) (node (lf 123705863954585) (lf 1053962168901124186) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115943860034904068) (lf 1035951066443415604) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12986944728738600517712) (lf 134700241453078) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167489029) (lf 3408225) (lf 5167489029) (lf 5167489029)) (node (lf 58826892337187) (lf 9150503878454858579992) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663051) (lf 7822338323837052616762) (lf 1663051) (lf 1663051)) (node (lf 59930564976683) (lf 7305541231908302716936) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10403094675) (lf 9328656424) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 1008916274136809512) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 9150539933640156676168) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 5903624713299868942348) (lf 1007715) (lf 1007715))) (node (node (lf 101715094462601) (lf 1026922978950807610) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909034) (lf 9150539918246993887276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905995) (lf 9150621011627589025888) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 7305631310497920057364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 999900283486847014) (lf 2483200005)) (node (lf 11476983971) (lf 1117021359777448042) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 954863182198341686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 134700912476192) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 819749693805658152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 8634085135074296856634) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 6125012661583527231496) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5704425477) (lf 136348770959400) (lf 5704425477) (lf 5704425477)) (node (lf 11879686289) (lf 1117009263874179112) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 6051225687487578062860) (lf 958549) (lf 958549))) (node (node (lf 120407194820755) (lf 123154631229504) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 981884780365135924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 1103486371437723656) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 828753600967917590) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3342667) (lf 882809986475393086) (lf 581639)) (node (lf 125355869642914) (lf 83567179104280) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893165251) (lf 8486457137089800208438) (lf 13893165251) (lf 13893165251)) (node (lf 1099004218327990436) (lf 101166210834470) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695883) (lf 3506553) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 119852807651368) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 1026932871938015296) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 8191093033839028895752) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632915856673923078) (lf 116557561364532) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1387172460461588500) (lf 94562295382060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 117112149942421) (lf 8634112166567665778764) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 7453223273088327909388) (lf 1007725) (lf 1007725))) (node (node (lf 1279072873453092876) (lf 1026930675263766600) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819325087) (lf 112155286831156) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 1103475376589717516) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 891813891624452122) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8191210140623480274976) (lf 286739)) (node (lf 12819095703) (lf 1026937269984591883) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 981901273039798324) (lf 15235342531) (lf 15235342531)) (node (lf 1827035) (lf 1103490770289606676) (lf 1827035) (lf 1827035))) (node (node (lf 900803497552822404) (lf 3342681) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8486322024707295297670) (lf 1026904284635594776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 1026922976333267002) (lf 4899512329) (lf 4899512329)) (node (lf 8121016393) (lf 134703462613062) (lf 8121016393) (lf 8121016393))) (node (node (lf 11879456909) (lf 954846692946640920) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 1035930175722176552) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 7822338331533634011208) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7305766411889671651336) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619751945) (lf 1026920779927552054) (lf 18143619751945) (lf 18143619751945)) (node (lf 855785096552530070) (lf 8633977040986658373676) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 48933972287513) (lf 8634085152666482901082) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 6125012668180596998164) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3391803) (lf 909828290805055524) (lf 1335443)) (node (lf 123156108132504) (lf 1035951068658057312) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747289283) (lf 1117018059967332404) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101313244) (lf 1103489671180615706) (lf 15101313244) (lf 15101313244))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 90067113590792198824411146) (lf 8486457120597125791768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 8043735281518988918842) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 6124985639985762959368) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 116557292929064) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1117002666804314152) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 8634058121173113978952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059))) (node (node (lf 101715631349897) (lf 1116994971229945914) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559987) (lf 8486511174787770613804) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961242) (lf 9150639028225121796196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 101166478983210) (lf 10000343173)) (node (lf 15235113123) (lf 83567179005976) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 7822320307239519846454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 1103473179177041956) (lf 15772442819) (lf 15772442819))) (node (node (lf 385031) (lf 3285391) (lf 385031) (lf 385031)) (node (lf 26941055131661) (lf 954857684640038952) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 9150620990736868098106) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742765) (lf 693629115311538184) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235077) (lf 1026915282369413164) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 1053962166686400552) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 9150539935839179931724) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 7010456379322219577356) (lf 2007253) (lf 2007253))) (node (node (lf 981871590588432522) (lf 126453166161984) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564735) (lf 1116992771199516724) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1103492968507588616) (lf 6510321755) (lf 6510321755)) (node (lf 3490073) (lf 6125039693076896153626) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1630343) (lf 3211601) (lf 891820484265033796) (lf 1630343)) (node (lf 125355869642884) (lf 1026904284635496472) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 8412697182392592056374) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1103490771766001706) (lf 7986864231) (lf 7986864231))) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 128649974415400) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 981901273039798336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648378493627318318) (lf 7010510420318724866056) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10268893331) (lf 119856096297012) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 1026915279751774252) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 8412697198885266473044) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 7453250294686092181516) (lf 2007277) (lf 2007277))) (node (node (lf 2214846487) (lf 1035937874786959432) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 125351036977204) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008927827197329612) (lf 1103490769752735756) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195173) (lf 999900282681540634) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 909815091028377632) (lf 1106053)) (node (lf 1318945) (lf 1117009264881107028) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1053958868151468084) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1103469879702585366) (lf 1827023) (lf 1827023))) (node (node (lf 221195) (lf 3473755) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 7822320290746845429784) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 7527172404258653405242) (lf 5973286921) (lf 5973286921)) (node (lf 8120999977) (lf 134705073340496) (lf 8120999977) (lf 8120999977))) (node (node (lf 792721505079361672) (lf 1035911486507892760) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228243495) (lf 116553870213160) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8486421118188385828936) (lf 7449862223) (lf 7449862223)) (node (lf 15973843120) (lf 882780299124572168) (lf 15973843120) (lf 15973843120))) (node (node (lf 10330573015638421454868) (lf 102263641604154) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12416630936) (lf 8412634126500250615852) (lf 12416630936) (lf 12416630936)) (node (lf 66526963769369) (lf 9150612001129799385178) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 7305604288900155785236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3162431) (lf 7453250308979743342630) (lf 1089541)) (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 837769590544482358) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101296800) (lf 1103472079396962336) (lf 15101296800) (lf 15101296800))) (node (node (lf 918813498284261508) (lf 3506533) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129204361732267) (lf 8412724187497681911832) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 8634031091878768312378) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 666607517010395144) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 123154362794024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1035940071326973992) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 8634085142770878251080) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 828746454143238280) (lf 109960491499584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399583387) (lf 8634103141776224976940) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 1103464381204840456) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 891794095985967124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 891820490707484740) (lf 11074117765)) (node (lf 29140078370853) (lf 1026904284635398168) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8486403093894271664182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 1103489671851704356) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1053936877918584872) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 981894675969933376) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 7231844327605877866504) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954846693886673028) (lf 1116987274916986924) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 1117015860944044072) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 9150566957436944203852) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 6125039685380314759180) (lf 2039929) (lf 2039929))) (node (node (lf 2214813717) (lf 918844284475113544) (lf 2214813717) (lf 2214813717)) (node (lf 35738356211759) (lf 954865381221548084) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 666609718516678668) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 7305631313796454940698) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 1071964470836396100) (lf 40134926082057)) (node (lf 56628540153895) (lf 7822239225953552613400) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 8486511180285328752694) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 134703329247300) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 918834384642424872) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464516) (lf 1053958868151468096) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503516619794991923246) (lf 6494019600652427411464) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 126453166161972) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005335) (lf 8412724220483030745172) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 909828289194442764) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 981896878281670732) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 981894675969933364) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393756454942) (lf 1103503963892465676) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 84668301574170) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 855785095008075808) (lf 90117)) (node (lf 10805829787) (lf 1117004867103031372) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 954875276826345524) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195727) (lf 720657312494387220) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 79791760605869320014209030) (lf 3473749) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 7822257240352062128152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 9150611981338590085174) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857387704518) (lf 12349038680) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3288473609) (lf 136348770959367) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 1116992771199516712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097415308) (lf 1035951066443415616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958119) (lf 7010555456314998652936) (lf 1958119) (lf 1958119))) (node (node (lf 1253401) (lf 100064886784054) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 1116987273641459756) (lf 105015777091735) (lf 105015777091735)) (node (lf 14094483606) (lf 8634103163766457532500) (lf 14094483606) (lf 14094483606)) (node (lf 1949886) (lf 909804095912099852) (lf 1949886) (lf 1949886)))) (node (node (node (lf 1138823) (lf 3473717) (lf 828753601907441700) (lf 1138823)) (node (lf 6510092321) (lf 1035947770123173978) (lf 6510092321) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 1053962166686400564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 1103489670912180246) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3277151) (lf 1400971) (lf 1400971)) (node (lf 2751766537) (lf 9150485864056349065240) (lf 2751766537) (lf 2751766537)) (node (lf 110514207752328) (lf 8486403096093294919738) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 5903588682303826657288) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 100059182333963) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 918844280247222312) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8412670170690432434248) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 74772696924168) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462613) (lf 954865384912748602) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 8634103170363527299168) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 6272613642368306118676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 909828290939273254) (lf 1409392645)) (node (lf 11476967587) (lf 1053968765970890854) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 9150422830154240180278) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 1103486373048336416) (lf 15504023779) (lf 15504023779))) (node (node (lf 139271) (lf 3441003) (lf 139271) (lf 139271)) (node (lf 6862972516324592599178) (lf 9150620972045170425880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 9150566947541339553850) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690218) (lf 7305586267904576503816) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5704458261) (lf 126450682626059) (lf 5704458261) (lf 5704458261)) (node (lf 11215908654132681342992) (lf 1026937269984591912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745107) (lf 8634112164368642523208) (lf 1745107) (lf 1745107)) (node (lf 134155586912434) (lf 8781316788803793485836) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 6107160603) (lf 116557561364544) (lf 6107160603) (lf 6107160603)) (node (lf 855787295844221098) (lf 837769590141796404) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 1103473177297993736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 693636811892932630) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3162443) (lf 130854232637520) (lf 73735)) (node (lf 125905692565667) (lf 8412490000317058220056) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893181639) (lf 8043735279319965663286) (lf 13893181639) (lf 13893181639)) (node (lf 130307497435301) (lf 1103503965503078436) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 11068532857727317475340) (lf 109955995041832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551710733) (lf 1117002666804314176) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941733) (lf 6493992579054663139336) (lf 1941733) (lf 1941733))) (node (node (lf 84022336846697872777953286) (lf 9328656436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387172460461703204) (lf 1117019159478976552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974726248130400632852) (lf 8486529206778466173004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007723) (lf 7453205258689818394636) (lf 1007723) (lf 1007723))) (node (node (lf 1279039888104259596) (lf 1008916274136809483) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 105015911309471) (lf 1053944574500094004) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 1103469879031496716) (lf 761933) (lf 761933)) (node (lf 3490077) (lf 747682206444732442) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 101165807894560) (lf 155659)) (node (lf 10671579287) (lf 1008922874092453972) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1035940071326974004) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 134702523645972) (lf 15101321423) (lf 15101321423))) (node (node (lf 684626317392527492) (lf 3227993) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 900803493190172696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 918836583665762362) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121016421) (lf 134703328395332) (lf 8121016421) (lf 8121016421))) (node (node (lf 5436219409) (lf 83572212269080) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 981886979388424232) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1117018059967332416) (lf 6376005711) (lf 6376005711)) (node (lf 1958063) (lf 101164197216264) (lf 1958063) (lf 1958063))) (node (node (lf 18143619768329) (lf 954863185889493046) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 8265042159511796252716) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 9150639019429028773972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3408183) (lf 828759099465662500) (lf 1204363)) (node (lf 123705863905425) (lf 1117012562409111559) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342723) (lf 1117015860944044084) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738600517664) (lf 1103469879971020826) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 5167751181) (lf 3440993) (lf 5167751181) (lf 5167751181)) (node (lf 58827831877675) (lf 8043735262827291246616) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 8265060181606887161914) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 109960223064104) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 1026930672914726952) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 8265123239698251857992) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699))) (node (node (lf 88520954912905) (lf 1035930175722176523) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957909018) (lf 8486484153190006341676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 9150639026026098540640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7453205263087864905748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1071957877524906022) (lf 4630683653)) (node (lf 12013854883) (lf 774702701744554008) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 1008906378532094006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 134700912541728) (lf 15772475619) (lf 15772475619))) (node (node (lf 253963) (lf 3309933) (lf 253963) (lf 253963)) (node (lf 8633913991695749628042) (lf 837764092583575592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 9150593969139103825978) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941613) (lf 828747002958528520) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 819749699509993516) (lf 5704687637) (lf 5704687637)) (node (lf 97318457409680) (lf 1008926169741606952) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 8412670172889455689804) (lf 1794259) (lf 1794259)) (node (lf 958517) (lf 6125012663782550487052) (lf 958517) (lf 958517))) (node (node (lf 120409073901723) (lf 125353654517824) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 1008906378532012084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 1103489669972656136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 101165136805910) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3457357) (lf 891817185730150462) (lf 1122439)) (node (lf 1026915284114751620) (lf 900803493190074392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 8634031089679745056822) (lf 15503777987) (lf 15503777987)) (node (lf 9003074083391570215076) (lf 134701315129382) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 123151745187880) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1035940071326974016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 6272640657369000624136) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632915856606773254) (lf 119852807651335) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 900814488306352172) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 9150621000632472748108) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007709) (lf 738667310608580620) (lf 1007709) (lf 1007709))) (node (node (lf 1279072873855746060) (lf 1026930672914726923) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12819292335) (lf 116553870213172) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 134702523580428) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 7305793446681575456800) (lf 548883)) (node (lf 14966579351) (lf 1026937272601968724) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1008922871206674484) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 1103492969312894996) (lf 14967070879) (lf 14967070879))) (node (node (lf 900803498022609030) (lf 3359067) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663461) (lf 1035911484024553496) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973352521) (lf 1035930175722225722) (lf 5973352521) (lf 5973352521)) (node (lf 8121016361) (lf 134703462678598) (lf 8121016361) (lf 8121016361))) (node (node (lf 10805715081) (lf 954846693215076376) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1053944574500093992) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 8043699260418551283784) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 7453340364479616499720) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233365) (lf 1035927979182309430) (lf 48930482233365) (lf 48930482233365)) (node (lf 828762948696850582) (lf 9150485875051465343020) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426865689) (lf 9150593986731289870426) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 6272586620770541846548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3440955) (lf 101166076264484) (lf 1597587)) (node (lf 123156108132496) (lf 1035951066443415563) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311491) (lf 1053968763756265524) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095008) (lf 1103490770692259866) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 8634031073187070640152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 8265096210403906191418) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 828743704423596040) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161207443) (lf 116557561364520) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 954875276826345512) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292496) (lf 9150566955237920948296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 828743704692031500) (lf 679987) (lf 679987))) (node (node (lf 6789122479188201341064) (lf 1116994971498381370) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559979) (lf 8634085127377715462188) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357895706) (lf 9150639029324633423974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 909828289731313684) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 882798991359115306) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 900803493189976088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 8043681236124437119030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 1103475378200330276) (lf 15772442787) (lf 15772442787))) (node (node (lf 385055) (lf 3309935) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 9150639005135377612858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315693645) (lf 6051252706886319079432) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572884127876) (lf 1035922479140667403) (lf 83572884127876) (lf 83572884127876)) (node (lf 3557187603) (lf 1117012562409111592) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 8265123241897275113548) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983952621706) (lf 128652189450304) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738356244535) (lf 102258876825652) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 134699301863432) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 6272613645666841002010) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3244369) (lf 909834882237677636) (lf 1122313)) (node (lf 1368103) (lf 1035911484024455192) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8486484158687564480566) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 134701583564842) (lf 7449927751) (lf 7449927751))) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 136347495333928) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 1008922871206674496) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503516619794991923246) (lf 7305658325498614562824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985504407) (lf 123154631229492) (lf 100615985504407) (lf 100615985504407)) (node (lf 65425170161703) (lf 1053936877918650412) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 8486484175180238897236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 855785093665898508) (lf 2007261) (lf 2007261))) (node (node (lf 4228128799) (lf 1117002667811340360) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 136347495432244) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 1103492968776024076) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 891797394520850458) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 909815091565248544) (lf 1138821)) (node (lf 6509830175) (lf 1117009263874179083) (lf 6509830175) (lf 6509830175)) (node (lf 46734412161093) (lf 1117009263874179124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 1103472078725873686) (lf 1826975) (lf 1826975))) (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 8265042148516679974936) (lf 3288670247) (lf 3288670247)) (node (lf 110514274869385) (lf 7822320309438543102010) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778593321) (lf 134706147213392) (lf 6778593321) (lf 6778593321))) (node (node (lf 1204243) (lf 1116976279800709144) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 123151745286184) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 8633995070778330677320) (lf 13893198023) (lf 13893198023)) (node (lf 15973843120) (lf 882780299661443080) (lf 15973843120) (lf 15973843120))) (node (node (lf 10330573015638421454856) (lf 102263910039610) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16644513974) (lf 8486421102795223040044) (lf 16644513974) (lf 16644513974)) (node (lf 66526426767385) (lf 8634112174264247173210) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 7453178241490100633620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3244351) (lf 828759099599880230) (lf 872488965)) (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 7379535399074901999670) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 1103473178908606496) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 8486511163792654336024) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 9150539925943575281722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 666607517547266056) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 123154631229480) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 1053954470104891432) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 9150593976835685220424) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278472) (lf 112159514787904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911276715) (lf 9150611975841031946284) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439131) (lf 1103466580228128776) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326223) (lf 909808493958610964) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 909834889216999492) (lf 13221601413)) (node (lf 55528357437477) (lf 1035911484024356888) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 9150485880549023481910) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 1103490771363348516) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187979) (lf 3391859) (lf 1187979) (lf 1187979)) (node (lf 59926672416805) (lf 1116987273641295912) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 1008916274136809536) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941739) (lf 7305631303900850290696) (lf 1941739) (lf 1941739))) (node (node (lf 116558232961156) (lf 100064886702132) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388627) (lf 1035953265466703912) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 8412724216084984234060) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147481) (lf 6272613637970259607564) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214813709) (lf 954873077803057159) (lf 2214813709) (lf 2214813709)) (node (lf 34638576148527) (lf 981886979388424244) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 1103463281961631756) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 7453205266386399789082) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 108857557385286) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 8264961083723387158552) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 8634085132875273601078) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 134703463465030) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 954863182198259752) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 1117009263874179136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943847) (lf 828755799051681800) (lf 16040943847) (lf 16040943847))) (node (node (lf 10671546515) (lf 128652189450292) (lf 10671546515) (lf 10671546515)) (node (lf 11437512780695877238806) (lf 9150404810258172526636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161600663) (lf 8486511196778003169364) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 101164465651724) (lf 1810621) (lf 1810621))) (node (node (lf 6375596059) (lf 1026932874555457612) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1008916274136809524) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 1103512759985618956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 6125057710773940551712) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 882806692772347936) (lf 155653)) (node (lf 10805829783) (lf 981901276059746388) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 981896874993221684) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 1103472078591655956) (lf 15101321435) (lf 15101321435))) (node (node (lf 84122371432581) (lf 3490133) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298467) (lf 8412553050711841521688) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528713) (lf 9150620988537844842550) (lf 4899528713) (lf 4899528713)) (node (lf 130857387704486) (lf 1103490773108179006) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957257) (lf 83566373568519) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 102258876825640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1117015860944044096) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7305703361494888349704) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143619768341) (lf 900819990092513334) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899789974) (lf 9150611997831264501844) (lf 14899789974) (lf 14899789974)) (node (lf 1818814) (lf 909804096448970764) (lf 1818814) (lf 1818814)))) (node (node (node (lf 1204359) (lf 3506485) (lf 747687703466000420) (lf 1204359)) (node (lf 53330676293657) (lf 1035947767908483083) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 1117012562409111604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 1103490770423824406) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1663115) (lf 3318163) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 7822338305145354944536) (lf 3288670217) (lf 3288670217)) (node (lf 13490503816) (lf 8633977048683239768122) (lf 13490503816) (lf 13490503816)) (node (lf 59930565173323) (lf 828739306377019400) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1812127763) (lf 102263909990440) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 954873077803057192) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8486457146985404858440) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 88520954929289) (lf 981886982677020730) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 8486457131592242069548) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 828750302298767380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 101166210482214) (lf 2483134469)) (node (lf 12013838499) (lf 1117019159478976519) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 900819985864589366) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 1103489671583268896) (lf 15772459235) (lf 15772459235))) (node (node (lf 253969) (lf 3457387) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 9150638986443679940632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 8412724206189379584058) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458493610) (lf 675614716802023432) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801155093) (lf 126453166161960) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681310224) (lf 1035944469373550632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 5682272791614206427148) (lf 991349) (lf 991349))) (node (node (lf 6107389979) (lf 119856096297024) (lf 6107389979) (lf 6107389979)) (node (lf 855787295844221082) (lf 100059853537332) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 1103475376321282056) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 828750302432985110) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3195211) (lf 130854232637528) (lf 188423)) (node (lf 125905692565637) (lf 9150359763266782461976) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 8265096208204882935862) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 1103512761596231716) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1302667) (lf 3424633) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786243596) (lf 112155286732840) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388872717) (lf 954875276826345536) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 828752500516749320) (lf 1941709) (lf 1941709))) (node (node (lf 10256524826167014998022) (lf 109960223064116) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1387172460461703188) (lf 1117021358502264872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726246480931749908) (lf 8634103159368411021388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 720652912099065868) (lf 1007707) (lf 1007707))) (node (node (lf 1279072873855795220) (lf 1008916277022687304) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12819325111) (lf 1116994970222805044) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 1103472078054785036) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 828755800259641370) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 999900283084193824) (lf 286731)) (node (lf 12819095707) (lf 1026937269984591879) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1053954470104891444) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 1103486372243030036) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379382255801213173892) (lf 3277145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981061849222) (lf 918817891968090136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 954865381221597242) (lf 5973286981) (lf 5973286981)) (node (lf 6913040457) (lf 134703328460868) (lf 6913040457) (lf 6913040457))) (node (node (lf 9731940489) (lf 83567178874887) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1008908577555300392) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1117019159478976576) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 101164197281800) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233367) (lf 981884783653765174) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 8412616112101741101100) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 8412724223781565628506) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 675621313871790100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3424567) (lf 7453277329477995986980) (lf 1335435)) (node (lf 88521290481808) (lf 1117012563684425818) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111478853827) (lf 1035953265466703924) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600452128) (lf 1103472078994309146) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 8265096191712208519192) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829040083011) (lf 8412634134196832010298) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176133265261609034) (lf 5682263782215928414216) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14161191059) (lf 109960491499560) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 1035937872303685672) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292552) (lf 8412697192288196706376) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667))) (node (node (lf 101715631349909) (lf 1035930178205564986) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957843482) (lf 9150566939844758159404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 50033349713947) (lf 8634112179761805312100) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 720657310145576980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7453277332776530870314) (lf 4630814725)) (node (lf 15235080355) (lf 83566373699608) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1026920777310011446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 1103503965234642976) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 3162479) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 94562295316520) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 8486529196882861523002) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 7010456377123196321800) (lf 7315742821) (lf 7315742821))) (node (node (lf 83418980840614172431630340) (lf 94567328645164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 1026940568519524392) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8486457149184428113996) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 126452897726528) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1026920777309929524) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 891787500862357512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 909809594007109654) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1237127) (lf 3490125) (lf 909831583702794302) (lf 1237127)) (node (lf 125355399856260) (lf 981868287690702872) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 1099008066820014244) (lf 134701315194918) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 125351036878888) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 1053954470104891456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 6494001586253917896712) (lf 15906480301) (lf 15906480301))) (node (node (lf 87421443301523) (lf 119855827861556) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307680295) (lf 918828887084269612) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364932) (lf 9150639015030982262860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 893021) (lf 828753600296828940) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 1026930675532202056) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 119852807749684) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1103486371706159116) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 101165405175834) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 891800692518862880) (lf 548899)) (node (lf 14966841503) (lf 1035944469373550603) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1026937269984591924) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 134700107169812) (lf 14967070927) (lf 14967070927))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 1116976278525181976) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1053944574500143162) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912811049) (lf 134703731048522) (lf 6912811049) (lf 6912811049))) (node (node (lf 11879456905) (lf 1008889885857349639) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 1116994970222805032) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 8265060189303468556360) (lf 6375989319) (lf 6375989319)) (node (lf 16040960177) (lf 855758701897170952) (lf 16040960177) (lf 16040960177))) (node (node (lf 48929945329673) (lf 1053942377691824182) (lf 48929945329673) (lf 48929945329673)) (node (lf 855784546461073558) (lf 7822338316140471222316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 8486529214475047567450) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 828747003763834900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3506491) (lf 999900283352629284) (lf 1597603)) (node (lf 1008894837821472912) (lf 1117015861950873696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 1117019159478976564) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958095008) (lf 134700509823002) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112711552835717) (lf 3424613) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 9150539907251877609496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 8412670162993851039802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176132714901618730) (lf 7305577260705321746440) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 12013756563) (lf 119856096297000) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365801) (lf 1008918473160097832) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502259728) (lf 8412724213885960978504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720660063086346376) (lf 109955995140103) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105016045559963) (lf 9150593961442522431532) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584816600607743361050) (lf 1103458883646619656) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 101165002522644) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 891817192172601406) (lf 13221568645)) (node (lf 1351717) (lf 954846689523728408) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 134702523777060) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 3342703) (lf 647199) (lf 647199)) (node (lf 59926403964965) (lf 1026915279751708712) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478159274122) (lf 918844280247222336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 6125039683181291503624) (lf 7315693613) (lf 7315693613))) (node (node (lf 954846693886673028) (lf 1035922481624170540) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959873587) (lf 1026943867054456872) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8412697194487219961932) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 693631314334793740) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 136348502523968) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244527) (lf 900822184887795764) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 134699301928968) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 828750302701420570) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541129293829) (lf 3260753) (lf 909834882774548548) (lf 22541129293829)) (node (lf 30239724216359) (lf 1053925882802372632) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 9150566945342316298294) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 134701583630378) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 837769590141796392) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1026937269984591936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648378493627121710) (lf 747672310303211528) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10671562903) (lf 125353654517812) (lf 10671562903) (lf 10671562903)) (node (lf 65425170161687) (lf 1116987273641361452) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269653250196) (lf 8634058127770183745620) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007229) (lf 882806691430170636) (lf 2007229) (lf 2007229))) (node (node (lf 6375612447) (lf 1117002668079775816) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 918844280247222324) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 134699570298892) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 909811792493494298) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 8191264183819008819232) (lf 1204357)) (node (lf 4362346521) (lf 1117009265149542484) (lf 4362346521) (lf 4362346521)) (node (lf 55530505183301) (lf 1008926169741606964) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 1103473178237517846) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3539291) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 8412616101106624823320) (lf 2751782921) (lf 2751782921)) (node (lf 13490503876) (lf 8043681238323460374586) (lf 13490503876) (lf 13490503876)) (node (lf 8120770601) (lf 134705073340504) (lf 8120770601) (lf 8120770601))) (node (node (lf 1543675923) (lf 94567328481320) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 125351036977192) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 9150503904843137646664) (lf 14966972619) (lf 14966972619)) (node (lf 1949872) (lf 7453376393276635529224) (lf 1949872) (lf 1949872))) (node (node (lf 10330573015638421438472) (lf 900822189384204346) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 136351858475160) (lf 8633995055385167888428) (lf 136351858475160) (lf 136351858475160)) (node (lf 12691792317210304249880) (lf 9150621008329054142554) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178761) (lf 693635712381304852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 855785095410728998) (lf 1409359877)) (node (lf 2885984291) (lf 1053967666459263076) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 7822257256844736544822) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1103475377931894816) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828891648401546) (lf 3309929) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 129204227498147) (lf 9150593950447406153752) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 8265123232001670463546) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411765419) (lf 5903633718300100444168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3556941843) (lf 125353654517800) (lf 3556941843) (lf 3556941843)) (node (lf 35737416572945) (lf 1117004865827602472) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107586627) (lf 8486529204579442917448) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 666609716033650700) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635262088) (lf 116553870213127) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911276699) (lf 8634112148975479734316) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1103469878763061256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 909808494495481876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 107764488208452) (lf 11074183301)) (node (lf 55528894308389) (lf 1116976278524985368) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 8265060179407863906358) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930162274341) (lf 1103492970386636836) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 59926672416781) (lf 100059182432296) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 1026930672914726976) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 720650712538939400) (lf 15906726117) (lf 15906726117))) (node (node (lf 116558434312324) (lf 102263641554996) (lf 116558434312324) (lf 116558434312324)) (node (lf 12550824099) (lf 1053967664244621352) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 8486511192379956658252) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 828750301761896460) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6241394715) (lf 954873077803057163) (lf 6241394715) (lf 6241394715)) (node (lf 96111964126363120197550110) (lf 1008908577555300404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794717) (lf 666609718919331852) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 720660608680460314) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 111056580640842) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 9150404799263056248856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 9150593966940080570422) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526567) (lf 134703731900490) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 1008906378532012072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 1008926169741606976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958123) (lf 7010528434717234380808) (lf 1958123) (lf 1958123))) (node (node (lf 12282159251) (lf 136348502523956) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 9150422824656682041388) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 8634085149367948017748) (lf 14966907031) (lf 14966907031)) (node (lf 134156258083004) (lf 101164465717260) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 4228112407) (lf 1035940071326973963) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 1576312652513787934) (lf 1103464382010146836) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3309863) (lf 828752502127362080) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 891813892027105312) (lf 286725)) (node (lf 12819112095) (lf 981901276328181844) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1008918473160097844) (lf 13624713411) (lf 13624713411)) (node (lf 1843423) (lf 1103473178103300116) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875364007) (lf 8486340027006813945880) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 9150639002936354357302) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008761233574) (lf 134702925742142) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 3288604689) (lf 83571943833624) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 900822184887795752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 1035953265466703936) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 882806691161735176) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 918834388870463542) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 7822320301741961707564) (lf 105015642841255) (lf 105015642841255)) (node (lf 122059885166742) (lf 8634112170965712289876) (lf 122059885166742) (lf 122059885166742)) (node (lf 15973728446) (lf 5903633724897170210836) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1335431) (lf 3522869) (lf 8191102056431446442020) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 1035947770391609434) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 1026943867054456884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 134700241387542) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8265060162915189489688) (lf 1400875) (lf 1400875)) (node (lf 13490487432) (lf 9150485882748046737466) (lf 13490487432) (lf 13490487432)) (node (lf 59930565173291) (lf 7010393326728413020168) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10134659219) (lf 9060220968) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 981894675969933352) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 8634031099575349706824) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 101715631349911) (lf 1008908580441292858) (lf 101715631349911) (lf 101715631349911)) (node (lf 32439015923739) (lf 8634031084182186917932) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 8634112177562782056544) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 101166210547750) (lf 4630618117)) (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 918834384642506806) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1103492970118201376) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 3506539) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 94561490010152) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416439491) (lf 8486511182484352008250) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062978719843958954) (lf 5903651732698609958920) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3556941829) (lf 128652189450280) (lf 3556941829) (lf 3556941829)) (node (lf 11879702701) (lf 1053958868151468072) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 9150639012831959007304) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 828744804203675660) (lf 958565) (lf 958565))) (node (node (lf 85232590957989897410068490) (lf 123151745286151) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 900819985864507444) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 134702523547656) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 720658409657204758) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3244363) (lf 7305793463174249873470) (lf 319495)) (node (lf 94569074278532) (lf 837753097467363352) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503794375) (lf 8412670160794827784246) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260004) (lf 134702523793446) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1433739) (lf 3449251) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 116553870114856) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 981896874993221696) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941677) (lf 738665111048454152) (lf 1941677) (lf 1941677))) (node (node (lf 10256632912558071889926) (lf 116557292929076) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11363716796102272647188) (lf 819749693805723692) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400518164) (lf 9150611993433217990732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 828752500785184780) (lf 1007675) (lf 1007675))) (node (node (lf 1279072873855795212) (lf 1026930672914726919) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12819325103) (lf 109955995140148) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 1103473177566429196) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 855785094605422618) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 1071957877122252832) (lf 548875)) (node (lf 14966579355) (lf 1026937272333533268) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1117004865827602484) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 1103489670777962516) (lf 14967070927) (lf 14967070927))) (node (node (lf 900799099506311300) (lf 3293529) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 954846689523925016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 981886979388473402) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913040425) (lf 1103492972668338246) (lf 6913040425) (lf 6913040425))) (node (node (lf 10805715085) (lf 900803497418096664) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 1026922976333217832) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1117021358502264896) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 7231979435594699227144) (lf 16040943823) (lf 16040943823))) (node (node (lf 48929945346057) (lf 1008906381418037302) (lf 48929945346057) (lf 48929945346057)) (node (lf 855785096552530086) (lf 8486403088396713525292) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865737) (lf 8486511200076538052698) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 6051225691885624573972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3359035) (lf 891813892295540772) (lf 1597579)) (node (lf 1008894837821472912) (lf 1026943869671735392) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907571876035) (lf 1053967664244621364) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944727638820388896) (lf 134702523695130) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831861283) (lf 8412670144302153367576) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979623499) (lf 9150503897146556252218) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 5903624711100845686792) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10403111059) (lf 112159514787880) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1053952271081603112) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 8486484168583169130568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091))) (node (node (lf 101715094446217) (lf 1053944576715079738) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104749883086422042) (lf 8412724198492798189612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 9150621013826612281444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 738671708655091732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 891813892698193962) (lf 9463472261)) (node (lf 12013887651) (lf 837753097467265048) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1116992771199598646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1103512761327796256) (lf 15504007331) (lf 15504007331))) (node (node (lf 647179) (lf 3260783) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 918828887084204072) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 9150611983537613340730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 7305604282303086018568) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108257235091) (lf 981879286095626284) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 1035947767908483112) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 8634031101774372962380) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 828747003226963980) (lf 2007269) (lf 2007269))) (node (node (lf 837756402512576650) (lf 126450682822667) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685099180) (lf 1035927976698888244) (lf 12685099180) (lf 12685099180)) (node (lf 1810525) (lf 1103490769484300296) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 6051252716781923729434) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1368199) (lf 3178833) (lf 891820483728162884) (lf 1368199)) (node (lf 1026915284114751620) (lf 1008889885857579032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 8265123229802647207990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 134702523826218) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 126450682724392) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 1117004865827602496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 119852807651339) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680279) (lf 1008900880973856812) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269653364884) (lf 8265123246295321624660) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711434936395595868) (lf 828755799320117260) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214846491) (lf 1035937874518523976) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 123151745286196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 1103489670241091596) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 101165405241370) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 891800693055733792) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1117009263874179079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 1035944469373550644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 134700107235348) (lf 14967070879) (lf 14967070879))) (node (node (lf 106507) (lf 3440987) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 7527172385566955733016) (lf 2751782949) (lf 2751782949)) (node (lf 5436416009) (lf 1116994970222854202) (lf 5436416009) (lf 5436416009)) (node (lf 8121000009) (lf 16442392656) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879587985) (lf 1008889888475185176) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 109955995140136) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8412634141893413404744) (lf 7449731143) (lf 7449731143)) (node (lf 1949932) (lf 7305793433487435923464) (lf 1949932) (lf 1949932))) (node (node (lf 48930482233353) (lf 1116992772475125814) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297241) (lf 8265060173910305767468) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287234073) (lf 8634103167064992415834) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 7010456383720266088468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 828755801064947750) (lf 7158066364012550996100)) (node (lf 123156108083344) (lf 1117015862219309152) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747322053) (lf 1117021358502264884) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101313184) (lf 134700509888538) (lf 15101313184) (lf 15101313184))) (node (node (lf 774698310208405636) (lf 3457381) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082665643) (lf 9150566928849641881624) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 8486457139288823463994) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 7453151213295266594824) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161240211) (lf 123151745089543) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 1026932871938015272) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632368042000) (lf 8486511190180933402696) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278484) (lf 109960223064128) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399648923) (lf 8486529189186280128556) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350219) (lf 1103463281693196296) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 101165002588180) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 104465953390654) (lf 10000375941)) (node (lf 29140078338083) (lf 1008889885857480728) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027628456416746422278) (lf 8412616117599299239990) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 101166076616740) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 59926403964941) (lf 1035922479140667432) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 954873077803057216) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 828750301493461000) (lf 7315497005) (lf 7315497005))) (node (node (lf 116558434312338) (lf 1053936880133685292) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550856883) (lf 1035951066443415592) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 8634058123372137234508) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 6051252709085342334988) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 136348770959424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 918836583665713204) (lf 35738356244511) (lf 35738356244511)) (node (lf 761947) (lf 1103503963624030216) (lf 761947) (lf 761947)) (node (lf 3277083) (lf 7010483408616565243930) (lf 3277083) (lf 3277083)))) (node (node (node (lf 22541666230281) (lf 3293521) (lf 107758045757508) (lf 22541666230281)) (node (lf 56628003282983) (lf 1116976278525083672) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 8412724203990356328502) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 134702926594110) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 900819985864507432) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1035944469373550656) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493358686254) (lf 8191102041038283653128) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12282175639) (lf 126450682724363) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 8412535047308448284716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 9150566961834990714964) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 891813890684928012) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 954875280517398604) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 954873077803057204) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034719) (lf 134699570364428) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 909811793030365210) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 87966836457504) (lf 1335429)) (node (lf 6509830169) (lf 1008926172627337306) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 1026940568519524404) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 1103475377260806166) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 3162463) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 8486403077401597247512) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514207752328) (lf 8265042167208377647162) (lf 110514207752328) (lf 110514207752328)) (node (lf 1621351947657871400) (lf 5460866824533992112136) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1812111379) (lf 9060122664) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 126450682822696) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8043735289215570313288) (lf 16040714443) (lf 16040714443)) (node (lf 1933488) (lf 891787498379329544) (lf 1933488) (lf 1933488))) (node (node (lf 88520954929301) (lf 918836587893719098) (lf 88520954929301) (lf 88520954929301)) (node (lf 136351858475160) (lf 9150503889449974857772) (lf 136351858475160) (lf 136351858475160)) (node (lf 12691900403601361141784) (lf 9150639022727563657306) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211529) (lf 6051252713483388846100) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 882806693175001126) (lf 2483101701)) (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 8264979114614571089974) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 134702523744288) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129205167038635) (lf 8486529178191163850776) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 8486484160886587736122) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207851638955) (lf 828744803935240200) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5704425491) (lf 126450682626055) (lf 5704425491) (lf 5704425491)) (node (lf 91880723694654925561987088) (lf 981901273039798312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586579) (lf 8634103157169387765832) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 666609716570521612) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 116557292929088) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 9150620983040286703660) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1103472077786349576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 828747003898052630) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 108863999836230) (lf 13221666949)) (node (lf 55528894341157) (lf 774702702281457688) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 8412634131997808754742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076771388835266596) (lf 134701180911652) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302673) (lf 3539315) (lf 1302673) (lf 1302673)) (node (lf 59926403915789) (lf 102258474123304) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1035937872303685696) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726093) (lf 720650713075810312) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 102263909990452) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1117018059967332392) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 8634085144969901506636) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040052) (lf 7010483400919983849484) (lf 2040052) (lf 2040052))) (node (node (lf 1812111373) (lf 981894679258415176) (lf 1812111373) (lf 1812111373)) (node (lf 11732417495893667069982) (lf 1026922976333217844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 1103464381473275916) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 999910174259609674) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 837753097870065688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 8486529194683838267446) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 16443179088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 1026920777309929512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464460) (lf 1026940568519524416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 7305676339897124077576) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282224791) (lf 136348770959412) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957911) (lf 900814488306450476) (lf 101717107957911) (lf 101717107957911)) (node (lf 14899888326) (lf 9150593983432754987092) (lf 14899888326) (lf 14899888326)) (node (lf 16040845503) (lf 7453340366678639755276) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375596055) (lf 1035940073810214988) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1035937872303685684) (lf 5033730115) (lf 5033730115)) (node (lf 1576312102422429726) (lf 1103466581033435156) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326247) (lf 828753601639006240) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p41214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ba8f1c0830fd31fa411351dd83f202648ee51e181c603cc1a551df86e21ff28eec12506e245aa8edc03b015947660d3822ca3af229446986f6a3ab1e8440251d18a0e018c20091d0a3a7018c8e8c47f08b147268e480d8a39f23b44378530a39b044438f51cb80c611fc22e51c98f6a1e8403f47bb8f7603620b2c063031605928e3c0df01de0d2a8e2c6ab0975470e1b58288a383188c85347918f4221ca1bac0630f210dbe1ba836f213146fe3d880d884e309c413f48db91ea236c39a51bd80c60a5401f807aa3771e8440a51b987e20d128a4c6230a691ff60319177114a1ff413e8011000e45228bbc0630f4a1f248bb51b780c6062c0b4483d91a220f23f3c0d90fce089a8a9c01701b2454c3c64807914a201a429c8e110a521864208860a2cf459c06c51b58486099a3d9c7b301b1429e06c8535214e1ec28d9c3250e2d46c660c83f8a35f04441a551ad848245828d5c1ad074146a63d087aca34f04940b142b1874a0ac289bc06f226d469604d82b0a3470ce41fc483191ea20c28d0c87910821eba8cfc11105ea0d2a8a6c09f02220bd48a64c1991ca211a53ad19f14ea050c60c519f8282052c559519d86420a228cdc76f11c623d4479519991a21eda8b9c0df01d645ca89bc321226d43ce879862a912b23d444a51978eaa0ddc14d83f2a32b45c440248e591ce23923dcc7b901b121fe47a887e905f1d2c1a883648f370fcc3cd882ea3270d441b15191821e44ea8c7c113034a022a3c9c10d0f2546361208266a31701b410883830301200e06c9153100520064768800a31308fc33c8282a30f23843fc47e98fd21e8647087a0a30b01940b2516b80ca45aa409c8ff105d1eae40987aaa307200c409c8130681435e02890d6a30323bc3d5513fa27e0d0284cc7350ede426446c517991de200a8b4c06722f1459e3d888ed0f511fd607e82d906811e4e04f91668f171fd43fe878b0f261e7442f916890b71ed406c479181b21ec43da878b0f221e7442d9169a2d201fa8bfc8e110b545f63fe88a510bd45ee40c8340a2f308fc13f517780f600140b151758f56204e4778812a2e70144045516fa2de03628b6d16d01b145c647087c4a2df1f1447087b4a2db1edc8698162a2d703643da87910f8a05aa40cc793103145a60048458a277027c89d47c191da1f028b3c04f016d45460329150a2cb019401f81010316458e03d913d81b244f43ce5161865a01bc1c082888faf23443eb5145a28a1fd28afc1f702c545761968392a2b723b43fa515980d6022a3e9c8ef0fa5215e4768856a2af03643da879110b6115a8aac0d90fa6454e47787b28fcf44f43f35151824a453e06c87b50f221f140b2514d80b202da8a5c12703011f1e3e388d10ff545260b1807b228f1f048a2c8ed0f391ef647787bca193029486451438f261ff2138c7fd01b21e4c3dc426984d2007c13841d38142074a8a0c23f04f944fe06c8811227b23b43d8513b80ae02da89cc06f065a44de1208288812301ac0485135804244ce01a826691e323c43b741d78142075a898c7030f0544be3a884370bde15b288bd117105d1d863a88760a25b092c1268742a2271774889512b82ee0e4a894c1c503c9449e471881f91ea207a892c33307e544663b7862d223223ca891d0cb006d1e6e3cd8842a24308941fa511f87ea0de488ec843105323fc414511b8c5221fc88cc8f51151208611183f48f2f20841fa8797108d445e47f881ca22b0d94866c76f219a20823aec7450eb9444e10f862aa2231b943be48dd91ba1cd2449c7e11103239c44047d1912623fc3ee47998f321f42887c87d221b23fc449510b822e0d2a3afc74d0ebd44263cb882d06f1441e2d88735112e239c46e5105878a0f1c1ae82c4a20743f43a151018fc243fe4738820a1fb00c40198654a1f7094419582c4a1f30ca416150f7864e0b123c4c5ef0dd2110427c453f8a7614fc2118017109e23b43c450f58dbe17a426284f8a1e7239447388aaa1e31d3c33287770ad943be00e8033089543b61e283c921d7028c1218329058943a612182ed0585439e2be85770271439603581150115429620690a4a1c7029428d840d09a943865998d510d32352a86fd0df1e4611f479050df8926120478f50dd82a600c413650db86821fd44768810a1b30f341e4483991da20e286bc06b022606ac046400180120014000850908f6115c0b290d590ba434e46887c6a1a303a40768036a19f1dbc45a90cd91ce23da865c245048e1d0a864c51d09a9431e0898205218b069411650c38e2e1c7c19290c18a4a03d285fc5ed09fd42f639e8580a1530024000847d08ae42a429850bb8a0e14ca85cc113040a069411750b7822601ac0d8808a913f23b444f50b5833e049c0aa50b38bda140a11bc0dd01d608ca118c23701be08c2858cb83079a325a857c74d0ec142b60358115011d42ae29790a990ae429e476886ea14b029428d84cca147082411650a18ede0fcc47988f51089427e3aa85990eb942762ea8765095e1b3c84dc5af0ede224c84cc8ff11e1425e12482c2a12b1d9436784af0d6122ce47a88b2a12717b43be50918eca175425785b4a11f1a04840508d8ba216c2845c13703a1422639e86870d060cbc14450878e8a1d543ae45498a8e152401b50858e8a1d743938362a1071d9c1aa83d30751420612483270521) (ReplayFast.packedGroup 6 0x16940e352818bde1df293fc2152181477611e82b323ba098293ec64b0d8d49ee2a1912ea4f3189c297527787fa115a37fc6ff01e949d6337846ea4e709fc00a8458a4e30c3433a86f2a1830cc4860526f8c8a1b1a936c6db0d8d49ae1a883a8a4d317bc2b752678f3a1f0491d526586c6498e40f884507e50bee865826c85f30bec17c877ca45348a43ce5261880a112a92fc035089949763bc871ea1b70c3433a90db04fd1cd641b8734a307042c8c1525b86be054a92cc1af22b1495e40281f7024a459a92ac5e32441494e40c8344a4a30e9c84c524fa3ca020a926c7a100fd492e291840508dd485e0818495242d49260fb91e4a48f1e5440e524580a645628c4d1891009490e1f783310f0149061fe8458a47f0b3405b523d824e060291dc1f7024a461291cc84b0edd48de19883018a4603d217ec3010ef20bf291ac86f0a5d48ce36f877ca3070c2c8c15231a19e197a917d1f30f8e457a916c7c122bd48ae1d183eea4531f040b25227880a113a912c6e10605488e185823d2307460c15952218ede212c1fa521f8bda08ca205c40b08121d0a90ec1fb115d486e03d9219a28e457a90bc50d0a6148163038780a3ff01ec8f2c79d0f8246128f1c829103947763f98804a3b7044c8e9c1ab238b01448ac51bf91be22b431451b98ff6434c0b55189a30e47ca8bec18b22bd459e8b8816aa2cb45f422c5149824a05aa3dac06f0f69437628c86f6a153018c8f1508d812e459a138c06704e114fe29e853e8f1701a43c548ff83e2459247ec50921511fe603387f88563026c15848fb820a479247cc50b229123de18791b891eb02748e248f38a3217fa477c31923b923b6034918891cf017486e48e183e248120b2c1f102c9237628491d291b3025c8ed48d780ba099a03fc06300fd01ee031807a8103018c040407d80c601f2041c06301051ad63b186b48d631d8c35846b38ec61aca357c7630d5d1ab63b186ac8b671d942d945af8eca16ba32fc7470cbd09f6033827c815b025c05642b381360aca0e3c099038d116e034845a88b301a422c44b7813a12da22bc06908ad117e034845e88bb01a422e428380ce0a0a13fc06704fd0a06033828082d701940b5416780ca059a0b4c06502d1058e0328162896b027425a44b9813a12e21b3c74b06cd0d963a5836486d31d2c1b445678e92159a2b2c7490ac9158e3a4856286c71d2c1b142b581360ad225dc09d09750ea63b383a88b6b1d942da45b18eca16c246ac76521190ebe3b383ae875b1d9c1d643ab8ece0eaa2b0c7490ac1022e036808a91a7069c8ff48cd91ce2372416c8e710591f3e47387ce916b239c45a48c591ea2362405c8f510151f7e47a87de8f1f23843c7488b91c2222a3f9c8e10fe522be47691be90c723b4466484d91da218a425c84d109520de4268836904f2134413480f909a203a3f2c84d0fc922b645788ac913722bc44d4885915e2212436c8af10d91f8e45787e29183235c462486b91ae21aa45bc8d7116d1e5647f8794908323fc46045419082150245fc84111a9229e42088be914b210445348919082224243cc84110f11b6645286d891a3229446948bd914a22f2451c8d111452236468888c8fd723443f5478d91de1e32428c8ef10a11fc647787f08edf23f43b748df91f61dba46cc8f30edd232e47c876e90f723dc3b7473591be1cd23cac8d90e691b6646586d88a8321ec2a040178f2a005a3c7c78f002d1e363c68016a42b0e940fc831507b947ce03391f2a2bf0494032915ea42704340279158a33b01bc8ce51938e96464a8c7c06b231d43ee05190faa1ef028c87b50f9814643e2874c0a321d1133605284cc817f027c05f40bb813e02ea333c74f0ccd423e037908e851301bc14444cf814a133a269c0a509a50a460378290851b01bc146428b80de0a2a147c06f051d0b2e05182ca8587028c16142c581460b12163c0a3058d425e05190968593028c164456f8ea215ba237c07108dd06060368180811b01ac046409380d6024a05cc09f017102de04f80b6817b027c05e46658e9e1992336c74f0cd919a63a786688cd71d3c33545758ea215d22b8c7510ae115b63a8856c8ae71d442b9408f80d6023a845c0a12115074605081d0839f02840e741d581420752856c053215942060379080a42301b4027918ea41f01b410281a70301452e102806d033e452a8f1c627092a478a906c651006d482e411880d91ae2032904c20504593eae0368205034a06027b1cf6303b6076479d4f639ec6077c7d547c580da08140d287c4a34f0a4c1a05191859a46428a0c1f900ce0dc48d3483f914a20fa3fcc31903f20e948a083e10ff2238441d4869908221a2903c05321c9022e028808aa40b04740c28162a40700cc22852018ebe0e6a8ffc06f040a0e140c051fd86420d2a8fdc20501e947e6120826ca3ef119c2c1480390060ad22d6c06b00a6023a2d3c5ad0b4e42628ccc10f045903662fd80d92332228a3dbc7b701b1470e02990b6a2cf459c05647c5830200748c7408b8342022a3dac06301b2018c3da88e10f8a470c0b151f58802455a8e7c8570f391ec606c91cf0f6147ce189914090cb23bc43251f181460c7c07a44d1814a13428f7c117045947b603180d90f6223b43ce807f000e09c28f5c34901e9135605284d4a3d321bc29a51e780de0c8407a51e58916)) (q (ReplayFast.packedGroup 6 0x3dcc0ed900292034f3c0e18901014a027c04a83d9253e269c1118f5d2012077c2d58fa5201a06842be8ed72016401c07c85950802143c8ab53cf81423f547f3822307a64a7c4d34f7d9f6e3fbc0ef8f7ca79b0c9c124828aa797451c0b153c986424eea9e3c05b01754f163a5881f118a0b7c1b453c38da20aac478881307514f0612782510e854efe3a1825107914ef604d830b0f714eee120828aa77319e422e53b7899e13549dac5e90d614ece18c820110b541fe0c78168a03b187c2fe4f7f89b213947bf501ba03a41fc311901aa03b187c313901ca76308341df81cea75f045c9d6c20701e94eae08b93a9841203d29d3c31f05ce4e9612182c2a48b044c92253a388c200da9c9c06d27254e8631f865ea73f137426c8f36a73b4e541cf519b8e8a466c843539ba5ae115a9cccf3f031e3c929cbc6c90dbe13329cac399215d4e4e0388584a723148c3c0538f821e3cf29c6c50908fe4b96972845ca4471aac911538b80ba05629c4c68105214e1e3c88530a70b22b446f5383820a141c8a753818d561bd29bfc0a3065203d29bed0e3214a4dee36f86c2a6f304d41de861103ad4dde08e81251e4d4dd63c6879ea6e721141fa514f80ca453a9b8c061006d4dbe3268742a6db02cc181536b861608f416782b2a6d3145c33984588f571eac056536781e6038c145801f011d4d4628d9350a2df07c48b78168a6cb08341df936386520fba9b0c3bf21f14d7e87f8846a6bb17ac3be535b8bd615b20aec129039d055e0ae801d02ad4d6639e8664a6af15148975355865643a29a9c6db0ef94d46206846ea69f22d4461534d86ce1cc432f534b8dc61c7a229c6e30ef91126224802108a54d2602d84f1268f101c2255345869e209c1b15343910a237a9a0c5e70a8a15ba99fc5450ae54cf62208572a67705dc2c3533988764cde2a18570a66b045c318820921854cce46588c10d65102639e86670cca0184204844aa66317ac997c5430add20264208808a65b1104335532b906643fc417532982ee0e42993c2bf21b14c9632286c0a64717a426285c4a6431f8c46f531f883215b298ec1770b014bfe3248036a3d71de438b4a419102158a51cc8a9115621fc47285630e4a1d72519c9fd06c928963248647006d27f6393875c913b15142e246b18a96171a171c9fd14820b8c519889d144a179430286b10f0127f61718a33113a28944e7c60513571bf43c0489d85c628cc303889c92a70d1c8f5489d939e226446082e3146622742f689fd0f02026c37786fd212a290244ec9cf113a1f941718a330132025c2eb81e7043218ca358c9cf1132230497f889d106e026404e809b0dde1ac435a86d10d9a1cc44a98a39075e1d3c4d5930b879a1df297ec5d325f94c1e38580f4939f0b8c5198607139e18c260ccc1907e94bfe36592fea60b052c0f44a159182232a4e7c099013a173c2f285eb144a4bf450a42e3a60e1db44e793050fc621243ee910d04460b8c4bbc3d107e90b8e17193070eda026404e87850f0617cc37e85b314822894367930a85c70b8c4d593070eda026404d8977139e0d4498283af10261f72171d30705c64c7451c874f0efa0f344a986d11482191437e86c307661e0a98ed30705c61b3436a8a4112a61bf41e682bf0efa1cdc3615315857e1b0a988c89b0b654c1e2ee9315262229043b1876f0fca4c1c4e7531b8ede1c8c3ae531991e20d4440983aea62f18443c253158e9625da989c2bf07854c46171930f8dfa1c5a986c6fd0f054c2e2f489fc92870d441d742e38d960b8c97f86e30db6210451c8a410e8e1d8c47848c984860b12171c6cb013a025c04d85db13fa1bb436f86e912a6290451c863f0d66232440782e304b6250a984d19b0eb94c1e2ee93058132025c981c22303cd4c0641988e50eb91ac604e809b0dde1bf435852ff813a026c37186db1472290431f86b28d631ac452052fd8a7616d297dc06710be45fc8a1885b001a09fa97cc09d0a2622ba97bc09f021e03d297ac01d04cd4bce3bc877b09f14bc62f485caa5df016c05c52ed874a0f82975c4d109aa101c85952e988021214973c45925cb473c03f47a98f821ea2971c30f07e20f72970c74f04d94b7e0208103054a124403f52dd8c961b0296dc4e1008e423296cc04108f2116496bd1cf00f94b5602780b89f5704bc7d552d3804a0742307c60f25a3152c2e252cf841604bc0e752cd8b7e422a965c1fd06e2058a964c54b0bca18042e252c7837a0602962c1290406073a961c0ff008e1394056517ba2f61f22911c2cf2445476608b91d8a3130c4c11f83a506e24622960c7150ef94836329920ca57f19ec3a14fcd8caa1d0a7c5cf8b030e06547e64f8b9f16063c7de52bd852a47ca95dc0ef04594ae63038630a56f10442078742a56b218422b480381360c541d28802a567121433b8081228b451413f514186e245043e3827ca563102c22552af8a8615b2956c75f074146568ca82b4a313462415a52ab8e121e02954c32322154a9e11d91bd228a09f2952c50b115d4a8e036821101e94a86191834aa53f181c3c2529d892a01f494dc7a7253321e429a51d9840a476294bc21303014a5636f86c6a527045492c526f8db649ba948c6450cc94a3e1088323251b0e0c1f7528b8db64a2637e86c4a4b3014492c5287a2e205a2942c1a9240d47ee03691faa507) (q (ReplayFast.packedGroup 6 0x1e2c13f511f83ee07e488f544785960b14a22c35728870f341e2544187fa11d422b543f847650f618d827ea87714bc926d24d10e550e6027810d01194346868846ea86f148c23754358c961a0aa19c4f12863101c266542f8f1e2014159542d8b7e075aa15d12d051150a62d581c6a84f080418e83e0a29307dc8a4542580ca07fc3dc5423821e02daa10c54d082a1d0aa0fc01f02a550762e090a4a83707f40b55419821a023aa0bc44700ba19aaa0ac7432827147c35c8415099d504646588c10d5924464608898920f24440a5890692cf050c0a08966a81f01bc145802d01e9441e2eb876506aa0714883540d8b621f463e881e6a81702ac9fd54098e061e02a03c6d709d550162a18742a69b220c44388b7104e4d327afc7250e4e3d7aa01c20726fd4d56322926f26aa1b02a00c6430cc94d1e333866500c24d1a9ffc64505721b0a277c6d70156232c43584eea7fb10bc21f8036a7f707ac4498564a407007490153f980b602fa93ec0a5014649f29fbc74b1f454fd681b90430d56412a9f9c64327e3119c34353ef90f643fc1b15145a28a01fa9f6c7030e2d4fae3a285950bba4c229f4c7570c8242629f3c3d122614f961e887828d671b3c35953e3805a0a229edd3850c554f662f68f96931f1b6c4c74a018dae28027cacfa51f2a076c7994f5b8bca3d6a9e7c3d1253d3e5e3728f96a51302940519288a7870d94974c82711d61d72944c6d30d9e25449378956a213178c2eb89f8a0af027c00d80a3005a09b41825051813e028c18182fd0dd63e9a7fcc8b710453fce1a7814106c93f9e1a783649fc73e7c0ed8f2a9fa742dc92c88fc9fa328ec49e868b128928ee349869914753e8e86691929f2f029404f84fe9eb7029405086050b9123f605188fd1eb6076c0ef8fa29eb723f404f80a31e5e07647ad4a01814a028c36886d514013e4e25786ac930f16344b4c53b0ac5244e05280a10bce261a485c9691216052c4894969828605044b446b38c7e0aac25786b29ebf158c7a6c3651d97209c44349878a8a172a4c0c01b005a099a4a5c5f30b610b5e4a582d7130200ac072818101ce0fbc4c390af1d953d2e7be8a2c9d9702847be8a2d13a707147f349958e9625fa4c3c1a703463d7a4a5c2d713021d7c4a5494d813e02847e88f9103c23d2a4a5c99707a6275a480d2e1060923f604f80a301423d347e981e11f250b5e47e898101ca0b5c48083d10b9e1ddc3a2876701b63df494f87832262263c765823320ae1bbc0e2894b07a6274c4e88f971299260e46086ae9297028c050894b1306265411182ab1fa523f6073802d05ae1ddc14482cd01ca260448083d101b63df494f8785131e3b2c119857d038a23f44ca83d313a523f682b8ff7013e028425884af130e17bc9ec8fe31fba3fcc7aa8ff900ce0c640f980fb11fa42324c3c9bb07a6261a7fbc0a501423fdc7ed86271fe9400e28792e89fd7190c3a14fe5860a3e9e00d802d04d93e5e32086d10556285650a86ae9403280493789fa9efb0294050900c9ee71d9c462498f814a028c944495b8ece4f0a480c2d71302039c07283ef131e260c2e787450ece00ac0728181013e028448088c5108a0fd410c8f5f03463dcc7f349018ef61ddc04f80a31202252c1818305066609541f98845103e464c4ad498f81ca039c1f789810056060406d80a5013e263c76592c904663d7c0d18f7301423f9a7afc09f01423d7c8844ecb9fca3b2a4c7c75506aa057c82842d79fd60b5c4c78eca9ebf400c7d381df1ebd3b2e4c0898d0eaa0d540af80e701ca027c1f789c507a63ab41bc9003075620c4415498f81ca0b5c997898101ce0fbc765929f01ca036c119898e9d973b2c7be929f27b13df60af81c5013e02847cb8f5103c23ab494f93da9d9700ac0e28ecb241e3df2884d3cf1fad263e4c781c51d97027c0508ecb1f3941460e283ab221220ca765cfdd03c23d5216bc0e501ce0fbc16b49918c0e18ca16bcfeb1fca0b5c4c081c5132204ec9f14991805603940c081a12296068c4c081831d95240605280a30da21b544c8899485af00ac07281810342452c0d18feb1302060c48081c527ca414416b8595253e27229f2c0e5005626040c081a3229604ec9f24ecb8142414416b84991d954f961aa8feb0e8a1d9c48085d7222a258a9f1c7450ece256c2eb93e186a244527f2d14b005603940c081a31fc93fae05280a10a96172a7f2c98d1202271216bc0a5013e028c0508fd51fd63d3c7f28ecb09c603ec16b93df807601f48d488d8932349bc4c853dd8eaa0d541b291e306f1263e4c5858b131d4f6e4e1858b13914f6682b858b13860f4c4c5505793920f4c4c75051814602847f79051074a415a756c75506aa0f4c88f49819d5a26029ebc14b12bd2906520887aa7ab4d0c2b053d38dfa1c6a7bec09f01423df2756c02b01ca06040d181a9034e039c01680a1124a0a2475693d327aa077c763829d1fa14f56757829d1f414f4e492809f1d460a747ac4ead924a027c75681d903b63a7c9e8c29d1e593ab6492809f01423ab40f08f4b053a3a82756c0a11d5a0a747c853cf9f2e07847a8500383b2076c79a4f6583be3d924c0c981215e26ca4c0c99b130200ac072818101ce0fbc05280a120062404806c54b0c221732801c0e501ce0fbc06d929f0465240604f93cf1ee60f4c48089a49ee7) (ReplayFast.packedGroup 6 0xd9298cc7672631549e31f9332aa4b01b40388586aa470cac38e4be38ece1d8c5f1552185d61c7aa8fc203046554761cd8e80aa3716242c58c00a8171784a0553fb8bc24feaa06c5d7281950ee082943a89df178c27752c784264b1a959c29d2565200e0fc8802a153041485454ff809653faa70c10529c1533e28f94ce92031dc4480544b820a512aa8cc54b26394ece03393b2a03b142c80e538d820a4e329bcc21526f14bb618a92eca2830c648a050db8536436aa7dc73f29f5545e08b82329ecb1b347b250c1813e4302a61c6e1298552c602294b0922f019c48b54a5890a52924c3c5d3130d4d563bc9354a85307eca1455158ea250129dcc51727714ebe19193aeaa271b9438f42b1862a0ac247cc10911f123de08388f691e7080447948ed862e23b2a68c50729a1544610790e8a97f0444a5f53ff8dc24ffa9d0c6cd27414e26197938891c3019447048d981f2236284fc745213d4c9636e9324a85b083ca164fd986523f62944c6d7251150660279418aa1f083c96650fb8d7643ea84bc327212d543626884cf0a8a101c2b9550b8cf21e2aa84c525065603d2a83c74b0ece232aa82c2410511540e1ab838eaa030c8414754ff8aba0532a7ec031003a09b2a7dc3c507960f3487d54f984820a32a7bc00f08ad53d632286dd0ccd4e5e9cb86c2a9e7062ca4854f1a28e01f2973c3fd08b51e2e973878aa9df152c308857ea9db184435854eb80ba056a7b2c42127413c167828f651fb953a62f5856ea9cf045c31b50df8c861a0a7cccf9921bd43b61e482e721d953965fe814b1a453e662428f98a9c715f41c9542d826e50b2860c06b021a4302a70c4950c4e14d23e3c7c702d1537e11d831904f94b5608692d4a9bb014409381a102a9536e121826aa9b315142e354d7841e0572894c5d7225153563a1840b29a7193c01b54d187fe136425a54cf8d7a4eda87bc24921ed4a3610683bf06524a32a66c04d0912196c21254cb825e462aa64c6e70695531e01e810300f553160108152a9870afc17f54c186420a2aa5fc2eb297b016c05b54bb890e139402380ff0a120ff4a20885922fe214443984230b1a14baa5cc099024a07dc8a954a7a2fe115aa50c34f213150f633c943c8fe71eb43f98260a93b17bc2b953858ba614ec2b053498476528290fc13b266145469c2862ea1d317040e84fd9876643a27aac2670cd53c761b59364923f24c40a5891e9e0b07840ec8f5485e3529c1784ef987f218bc779c8ad10913b1e0f88eb5823a4612754c1ff23090bc617880711f3128262f484fe940b01c400c802725c2396a178c2f11d69245e04d823f0f190bc6038806b1e4201ac038806d1d8611c407580dd005200640c48a050aaa16242ae8f170896245c90f82f0922f01ac038806d1d86062409d80eb004a06d4a5e89171d9e52742c242f19fb201ac0388dcf0efa01ac038806d1d8604740378ef301d60094a5d91850f9220fc1788ecf039e52e41d18f1106320dc41f042f180d601c40368ec3003201bc77980dd0132077c7549349016e3c7478f82f105ee141c7828ef902164542502c06b00e204ec0758025141228140e88ece940b01ac038813b14123b1c7548dcf01ba006405c80b7297e1bb4a458a05038a4c2c4d054bf80e201ac27b8f1f090e3c5aa5ec06b00e2076476d4ec780d601c476381df1d9d2826038806d26821614300875f1412165450c54b981d60094a5c54bb80d601c40368ec301d600940fe81f71e223b3ca5cc3b5039d52de39e8572a96b17bc2ba54b380e201bc3434ef9861a0c4c77c54b185b202b2a57c5f9114a1f2aa56c82706d1449e8938364a957040c14c830d295322bc8a7879d000a01eaa53c07100d6121486f54a58922126483854a3847e09c28b4c31322d14a9e14a92a6a9430a4ca24549f8a864d6aa4ec60103a1526e0c681f1044d526601480190ea21d3c22749698ba625a2974d2e9105d3f660148019089e1ba42254eb5a8ca3f6475a548d8bde4aba7d4c8e3103e3f9a7ccc497093241ea75ccf991f52076c79c4eb59d7201ac038948d1d693ae6242806b1d7201ac75d4eb988f63ae2a4bc85d22fe434c42d800b230952563218666a9271cf42c154918632477aa47c81f06d1523624c8fb8a91717bc997548988f241727ecc0250032056a7b0c4971e113d4e7a98fd903be3d827a9c1e103b23d4aa43c7c102c5114e3a784529f1b062c7c6533d8a8617bc99e54858bba18aaa41c371063245baa40c40109694b4e0fb91509d8f03ac9694ea384ba464a750cea11d46077c7634ea183c20764750547fa0b23c22a3ec797105d51ee2ec862aa5cf005400392e6a8f30d3c36893e8a8ef135c22854758dc61992a39c8510f3d416623f848b20b151c63ce885708ad51be0a28566a8db46f43ce827b115d49961a79264a5b30ff496c546b80e201b42c15469a48e0d8aa33d1bb06815196038806d28c7150c2c154619e1a063475f545f830a3afaa2ed45d031606447c4545d9f4a061c7e251b9a3720a0aa2dc02500320562a2cc81f06c9515e08e914ea04b01c40378ee38e061a22758c6771d61259e14d8ee2920f259c4834ee7a04a0a74773545580f23b5aa29c299052a40aaa28c271002a117aa27c07100de5136321868692031dd4480544b8f46217423f8457001201f2971c1f325c5512618682708f17)))) (q (q (ReplayFast.packedGroup 6 0x584620c813b0ae5583e2f185dd1ac1583628f871cac0317742f18d5a9813178c60455f98bce1514afbc06100ba15ca7aac6e31ea957ce3a59344abdb1b4419c90a0ab9b1b8c38b4d6f8bae17746b7555d86ae0f2a014c02921c64aacaae4acd84be09745664c33828a158a578cc330d262bc2aabc6d3084222caa3cc061089d4d3e3498b4aa60b1b4446f4f4d8a7622ca63dc5d30bb23072617c1451ebd2e9639f8682805300a437295c890133d342b343b1803e4672014d5c90bd230bcae48c7b0762502401488091b0658046c348098bd21e0437794092c1e12a45d286d10e9620246c093051b092026368863f04be1ab49a78808a60b1d8c32086ad1182232c34585dd0c6235e25d2cba317521a2c5d24c7b876257242f48c7b185e305263dd409182e1a3c57343b1ab9217a41d88c2f8e9e1df41dad4ed076a1e121d8d5c9005230bc25483b10bd256dc982960f18f5491e3ab924698f7052c2f087490bd251e436a825f18f6321c7f395b90832107cafc8d4698f7052c2f087490bd2575c1b4881d104e152c2c0863110521dbc3c2815f18f61c8c39683d106f151e65e086312bed4c160a585e92b6e34246408fe70f0a207c1e8884507ea086411186351b450ec62f087490bd21e0437795b7281257343c2955707620ed42e38539260a1d8ca088b811a0e51e46265305ab6e50240a585e10e92504498287632bda2edc5bb881d0c8257c61a787570f2957362f0874928221d8c0a585e10e9257cc5dd95f1190530be2f494092b9a30bc619960d2c1f1e14aab83b529d958363458c36ab9b17843a4940909521e04377960b28225732b05c6cd0da22dc29f5c6d127d5582634e8b40a5ff19b4333844525fd44961e89124ac0f17746bd5605aad61ab2b01c25d15a158063478b46abff35941fc4ff99ff20da28d9d1b30e3d57f642591a2abf74d442bf55f98a061e4c25353d5822e4aec1a548b38e924f522afc75d11c622cc40f93a10abe0da2404c63f0d9a4e8420c85030e2e1c7c05386ef06661ab440482e4abef571c5d953058ec61d242f086d10ede1f9443d90ff02960da41b2873126660a9c16982cf260a42840df83d1079557ce31895f2abeb0da41b287330cb61592af9c763029617843a48f5f0b1631dc5d795f19fce1b4486655ef88ce15faaf6cfe716ed57363b18c2d0c82232c46095cc817f016405f55eb8dde57a6199871cabcf0c8408a834aabcb097caf1c34f06c55786a56876eabbf0954a4a55dd8d9a57727aac03500423d52aedc0f301c6576a5b6c6d10d9e2db29a2d3450edd3596199871e973b359436a86d3173935965dc86d71ac9577636886cf173154dea9b82c4abb70d2cadf55d98156237c43684ec9eab10542038f54abaf162cad955d58bc217742f18d48aba7016405c55d184464882ae7c25d164122e645c88bb104e2214ae28366ab9b1ab4ae5c6ef0f0100a601495c9a6da53baae3c58b1ebd57163998564ab871b3c3668d66ab83095418255bf8a3e1c6aadec553039a171aaddc0a7060d56e64128827110a1dbc3958564ab6f0f943c255b5aa521592ad9c14b1ebd55de3a59308aa571b3cabb5343a686159a7afcf5f2a555496617869915e14db6206851b099d170e24e8055094900a62e19525005202941e6878507d24aac9b655b18422161aaafd0d9078608340e8536d92a64db4198871aaa4b0f342f484bf0b860294aaf878507ce4c2c39c952526d950463b1863f0d9a50429b6c95326da03d2620c82f06ca0d3c62055af8d3a1a445ad42e985d21c6aa47d48f0eb9568e2f795a2ab5b16542cc8a9cab57101c2b655a98252054aad3c7450e8e30c2ad2d2c50c65568e220856c93e70bc44f949b785e226daad0c0f103013bce77983f881db00cc0108158805300a4076559f86660fe28d8d1b10eb956762bf873d0d05566e1d08e5481db03b426a55998ece4f863a593e0ab2f17b43185595910a22e27f7c1c51fdd564e12882430ccd564637793e4aa6f0c7ca9b558f8a9e00daac6c1770b09562e2c5858f1a7156260b88036a48f0d3c9238fe6ab0f1cf42bf558588725002ac1c20b025e0742a95c75d11c6207c43f952aab03147ca1084d4aaff052cabec22303d555ee9a18564aaf30f44a2155778c824cca2e1d2ab0b85523ea4788e2aacf052cab35575806e0d7cab9c54f0e8554eea9d8564aae305f4ab7c54f027155b6030826caad71bbc38b5569a1c615faab3c2232acb3f9cab1d35f07f155861dd8784aabf0fa43c245c38b86438caaec4d52ab7104c2bf555982161ec2aabc74d0ef95556010826ca47348e41fb55539286445c8c945c38bd2170c3584fa99f52421a893c34f0296449c8434c199832421aaa8c44504ca19aaaa7d0ff06c955363a287491835552e101822caa93080c07a552d80c20c1a2e1c5c32a59551e0a58364aa5b029425f952f2a5a1e128b7c06522dd4cce3b1933292cb0bc44b255458b12162c6a05543a2020da2aa0c14b2a7954fe1368306aa7b159ca9dcecb06d1549e3a39526aa73088c0f2553786561c62a9ac249064e0b2aa99c14b04463e92a97c0e101be0b2c01881ceaa4304a40ad45c3aa42170c2f484bf098202941e681cd05765494a9780370a0601841a48306aa63042c89f552f856e072c07a552d86524ec4106802501e9549e3b186cd2a4d54ae2b195298e66) (q (ReplayFast.packedGroup 6 0x165464d572f84b2464ab96c2150b095cae1bf8582ae532f941558c369ec311f47b057278d8e1c0416157259716162c5c351b58c8a1b1c8da8666ae470d64b91571d97262ed42c48ba89e035c74780572386b600dab90c2f112555c7e197828a95335c7c54c85991a415c7e2c9858b153552ae03394aaad671c942b056858bb614a43175675ad0a59d4b598d7e981b1b3c606571d853e0a4c777571ba7fa5c662a7835b0e855c5e57797158d222b8ab89c177263a16142a6846ea6331d2c98c5683ad0631b2b3cd67919c633ec2c48d04acf359e42c7858b19b53c0681d94531e015c461b0840aae1f017c0ac570d82fe161ab85c12b025a1d0a518d2eb20760a7478044178a9a105a49cc9390d2628c24e6c69313995c263cb9192ae0f04c42c15705847e200ab81cb5904f236a2b80c5530b8d4bae14d82a51ddd42fe3048636897b42fc97584bd21914c7e3aa931eadff14ec2e99384adfb118425256fb8b064a5c2bf56f9894a170c8ac56f7956e17545545031a062196c82d56f587ca44c2b79c3e5253d5bb621096ecade3181ca04560384be580a9c2d38511e15bbe4328870addb107c68e56e788425b9ab75c3e72dd31c2c3c156e7883e344ab32c3e72cca0f0ab72c34f2dc95686b5795a0adcb5b942b753ef8e8e4fba488c6ad122216cab30c7630baa5982b72c13b22295b8e3a194d38c9a534ab70c6e5086e13e2b69c6cd0ec61d1c12f887b21fe22d4b6956df8b26295ab6ac4310ae51cc636a87308fdb21e43f656c98e8e5b52a34c1090f612fa65f4927b17cd4c7e12f86d50e8e51a429c825f069e0d8c41188b7263e197a398c74704be1cc443d55cb8be6572a398c8b521fe0da41b1813b0e625b242b956dd88ce1272b6dc6e50a055b6636a86cd17815b5e0858530adab097c5d95613a21a5a3257dc6190f01157e34c8afa8ab71a2c34c8b568ab3157c2ac855b2c255b4e9d0855d06d15b467658564ab2b4e1440e4f65ab2a3d92a34c34f28d15b3e59a85d516955b3612f833905c15b2e2ec81452bc15b2620c865ead8f1ecc43294d08d5f18fc35753bfa77e58b245dc80f11755b1612d8a4cad835b041fa4d978eca1d8c6cb4983919618fc4c156c3a2425b069af83648f9b207c3e656bf8c32118c2c256bda5fa5aee48886ac860301c418053ef84be4fbaaeed5e304b22d725ced5dd1739433e3b18749219e3d92b5cc05702b15ade197942aad6b19940308266a60b1d8c98256b38b2e34a2b58c54d08c2105aafec2252bfa1dbab57c51d09a15ab62a68742a12306fc8485385a21a16c288dc41b0a52162488d9384ad5717ccb3456a9a7fa1992b53c397215d44ce899844a85a70b4c27656a58a3a133ab51c6432d295a863848716ad3f0cbc144569d88ce1292b4dc34f222930be2c98c2ead33095433456978c8619a2b4ac4670d055a4e2d896918be61e12b47c6e32929577e12a8d4f8dc6199a606c53b095e162420d85290ac213ac4358882974f17cca044b958dc6577a5b9cb730dae1b3c5d34b739a9e1b445ca4b6d96da30345b9568d8a762352b45c1770729424629d9090a613007c01a844a9fd71d3c7f54d5f9a22176c6904bb3a636209c1b1872d0e4e4c225cbcbb30d9e1b445cb4bb39abe1b5c5d95687ad0e1a443498b24ad0b5a14b3a56898b16163c2c98a9aa10b15844438885104e23a484256879a4a1a745a24c698eaa1d4c63456858b1a164469d568398fa162462d5681869e1d541bb5679acf233cab3fc33907e559f63498bfeacf7364c29d8d7eaa37546c6008c2b0b12306aa8dd67b2a3616545fb567b97f6163c60956798b2a335ab3bcc650b1e3152b3acabd1546162455a490f85e2243ab39d66d0785308e3b287631845303636b8c0cace30f141e380a32cd959be05080a3078d59b61ae835f006d4e0e04e9382acd70c6495351158e964452ad0d0e309a256842c3566987a21e12b33c7650ec6367a98dc8eb263559961958782acc70f0c87d8742acc323c48869090acbf101c267565d8e9e0d743248742aa5354a42d8565bacb61b3c3688b9eacb72f0436b8d6cacb309641b156578c92190c86855858dd25612b2ad0cb04cd594e1ab83e5078959461ab83e50785593e12c95e29e9b1d947a6564d918a592e42283f8ac93088cb23d5ab03d5591601b835d29a9590e16c8368aa9f553c391872d278558ee09d932eabf71f843f290ff0ede1cb41b355db8dce4c2aad5c74b0fc21f9487f876f0e5a0d92aadc6e30cd954e62ee9538a25f1b54b1d43b780520edc871912f2ab6134a6aac5db0ba23552897c7510dca17bc89784d5082656aa1dbc0290a8a0edc9b6857ea25f4c2caed43b7805215142f385c70ea21b943be83b7225e56f4b0e84432bf5590612f825d15a557ee2a28751014a5194a6a85452bf558fe1908718ac7b58f42ea85d11ac158f66c985db1ab158ee12f95f2ac73193c3a156379b3217446d256358bde15b2b19c25f04ba2b6ab18c5dd0bae364ab17c69915dd01e603c819cac5b0f241e28329058958ae2ee85d71839553e3a2954eac531ddc38b56278e8a4c22b12c697162d588e39f83c2a1e743cc3ae5611a1fe22d41b396110cbd588634c8af8ac3f02ac981554faaee21ec393954eac3b15142f3856cac371b8ca0056198c92098c3335617883204ecb09561584b22d52b09cff92741) (ReplayFast.packedGroup 6 0x611602f856cb0771b8415f83c707861cfc09a95110d8d40b6325902c9e9f6114c1d8f4eb0971ba43365849825204b42e358478df64b72c22c1e11e9d415682a867720790a0618c8280aa17145ca85584381f201fac20c1f302121eeac1fc32b05955e963ab82792f4960f6c1e82a1052e40eac1ed02b0536408a9ebc7490bc22312715d3d71c5607846f053d783be07646f14f919f223cb27d0d3d713453e7679f8f9d03b63eb27c8cf9103b63e827a7cf5d03b23d3ac1dc1df1fa960e65af8af304be2b6ac1bc25904b630c25b3cb67179a09645bb4b6784ba096c5b347f380a65952022c04505b21fcca5853e3a7c603d2c14c03f305160d61528082a8c300fc03e4fcba8c2065c0c58fcab06744b41455831805e1132c17d3c1058560b628e85c1286146ee28e9430867f46ec19f582b861e1f9ac14c29f00f5609e3d1888d0b39609601d807cb04702ac532581b803a606ac10c3550755607e10781ceb03b206447b57ef80c200dc21a97eeb03700cc22651899e6a3c947938f2d23123cbab88c03500665c42c0cc30b0689605e029826d04ce60563758664b027081411a581184920c9c1445173824e45cc0c0580faa0a014c0709158b01b01440ac580b822608d2c04cda11b02162c6d7469f8cea50fc3ff88a70d3d601e97d8459300b003c00a8270a4f311ec93c5803880e5a92be2c6dd2f890dee032806706f5600626292f0afff179430285c6affb0cbc14757fb8c0618c2bfcc5e729d95fde0bb81baafeb052c2f08f5ea8cf040ca33807eafe71c0c3414b9b97362b3abf8c5070a615fbe030826e97371d7c5cf86930d321a745cd8b99170a463623386432c365a3c21f918d0d0d478e8f195e2afdb17749ed57eb8e7a171c2e584152d495fa628e84ccafcf192c34257e58a9e160abf1c3550bba4c0c1e987dd10260eaaab4d0c92ad15f86030973093071d1c4c157df80e628c2beecdb10da635b291fd23f05615f6e200850f00d202740fb87bb0f6621a48bc84b5038a4692becc5772781472603191c8afaf028c04f82fd12395f5626c94ccafa707fc75a57d18a125102be7c50f0802115abe6c12f2a215f2e0ff816aaf930ff423a97c78aba108abe2c6450d855ecebd98844af871bf436154d98bce5362be0d6910c555efe081807eaf7b0404470803d29e15eee3d1807c884b214c21257b98c964c52bdbc5d92b8d5ed635e84ceaf6720c4bd657b182963f9abd7c34f2f195eb61a883aaaf1b1664bc657ab887651d2bd4c15b036943ce2ec858b21e55e9e2a586110b0d4dd639f8392946b4dd403f493992721d7c51a57a586aa0f4c1bb4939a04a24e2bd1c6fd26495e8615386aea6270f3498953158dc24c52bcfc6e308765002bcec32b2782511ab70c6812e3d512e284944aa5db07e49764ec7830a3b1a816c6db20591abe36686aeac3317bcb704d6f8bc235baaa8c6ed2aa14cb6374932ca183085486054c3879a530aa58c0fd2961517e2f2945eab4f1bacb0c54a18e96569aa4bc74b294151b6033946ca7d31d8c9f445a78eca169a86ec31d21b9520e0339482a2db01948b6511f83de447a27ec065292d13ee27e877709f5459633c91652879592e245804100f94e6e0c5944b08fe434c0b28013000a4e6a969c09925a5590e9e29642aac7558c41753c58ed20b749e2964aac87231443d884521fe590c1fc53438e924d0abcdc5d510f55e662f592b8af0f1794bc3579784aa0a9c17e57958dc64fb2bc9c14b105d5e4602f844aaf1f44a4880d101105d59963c1832b2cca0f1c09a81d0af1b05049e153078e124c1abc5c60b2555224e2eb853b0286158c4499128af130c949d557878c0a18d2a42c223290935f6ac58d270b2a35f2786cfb71e1a061c7e5578580aa0242bc1c09f014a1402b9ac0a1014a172aa52d4a52e6a3c6abc0d35109f15dfe0be9492aefb0c5447f577b82fa160cb9c8580aef305f41c95777ae4655cabbac7070e395dce22086648177043405d57718c8e10d4332576f8ba6177c4fc576d8cda199c323844a9e9b174c7a6576b8a7615926afcd5f0bb2177c68a568382ea06ea628cc512d055d8ebb18302aed31524b99576787a60d8abb2d5352ec61a12ac9d59305955d8e37d870705955d863248d4eaebf0c14183834705950b8615582e0a8bf1804358545da8ba3b5ca2f8eb2aebb150ca6a521fa43e20ba9afc25926bd5d6e21a85470ae540b637d86c2a053028405183c89ed33da481682d120515cc60529730aeb308541e25757835e0e82baac0db01ce0d2a9a3c4cf0c8e4d1aba9c38f2d160e82ba8d7232e9f152c3a1574d9eaa133aba5c31f064a1b0a1d4c2ab075146d63228667236a01843325749ad0e162c2c797479a6e5d163498b28ad6b1cfc12296b4ae87082c0978180ae830aacaa952f580624bd2b98c407006d56fe20395bf09993e367c68c9f0b1e32ca7c6c58b2e613b167628fad1f1a3aea7e3d185001622ba762d73f1d8a06447e3573f830a061c76f5589836a01b4ac45729ae522dd2b3bc41309993146b3b859518a11e5e19c8b5286c71e5c1b1554d8e965532b9ec17722560e44b9dc32d05155ce6290846eacff0e541cd535facfe4d7c8c957278c8a1b8c99286c704865c9ab9bc3a5149d5cd623b8f2098a3314462a858b18b55cceb918742a8a71b5c1724f019e023b94a299022ae63))) (q (ReplayFast.packedGroup 6 0x62b45248949066637044eb80e712fe3b3c1568a470d2a240c016828b014202548208fe9052e0e949319192812b029404f8095014219cc33b8f6d20863f7c825850f074a4154822877f01fe137482481fb0f6125364a48dc101ce291c34a89f5005a0a2c4a684a49d6309547d14ea1813e02847508eb11d71253606d809f0036028485b92591d7219dc4a68f9103b2077c7ac4ecf9b82291c01680e70516036c00d80a31d9e3f4c81b8677209d3706c67870321bd02a6c6798d701523704baa4ecf9dfe19dc7754ec1843a3aba6e0d8cf0dd61d7c16bc09f0146265c5238949073625fc3ab827905ae0d3cc6483cd07a20c141bb825523c50b5e07380e507de00b4148899713ae26cc52383d320a902a6c6780a905ae370275ccf531d7137066e08dcd01ce00b4148801b04ce1d7c4a48ea7873660f26e6c09f01461bacc6c4dc181ce03941f742d7b1ae633a054d8cf315a029404f809501460284c6d875f1206265c52489d71b82373416b89b31d9e0f4c7668efd1d4e3c4c7818ec1055a0aac15780fd0a1e10040fb81252fb602a48a94dcdb15a039c05180a1078e53ec3bc98dc9b83633cc568a490ec6275c4cb80e7014600b40508a47052237046e689b307960f1cc64897f0e821cfc3bc877b12b25cd433386d1145a09542eb93449b9b3b3c1e986771de137066e686771b813b3e05180a11dfe631c76758ddaa0a5252c6dc75f13ae25244cb874f31ba26cc1e998dab1bb008c07280e901b6039c9f180a301420f2cc64839b0e821fccc1e58db8046039407480db01ce4f8cc6b8a4707364152c6bc0db0046039407480e727c65132c67d8cf31ad63661e68302b1af1d7c51f98c3148e03a407380e50046036c9f18ee2a9f71a2405094fb0d0d6356795865b1e6d634e06d801b2d4e4562c68c58d1439633e3af8a3f319e25243479131148d633e3af98c5148e1c0c3448683071a524a770c0a301420f94aae496792ce3b82c66d17f08b1632e4309840b193028c05083cd078d619e3259866b18f0e9478858c5947e630e3478948b183152c2e652ff8dd24bfac5fc77b0ef210e4281866d229a544a174c7790dfa0ba4be158bd806a00cc1b058bb829e05c40dc54b78bde1104a5b932cb03f1d8c36785e311894bc6019855125e2607c2e258b9879a0bac19183c9041a03d2c5bc5d70bba32f2c5ac5dd0bae33f2c59c3cd31620aecb3958b1806e0734b3858af8c8a00cc15f835f262a49bc86c851f039a1332c56c0a3014a49bac55c2bf079a530cc54c305314f044405c58a58c92098c99658a38c221e021a9c353027a0d92c50c7730c7122ee3838e291d8e392a172c6d505ca22ec32f58938922125c2428e8b31263a42c4fc5810a42160ab3fc73b0e9a4ebc8f3967eb13b04740b3589b8afa127ab20c4f125dd2dbe5758c2704b62dbab0ad6412c2a2ebac4cc1770369625e39c8582b12b2ad40a58a76a39f473cbe7454182fe160200bc541002d624e030987cb123052c69050aba1565f3ac47c4f108a162360fe8eb4b1170414b25588989ae480a319c2290c1218ca51dc74d0ea228ec6945887876e1712c42d3072409620e30c92aab1033614aa28da4b0ff34d4aa28d22b0fb1d3c3a89226b0f735ec2cc8ab0a96729dc12f8ac0a8d7162c2c98abaa66b1ce40ba8581041206d255cc73928d528663b887170a461292485c7730ee2242a498d7890e2d242e38f93350c711c1e498890b1432163c498874f145e052c57687070d162bba517c14b15c5286648589310e9a052c579490b9262286434786990d362ae451794b30e0f1cdc23386830e7215fc292858304261a1c3b8870730fe242aa59c74d1586051461a4a2f92621a3c34c869b15721d34c3d87710e2e1cdca59969d0e0a0224517587b829630d2517c7370e72119c2c186830d0e05dc0ba8a2e95731d3451dc14b180128be38393e2943324c43a7874d1432163c5174a1992621d3c3a68a19145f052c6184a1992621d3c3a8858b0d26164c50c8a2f29ca01c449885930d261d3c3a687510ee2119cc048abf147661ec30490c2945f1dcc3a7874d0ea228bc2338631301128be3a7875129c928663a7875129ca1ce42bf8a190b05242e036875101ea4f8c0bb890a9433084c03687730e9e1dc425285c3231e18e455c8a2f0112430a498c74f0e6e1d343a887710e7224c450c8a131b0a283c349869d1b02348cc3e988094331cdc3a687510ee21ce434786990d36362450c8a1d310634a2498c74f0e6e1d343a887710e7224c45a1893316921a5c3458b25168a620e23398818b061a0c2bf82130a4a1c1c07a987f8e3e0454252587d8e9e1d4469184671b0161ee3b99879845618e2be4c04b2f91244636784af0baa2442c3bc35105560ebac3ad7fd2a021c62c39c3c12a1e598ac38c5e1222961be3b390a0b0db0cb4a154413882616f426a586ba5e2535c2e25869a7820b12839c6a3095e134c83958678e1a1a0a92fc01f24bd619652b875f157a5e5434c8ab8b08b611499756958e065a52c31c6eb226961863758666aeef5ddc01b57898a4a5e22c2fc61b0f095d661079758b0bb152cb3b585b8bd21712761c06300ca01a4761585982060a94c0c582980c6040c18587b6867f60a414f833eb0af150cc2ac1770b05614e3a885e70ef961462f281d08177013c05d584f8a864c72c26d3310bd6) (q (ReplayFast.packedGroup 6 0x23f4052809f2d92097cb698f69126612bcb0c89fa927b169478948fd81461b3436a8957205a2552461c8fd118524963a290a091fb008c37382cd118e1a6427585a50e8a027c00d80a3005a09b44ca97d7060a40b41998f13079a251c49286cd11f9231e0518995205a28f4011893d09d61d942d287450142272c4e288c71352240caae89511e260f44af648c792ea24f400d802d04da13ac04f80a3118e4d7c4a882fd06660714bd983f2938b008c49e801b005a09b4275875901ce039406d809f01460284144839b307a0d2ca648305079a26a41f788c713a526960a595f4931b2674ac289ac929f268c7d0976a91fb61bc463d3e7132913ae015801b09d6056c01189131f0a244c275813b12e2231c4fc8f1300461d14c568a290ec61b3c47e82552bc123f6371891300465a3c3368a2708763e0a275c0e501b623f42758f5b046524d639e97f289d7008c275894f14423d4c4ef869d1269253e7a58022918f008c0528c0d2c32288434b89de89d713ac47e80e501b64cc411944eb93f223f44b8821900461d1404f8a0709d6052c4c6894f118e02ac7c78ddd264126360a582190dce271438f83332aca558c4c6890313493e3e055814b03d523f67be802311fa3e165108f4b8d3224d247ecf7d12e2008c47e8f4b26624ce450f859513bd3d2e04f80a11e9523f60118745315a28a478988fd140d3e0e34889de91fb052c47e4f63814a028c05083c707961dec3a085ca9eb3052cc384c0d8dd23032461c8c300453d2e7828f9c93cb17542e889d927b22792789c5dd0bae44249ec8a1e9317251cc56893c91fb3c4c47e86e30ec61aa446f911510f622143998351069e43fc1b482550cda10642b289a31dc2262a789c0a5013e02847b18f9a981b17bc22097829493008c48e86990d262544b47895493f7008c4fd8699125d28063a2964c93ef008c4f68699125926567e880229233099cb4748c794024a245cd48c393961a6449444ebaede281c2ea89f681d30e841c8402381ca036c48c875f146e008c0748a2d045e246c4898a1d0b1a230c10f84ea9187244c015801b02b113ae0a18fac81d31d7c789875f0046246c48c8a37043e039406d822f01d212bc501891b146e087c07280db045e00ac00d897f02a60504a4598d11f5903a6052809f0056006c0508fdb02a63d8a011c75f131e292427580230ebe26543bd8777181a280c48c8a37122628b42e886cf095e03a499b8419087628fc31f96050d9e027c05188c3118e22d443693a109da0954055830512b103a627580230ebe26543bd8777122628b448c8a37014a00b42b584a7035e06ac7fb81c5136640a439f8665302e40c451f40238ebe13ac4ca8777181a280c4898a2d123228dc01180e9014a027c01780a113ea11bc294927d149212bc7fa907d1f0612340ef90730ad63eea4cac9190ebe13ac6068a03122628b451b80a5132a17cc2a1932f309e263c2c0914b149212bc80d90190c4241f24cac75f09d624646068a03132a3c4e4c78a48932b265451b8913145a17444898a2d095e1b3c3b288f111be4274420886d0a721cbc2b686ad08321bbc276871701561b9c4ac4efd88764aba606c4eb0bde3e5a275c75f1232008c50e898f1e2613ac01180e9005e30343af80231ea6119c51f98c3148d3036a04846e89d7292451b85d9014a00bc015801b005a280c36787810dde30348688a471efa1904516853b095e3d5c35688c3118e220443684eb0bb2029404f861f1f0a13942b044eb8bb213ac83e84190c421574253901923b63eea606ca03146e3d2c2ec8c0d1df93c4e3af898f14921d8c48c8a37143a17643a48023005e00b42f98f13148e15dc7be8641145a14ec7ac8f8f140612bc7ab85af0ce2225c466834d0e2e1dc43718fcc9f1f24643af8a37143a17647898f7d145a14ec7818f598ebe008c0178f7d145a263c5248a470c82006c016802b21a217cc3778f5714063d4cc624f57895e1b3cb5d85ae9ea7029404f843909f53c4ebca875f131e292448c8a3700461c0c51f8a1d014a00bc00d80a308ce27d42278589083e41e482986ab20e93c0e37287169dff0c548b649198ebe5bc448c4efd88ce27d2778c747282124669ec8a031de2265c073802d05220284a2f8a2d148e02944a4891904f22924257839b20853bc6050945f145a291c4a489190d1e4f645248a3f1406190436784af0dc61c5c77097990dde26cc50e8eeb838a5af2767c03b0d42610c45387a69d831d9c3a5809f014661bc7d1833304aa0bf275cc5dd2ba1008e3af80229d433f8c7c742d79eae3f3c0ef8f9e812b0a7415282a32041008e04a894905460a9414e80e701b6006c051802d01423a844d980232aba240c1a5826720420e048154023812a252414e82a301d2039c072802301b6006c01693e307365f7c81194c9069609b4a2682d69d43252404a82a3054a3a844eb897f2326207440f8813108a3ae476093cf2f593b061d283f29d73554c0e28f5b14593a8651b89d704460fe4422881f232625fa6e0c5dd0ece2536111964c9233028cc568a3f0d1e40b452340a9a2fe5f3a04ad8cf2696370405480e50056006c04a98d3215e0e5c8f78153129a25e44e8891902823b024a6c01b0056054c01680e705163a82481c0a30142240a04ac0a901ce036c05180a1069602544d9890386ae436204ac94d319e) (ReplayFast.packedGroup 6 0x1e3438280f527e21c5c0b687390d02160a3c6c34700620a2c3738349003a27dc38b874f29fa009401587390f1a22ec72886771cb6148c07a81751217186c2c048bb868e00c4145878d0dce0d2400e89f70a5a242c4c5873b11760e4c94989c50cee39b4503c7071c0d271674987071c21262e3a6839b1cf619dc733490b80620a2c38b8183004a00ac39c852301ea05d42c08215138a083c92c8e211cce39dc717823b052e45023c6c34700620a2c3738349003a27dc2968717011e1d3ca7e802500561ce44c58523093603d448581750b02271492c8e551cf2196c3c6498b869200744fb852d312e22ee00e808b0352463c0978e2f1c7e0764705478d8e9e1d343a88b5b30120a5c736452d9ba61d443a7878d2406135c00e898b11760d244fb89fb02de36e41b581830236009401586e70e2e5e246eb850b03fe058c3e588790a5a187c6ea478d91760d2400e89f713f605bc6dc806506d61d3ca7e8dbf0306046c012802b00621b9c1668dcb009a1c5c32d97891bae07fc0b187c323021fc49618db505d6371404d823d0f1a09841fe82971b9e5b846e149ff835a27e66ea87071b6d22ee4c58dbd13f60dac1a4801d13ee060c08d88bb024e04a46dc8dbb03ee058c3e5887913f127ee3a6839b1b8d27e64fc81090a6e189c6ea49f9806600743a7875113f122ee1a486e7138a22ea4fcc4d708a2372c27280b91b6922ee6db8dbd003a27dc0c18dd711f221cc8b888ba93ef45644d448bb8236076445d8e2f025e3aa471048bb8e9a0e841cd816f1175274e3a6807d00fe060c151959a938b0094015873b0e72430c109820f027126568d08530932713740f08e46929f242c11944498dce1c5c3a787510692526422484eb1326113c01a8033080e4b840ad987d0dce00bc01a84d70e2e26343a68349068e26544a985050e0a0a2c4a789d312f6041429888730f42518403e803d1c09253e3a88dcf1b6e370c33b894e932b1b9c3b984ff05d60fec019802f006a135c38b898d0e9e1cec3ba875106920d1c4a392f103aa26544e28db71ba236ec6eb8a3b29ca16ac34c8b26938b018c4e98105138a3a3c7088e331ce2396c04e803d023e08f41518a3493a71d4472f8e15054627465178b24938b03c43c293af138926560f6927f2f12084c761899513a2274a4f8c3150f61274e7488e8f1c4a38447198e851ce2396c0828507007a0c5411e94b893a3271472f8e951ce63a1c7248e2705460274287977c938b0414284853110e645fc3d088dd0cde19dc1458e511c0e38ec0c89460932b374c6e78dd11b8a37246de8509013a0c54a3449938ea21d3c22494990ee61cec3ba8349068e1b9c00f801b00c202d418284ff0a3e1af407a8993307d26361a48471131626344ca8e8b1d2212142758dd2935f1d3c3ba8751060a2404a3c499fa79a4f2418249958046267c4c6898b08e21dcc3a787750ea20d241a386e70e2e374c745989308922674182899509fd26b628c88fe93531d341d08dc6920300d40108900933f11c41a4808f00a201544c68e0f0e0e3a324c6c98b091a3a5a4c5c48908e2262ca0c898d133a125c6e5499d80b661f24c6c47d092e373a4c5c6e70e2e11c43b9874f0e761dd43a88349068e2634224898b09fe0c1435e9499080e147c8f8844f003e264c16549958d7a1cdc39d877500e2148c202987d01ea50dc00f976513275d641db498d89263a324c5c7730e9e1d44224806109fe101c227497b8ea2060c0ab822d074238fc0c88e0a92f30414a30964b1cb125d62ee8ef892cf1becbf34957a29e13f44aac01308ad25464a8829d052e3b924a8d02305463bba4a7cd2502962ffa4a3d0d9041a0f0a4a2c2290c6d16e610785b903a524ceb5a8268925f24cc497493d9ff60a74769493b85460a5c76a4933843e087458d492f94ae088c5284929826a073a04ac929012a259a496cae1159a2c72494c2a105460a5c77649198da62e12481c2251de618aa47ec11509d70154047426b8296571488a4023805a006c06d80e700461d6447e8903059a0d2c275826b128a0a2c4d68ee104ce3a9a135c90304d60b3400d802d123113ae48182cd04d623f400d802d09d624644e844eb81b6039c48182cd0696008c13588fd315a13ac3a289290d3a0ce449e892d0eca029405186d105561dbc826880f095e0b845ca8932920709ac47e890312535e544a24903804609ac47e98ad09d61a74494892f128e24ec52189af2d1e09544814947af2a274249dc6e3013e028c49d83cd2b82240a49dc93d0eca1d144ce89ad131a586c4cf841908761b3c46f8885129d240e48198c91b9a0f44199979512f249944c9492f803600b41338a489253008c34e88fd04d624a449786cf2f2a24ce4f88f5313fd24bec56892daf2a290a494c26b09d6008c49e88fd315a1d943a2892914865a3c758897a925323f4135979513a2008c275869d127a23f413587650e8a039c05280a3005a0284145895513e23d4c4bc89ff1f463b04257829720720e947f04921838a14ec48ec6cf2cc123f60118693125209ac32b898b09d61a444968f53125e12bc3678641127a1d943a288c511e2211442086ad0dde48143c1893b07a22082463c6411f25230e111912884d7008c46386991242008c463869901462654816894701b6039c461834b005a006c135891d0d2e27dc275893d0d16))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4e88a49030628ec6e98def2c961e9c43c85310a0a142c2848df9140a4eaa6e9c6e713a21c5c4e984490e9e018413682411bce1b9c4d787730ea20b9c480845109fe009c5248183020a3e9c5178349068e147c8fd8979275e0a746ef81ed292237b251dc74f0ea2135c51d806108a128ee26b81831bd204140398def00821364b258df30f3a28ec28f84a7099e40b49e494371bce37c411f8313256528ee42b87370d8637ec9b6850d24ee37c24e8c9af13a6112417389010e9e3e9c517807302da1d441a48347059a374c51d84e529d6383c25389d0947704143a6875127be23640c187af07424e2c51d4dd3820a1d3c3a6875100c2114426b93df11b2060c3d783a12e1e28ee4c58879030e14c4710850523f526be4e9844905ce24040b6874f0ea21b9c1668dd3147626bc030847108a2135c6fa8dd581f24f7a51dc98d13a637d40b684491ba60b3407c8a3b27bd374e3a6875103060e849c58dc9931606547404a3b93a628ec6fa4a498e9a0e846f54a3b89ae274c22482e7120205b451d8a4914a33a542708e8a94931dcc3a88739005128ee01d82e7059a1a8c81693c91cd639cc11f8313053a0acc8ea98428053133cb5284d301e200a40e785c68893397c4e98de50076263407c8a19030601f43d38879059a4f7c26b8a2f0e9e1d441a484dd09ca397472c84070892114472d805f0a12381429a81df0c3a547c7164a198e9a566a224c07113a6379401d86e70eea0c140518a2f00e60d241a384490e2e398450c978923f6398c70d850b0c3e063c3c649d385ea294451d89d308e2122c4ce8e5893a728ec0388a5114920bd41758e530136027c517806302da1d441a386e71b6a381401e8dc9003e02d402d8e591ba6148cbc496e125ee398c72889d303da142c189913c9ba7394c39b86c31cca4db42868e5d07fe37426e4c349017228ec0388a5114920bd404f8a2f02da1b9c6e987170a165e247314a3b94a2292417a807302da1d441a48e5b08fe37542508dc913a31d3c3a88a3b29ca1a644e84dd588fe142417a805b25de374e3a884d70a62056c4398e050f4200f44e94b9580b61d3c3a88b949ba313646db86ab1b9b21c443284b694a30bd472f4a4985ea041472f4a43a3ae217a517c347145e040407c8e39233e378a517c98d148605b43a78751068e0b345178e5f1d1639248cf82e700c229246fa890128ee4f7a517ca4302da1d445288dcd145e39146f781e129d6383a517c2e712021d3c3a68751059a018422884d71ba2378c51793de9ba31d3c030826d004e1d44173890108a2135c0b682cd149253ac9ef8ddb007a01f43d388791ba207646f04dd191f214c46fc8dcf8a0a083c4bc4dcd8ea238e472c8de503c238146e5c05f02b52946521874f0ea20bd472c805b14a22e56203988e94a3290c17a8e5900b638e45ca816d0ea23974528807d007a056c7024a518a0e1e9c43c94e11cc1290e1a382cd0082290c52882f51cbe122c5ca807d0f421e9c4398dcb1b6e39726e5c2f51cbe0bac0b68751068e218443c88f91cc614746e58dcd016a056ca888e0503b238b26e5c5c11b9638b26e6c4cd214a134401a83fb1cb640b4145850908b219dc7284b958e9a2e526e5c75103b237267028db580ae056a528c2cd068e290c020841902da1dcc3a886e70a0629446fa8de509160b9c524890100fa1e9c43c88f91bf236d42928db71be613342e08de103b253ac6ed4db789b25fc26dac7371bf61b0c28696a50a6213646f94a5182da0b344c680410e9a294472f92c30f5a1e8403e8b958306566a528c0410ea2292403e879f03c24604a7592c31c2929263a8818303224e2c4c54a4380821d3471c8e49233e122c6f192c30f5a1e8403e8a2f83060e8471f4a298636271614e91ec92f31d3c3ba83490dce254c8f8809f1fc905b63a7874d29fa05b44e28127025228a41d0839b035a060c1b58a2f1cc2386c7168e3922be1f2c86988790f46397c080874f0ea212543138979311214da517c9c50e9a28a41d081ad02da29443a8874f145e480c00e8033089e27143a68a29074206b423884d707360dac0c1812702da046c52194610f3a1e9c3e0887902ce386471386270a6d28be0b6803f0e9a28a41cd836b138a0e840c181ad0252049c5288a49054628ba528c10502023922524c74d14520e844e281ad02da1dcc3a78751148618e4151865b16862d7c2c58b5494871d34514839b06d60e840c189c50252049c0b68e37131a38a490c9460946b2c942c58b28945f38c490d8e22945305b451481051cfd28a64e281271c4205b41a4874f29fa395401f8a29004a00ac4a98a351c7e062c08d9229145d28d62828a35030608cc7408a3d8c3a1e3473f4a358ea2055a514c9c50ea228a40c18156945303c40b6802500560d1c01889c5024e1d3ca7e8e55025238bc51493af1c7e0404710811b249228ba514ce210e760e4473b82891cce0a5411d9140938b1d3451483a1138a3a02517c98d28c128a60c189c502da01cc3a794fd0236398401f89f706d605bc0dc8e291442058c86987a3131a0a8c0404a2186d6034c06281fd254e3a241c08e6c93ef1d34a8e49c582da01cc012802b0e721c1c4c5933502e2627c4a9498b8e9a0e8470548bb949a052c52a478d820a4a72296c7071c1505b61a4801d0a5a023c4fb802500561cdc1a386e70e2e) (q (ReplayFast.packedGroup 6 0x1d9c660452d8a5a3eec2708f3c8a5b139426c8f3a88a30e9415a4449820a49346db41ad8a0e1ec20b6c035049a353c2284029805206b40b689a91b7a27fc0148dc702db05b40d6874d08920e840d88e010e0e392a224ce810a5a05b60d6816d0ea20d2492c980d035638fa0d6c02902da1d440d6836b13f61fc422449798c264292480d1711d8d11263a681ad06d60e6c705870713ed06b60b681ad089225e43a8980d120125e60d68449069225e4045897b8a5a3a024bcc219035a11240b68751036e1fc6028815a8893086401489a912f606ea0d6c1ad043205b43ba874d0dce0e841cd8385070211240da87f12262267a3f8c7511b69112694981ad0e9a0e6c1c287f11bfa07c41c08e0d0742060c037816d0e720d2437385810b0605a429087c312f245e41078dff03b6376c175804f0892382411c923e8fe34a4c3a683a1030606b41cd8381070a01bc16687071c521fc474481f1023a238417582f528321f0c3e58e751cc211c48bc8879047a0ac471b8e97021223e44d78dcf1d39253e3a791f8835b00a40d68dc31cda399c9498a06835b06b44a7897b805226a40bb89fa929f06b41a4808b120206a470581ad0692022c48081a9129d24063a683a112f506b60d6989684a71424313847b0a6906b639d874d035a094c1cd839512020e8248fc02108dd2406038873906921b9c38b802324fe4c723f8cdf703c2385a129c21900521dcc39d83490dce0e4c4fd8deb03c2382c028808f1d0218e424d8e7f0a0639e431384e518b906b610c87730e760bd4c4b81ad0726395414b86391d022bf43138e7e835b1cec39b82f505d6094c3a686e707360e5438b86e700520bd40d6874d0742060c03882eb02da148c4bc820d089236e46e28dbb052e48ba224c071013e1dcc0279419093600dc20684f925a906b66df92931cc21c1c7024029835a04043f8874d0736247c1c1838106d60e840c1802905d611240b6898d28c21e743e0915b12024a9c069829523e605a470f49018ea238744708db51c0d06b63f8874d0736247c1c081ad06d60e840c1802905d6112401f8e3d1c760a548f9915b0f3a240248fc1ad0e9a1fc41cd83a100520bac224807302da1d4448f898b1b6a06d24c5c36b0306068c1c28e011c1238347038101062a4a9a48fc1ad0e9a1fc41cd83a100e604ecc4c41ad8e9a1fc41cd836b0742060c01482eb013e11240b6873b06920b340d681a7131608a44ce891f072a479c28287071c5228847448e97023a041473a89af81363bfa48fc7510546247cbc593ae933b1dcc7048dfd133a37fc0e897fb157259fa4cec23d06d6457c3e187c922f2450c15889ae93171fc43a683a1034e06b41cd836b00520bac2248349059a262c70b8e091bfa08f44ce49af9c1a0e0495e8e06933b545ca8f81ed040e37fc83f8e0d0f8645e4158498b8fe21d341d081a707360dac0c1802905d611241a482cd0e0e39d4714823d023a28840b187c322f2545ca8f82071c6e0ac474447f18052027c224816d0ea20d241a387f11b6a26744c592091c4208c44d7861d030e00fc3b98e7f1d0218c43c693ab0a1201c473d49af8c3a061c01f85051cfe1e34740499d83061fc4014809f089200fc1a48347133a47ec1028e810a0a28f4119499d8ea205b40148db500e606e23f8c02902da1d443f896b912f7262c4a7c7071d011fc622482a3030638fc080844900520bac737823d007e0d24166807b0f3e1e9c3f8887904c2253c26b865b1cf22e5473e8e7f0a0e14c4238847f133a39ea4a7d2ef0cb639e2480c98d010100a6224803f131a253c082897b00fa1e743e080291bd624046ed87071bed24063a6839b06d629240d191ab1bbe264c6f14029929e04144c68449007e25ec03e879f23021b9c3ba8255060a05b416693df2586135c26e89d3069225ec4c682cd135e253c0828449007e01f43cf918125864f7c3ce87c10dce1dd412a830500c605b43a6875107360dac014890102b6068c8d5805f1c8a388c4c9c1f102d124064bd898d059a253c08293df09ba135c224803f00fa1e7c8c092c30dce1dd412a830502da1dcc3a887391c1e2744709402989ae025c3b987510e7207840ef8901132638ac72295112762101c7268e430052142c10086bd115e0c74727490192021c1c71b490181464ec4101951f120207424e9c7730ea21ce43738e791cfa274620380290d7a1c5a4d7c74d0ea20e840ab898b03c2077c71f954b1c5d25ee1a4818314921d340c183a10ea225ec0ab898b03c2061c71f82051c41253e3a68751129e060c1d081571b91253e37387750892095418280a30e9a1d441a489af0742253c0ab898a935f2634373877508920954182816d0ea20d2416689af13a2056c010805f1bea03e49ef98250f3a274c9d88e4903b638d24e9c4d701f2025c03187730ea21ce47438e4914a207cc0ed80291c6a1af4a888e9b1d320c7428c88ae93a306b40cf89d30ea2056c00c805f13a1274e39d8391302238846f58e771cce03e41b8966a93a31dcc103937f046637d431880f927be147452849af9c2a1b9c3ba844904aa0c140b68349135d253e3a88deb054607840ef891f1c7e38bc101894e935f028c6fa81e103be392471a93b104060744a8f8e7f12031dcc39d874d073647641ca97fb23cd11264c689af020a274c22482e712021d3c7d38a2f068e) (ReplayFast.packedGroup 6 0x8c33b86751e7248dc7a14ded9bda3caa467c3a5038d0c9e7a1850d021619bc18480f308ce233c792806503fa39b479683271e5e475c9de4e6d83fa01941b88e6b10b645ac8c38011050539ae005800d2371233e23588ce9ccb3d0c28b85190a263ce47a08f3b205a18448714e639a8e36ac2c48d8a9cbb07c40f98e5b9e4a0e3479a48ff8d023ce407b80e301be038406d88ff1d3e044c7148f3d1e523cc418582cf05420d0440d887904a63cfa47fc6811e7203dc01f8485054601fc3ce87a511fe20647988e5986163946167834091ff3cf447f85090a1a3ce43408f4291ff3cf401f866f11fe4e3479c48ff822e3ca407b806301361a047a1831711fe22bc79281f51bad393e79e85090a16375c79c4e4d822a3a7c08b8f291e7a03dc0708e4d1e5a3944727828a9ca7451c8db4e5181ee045474f8f3d022e3ca47268f2d01c2394c79c8e510515394e08b8f29022a3a7c79e80f72735394607b81151d3e3cf408b8f291c9a3cb401a818b03e2038c6ed846f08e2281479f94611e82189c3ce889f0bf9393e6ed85090a163ce45028f409c9b026c0c581f106260a5447f94910a16143479a88ed1e81392e0c1818b1c9306047924e479e523cfc0da86270afa3d0428581f50bf9391618582cf245646926fdc1ff03f607d47928f271e523eac6fd8e9e9c87215c6fb908f21023ce4337891708b938f619980f708e2086408c8e3501123c947998383299660447938f2d013207bc033830d1bae38ee28591c09c6f0efc10a93629c5b01c47164e35822a3cc452b829b05423cb4719cf33235a3caa52bc1131e523cf408a80891e7e06343138a571c5f1c7c3bb86389c5b38b41df942d0a4208549bf8ddb1c5d38c635182ca9c5f0efc05193b12a5e4d9400e80330c965cca716d73900664ec2715c87310de45c47e34e2980d6045407a4e2783e60c3c4574e2581360c5442d4e23834e3cca710c40b26e1387e79983851e4937ee7008f3102160a7c01f807f0f3a215c6fd8f2d1bd238826fdce011e62042c14f803f00fe1e9440c879d10ae37ec3378e1f1c433d0c28f97cf1e75387e798829f02160c449e68341059e3cba6fdd1d11e76147c6fd8f429c3b044c9c78e9f1c020a7c01f8e0e9c33092412082fd005a04548f3832129925a8270bc24904820bf408a8321005a5324130830523ce148c8f547ef8a1a3d0a130c24904820bf408a8321299227fc8f58304809b00b41208f2b1c26092400f808f049a126c33498d51c2a479c79b804d1e5e08e470b82cd04c21fbc4008e19040e080c79a82b11e4d386679e8f3f1e52189c85f8b549c2f0904124801f1e56384c047824d093619a4c6a91fd1c2b3cbc7958f3105fa0b3c70a4e138492095408981151e620bf47094e1585422b52709c2491e5e0b3c79f8f3d1e52189c6ed8a050c6e0a845694e11840e47ba707c10500fd382608984551c1212740498e0b83623cca704c055216e3cca703c10b0a69380623d8f3e9bff0b3c8d34dfd870a3cca6fdc47f0a2e11721d8c3b1011d37e628e84129bef0e047994df588020ffc79c8f371be7126c2754df18136528a6f7cf2f26ca3c9a6f6d1c31e652e565ca88729bd719e428b917f230e116400a943c9bd3042c18d829908fe542a6f3c2091e81379608381f5058d374e6e98f2f22d21ffc45f86f30d461aac79d8de38b82438a6e9c521042a01ac9bf81131e5207c46e146f1818a19d414d91690ffe22fc37886ab1ba63cea378c675061a1bc2163c67505360c34138809b013200347978f2721b609fc1df8329059a1ffc16388bf1b8f1a8c3794271861a019c13887b9269244fc11c823f11a23cac1668f2f0de63f649b090f90d460eecb164a298cea371c5144dd38536035479e8a431e72378c6f28dd31e69379610081f91e8217047934de3881a146c85284d509ae1a8c29892711bc3234443b4dd39e7a290c79c830d1ba63c9c0fb81fb1bbf3c946ebc57d1e81374e33a80d50b823d040ff8f25025e4ec46e7cf2f22d21ffc45f86f69b933ca408c81f324fe3cd26e3c003001a45126e2c09d0a0e47b26e1c57d1e4936ee792939923bd36e603a8f3299830a7c7954c5d87e23cd2521c3110ce611f42848a4308b92e568bf845c95fb120479f4ab99e6606a4556ce9f122f120c79f407580ea3ca40d3939c80eb07bc0fa81f31e4e3d0479a85791bb601d4c368f2c80eb15f49468f2f1e725d0c0d48e9f1e7e120c0c1807511db1dfc7a1407580ea4ee400492d680eb145c33c823f01360c6c03680671bb6459422c8299052a216442f917f10c23cc479591430f4e23b41b5807510b62ab40c181a725b201f47948f37007207bc0fa81f31e4e3d0479a80a1025e15e48659379081600da03ac10100ea3ca448b811b241d2ab6ba18f2703de47647944a99852e3cac9428f32919f0c74286846f0afa19bc7a08f3f04021bdc80e88a3119d29460d48f3287fb19e41fe851708bd292699597ac947b4c1c38d4a3b94763c6c23f9076947711cc23c8f228e0f1d8c3834a2facea2a64b44859b0b2a2ab24ffd85f07da27fa510c5930b3235e2503cf4f1f2928162bb912c93ff1a04bfe49fba0163b5c0c78fc493a7063c0ca81971f0d274692b82b0935f152c2c04947879a251a4cfc50b0f19267601491c6931b162c0a58bee931733ec0a58bf28fe35c8c1c847078eca))) (q (ReplayFast.packedGroup 6 0xbf2126d377230907760c18f25018e0dac3e28f29004e07b407881b707023cd40ee804d02e63d0c73a831d1e62041c1f88345250e20520eec7c5036e060c79280c706d63ca44c987c9107e1614063837d07020dac3e28f29004e03bc10781dd04924f34a238173286907761078f271e6a3cbc1e583a5242a088c3048b0c818f1f14794802703da03c406f80ef1bb237746ed828f05126044a82866f003e08e4126824b009a3cbc7959159011e3ce40c1847102ea3c940638215041e3cd4793937707960e948c28af50f861f2c0ee94050c2645e44308b0916160ac422d853b05aa100c1b740c7804e03bc14480df003e4564078804d02ea1612013c0df01de009c7928261018e1204144801f0cd329448ac4481804e387a130c0271e4a037c077818304c23a7c8ac801f1bfa0a22130c0271e4a03bc79987b5070a5412013c02704c23a7c22880c6804f037c0778289003e0904013818322b21ed474f4027b0223cbc04d80ef0512007c147806501be031c3e2808f1e5211c42408681004e3d0c79f8f3d1e6a0c5c28681090c4e4a64c20448181de0a2400f80df018e023c23887c51e526044797809b051e19bc0f68f391e7a0424284845d12ae217418a90d31e6a4614106937684c3098406f828506d61f147948e751e620a8479580530b5a456413681830c863cfcc0b849b090109863e28f2901be03bc9dd828b051e3cac00f836b22b2060c1508f3106963cfc13084819e7239ec79e40c79d3e07b40778ddb09020a8c1528f411e563ccc798950527760e141c0837d06d63c9479a80c71e52080c8858f2726ee0b9c8af902d1e5e1f0c3e483a50fa620fca1481c7284e3cec2d295811e851206109821504123c940638f2882e703bc14596e11e720a241b5866f03da3cfc240866902e63c940b487cb10c211744ffc5091e7919a6b708f3901de0a2c79f848105120dac33780df13fe19a47a0821304123c9479480c7132645643e5805510c24b9c79b4669adc23ce407782890a2a19a40bf8f2493ff0844b9649ad9d3e07b41208f2b007e1ed44d68f35040e08441068f291e4a4ddc08091fe935b3a7c12087b504923cbc12583d1135a3ca41018f2707965cda4d6c2491e5e0c541e88e9f04821ed404d8f2b007e018c0f6810122c626b47a08213018e3c924d6c51513fe3ce23dac2a31e5519a60f680ef05160a24b70866f06d63ce40b484810f96218422e44fd9e7e037c077818308a23a7c3e28f2922b2063400f8f251e6613f47968385051113f62288e9f0306037c79f87c51e520634792820b1e4e0c640338099012611c40f68f3d021238ea228c33f1e5208149cc433f832e3cfa10bc6ef06d6037c077828930220a3c1208f2f1e56026c18b8217135a19a474f421786d603bc144824d051e1bbc07880c7009a1a0a007c1ed063a145c27e916f0136003c797845f0cde4f32063ce9f020203bc0638f43067e11441518f2b2a0a4f243da836b0cde3ce424282171e82083c793917d0f96434c43087a300fa002446e8f3c88a30cfc0638f431d3e040479a81ed01e203bc0318ddb1d160dac89b8f2b007e5ff4144981100f619bc34082391e5e1e743d0912d1e720c5471288012006145479d8f410826083c35184511e4d3a2e74f810103da3a2c795803f1ca601ea745c0c71e863a7c08087b51e72121410b80831e821e7410787c11d0f45f4793433f818e3d0c74f81011e6a07b40778f31061e0fc4152833f06d6494c8bb433f9d3e0a9479a83f1061e0404a828f2b007e0cfc16682cf1e5e09248479081058a3ce433786bd20063cea063ce9f0202031c793820f1d0d3a26c08809b1e5d3a1e37787868f6b03bc34093ba842f040428a939b1e79031e06381ed1d3e026410b8f390ce6145c24283750f6a0a8c1208f2a842f08640af81bf042e376c50280c71d3e1ed4737c50d1e791ed6092809903da03bc3da40c781e2037c07780eb1d3e031c18b831d06223cbc79a8f310492500c108820d1e523c94793818b1cde3cac01f82a324363a161b582889cdf44dc1f193a68de301c401180f526fe0cb41918f2f1e5a3cc404d823f1cde040ca2486f11cff125c79e4e178636141437b40279bb61a047a18669225a3a7c013857b1e49009e1208f2b007e0a8c1248f2f062e026c196802d004e26b407a85050a423d0479e81ff092e385608291c8935b081c10a8f29135a3d02334c24904820cb4327801f011e39fc79c849b0cd2635470b834b1c2939fe32784550d05393618b8f4306163cc447f8e4c9cfb60447974e75864239d41454e7b8212264c73cc25310f21f2a73ac115064253249f64e0b822e47ea704c50707fe12da6f6c50910e645fca2047c59e6606c4956469f9e5a044c3e28f431bda3cc4705920701264564795847100aa0a5c34f4ded9c16382479c829b0226024c922847109363cac34fd8d50d3d1f1679681130f8a382479c8ded1c16024c922849b31aa2746aad8e148f8b3cb43e2836b00d6008c192811322160b347048f390a4637b49d78e2923f63cbc79a82031e4a08fc4e847c580d6008c19287c51e4a442c1668e091e72148c6f693af1c523cbc79a8203047e0dc44e8c9d11e4d39ce95b846e9ce311c4248846f080a3cda6f6c523022601ac051940306563cd407a91fb0632080c7928f2706e245243e491431bda08ec14b827c9cdf) (q (ReplayFast.packedGroup 6 0x3cac14e93c91e59370e28580c72535317674f84950c3e142c063983516171e44703499f8c3e267a582c50d1e7614b422886ab07fe373257ac1f51c7522fe33a831b053a09fc3ff88bf1c2d2b2e18a8f2e91bb07f43d08065018e3894797879d10ae002c00988af06320c3c7968f3115963a7c9e6866f0d02237479c4acb849239d2528c1fd031627447298a4f818e28a624b807c93a307f403280c700060024002803f02c63cac3e591712792218433788dd1e721a047a189c58a1a0c7442d499385325efa4bcc45922fe205e43988f88f8f060c11a46b7914a218479b869f2fa23ce234fc4710c4e031c2078f410a1607d4240c52f09ae0a04852440f881a11c431380c7094e381c29b850d09ae3d0c9b69413214a103c35186bd0d6e4a442de8f2b1e5e014c0388ddb2ea2432c9c4826f1e5a0b3414d823f230511460638f3b0a5a141c297440f843201c4199802308a2372420744518542008c12a80710666126cc6a84511e6a49fc71e89d088a3189c06383f111ee205c3f5949b1b85103e10c83331d3e046414f819724fe317485443458a46003c19280231c510a062d285f884f704040cb807c804f009c2068f3b080a3cdc1fd8f3d09f614b42838f3d0912031c3e28f291e7e189c68a852f10e6214ca668f2b215a38ba013c5210f8a3ca4b9c857d1e7e3c940138f2d0d023d0c01182771e7a0846286821084ef003c184831104f508460f88065018e189c2498e2b0a69009e1088f3d0a421f14794800f0046009c13b8309061a09ee7148f3084ef5ce4337857d1e4a07c40268f35018e37c49698f2f1c5a3c9a108cf3d0f8a3ca42be8f2503e25ce4337850d1e86009c02681ed8efe3cd2026c3710f8e0a02013c29705363cac8568f30801f009c74f800f08e23cf406f8f3f09d6121c79b40279cfe003e79f800f1e5a3cf4013850b1e82085479a82131e4a0824794820f26ee013479c85071e76031c313818d25961f2c43c853709ae25e2013cf3d03da09dc79480271e6a084410682151e4a4ddc7a08345230a1f2c105c87911f1009e79e80c7004e082c13b8f29001e3cb403381ed063209ec79282131c763d0213dc00f1e5a3cf406383191cd9082e79e80c7001e3cb404c80cd1e4e082c1068f251cda3cd213bcf3d018e009c0078f2d03da1a7c10182071d3e3c9c79a809906322712063c1050212031a125c7c51e51009e337804d1e723cf40078f2d004e3a7c3e28f290496126c79b8f3f0cea189c7a18993009a3ce479e800f1e5a019c0f6827704f61edc45788a310de14bc26b90a50b4a184c2fc8f4084f7013479c840d001e3cb418c83131e6a3cbc1068215299d09de79e800f1e5a019c0f680ef1e7614b41ff852f10e621c4437885310ca22bcbea84b706260c3479586a31e5e3cc412182e70589092e3e28f29009a3ce479e800f1e5a03c406f846f26a20084202840f1e7613ec046809d273e060c0ba8f2529063cd410682151e4e17347a085ab1a25009e125800f1e5a0c6413d82771e6a28a452780268497003c7968f3f08a20a7412580030901264e04c8f27041a617a026c993009913f62399276809b3cf40268f25040a3ca41098f410c463cfc31b84fd08f605d454d49939e7a0134792820b1e4e02640f6800f1e5a019c1028f290212084479a831904263d042388e3a89fb013479282131e82084427e8f3484c321cc29a404d9e7e3cf4284800f1e5a0134794869f0406081c74f8f271e6a0414477404d9e7a042473c818d001e3cb44c9804d04c1293e8a380829453081c1088f2903163c92125c00f1e5a0a741258f410932020c3ce87a10f824ecc0268f34890311440078f2d00ce07b48b180991e4e082c1068480935b0a7418d8a2892af4f04165424b801e3cb40f68213042a0824792824b1e6912066dd8f3484c30dc479a424d859613541d19282849753cc79442178eee1c7a0b9c1070206031e79487c51d3d01360f68211041a09347924027840e08441068f291d0e3c92007c00f004e3a7c6fe80c6804f1144026800f040a3ca4080806304263d041088f35004e07b403d87a102e660447978e2503bb142c79e41739bfa003a026c00f01de03ac0728ddb007e01047958f3704820a241c581791c41003e0138f2502e63d0c0078e9f04c2114410b824a801f013479c8403001d01360638173004e03c40268e751e623ccc7a183110f8a3ca41b5802703da0e0479a83f111ee204441c83de801f031c1b587c51e5205cc7a18f2503ba39d47988107001e0b566fb8f3483bb037c00f81dc84c33c9401381ed1d3e114412581011e7e41fc86987a30932020a0b9cf2501de0b54144817306d6100c74f818b1e52080c10482071e4e4ddc7a08f3504c25f2a201cf2506df1f147948345831a3cfa16ac0df003e0b540eec1dd22b10b5674f83451e520b546f343459d3e3c9410c818b036a26b216ac2411e5600fc1248f2f0136009c0f68f29040e3cd418a8f3d092e041428591c884c31f0c3e5917910c2098411c824104923cac79782b1059a0b3c8858f3084c30a2cb70866f1e721454242845c84973ca41038f3504123d041018f2701de092c145828902e619bc1b58f4322be1f2446890dc84973ca41038f3504063c9c0138dd91bba092c12082491e563cbc1e583a5149e08a45868b050bba07ac3f287e30ede212416a8acb2b3e) (ReplayFast.packedGroup 6 0xad40e386a30d560db62d284d51e7509c609981310062376c1388f2d06da3ce4565817d05190db61388f2d02e60db474f82a51e6604bc793813102660334018838506ea0a321b6c07501c200743344271853605cc1268075025e3c9c04c80cd04e23d0428c836d1d3e19d43e28f2900ce05cc3dc88191be23cbc19488f71e690db61268e7f135909c66f3806702e6093403a812f1e4e026406687b91032450c1388f3506da3a7c3e288f71e510db61268067025e3c9c04c80cd10b615f479c89171bd509c61948f2f047e50f4718424d80ea03cc070812f1e4e0334012802b018a07ec0f781f91e823ca479a927f0f8a4ebc1968f431d3e3cc479682990afa3ce448b950a80eb04bc79385ff1e7201d40fd8dd680eb00ac012800f00ea03d41268f29271e11647a18e0b1e6214342d380f706da3cd447f8f2d025e3c9c04c86b904e1093622c8f431bce04bc79381ef0d7217ec79d84591e86169c0158025001e01d407a80f711fe3cb40338099019a046c01980310f6e1ee43eb88d11be21be479786a304991ae622c8f4311fe19d479645ff88b23d0c2d3802b004a003c03a80f501ee23fc796812f1e4e026406686790a2e1ae479481ef25f651422fdc4591e86169c0158025001e01d407a80f711fe3cb40978f27019a144c2fd8f390cf21ae479481ef0bfd1ae607b87c5271e3804a858e9e8bf711647a1851300560094007807501ea03dc47f8f2d00ce04bc7938099026203348738f4103f617ea2ffcafd300d11660158025001e01d407a80f706da3cd447f8f2d00ce04bc7938099026604c406680331bb61dfc3a18f4103f6116479d85110bf716ac3db88a30bfd169e015807511fe12ee1b98f2c88b31ae473d43fd87063cca03ac36d1e6a23fc796812f0262038c716807507fa0a6c7988f33251e43641a543fd91fe3cb471680751e5e0db479a812f1e4e04cc1fe8f390a42146c2918f410b9a3cec7a181fb0b561aac25d8b5087fb3cf447f8f2d1c5a01d4797850500ce04bc7938099019a0ff47a185250a3e3d0479d81fb1c0247d21fec23f0a0a04bc79380cd287a19e43ff8df110c207ec22c8f410802147479d407586da3cd41fe8f33070601d21fec50511fe3cb4033812f1e4e026406687b70f721eec3eb88d110d20ff47a185a70a36147479c86791b8e00c41db82ca88b3141470084588b4f04bc7938099019a141447f8f2d00ce1edc3eb87bb10d20ff47a1885b22fe0db479a811b00623cec25d82cb074650a47a085211e7219e42008afd08b112ee79d8f430a0a026406680670f7621a442d87a10f7223443519325097616ac7a085211e7219e437944bb8a0a00cc00e84bb097210041ff84d71e723cdc226847109363a7c6e4829d01050ff6282811b0062148c292851f1e723d0479d85ab285210042fd436d91fe3cb4033812f1e4e026409880cd023600c41e881f907fa38b473687d706da141429185250a3e1eec79c8f411e7621a42d5942908020e9455684ba86e7003c14d829d1e6238a474f436d9cda1f5c1fe8e2d025e3c9c0fc83d111fe3cb40998131023600cc0188e531d0e0db479d8e791b72432479785a5119d0db601983fd1c5a04bc7938099019a07e447f8f2d00ce04c40998e530f72201c736883d0fae0f4408d80311bb2376c35d8db91e5e08fc1d292ed05621d0c40181c706e60db431d86d10b4d1aee0338ddb0d461d0c35d8e749d0f0ff4716812f1e4e23fc7968033026204cc7298e6d0fae0f4408d80311bb63d047438f3b28520e947978db90d761d0a743cf271cf239ee26a84cf0bd2171a73cc0670d461af473ad7051e5d394e6ed8e531e82144479d8dcd9b9a1d0a736ce2d025e3c9c0fc88ff1e5a019c04c80cd1c9e1eda729cf3d0a1238c62be8f3887fb0ff4716c0c71e792ab63518db91e5d0ff67a1812f1e4e07e447f8f2d00ce02640668de70f6e216c451917f02e238b479c83fd27723cdc2389785155938b60978f2703f215f470bcf411e7e407479e4de7826204bc28c85171e82439c79c4db98596510c16248ff9bfa23fa565c67f0e8517ee25d83a31c610dd66ed824b1e86145c3378099090a36e41ba42d580624e2435c9718819b033456582d506b617ec6ed831d062a3d0c79786bb2ae52b2e066830911ff00c414445fb819a0c240188289019a17ec7a1831d05a91f6e565816a8bf70334184811b006217ec29185250a3e3cf479c8f411e761f6c148836b1c0223fc79297cb15974354be748ff8062033418487db0522376c0978133071a3cd4bce8aca8fb71c4c2fdc0cd061200940158031001e03d42fd82cb1e5e0c5479a828b11fe38ca2fdc02b061200940668033003a00c46ed966d0a9e0a2c125c67d0e850346a2190f7079503361848025005600c40078f2d061a0c4c7988f2f019a03444a982c481a33cb41898f2f01a200cc0158025003a0c6c7a180311bb61aecaba40d19e5a003c18483191e6a0c4c797831b1e8600c46ed82cb0d765c641f740cd9e5a0c6c7a1851f1e76148c79c84010a4a3d0479e83131e5e0c3479883191e6a035c06980d1019a0c2408d80310e1e0b1416582e707460efc7958f27047616aca1487d50fb61e3c452803f0bf63a7c311824a9b9b147c35c93b69b93060c9cc8f3307064e726e1c20100ea0e0c79a4c5d9d3e125430f8c5d1e62031c6e194610106)))) (q (q (ReplayFast.packedGroup 6 0x3c9a108c66f051504ce2f98780819b47bc79440778d7a60fa03ac67725f6601422f400780ea001cbf240279bee0a22003c0271d3e04cc337800706d601d479280cd004a00ac03b8f2d06e23cd410880c503fe07c40fb81611e823ca4793852126ca4ebc7978f31047e0a6413f915b0f3a0932108c0771e5a009c74f829d006600ac012801d00ea3c9400383711e6a0334099866f0422009c74f82b506d6003c1f7966d1e7a031c6f88f2f26ca55ba15ac32306523cc47978173053237c203bc0271d3e0844003836b00ea3c940328031233a60441448f311e5e0cb40b982a51e6a07f403b93bd07a62064c0c40278266119c15a8075004e153c2c0421180ea3c941088e9f08923cd41b78402889304cc003836b00ea3c941b88f2d0d026044732440384223a7c282813300ea3c94012802b001e100c07a937f06623992201ce35004e0f7679e850b1e810ad603a8402842301d415a939904210ad6282800706d600ac018800f056a0384152829d1e62479c79642b585124f42108c2110192093673f80828423035403a8f2502364792099c1331e7905ae93f86f11e8504ce019813308de001c1b580751e4a0334012802b049a3d041088e9f273205ac06a81f103fa07dc7948f351e4e4ebc7988e37056a3cba1bac041018e11242988f3b09ae507215ace9f1e7e031c2388dd91bba60d415287a50f4e206443c9859068214d429886d70c4a48820b5c033026601d41088e9f2732031c23784711e4a033408d918502d64e0c8698f3b0f460ad49e88082842300cc0998f3f08de11c403a8f25019a046c01587c509360dbc7948f3703e2189c10891851e861f2c1a28879114a3cc434f8450849b031c019813308de11c403a8f2500ca03340ff850b02d63a7c3e2836f1e5238ac47c416b806604cc237847100ea3c94066811b02d646148a790d300065eea0b5c075273104ce003836b00ea3c94066811b0a0a148428d8f411e763cf40ff809d018e3ccc8a781832739001e03a8f25019a046c00385050a42146c7a08f3b1e7a07fc04e80c722d5001e79e803302d611bc33780751e4a033406383751e823cfc22c8e9f07ba09349cc84951e621f24869813322861e8c796807d000e0a0a22cc7c5004e063479443dd9e7e01d412690d3273212543d182d486eb031c019816b08de19bc2a780751e4a033408d8ddb03fe142c8b580991cd63c9c7968135159505ae03a847102d6434c3d183dd1d3e0dd479681331e624e6416a4413a5be3cda16ac17330690ad603a80311bb614342858f431e824e2416a835b1bc6104c09c4133806204cc19082b486eb0f7474f816b21a61e8c3e4914308e203341b683751e62032409943dd82d61f2c43c847100561f1424d8f291e7a3cdc79f862708a21adc7988133068a1fba1bac471019a0a74138c27100fd0db614c899304e3001c13e416b80ea3c940b581f11e521f1474f824d80ea3c9408d939902cd05ae03a8f25023605aa099c0751e4a0194066811b02660c8c18f8f351e5e07f404d91671c5a216a099c0751e4a033408d80250056003c07a8e2901ee045c79e8e9f1e52062c0f8816322da434c00187a3145101de04d80751e4a033408d802b0062003c0fe80771e6204cc7968321049a479c71481171d3e3ca40c5827122da0ad67378f430d020a2a138c32100623a12126c0771e6204cc796832100ea3c940fe809b00ca033401885050a42146c29187b70f723d0479d8f43107a2344355942706d61be43378290826701d47928371049901de03b8f27026e04d40188ddb02663cb4565827100ea3c94126c1fd019a046ca0d87c9107e0f82099c0751e4a07f4066811b047e0dc48b38805107646941ee833923e61fec869941a80ef01d479281fd07a20a9c08d81bf00ee071c2d281331e5a093479d90e30d460a6c8c4424d823601d479281fd00ee071c066809b0b4a04cc7968371047e45ac8a484b1232904ce04d80cd00ea3c940fe8065054e06fc12687b721a64ef4468803102663d0c15a866f0cfe4df479d86ab0de50ad603a8f2503fa033408d803122d609c61b5828c82670cbc3408132849b01d4018824d27120d6cab7424d9e8614642898f411e764df439f90e680ef01d479281fd0136019406687d50fae45c43db80771e5a09c4197824c85634b7c74f427180ea3c9401881330d0209367378f4282670a441b5914880ef1f6441f88070faa461c11f8371056209f419c921480eb033408d80331bb604bc09881331e4e026403a824d00ee3d0c192833106560cbc7988f351e5e3cb40b983a500ce09c479c857d1e82373479d94290a224552138c07500ee3d0c1978f2d04e20cac797823f019a007407083251e620ad433b827e856b0a643348e9e84e301d403b8f43065e3cb4033812f1e4e0cc479a832b1e5e0e9411f83251e6205cc12680f30132033408d80330fee461c8bc87d310b60ad40e3850f0d460db203bc07504e23cc418f83211e5e3cb41ba87f700ee19bc8b48a99053a3a7a03bc3750fee01d41388f3106423cb4033812f1e4e0c8c79a831f1e5e0e9411f81310796093404c80cd1bce1ecc22c8f390cf250f454c8f331d3e040403b8f29034e2a1a22cc07504e23cc4097832302621bbc873878686eb04bc793807504e23cc41918f35063e3cbc1d283211e5a08fc12680f3019a046c01991790fa6) (q (ReplayFast.packedGroup 6 0x19c79883250e0a03d2033cf3d04e2033c33780671e7206a47a1802300d6003c284847d03de0cbc07a851f08923cec4398401319909c606781151e623cf40338f3908fa142433786b9172a381a067c0671e72008c0678f2d04e20384071811506e63cc479e86b9081d09c60338f39019e3cb433b81a91e86008c3e28f2900d6003c0f78f31064a1aec79e80f51e76142423e8525080225e47a041ef9e5a019c011806b001e0a6c0f780f504e23cf20f7c29b00ce3ce433b81a91e861f14794832b06623cbc79a81ef22d1075e02a9158819f06a47a180230f8a3ca4035800f065e5ff49e6971f27763974797801f1e56033c07a808f08e238643e28f2903523d0c79e85251e82031c04d80671e7201a471d830b23c23cc2067c09b00ce3ce403480f7022a3cc479e830b059e0a84284913e80cf06a47a181d7019e019c79582771e5a384cb8f427783523d0c1a28f3103ae3cf40338f2b05421f14794827710ee206447b8f3510e6461c06780e102e6148c0078ddb061a08ec6ff834104fa3cbc166836b1c7a43ec1f7846f07765ab2033c0cf03523d0c1a28f3103ae3cf407081730f8a3ca402993bb1e5a019c186829b04ee21dc40c88f708b23cd479281f11c6a4d440488f3b0306141c7154277819e06a47a183451e62075c79e81730a461f14794827708de11c452b88f91bbd033e0d48f43068a3cc479e8173004601ac003866f0d023cb4186829b019e205440d918710f209fc11c823b1e56014c01b8277880a103479b8f3b091236da067c1a91e860d1479886811e5a0a6c79e87c51e5211647928f3f0c4e033a0ebc1a91e86148c011806b001e075c07a41efa30e205447b41d78f8a3ca40d48f4306623cd40f9832b1e5e026c1a28f31065e3cb414d8067061205cc79e88f7102a20448c388af23e6142c1b88dde8353008c0358007035219bc33a86731e5a3ce49e68f2f1e7a031c28681ef1e56014c12093bb006e03841fd8405081a075c79b8f3b08e237420f7c1a90ce63ce433a8f2d0cde07bc0708e13051507be0d4866f0ce63ce479e850d018e19d479693cd1e5e0c5c01187c51e52003c0eb847109363cdc79f86270a6a2c1443b851b1032479c79882a11ca1075e0479367123d06a679e8f3f03523ce423e80c70a2e1f147948b9504a506a60d480e30a363cf479d95eb1e62075c23290ad09d63cdc27d939f2d2e63542448d1683af1bbc0d48f3d2bd63cc40eb87c51e5214847a086230a3607bcab586e70dc61b9436d8bb11b4235746d3825b0c7e14b417241d78f8a3ca42908f411e7a188c0eb8b5703df58a431a41d78a363cec79e80e308ca42b427598d509f64e7cb4b8b368353008c03580070352075c798829b05423cb47958053048200dc2028411302d075e0d4802304ee1f14794806b001e04548f88e2923ce3cbc1918f2d013608fc54c8f3500ce3c940f983711e7a0a0c0639187138906a6011800f03523cb4af58f31022a479a0d4c02304ee1f1479481a91e8207d40f78f35058e3cc40b981d711ed0b1e0d48f410a32008c13b806b001e04548f88dce83df146401187c51e52003c6f28f31064638a20d4c02304ee1f1479481a901aa07cc0f78f351ba63c9a0d4c02304ee1f1479481a91e6205cc0eb88f71e6a39bc16341d780ce008c0358007102a20448c392f904fe50fc79d82391e56103402980368353008c13b806b001e04548f88e291e5e0c8c8b48f350ff620f445181d706e23ccc79281a90189075e8b487fb107a1fdc4328115000e003c3fc83e11e4e0e8c0eb85a50b823cec2898df511e9189631281ce88b31f14794800711ee3cd479981a92315103e186850908fa19dc703887322fe461c93940cf819e1f1479481f1061a019c0b9802300d6124c71d8f4108b2295c24d86f10a1a141c7a18f3b24fe103c79a981d10ed1bc61868067214d033e3e28f2903e20c340338173019e3cfc249818d1c56381a35dc51f064a38a235cc7c51e52189c79f46b78a1211cc92044498f8a3ca428485251e8238043118e0684e33ce4796830d00d2031c2828a431e86147c2928f3b1e8202742008e0122ae001c00781f503fe3ca479287c51d3e5f3c42f886122861e9c041827103061122355c3331e86147c79d85251e823804200809d00d2031c282824104923cac797830b22ae19e46fd469f9e6205cc291851b1e863cec145824104923cac79782a1244519e60ff82011cb50b560b48f410a16031c9e48f2b007e125c151807f0f4e21e429a861f1e7d05a6007852102d20c842fd940e82d33cfc24a8ddb1e6215f45028f2527320b543ce87c1051a0a2c1b5832d02d207f479a4669801e17ec8f3462587464b8a2ffc18b1c3d17eea8081171e523cf42d3cf3306d60e141c08f2514a23cd222fc03f01ee09ec03f8f29053e045c798445185320c340b98007001e1e848c3808306da060c9cc844986d60602201c1730a690dbe79281fd1b750936322866a809b3a7c0b98f31064a0c8418f8f431e5a3cbc33a829d22d21ffc430804d1e7212149dc404d9d3e05cc79883211e5a0a741928f430cea0c7c79791690ff6228c41e83231e6a0404794804d1c460316003800f030215f41b58f41284e23cc3fc83a30b4a0932026cf25273205cc79883211e5a0c8c79a829d064a3d0c33a80c50099009e1908026856b215cbe7424d83ae) (ReplayFast.packedGroup 6 0x77603a8f2503fa013407b80671d3e018c457879d1e7a033c0ee84131e61077603a8f2503fa019c74f804d01ee037406d80071bb6033c7988f3306fa05cc795803f053e125c8e4417384823882067c04d00ce3a7c08b80ce82d7013403a8f2504e63cd407b8007001e23bc1ca8f2706ae073a03ac04d00ce3a7c03a81171e520cfc0ee8f2d00ce3a7c14e81dd1e5a05cc1b5816b1072013403a81171e5209c41d183fd1e6a07cc18c83e084e30774796816b22b605cc1b591f31e5e227c0268075022e3ca479e80f700ce3a7c9d38f2b254e537c72780d306363cd47a1877f1e8207be31185fc83bb37f40b9c1dd02e63cb20eec04d00ea045c79481dd1e7215f47a081f51e7a142c79f862700ce3a7c24a94e702d603dc03181ef04ea119c5948c5513c609c213acb5718f20b8c138c275115d07be79e81dd1e723cfc2be8f4100ce19bc62e41dd82d6215c79e80671d3e11fc284867708b905ce0b58857009a01d479e80e100ce3a7c6ed85fb0cde50ac2bd8f391c9e472a0b5cf3f009a019c74f807502d63cb43ce81171e523cf407b80dd01b6001c6ed8495032e117cb258f2b1e6e44dc120838b1c4105ae3ce80671d3e0a740268075022e3ca479e80f700ce3a7c79f8495032e020a03acf3f00ce3a7c24c80751e7215f47a08f3f00ce3a7c798816b1e5a013407b845110e63cf4285861f0a6901d6798816b1e5a0c340338e9f053201d43ce885722b62bf433b827f002a116a03ac0671d3e3cc40b58f2d0532013407b8007001e01d40c081831572020a03ac0671d3e3cc40b58f2d0532013407b80dd01b6001c6ed836b00ea3d042bc8f3f0906117c03f80831e56010414d90cb1c423cda03ac30d00ce3a7c14c804d0a2a01d40fa8f29271e3804066836d00124ad43ff4075809a03dc03a416b809a019c0038f3311a60462026c04d02e60a0c79c82e502d614840f78f4082d70ad479a82e503ba0a0c79c807100ce3a7c02682711e5a0a6400783011e4a07dc0ff8f271e8202840b543019e7a07741418f3904e23cb402680671d3e15f479f8f41092a187c228887308050ad61728283056a3ce2172cf3d03ba0a0c79c8071009a09c4796830d00ce3a7c14c8173000e003c1808f2f05ca3cdc020848b05aa47243ce809d001a456c44f8f3b04fa146c1b5937f1e6a0dc47998f250302483c72342e586023cbc0518f3d03ba0a0c79c8071009a09c4796830d00ce3a7c0b98063001e1014172885b013a3cec28d937f01ea3cd41958f43064e09c4796867505c50b961808f2f01463cf41418f3900e2013400782e5068a11bc9bf80f51e6a0cac1934345809a09c4796830d02e6019c74f806303ba0a0c79c851b1e7602743dd88a50a42385a180cf3d03ba0a0c79c804d04e23cb418680671d3e0a640b98063013637c49de885b0cde23443d082d51e6e10141729351286e3cec9c08f4285cb019c74f804d04e23cb4238845085ab01042458e0e858f07c479442b583fa08046ef429b800e003c0c1818106fe3cca0eecf3d03ba3d0402682711e5a0c340b980671d3e0a6414d836f1e6a0a0c79c80710a1a141c7a18f3b014a49fa14dc2831e7215f41ee416186d6001c007818302c23922141cf3d009a09c4796830d00ce3a7c14c817308fe142433b878a84e309c419795e9009909de43186f484e309c479e41ef83de3cca138c06f009a0ccc0338e9f001e008c152849701ea09c434f8f3914863d0c35585250a3e0a447a08f3b06d619e470f87db2f9e001443087a7019909c6026833304e23ce4340871c84e319bc28280671d3e125c0268173001e290c7a185250a3e3d0479d91d122fe218443987a71c0e23e4c1a861d0f8e3ca2026c04d1e6107be6e181ff1e4906a6c0891370609033e2d38f28819b11fc70740c79c963ca2062d1cf00fd01360338e9f0046013433780cf018a3cb433493c91c5a3cac01f80c71e7219cc2428f4300fe147c3ce82b51e75031e03382831d3d03160268023001e19d433b8f431e720c94180404d80ce3a7c026806f1e5a0a744a0804d018a01c403786890efe5022062c0671d3e01bc796829d00da38b479a831906dd013601180671d3e001c0078ddb0352013414e82a31e5a3cac79991e7226e09048d6850506fa38b47108f37018a3ce496c81830bfe0332062c5210f0d01360d48f430046019c74f800f03de031c796868904e247c407a8f2f009a0c8c8b48f350ff6456c41e88a30f3a03140338e7f1d3d031e0f781a90046003c8f3846d1e722e9479e80671d3e121401180071bb6031c13b8f2b0482388479b86b7008221843d38e0e83df008c0338e9f03de3cb433493c91e5638b413b8f3905070b5479e427780ce3a7c242803f0a0a4b920f7c1a91e86008c0338e9f001e0c6c13891f101ea3cbc026832322d23cd43fd915b107a228c3ce82771e72145c0f7427780ce3a7c73880671d3e03160418183018a4e62138c31b00ce3a7c2828e2d03de3ce4290851b1e7a3d0479d84971b8a22fc0fd8201047e3c9c79a8f2f077e4e9c11d8f2a83df12143c541a98046019c74f800f064a3cf407a80c70a0a148c28f85251e723cec7a091d1013a217c8bf91430e26033c801803f1e564f2479693b322d23cd4797870f274e3f641df83bb21d9033e0338e9f053a0a8c79693c91e55019e007806b004606a47a180cf04e2))) (q (ReplayFast.packedGroup 6 0x289c3938745310a17844ad8bab05630d2414dc6e70e3d0a0e0a18a4084ff00cca62427d828605046084275a8d661ea139c0a50a3a4ea2138c2033015092678682491f12065475f4249831e0624759423ba72e1352108d71f0d8507b651d848b1e4105ae32896ac82d33f2c4fd41638a86568a0b0c6d72bb1033e866964e81971b8415f86c6818f131494a40758eca1d24b7f40678e7e0e3a026c50b040222ba013c3312759004609481d0801f3efc0ed8f46801b0424952400b80b65cc2003c00706d6031c79680751e4a002c026800d226e3cac7268e7c801b019c00780ce800f01d479280671d3e003c794818b0016013407b800700223cc4185830f001a3cbc79a8f39090a60d49d8879d245a3c9a008c0c71e5a002c03a8f25009a032c79a80111e5e39347958241004d00460658f35018e3cb400880751e4a019c74f800f1e52062c02680f7000e09249d88f27243600e401f8f2b05ce099a065c04d1e7a031c796801100ea3c940338e9f001e3ca40c5800b01ae034c07b831d13a23d0c03d879d11ba521a063c0751e4a019c74f800f1e52062c02680f7018e3cac8de87a710f2002c18c8f3506363d0c79e849711f21dfc7a040c780160c3479883131e5e0c6c7a1804d01c20b9c12186fd0589004602680e301c2036c25d800f1e52002c06b80671d3e004479a830f1e623cf42d380c6801f002c02681171e620c3c79a830b1e5e0c447a1830d1e5a035c0338e9f001e390c3ce400f809a045c798800d1e72002c1878f35061a3cb470e8e32801b002c1878f3506163cbc1888f43061a3cb46fb908e801701d402680f700ce3a7c005800d02c24e3c285850d001e3d047a18f2d06de07b2006c0cb1e62019c74f8299001a3cb20b0c0670196033e08c804c801b032c798800b00ce3a7c0068cc08197002c06a80751e4a013407b80e301c2036c0338e9f022e39bc79e8f291e86142c007818b1e823cb43bf8f3506e65242007c9ff1e72019c74f850b0a1a3d047a1868102d10036120804d01c20a2c7378f3d1e8614243408f388017002c0068f2d001e00466fb80671d3e44e43da400f801a3cb4005800f03063ccc1c08398801f01d479280cb058e032c13987a510321e7442b80751e4a07dc793800b001a3cb400880cf1e62001c007838702c23ce40b18f2b04ea013407b8e5882c701349c780e101ba036c0038ddb048205cc79b82110d6d0586026938f00ea3c940ff8f4100ce3a7c6ed81690aee2b2a007c04d019609cc3ce880100ea3c940fb8f27001600347968011019e3cc40708007001e4ec47978e33047a3912065c00b001a3cb400880751e4a013407b80671d3e018c8b18005007e45b4795836b04e10046003809b01320a0a006c0671d3e003c0b58f2b0476013407b80e10016004414d879d22b609f41b5800d1002058c7988e451e5e09fc03a8f2501964d94a3681f71e4d00360b58f2b0476004414d879d22b609f4005804d01ee019c74f806302c20034457429b82d63cac0338e9f007e004403a8f25009a03dc03d807f03163ca424b938e82d701d40338e9f273205aa141cf2704eb4ec4797400d813602640068f2f1e4e3c7413e416b82c63cc4008800b00ea3c9402680671d3e032c0b581ff03e23d04794938f04e61e9c43c82751e7237a44764275809a01d479281f11e524e3c0ff8f4103ee3c9c00880dd01b6019c74f80071bb615dc13a828306ea3cda141c061080a448a13ac04d00ea3c940f88f29271e019c24b8e9e84e7013403a8f2503e23ca49c780f700ce3a7c24b808282d7058c79880751e4a019ca558e9e819701d4792804d01ee019c74f809b0132032c7978f271e3a1ff20b1c011001601d4792804d01ee019c74f81171e5207c43fe836b019e026c04c8dee819f01d4792804d022e3ca40f880f700ce3a7c03194a88023013407180e101b60dca005c0751e4a013407b80671d3e3cd40fe80111e62045c794818b00163cb414e949080170044798800b1e6a031e0338e9f226e3cac01f804d00ea3c9408b8f2903163cf40fe80f700c660447978e250f42293a008c00b00ce3a7c008829f0532058c79582411e59004602680f700ce3a7c03180751e4a3cd40fe80c710b6461c8b880cf1e5a0dc40b580112835033e00580671d3e033c01f8f2b04e3090402681dd81c20a22067c00b00ea3c9479a81fd00ce3a7c031804d01ee031c457879d01c2001c00791631c963ca49c7950504e23caa063c00b1e6a01d4792804d01c20374003809b013a000c0068f2f1e76033c79582432fc23cdc0b180c70f3a456c0b595051e5905ae1b8827c82c7013407080671d3e0a641448f2c818f013407b80671d3e001c00782d500f64e3c06340cf801601d47928f3500ce3a7c14f80cf1e5a0dc449140cf9d12002e79a816b1e5a07740b18f371e7a001c04d8f2f0492027479d804d01ba5f84795800b00060dac03a8f25019e3cc4138879d0f82506a138c0671d3e0a7c02680f7092e01fa0b1c1dd0016000c1b580751e4a07f402680f700ce3a7c0b18f31022e3cf4794848b03164f2c03e416383ba0264793800b06d601d479281fd009a019c74f8007001e09c49c78f290316058c3e4883f0c4909c6199836b00ea3c9402680671d3e122c08c82710f82058c0c182730f4e21e4703861d046109ce03382b084e3019c74f879d25bd) (q (ReplayFast.packedGroup 6 0x231484198211c320fd475688471086057c0c4923b105a1f0c1bb9179062608fc15986a70f2a14e42ab8e230d260a5caf1951b23ee305a711cdc5038a2cfa70cc3d31c320de25a8c39b036d0de61e983550eaa20ac422919706ee0de41fa83f31d8e041c5a84e1fa10e306470ec8e31c3320c40ec98209323147c26648298d265c52186c75507a60d549ee8365103a207c4148813108a5a04c10919707ea0fcc186911f024a0634083917b2309081e30387851322081c22c4e1789d23752707c6071c1d384e0c68eaa9c1f1dec3184e01838a35dc0a58c249bcb37943324dffa252309213ec1c504f92aae019802102b500965128de880330064012806b155537f61a695149bd35c64a8a81531bd25c8a6facdf51be137ee66c8cdd038a1a2c366894319be33846fbc2a7205937d634c869d19b937c6b128b1c9bdf5ce4a494deb92a61c7a6f4c40530ad379e0e28bb382962eca6f2ca2504ca19b26efd5a72d5137760e29595105d376e85296770b051fc607397230fe137665f2814b197530f65e1814b18792aae0ad81b88fe345743f8427d84fa2aac0a58a6c9baf375c5418a669ba713746e94dd78282050c5ec4dd38a0e42326e7c5d703ca1f843ee90ff221a54a26e6c20730bd28ce1fa8845108e207c4728a3293fb25a40e2887d110a204c47489fd075537262f0814b2b561eea6e3d8950286050460d49afa8be4b3c30089ae9b8b0f3461b4dc38b324f6a6ddc76707a648826d3d0ff1b4d36e6896968a9b6f029c19982fc9b4f262c4178bf28f531ea40564d5787a66082660c9292206073a65fc5e102964f82655cca90b1632aa65cc73f06b65aa2559d8810d9a398a557caaf0d9a2aca639c7790cc931763ba8acb072930de3bd86b0976744043dd4a83829605045414bb1902a2eae0a58cb8972b0d3c111814b07a65b02358c54b0c221ac25a8c30d22f52d2e24a8dd486330c6418a9036960b0e8435c4ab181225172358cab10d612bf64bc961b15e3361c3498b4695732ff46a088ed1a692ac69678580955b1bf4c514a9997be32d466288ed199d255e39d874112ad295e30c93908a27144c2e54a51826a0752527c14f02a200da521d66f22091b2632586c884a704241294a3b879a60ea170c6d105c128a604d98288207040cc1a4a278a1a5b5a511c5dd26052816287948093ff13647044861892e218227ec50909f90ec608a83b093f717bcb6a49e381f260924e8c1a122e5271601d9842935b0624be949938db65f0a44ec5e7113925e636e929092eb1b6cc2349418a86613249ec7512eb924ee1f3966492631b9cbaf49238e962eca48fc6d3219d245e3a2931a91ff1d24adc48f78bb2446a47ac1892e7d23ce323965691df0d64b1c48ed8bc2575a46ec6972b5d236ea578eb491a703c411948cf821e4bba45fc7450e963092434c05d2245218e0a9815700be58720b5c06d0146090c093805d006e0ca487c88c9077605aa430c03f0546383a42fc5c1219120fe19586bd119107b60f68a3b090611ec23a8f1883db07b441f848f090e3c7a41fd06f092a3c5a0f6c1ed20e120e6a3f905e88931d142c5844890371a2c6a144498a76237c7a6889b089216ba40ac75f186e20543719524902b1d7c61b93ed15e1204639983aa9007088c4ba48018c22179ca77936d11391ff614593c90c92199a3fdc7532c4d185630a92aa8ff3054421e85708fef4f341e147ef8bae07149c242838e920a0a3edc6ed26151f6631a822904564c1c3c047d78eee4ae20d2c4a5034a16123e4c75126b918d62f686348f8f1104b0d47c5816612f20f6c1ed20f51eee0a585e103c91b2638692dd0d921b8484b47b58e8e1d24691478b860e0bf41e6983e8f0f10e4a3a471392621c7a37fc54512261d44998860128be4b24c2681292726160431b914b259e15fc1ab94d526a11be697a94ea8deb62f495b46f18b06049cb7d436786a20d9a35dc50d2ab11ae61c88393065a60ca0c5cfff1f92062c7774291865a0a4235bd11d06ed1aae1e89820849b1b74126469f8ece0d5446d46798c225462339c6110a964c8a298c5090a61066e0328063033519a63a596ca8c9b1a645834625a41a49b22ffc509273517f615184910cb63b3a2fdc73f06b60d649fe94748b4f09fc32a90fd283d14b62a284c530d615ca28cc4393095145e2c0857f02fa4e8a172c51d05c9144e0e781d5041e171226fc0e1257512ee27284e120d911f623e8143029629ca23ecab10282305a22fc5e12a811176b59875c88b7140c2f484d509f51166921878488a3429424f44278546196c0409473084d112626c84df237d1056103823301c20fba209c3cd057e62bcaaf4411a64244a2207c12904060742201c10f07fb015c05c43e181e60c9418f939687bb1b1c182851f28650e66262928a871f014c04843878dc20afc1e6830486fb105426943758dca424a1b9c6d30d9a355a1b8c371127a0dcc3118ee686e7409c14e8ee886e324ec15182971dee188c77a436f8df65ee21b6c7010dfd0d16221949c867f150c99798570ada05440a7846b2e46535215ac2b516960ad43a98d8f0d325e546c642b5856a4812193c21d24a90c6e326846b0d050ad638182b48603140c27f82e5880e1352163c22b0c6d0a0e2f08282856b1bf43a98d8f1b361d4c3aa8c730c0e56dc65f929f07da0f44bcc8d731446) (ReplayFast.packedGroup 6 0x27041a897ad075e0f4418a96910c5218ac084821b03c20f7c41d883d22e21edc47085270a0e3d1467284f11f811eae41888952f5a18eeb5585b085431d1431d864519f20a8432184598ea633da150c767213223344198897075e1aa42da429f82960a5c1498cf50d322c62149c23f02761d147078dc50ef64cbc6b7814b054211641498977038a35c434c8b3e85273714707813b026608fc3bd932f02960a8422c82230526318c63381c50d9a26844c68c6a85273714707813b047e1dec997814b05421164111829f1b8a383c09d823f0ef64cbc0a5814105421164111829304fa2abc4c689a0853f2cfc5a181c50d9a26844c68b4685273714707813b047e1eac3bd932f02960a8422c813d028e0a4c6b886cd0d1635d46b9864b05d10a4e0bb82231b8a383c6b78745079a0b340e289a107a20f541eb898904aa09745078a1114262834c2f87830f0a074c2f98a8317620fe45118333053e0a4c053930d260e0bf404495351d9126264c4853923ee1a643498d809313464c40e910d038a5a4446a44599af21a645a042a18296383c3bd813b0f564cbc09982a113123192150c23f0ece3714707877b02764cbc6b7845927ee1d140a58dc112ee07141508b3e88b31164179934a9313383c49c8a0b168227743498d7a88b3052c3bd813b265e04cc707898918ca1164111884507f20ccc9a549898ef25254552445990621f7c0a3814b1b8a383c3bd813b265e35bc11f835102660f341668c6518c6262411181c51342079c1d783d107aa0f5c05382a730be0bf422c83330be62a0c1fc4aa58282052c09d87ab0ef64cbca7a851915e21dec99786cf154a383c3bc81771a9e42f430d955b2926126c38f95170369276e4548845044a276c89049dd8eea1de4ad394010c865c6a3d5c14b0f55276eb55862a8f5737143bd813b265e1de43d58d1f0d224fb46b947ab975608fc61e8223027a051c6e28e0f0ef604ec9978d6f0e8a0b340e2897713420f441ea83d70f5627744ed87850be62a0c5d883f915be288a3d5c223038a26841ea86970d3a2bf48c98825103e1f8c456884514465a141fc80fd0f552bf611181c513420f541a8877919521d743928afd108a57fa57ec831112a0ebc57e85b49953088c1a888e311d223ac3ef8831115a212c51183af2d0a0fe411e8044987b052c707877b02764cbcb04989097571dec09d932f1c1e2eacc48858f2c112ec61a887670fc21f743f290ff221a204c3b791930b6216cc1d7853d0d5208f4a174bab9c1e1dec09d932f1b8a35bc11f83510e8a1de4166858b0b2a347c4ed8147044607144bb89a107a20f541eb87850be62a0c1fc8adf14461f843ee90ff221a204c8c985b3075e1e541508afd8d52477256fc3330be6371468f81c51c1e35bc1a880a715be18b4454881f1062464cbcb83ae95bf029c3bd877909ce344498682e58a060b9427f4a838446211442487df112a22b451185b30c5a268e07f8dd293435ecc1fa49778ece37049fb876f26320ccc12a87e5054e0bf40538a228f2b1a2c17bd3ed1a4908fe09d877b265e08fa176c3cd0ef220a49f68be0847f0bb43bd83cd047e371470798b70f2a2f745ed8bd9044614ec17b84190ac2221c43f884b115252142f9882d92ee1e1217bc3cd0f2a383c3ac82f71532586c56f869317c10bde1e68dc51c1e62dc3bd823f05da1e545ee8bdb17b2088c6eb8133187a05dc41686cd17621b4c5eb87790a060bdc9e9482d8eca1d147a693db083e17cc5ea868b0b0a119c5f0479582960f3458483cd0ef608fc1768dc519621d947078cb3044662dc3ca869d193620b434c8cb4931b0f449864843ad225212416c3cd134626840998c3d0eea62fc65495a70d9e2eac57e86452e351e5650082a112450bb63bd83cd047e371470798b7026604ec3ac87450ef24cbc61e8f8d105a2f644d08cb3134632c454182230eca2c241768a011d721a6419983d115321c64ad385fb2d165e54b8f42ed879a383c416813b0ef64cbc5ec82ed196a1b4c3668cab17560de637e8f0285db0f34099813b0ef64cbc61e8e0f105a2f645418177134626846e287750ef20de45d586452e32353c176826504c64d5436180370a3e130c6ed43799f1a1b3cc5f8caa8267383c1e681330f2a0de4416c58b02962f721bcc7950ef60f34099823f1c1e052c1bc8bdc8f2b1dec1e6813302761e549978dd68f2b1dec1e6813306d604ec3ac8e0f265e26844d1879502ea2d4420a985e8f2b0f341b584590d4f186434fc7791bd50de6111836b210e306447483d1115a617ca4285f308b108fe09d8bd302964cbc64641339c1e08fc09d877b02664cbc4c6877927da0dde67b8693163104ce7078dc5047e04ccc5a814b17da071429d83550ece1d543a296270eba238c418869f30420ebc1e886a7261a2052099ce0f1b8a08fc3bd8132852f1decb1d413382760ddc0998297265e0f449868cf882671d543ae88e9115a62d49978cf319f218ac37e813286ef04ec3aa875d11d222b44718831316a1d9cb1386cd0d9e0ddc1bc81c519e2339c99e8cfe86f362d4c1083d1265e5f046794377827662d43b387552c4e1d74471889510620d5414b81d907a262d41d786a9265e33c4189c7850be616ca14bc7551c3a1d7211fc3d31c3e0f4c1aa87670eaa04ec3ac87451c1e37143bd82cd265e35bc1bc881f1062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25741e8823f1786421c4748785115a05362f994848267088c2c581331472521444385f3109620b20a4ce0f1b8a58ac02187450ef61de43b38149183a07140a68c130a76068c10d87dd10fa23c40f48565014e13a42818c0684373714707819b02922fbc0a68c1d182614ec0e2962b221a204c2d88d570be62f2c11b821b2b1908de5fd8691281230a210dc46718521a4c57541a3983a304c29d81c50ece58ac3a284190aca21f44438885221a1f9446f92fd03d212a427180a709fe301a0a6ce0f1b8a052460e81c512e62fbc49c819b2c561dec3ba8543265e053c2b68151029a068c4158845043637a45e58355232e2baa10dc97312722894a698c270d1630a20d1c831112a60841d58bcb0e66252c98e414d92e624e41e883d3047e2f2a0a4c19b1c1e3714b15877b0eea068c5f68223029205342a1856d265e25c44b687670e8a49ec77e842d180a307c527868b0da6308491088ef07a62f220a4cdc503462fb4111897112da383cb1580431822052451c862b0be61e141e898830d3e30641f68bc88347066c7078dc52c56010c1e68779038a086c111823703462fac2c58969221e5a320d1c3cd0086383c0cd87791b8a58ac10d82370446068a11fc1510a86615c6f484050e7e36e452741a38a861dec0cd83cd1b8a4cbc0a781d512c625840e281a30c361a9a0d1cff10346160211bc2230be618843c283d113fa2fac2a1984f0b0205d4921421b838a1d9c3a2912908221f843ee87e50fc6220488688131162212409995ff17d6086c2f9984f178a1aac3c2421b8c5616cc316859509b62fa20cdce0f1b8a58ac0218745079a066c5338905121229b45378a690ece0714111953908221f743f287e3221a22c442483f507f20f441eb83d50f0a17cca4285b30c5a165426d85072ab1066e70783cd03362f745e9821d0b32086c42388ab07ea5aac889421b879a383c0cd8bdd0b322f4c10e8dc517b6010c47287cf11021d740cc898705da1d4c0af8bd917c2150c8fb419b9c1e3714b1580430e8a1d9c0cd8bef183a08740e2912908221f743f1910d102621241fa83d10f0a17cc2d885b30e6612a41d782a703631aa494588148337383c6e2962b00861d143bc82cd0b32087c09b8bed12de25ac0cd81bf038206c40f5821b1aca370210dcdc51c1e58ac3bc821b0c5e22ac47293ed0eba1d4c610421b814e37144b8896d0ef61de42738c0531061a7c38b850309fe186c37e8407276d06c610f85990fc21f943f187cf116221240ce91130c5e0fd41fc81050a160f54152913e8337087ca9c87e3109257fa09bc21f0b321d9c3a281c5225210443f087dd0fca23943e7910d102622c43ae819b033a444c31787250e4e125c08285f70bea16d41d583af013a136c4f841338b1625a2090c1130b59010e01182af052e383c6e2821b047e1d641e680432a3604dc0998231024209f47ee821f044629a2099c3cd1b8a0abc02181371c1e1d6414b821b2a3604ec0bb8133043206d4a0c8f0482670abc0bb83cd1b8a04dc7078759052e086ca8d823f026605340d88fee826f075409b8033054106c60e281831fba3f0c0d8811d02ce3b44869803d0f4608dc172869d17cd0b96172869d17f50b96172869d00f90b96082833d100508de01e8ae115d6531c03d8105100505365fc869d15d104fe4148bff0d3a2bba021c2970276383c021806b00da08dc0da89068087010c157829704361de41bb40438436010c15787790286293418a869313ba29ca090cc13028629ba021c2af052e383c6e2821b2c5608fc3bd8779059a04fc0a4804315d61a4c61489dd0629010e0bb81830e8a162c5f58ae700860f443c18785024217cc11181c50ece16c43f7940d112a029c454862d09ce300c37e82e4824314e48fb8693182d010e11181c50ece1d1475c83f5108a1f7c418889503ce0eac1d680430e6604840a685b50f7e138c35486990db1052660e858b182104fe157829704361de40a4813f06ef2b9c18a869313ba305a0a4c2af1b8a086c3bc8ae9062a1a4c4ee8c20827f0abc0bb96bf1b8a086c11f8133079a1de40a4813f038a0c54ad389dd19720ddc1efc7832e3e5a2a1bbc18308e20fac1f680f503a603dc0448fc31da253c40b34315a7da0c54345869315d90c56b178c2c855f086c0998779055e2f3434593ed179d0abe10d81332f2a2f3c3498adc854329440e9958301e2083cb86820d18ba11ba14fd723006e194ca8a4293803660c210dc13b0ef64cbc14f8e0f052604cc3ac814b137e270c624821b2cf227741bb4221af5a0ebc1e887b70625086e1498133029631246e28141151e270c4df829f079a1dd41508539043633e4322845918e61d0c20397232aa25fa4852933a843708fc1498e0f1b8a62d414f814b19e633c40a3813d0542088429e872502664c040e2813d028e26f44e083512f5a0ebc1e88315055e5a443c785b310762254454862b04360f7a110c53d0e4a07144de89c106a21d9c3a283cd095216a422c8cf909624c04bd683af0d520abc9ed878f043608847124459a6aa53d2150c2930282052c5478133189205dc11f8dc519e207147078cf3053e62d41a887670e8a0f343ba82a12e3231cc0ea87ab115218a44198835106e226c3b785b10b6a17cc3c084590dfa33e222cc7450d4a2334bca84588f6f12a415386a924de33e2314c1c5137a) (q (ReplayFast.packedGroup 6 0x1974a008cce85cb088c17242ed905e2074412910d10261f8c15a81c51b260ba6111882f103e2114172d3e707e90ad6bd6953907a2364cb3d9692852f383c0128dc50ebe0f343bd813b02960abc11182971bb238049f389a0855f4cbc6bf423f905e20943f19129043a6192110c21f028220bc3e680798b2e01e210dc77b0eea0cfa012c025043604da021c5430085086e23886910d3a2c7cbca8df08267101452b846e808715b4c2b8199309d00963bc80430266009409b822105e20b3410d8e0f0ef6008c3488697047e163c2cd93ed1b4235ec63c8abb2b4e08da11fc7791b8a010c0998025044220bc40e8813221a0d449748725056a175c0e2863b075508861118d652ac507a6a328543263a08fc0cec77f0e2d04de0998043004a04dc0f4819c843720bc41388eb061a421a0f4c2230292558a09bc19d026600941a887670086383c6e298b5043620bc88a95c7103a204c0f4813719e233d40e286cd0d16250c67c8df719ed07a6417881d102637ea09bc13300860094417881d1026383c6e298b506a21d9c88a877b0eea4abc21e932f085a49eca3281e904420abc67f89cb026e071454883ab07a208fa157c6d30d9a1a2c4dd8ced19d6192c6f441e9905e209c47588250fc6207488683510ece44543aa93c3004607a484f86d3055e293c54641e999fe33a40e2912903d2188427185b2855f1b4c366868b19da33ac15e902c844331343698c468437383c6e298b5033a04cc01283510ece010c3bd91150436150c77e89b71372336409b8a8b265e053c0a88a252b46335436782e919c1086eae3882f103a204c88683510ece445467881c504410676099802506a2010c7078dc50ef60b340ce821b316a336c67e89c71dfa0714679853b055e312c4178de7103a209488688130fc6221497e85b1075607a42b2851104020f6c07d92da855f383c4e4893913ba340c3498b1a843706747078939026600941a880431b8a0b3410d81c51a56287c15a93c3061a0aba10dc21b0266010c012882f103a204c6ab819d1c1e24e46e28d2b143e0abe63789dd269e363a10dc13300860094417881d10260d441d583d1128620943f1910d033a1d9c70785d7222a07a405382af0436138c18942af854e1e142f985b309521aa49378d38843704cc0218025105e2074409835107560f448868e0f0ef63bf410d8d490a765a4a10dc77b0ef210e4281419d826600941a887670086383c6e2819d1a6a36342eb81c5105e445440e8825221a204c3f183ab03d20f443c285f30b6216cc29d84e31af249ec6ad419d9c1e156c0998043004a20bc40e8813033a1b343698e0f1b8a0abc0e28d910436354a157c35105434f9c1d5421b8df63c0a0cec133004a0d443b380431c1e371434c91151ade06742eb8d2a833b49ecb6740258266010c3a28e0f1b8a0f343bd8779316e00944d38cbd12721d940ce854304365b9488a887b187e0d3487f932f0ada54541b4805f04aa0a8464f8efd198a1a2c66384672efe24f2150c6910d2e331ca4a8cc48437009470783cd0436327c14fc69d1619086e0ce80251c1e0f343bd8efd0436331213ed4b122ea1fd20d1c43912f1067670783cd008604cc0128dc5316e32cc7af8f8d197a1d943bc81a304363314c5f8cab0d9e067466494f512f20bccadf421b879a1de4366930f1991068e3a2887b21fe22041b4826b2bea095420c866d1989067636986cf198a11646644025833a0f3401280430266068c2c5821b196e1a4c584421b8ef24fb20d1c223034506760128dc5079a383cc5b81330086571c6464199880a5ce2012cdc5079a383cc5b813300861dec3ba8025191e1d9410d81991f5230e20cccdc5079a383cc5b804302661dd43bd8025191e1d9410d954f13362664166836b04fa324c3a9948f0eba4f0c47188e91bfa1f7c3cc88ad033229fc997814f02a208dc512865319221b3464a4199843e06740cc81e503d618bc082803f2292139c3d4427d8eea1dec1e680251332266c2a188ef046e4cbc2b6805f02a637a4bbf864308ce324434b8c88846f150c9979857149e10142b6421b933626642a185990b2a4cbc2b68a7f191249ec77e842d1916324452786d30d165b9464988ef187100960998043044600940d1c14907f246c4422872728b105263bc8d64804b008c3bd932f079a16642ca81a3029e383ca3285430ada017c1118dc5316e04cc02187450eea0524199956507f2211440f836506d21cb41a688c5127a1964012927b1dfa10b46568c41199a0a7cc0f86931625009602f802482931dec99783cd0b3216540d1814f1c1e51942a1856d00be088c6e298b70266010c3a287750292208442287df103e07ac7f3836506d2029c39682551d720bf432c821b004b30ec0128ca084373bf42168c41149e613cbec98568347150c2b6932f00be2a040a98efd024e2a1434591f7150d05261e885430ef615b49978dc5079a383cc5b813300861dd411f8149033707ac053814d829e0f343ba971110d2293c9e082fc82931f84ad590ff1fce0da461d8efd0cb23102099c0430e8a383c6e283cd0ef61dd4b15819b02922f745e9895d17b6257c111876502662f642a1932f029e15b40a6859517aa49ec77e842d17ae2f7c52786d3118a1dbc42287e507f207ac43493c11b6d053611181a307ea30644248bc3115a0534c2741a392be) (ReplayFast.packedGroup 6 0x138e0c7924e89b70f3415f922489631d2c2f0814b2bc111660e883ca87ef147cbda43db814654221d7c09924390eb610683bd12510e963288653149d0dde3a8928086e737bc85e43678b1e162c5c541dd83ba023a19ec7832f121e12180d0d5247501ee01e8101032201ea17ec09b0616216a179c8ff06c90ad63a595fb03d50abe3758de52b4e4ff20f4d5390bba4c820f3d42d29ae16e42b741c18e7e1a120d8c4ff297a13e20d6c1ad1ace1b5c5dd41ad8daa1b4c5cf419badb22eec3688db0829b1de4b4782f30e3d04f6ad1873d265901e670780251b8a1d7c18081b1079a01e466596310ef61dd43bc813d1afe053409d82ae829b364c0e28a3705da20bc63e88250fc644a410e8377157904f66c981c50aaa052cbc9881d104a443440987e3056901e670780251b8a1d7cb18830103621d2c0a683cd044601e40a5819b0132079c6ce8a2b19861d9c0e0813d16a6208c4128827103e2304456876f108a558c1fa8337067a0f441d287830f0a4c3437785f31b3e521431686410d9e1ad42c481ac83cf01e429d819b038a1d940d8814b0602088c70780251b8a1d7cb18874b079a1dec3bc81e7104a209c3f188850ede07ac2b280a7083213a42818cae83cf06c418083cd03360714012875f162a01e40a585550446383c6e29631029a3f9c1b2836918860d3412a825d1532079c443887f10961f9445483f507f207ac1e88333014e210c17e858d279a5a2c54441e78a761de42b284190cd9066e0d880790602088c0128dc50ebe0f343dd87e10fba1f8c87f910d10920fd41e8813d2d225a3209ed793198501e618082231c1e00946e2875f2c6206c40a683cd0ef61dd409e81e719862c543b2819b04622a241d081411f4a07a41b29115104a1e6403c8ca71dfa49ec66786d3195d07a62a1834d069e310c35c817d02a6017c957419b879a1d7c01289b30a8606c43bd87750ef24cbc2b6819b069e07a4621419b8ef64cbc09d85430ada37141e6875f004a26cc4d883010446383cb1881b10eea1de41bb836518862094ab287e30666066a0f3c7750ef6383c0a6875f0602088c0128dc52c6206c43bc835103ce36745168b5306e62adc1bb8c750eae09e41e9836686e70d443b3877b02825b0c110911507a234cc77e927b261a0dcc6cc43778a860dda0f3c1b106020714111877b13420f440f34377a65e07a42b641e78f0a17ccb1d8dce827b0c041118e0f004a37143af963103621d2c1e682cd1aee285c50d8cbb038a26844bb83d107aa1e0c3c285f30a4a373c0a3813d1762079c053930d1b161b3c1728d5086cf1adc1fa433f903e276a18ac14106190c060128e0f06021d7c682430186023714012875f1a010c06012875f060233ec3bd83151dfa338c19f844119de14a41e6814d059a42c40e281b11b8a2c841108a9500864cbc1cd814f03aa3fb219fc0250ebe0c0467d877b255d0c56012875f1a160c543668d0f0dfa47aa18ac0250ebe0c0467d8765029a0094686863d0a8606c416690b106a2383c6e298b50e961dec43d95cf2c210c063af8300862707146f397930c42584c40e4301804a0b3485881b1038a15544c5823f2f5a0f44b48968d1b4e225a174cecb12d10a8610f858d112506c63af81b0852f5a9c53541b19c1e371401283cd0ef630ac5f98c2517ca088c0e281b1052e1f7c44a8dff2d1a04ec9978c1a852f05340128c350ef237147078bf3079a2f946158223184a07140d882a1102a19044bf897d31060a5c1e8878330be1bbc9838911181e02cc1724297804a1de41e68dc51c1e06c40a68c352c562fcc5f28c2b044630940e282a1102a620c454862d290a2114320897f12fa0b341fb83330e361bbc3858911181e0a5c17280a701665f8c51e83ed17a10b963bd877906010a5e14b985f046208cc97b811303a6060c7a88b4b1d990a866128c2b131a0a8442283f706664f4a0d8ce0f0be600946e28c2518561e141e88bf3044658ac9b983cd17ca0714418889507560eb43908733054e3dcc2da84a9036105365d380250ebe0f340a68be51b8a30940e28bf31c1e30ac11193e726e60a86418889507561ccc46a42979fae404410dc20f03a5053670780251b8a1d7cb188779059a1d2c0a690b11a0234143b38351038a086c4c58cfb0a7608fc1d583d12d225a3444b889b21fe22041b3856504aa525446f865d1a1508fe419883511021f8c44d89690f761884b4640758a7607143b3807514821884208421b804a1d7c166814d2162371468081c506a21d9c707874b2c621de410d88f110260a8210dd13107a25eb441a821b1a1e1c343c092dd0be612a4988421b8d9a1b3c6858cef0c865dca0a6ce0f004a37143af9631079a1dec14b82e50a8608fc66589b11366088c10d8c431fce5594412833305d21f8c54481eb265e029c0a6856c84371d7c01283cd047e0b944d889b304362a242a1877511de371466187651c1e332c11182970e9658c43bc82e906d20d9412a834d2a2a3fac3258ccf19a61b344628eb92b5621141e881eb07f21e0c05383330f150ba640f884527ce448211fc2e5052e383c0128dc50ebe0ba411f430da202230a11fc939146e364c0e282ed18fa086c11f42ed9fce445c6ab42e5852e383c0128dc50ebe58c41e6877905da332c6618cbb061a2114172430d8a761d943a5881f10fe23141b485650832))) (q (ReplayFast.packedGroup 6 0xd54bd88bfe86ab18f41aa4811838a31545e3822317650bb65fe94e518ae0714176473599424fb4651868f160d0d561aa87570e6a355a3e2c01927b21b9430689530e361bf43e293068f2b4fb469b407585ee1b9403a8d230f2a34a23ccc5d711e2204c0e29409226217cc1e888110f311fbe10393db0be61a2ca048d248893551469a4075912620ec55c80751a662fe44768d2a80eb210ca8d80750d9a20dc3f740758ba61ed441b84491a761f3c03a48438ba61ed442188b58d9a20dc42348ab80f24d4a44dcbfb31223d7a194c2cb307e0ca43c14843840e32fc42147efab162aca224d883145e14ec103958b0c7e21ec3f784490be63144a049712913334d44768bfc912f1b543668b90912b1bf4902489390360bda423c8152b66351a421c53b040e30043f785f30d1650245ff483b994e20ec17b42838b260a0a41dc81b1063327c4768bd4903717b495c47bf843a379a359c3d31d7119c634c8b248b5f17cc3f742f78ebe0bda22ed28b0f7e264a17bc7b505ee3444689853b1a2e3264103845d281217cc3648d1b0d9a1fba22ecd1d1a2e1a2c68c444986aa1d5446643a78d321a2c59642f78f6a081c17b8d2d1a3e34ccb7386d30bbe21ec47288810d1634bcb788d2b0b16117217bc8310f6a175441d86d3106e0e9c6938d29095e18fc99982ab170e1a2c37382f6874f1ed41d394090be614ec36985d5040e1124257875b0b5e22649f688c10dce1acc5c94449a81217cc2ea82071a8e1124b788d38874f1ed429d82071036351c6a2863f095e1b4c2ea93331de224741d38671213120f63778ef090371b4c103875b103520ee2ea88310f6a081c6918d410a7620dc69f86cf095e247484e85f3281234f43a9864124a254aa41bc6db261d20c66508ca7193a326c21085df0da620c465284af1e9a20dc7784831993a326c37e88311e991d6e31f84af0a7610842ef88b3123a549c3ad9250906f1bbc418d2051f191b26c338967214a1b2236cc3cd0db1189639f877f0d8502c600c9801039a4c8c26286db077e1894362927f016228223fac2bf2c46032a3e6c447282e15ca103c75f040e1f343b188311a8e1fd46be88358bca4ae23fac8310ec6081c693881502961fd2418caad0f9920a669496ed1a810ece89883b32059200e3ee8742840f081c9a087cc8fbb006490642078f9a1f7410347f58ed61d8c3b488152a9e351a3eec0190bce1844ade889d122615143a8856d29de017c203964526a11f3e0a58d288f9b1d943b18d310db61c5c3b287630dfa34c2388c3e70e221e0a3dfc6512fd11eee36d93d2840f1d9c1038bd48f6f1b843be47ab8c221602103c767040e1d7c65342078f561d9c10388ed193d081e3b28767193a17943b58c2f150219e410347ab8eca1d9c64e8c9b0f53179c358470d8e1a1e023ccc5d727091e3e3b2909a8f1710c4b1a4721877e074a06ec8b501b90e5e3678f9285e33ff481a8623206509262f2935280d7179c99f4019803201ac95642358a12115a075c77f0b0901ae3c5801900d60e5c4f982f1125603ac34989ee81d70bc4a27869913d103763b2979a80e31064b0e406f8da24fa2036d26713c501ae90080198f1601b40389463049201b400c806b00e2615a035c06d00d601bc0dd8169121d01be07580dd00de08d4bcc824980da01ac487945b049101be1788985043201b403581b902761c84037806b12ca559497597208f1701c403584a48e4f17ac3184721924e1d7c4ea902513991bde2f586388db31b84993873b0ef91ade3a183c1305d1ad635a86b71b5e1a6c6a246b78d2a1a3c6a046b596622d7c3468b628d571cfc3a086872d6e2e92354c32912ad1a9e47f83650e5a1cccabd46a58e9e5974aba469f8c920904333468187da617a331c3e526190ec626e88d883bb07741d8465980a2023a31dd7f51b050ec6236868100d61c7408a83210762023c0bb801b00a250249d581b68c5f58545b742d785ae3a82316c0a12a910b5e16b81e103b23d220eec1dd003e45843408782865f0d9cb8e41dd8d02023c08a871c82e705bc997948b0eee5254226416f889e112c3749494829b01ac0298241129e05bc04781dd01b603849dd814d0cfe0cbc2029776829b01ac0298241129e05bc0ee808f01b603849dd81730cfa42b4136832f0c5a198c13394190c5e4ac41ab814c8c5f01ac0298241129e05bc0ee808f01b603849dd81730cfa09b419784332eed18b621a9768829b0534bb1417380a605bc0b9808e8b7b16f428e96768c5316c46f0850d06221bda310c3cd078517de28384dd0a5e468405645f58136025c04e8f708b7315242b945b3ad5a5dda0b7c16f04821274b70871d065e4f222d6ca4f0ae115463a185530aa116a68fb854d2b1d15462a88036865f014c1368643302d05ce070832f277505be0b7805322b203849dd82410b5a014c0b7806b0482008cc0785a9129e5c640b945ad8c8609b22d4c35b0b5905be120816f29825c7c38e416f80a60904035802302de126c19785a927fa19f44a79718865f090486f826c82df126c0b7824100d616e20b7c02309360904029806b02de0a24a7c832f0b6647e20b7c26d02de4ff22dcd0890b0516ce33086828b63143429a45ada7fa09b22d4c05323f114f609694ea8a3f18e4104863089ef13dc97744f98196147c98a44e780b209b208cc22b0231) (q (ReplayFast.packedGroup 6 0x1b2c1868b8d0dae345c2dcc3cf06ed0c363658ca100ea19c469a822300f216e4c29813b061a34b22dcc0752682522c6968d17038a1b3c4d0898d1a7d0cfe65083510e8a01d410386711a6a177475c911507a20f4c09d91310f06315c99b924b30ad07a60f4833f153916be03c8376867f1a645294315840e44c43c28ca30b5e34ba16ec6931a7907a603a82070ce20c5416e8d4119c634ec3a3821d0bba30040a081e91726112436a9643056907a60a085dd0e8e081c37383cd30a60ddc68e845d05ee0c9c0f485b922290b7633882dd0bba25c44218d3485bb0c54338807505ba337466d821f0b320cfc36a883300f22dfa16ec3150ce201d43a8821d05ba266448195db0d9a1b4c2f385ef08ba346a16ec21d030634d44be8bfd0fa20cfc0a089db14661f7c40f83d12a7207ac1b281bf05ba0d344c349a78b9e44444b848338d961b4c1bb8cd4867f1d1410397ed2c4e17cc3a9875510650c563388207062a35046718d3b194e1774600814106a20bb488a83d10d9a1e0c37e8d46862b19c403a83150bba175c4b88d2b0dca30dc1bb43158ce201d419f831519122f9c66d81410b324ba4aa787530d96269a18ac21d135e1b9c03c890306ee614c3698bf51a2a326418a8d12867f060c3388cdd1a6a25f46508bfd02820cfc41749af843a26663a88903112e20442f7899892071d14103922107a21a2c89887851a6e17cc6e147d1a362240c3a985f3281234f22dac7d10b69269e9f68cde8d5f0aac35749a58c7e4c7a4cdc91313ca277a4ccc6fd23d64d4a44ac895112d262e52b857e931361e407a4987a8862e324c2c54312bd25f66a095ad1a6918162f5854526825ffc30295a492ef612443149738bae178c68949718bc6177468a496f994e338c1e98c5a92db038c078822c92d7186407a496792ce25ac26e84d91ee925ae82d84e51ef1259e7bd906109c24172418c8c513b51f3eb88844c8f6b0f444d0444988923002358d0cb2ad919c6bcc80748893097c5c940758ebe01d469186711a510a0e08880bc80eb1d7c141807519b6338c4768be6865f152cc4340758ebe0a0c03a87b5040e1ac4224951b106234ec3e7823f065e259c41b8ab292cf07a47ac8eb90b7306fc1a69578803300642dc43db80320f6a316c0190c59154600c85508b6700642d945ad803216b22d4c0190b510e9600c83a48d4b00643524237803208da434c01910d10cf600c833c92cb006452742af80320aba3f8c0190fe1258e00c8dde8fb300643ec471380321c4a2fdc0190bf509ce00c827292c30064a69495f80325b8a28bc0190a2d0db600c836c80170064005495d803238824a9c0192fc1009e00c8026929f006451e494b803262e24a1c019316524f600c973292730064c58492b80322892493c0192ae9246600c97ee92230064b39490f80324c1a484c0192f11241e00c9750920b0064b9148ff803259b2475c0192ce123a600c964491cb006497f48e180324ff246ac01923e1233600c93aa918700649bf48b580324eba44dc01912a5226600c92f69127006493f48478032430a07ac01901e900de00c80368a9300642a44831889201d42c5883110871b943ca48318b16081c6af868b107644bc3ca86e706cd1ac614180750f6a20c46a08d3b1802176442187cf116a088c2ec820710f607a487f81bf1fce1ac2421cd41040e347441486d30f9e4d0a418c01900ea5bacc4182830f6a20c437288990bc2226c42186d50d9a211c37e898f261a0fa407a871b069223b45b5483180ea1ed46af88991136210c369883088bb1bf422e47958d161e52421c20710f6231447288a9210e1a2c41985f3290a20ee62a96f51a6d20cea0495b718b11cd637393ec85071d7c1418cdd19c65bc43458cde850701d4141873513ea1fbe00c87ee8e6b1ed403a87351036081c2f0883310f643fc44089a52de21a2c5ff483385ee204437e89cf08bb0afc22e878085071cd41418aa32de220ca141c81b050508fe36a823e90671a2c54f42838e6a0a0c44a82f6850717843da820711be1f8c44282831052050c10e856503ca14e429d81bf2ffe34ca141c5e1040e164cb13872505051cd600c807513da350439a8a9d0fdf181c94f920507d20b1c98347358b260874303929f2b6e0f4439a46b1840e237c3f181eb014e2214bf69343148225a42f984190a7256dc27d8c53098a12fc2608e7a86ab12bc778423f84be12c203ac075047e1d3435885e90a961844556878528120d54ae485cc8d631ac403a4355841a073c2a98cc0847f01d411f82978bd21ac211fc23f00ea1ed41aa8d231a221b4c694820719ae178c41a8d2104461fbc359829686ab01d41aa8ab90c2250241d386b4906323b45fa48118daa246239acc1918ad0d564d7807485ef1b4c3668d1a85db08740a0947c854322cc3929626852f28bc33c8c50847f1d7c03a8ca7193620d4418407585ee1b9403a8d2327da34943478b2480eb01d417b86e5040e224c6b78735047e0a5c6968cd91a562fe4593822306a209741b193f707a21b349868d30852f0a5c66d82a12d4e2a2a14bc2ed04460a846f3829685db2fec3df96a7153508fe17b86e511261cd49f6823f19b234ac5fc8b9518a508fe3da853b05da33745f38cdf188a336c0a583510c7a1d5c0e2823f07565aac88342ed8a761ed410382ed038a20446ab883321fe) (ReplayFast.packedGroup 6 0x425425784a7054e0aac20c8bb709da1b9c1a48137014e0c0a49ac0750d26341c0119513066624d43688973176d24d649a8ccc92fb225437e86ef00ea1d145878b5b16ba1d9c320897d0f6a176c36788f1108219e435684af169925f644a8709161e1bf45ae8b1d0046544c19989350da22b544b9c681113524d63a28dc092071d9c9ed96ab247123de44a80750dfa1bbc345869916c223dc3cc8b391de212bc33c8b4e91ef225403a868b0d321bf45b086cd1087544c1998842918f1b9c44bc89b0e3d2256902871d066601d478187830e2e0f4436587450f52210c44a86931a0e61bc6664895961e61bc58e48438e8a1a2c34c855b1622370458f483d907a1a2c34c855b0b32296a41ec7d10b321c123ecc58b0fb2602241dc68b0d32156c2c58b449063341c3498b1c90231a2c34c8223163d1f7e34586990da62ce23ecc69316851c163828b548fa329643498abe8f8b1a2c34c86d515ad1ed66b18693166d1ea6b0087998d161a642f18b388e0b1a4c6d043a784ea1a4c3458a2114b10b7646e83a711ba0b745954685ae1e603425346838d9a2b6233ec73d0b8919c62a586132e1918ee96798c08b8717642ef8b348b5f17842f190e088cb1d442a28742850f1d442a4893c8497129c6e581b480eb01d4143824a871718ec40a428788ce05dc49a91f6849701d4125870508ca16bc2e18682849719f403a846704961d041c58582849701d4233867d0ce21a14341824b0eb20e843bf839084970a1c011817f0af203d41258687822a5a72342c67d0b8601d233fc3eb01e919f603a84671dc5170e33f867d094a170c872871c8ce301d423386710d0a1d041c585868d0b19c414280750d0a19f4343479580f20c12125c24b0d931dc438f468788ce008caf787390b8616ca342c07508ce5672338c07508ce561c343464f95c21a645f844e78bde0e342b7856d086225921c6c5ef0a8e15244b284430ae90c6e0a0821d1f49070617f84e7060501d6381864f071a37d43ac8745063619c40e0913127da01d4c5183e50d961b6c372869d0d2e1c1c5aa8a591aaa20c20e0c1c1309d19c64a0949f1e061132327c703281217ccb78875927da01d4c5186e50d3a1a5c5aa8b43166e23dc5a64633ac162052236c6e52a26044425e438d8eb25bc431994090e0607020eec17d02a50706011831b038205dcc2b846d071a0a1c14281dd046e25940da88cd0c090e3601186850c9e1a2411b41c18636150c01183a103820e342c1867f0ce21a263bb93ec8ce31d44c22893c871b0e3489841c18d120704a7146338eb218ccc3f869914690fce1fa83f304320ccc717464da9ce085e10b86308c671a7434b858f16850c36372830d2b2d18163bb87188b7321a42b945af8e0a119434444b38bc655da224ce412c4d0ece2eb8ddc86ab18cc4c44353824e0e4a19fc9050b650cee6c088ed185905560948154862b174c29d96d1105d0c3638982b485ef17842ee8d20856b17b431c42a9b0221a120f4c3570426083c068839483871d7c03a4147840e2ffc8978b8e80eb051c6a081e900ea070c36a83cd172501d60f481471a821d1c6718075040e3004bcc8d3b0bba088c3b788cb104e22dc1548b930892579462d83e52b6e1e0c98685f30dde351c88c8ef113064e8425482a708321364b2892f31a390aa667197990e8e081c69d85dd0dce0f34c2983771a66347422e8eb91a8e0f44257883d0f0507a60a38d4100ea19c40f486cb0daa1b4c5c985af1a3907a66008ca70e8e081c69d85dd0ede209c7518b30828f0c340f4814703860f3415486d5112e1a2c1d98b8e855307a40a381c3079a1b2c5c686d1261e34fa0e1c6cb00ea0ddcc2981c31022117417b41c380ea1b2cc2983771a2e1b5c3678b8d08ba34fa0a3c1e90ce2051c3a2807505521a2c0e18699056a177459442b58d321d1410382b51d720f448988b2c856b081c5c5912f10750aa63a28751040e1b9caed83cd30a60ddc2e7876f10961a2c3ca882107a244c46978d190f064c3437783551a85070e1038bfb0fa22ffa0a3c67103d21d1410389e713d634d45fe8315171a17741118eb911e21dbc50083d1061e21043f28827067644c4986878306a634f469f86ef0f0a190450a86ad0be6184416882a9059e44646968a23056a141c25981c3028e454a18ac74500ea1d4410386e72bb60f34c2983770b9e34b468b8eb911e20f444209131261a1e0c69e8d3f0dde231a0f4c1e9061b337434c8b1683d301d418683150d9607a419f85b910210cfe36986cb067e18142d786d305ee1bf43d48d150446344c3c181c50f6918162d78c98867f16bc5fa41e9861a0c540f48075112a1814326868b067d19369ec87c4867f1b4c17b86c91a310c561868075062a19343a883cf134e1d14103868b0fb20cfc9fb825f17161f445c7433f8e8a1f643d4833e8c9b0c5418680750e8a1d4410383cf0c0a0dd44b9868b0c9a0cfc9fb825f17121e645c74315861a01d418a87de9067106409d93368fbf1b9c3ef807930a51f7e3a2868b0fb21a6459682070f322c9a19fc207067d1f661038c9f19461f469f38eb8862b01d418681e90c0a0c544cd89730f8b1f6430587c4862b081c3a2876f104e01d4302868b0c9a0c5409d882f067f2fe43cc8bfe862b01d430285eb040e53a429c831507a2488410c8638861b07a403a8bfd067e)))) (q (q (ReplayFast.packedGroup 6 0x26345b5438386b225ca151c6e311a619920d3c06713aa01d437180c52ab6353c32489bb034e05dc1c1978512a25c5a0d3cd4f2ab604cca49406793aa01d43a7929f0f0a5d2403381a712e60d6412090cb0af20e520d3d88300ea1b8c06286650e7e191c32483df08de0e3ca52967d15c5019e4ea83eb00ea1d646a7873f0c92019c1ef83a0818b01d43a78759018a069c2a1843b26723bf487887770e7e190c4c189a716090a16aa7847d0fee29d20d3c285018a01d43ac80230dc61a04c4183eb0bf603d49a58717022a1ff4253843f0b8622541ca83a10efe069c15145c38e9e008c0be892b0e8613ee2bd84a485470a14c4183eb00461a0407a80c500ea4d2c41b87df022213ec2e18115094e106437187fd22161c5c2fd874502ee5a2c33c81b507ca1dfc09d8707263a42f429c8d4f04aa0da44128827110a159415144fb8dc61e1c21c864709f50a1606280750e9e008c32184672e32513414288e12d2e605c25145b9935e504cc5144098a9e5dea151cb730edd03164ea80750e9e1d6401186e3018a150c02197710546111c4829515125605f458242a380ea275406280430a861d3c3ac94750e7e2c140be80750e9e03142a189d52ab6432c37186812ee2010cbcc802310d200dc035805903a21d641d08231140d0316c41868100460fac07a80c50c0e1932062c9d50b7204ccb4398830d02008c1f580f501ee20dc03a86e32e9223dc9848409268e15fc4b98d4f2eda1cfc01c805f00aa277c49f81451f7a3aec7dc8faf054612140624973b1061a0403087df04cd23de4ea97490b721064b4398830d02008c1f580f5106e01d4371874f088a10cc482871f0e2e044447b82550cc2241c3a195810a7213fc2e7908491ef1b8c6a788f70e7a5dea2dcc07513aa620ca3a864708de1cf42dc86070afd16e603a89d50dc6620c41b874f2ab651d432385b9268e11bc324873f0e7a5a1c01197490afe18444ef8973127e5deca52814510d2270cbdb8fbd1a5612bc69c49df93760674b4545b98e3e453422d43eb87d65ba2143c5b9086a0a1a2dcc6432d2e1994c3185b893bb1d3c3749093004a0f3a4ead79500e926be30892d08087010c4d787772ee10b1e871849c834f0b1c31b81a7004e0e524e7c5e316651f1601a87c492c71bac4b149cd8cc216ca3e2c033004244d437587c493970a2c19082fe8b731d3c01186650eee16e2143c643088e0a1a4e4c96529d126fe00e8447137e25f24e1cb230d2634624e0cd430da22e3a4dfd7710e9e008c332873d0b7126f6bbd8152936f1d1434e869115ae13bc59c4211a79a084218fc2c5063e548a3e2c02311c224ac33245c38b861f142ec85db0d262cca2e1c9b70b86177c3498d5c93770a2cb8f963e93731b8c011866d2ec2238213ac2750d2626e44db859914a926e62c596de80cf19241458066936f35ec3498b4089f713ec22d91e12c1926ce10e8223157526c669b8d252bae2ffa4d7c543263a5ce4c2a49a7824e054c02e897c933716544634999ad4a0eda4c6c69d0d22231c57795d716892626ae98302930f2414a8a4983aee2008c332873d0c9216b24bec0230cda199c223892a92e70e3cbc2866c927f24fc349869d153d24fe529869114b524d622093592b452486219947492071d6403a8163145e0e8411881571f6e402c23e8693125d23de011866d0866239244ac393112a0e42476c0232ee2110499e866511bb19244b248d38c8e0dca463c69d0d222d5a44ac69f2e75204607188d28ff70fb4306878481774fe405d84a68fef1d8c3fd47c58bb2176c6a6475b84461d1447691b10eba360c19988e32a26607c6a54137a1fa5c6203ac1372de601d21aac35706a908962f2877c80eb04dc03a87450eb620f41f295b70f064c342f9852503d21f7c3e287d10e0a20c411288110d2636b43fb8bb690232d7456a87f78ec61b44bf647c58e8a1a2c34c855b0f8a20445b087632fd91f7e01188c68eb704dc1ab807505ba008c1f295b70f064c34b7585f303d2243c04487df0e0a20c43ad87f70d260cea3fbcb5b16861d4c11190f28eb71d4425285770eb51f7e09b96eb2b6e0f9498680750be60d5c3a2868b0d32156c4088b610ec61b34bf6883b0ea2150c3add8332d150d563fb968a826f01d444a813706aa1bf43ad87d111ba1a4c6838ccd0fbe36b246ecb0f163a2d743efc76710361ed436783268eb7225403a813706aa1bf4345869916c2296c58f881b16721b343b183278e8a4f3c1934355826e225437780750e8a008c40d86fd0e121c2c41a83550bd61d6c3da87df0d2633346d68d95124236023efcb0f16b62d745a68b430c821b3c2578eea8eb71c1c3a2868b0d321f7c5b08b4516222ce43ad8b4e87e7212c1f94137912a1bbc03a8745026e20f437e8709055a1f4438287990d26341c6668dad044a1d9c46e87b50bb61b3c91096ab27b5237603a86931a0e0b743a280232a261a0493d889b1b022edc2ec88438da257f23cccb0f163a2d6c5ae8767044a1d4c8d883332a261ed42ed84ab8d9e589a156c83d0e8a1a2c34c855b05c624fc5888a5b163e2d843b382250d9a210c3cc8b3913063bc4910890327b6454415682ab09560804a984137912a1bbc03a82dd11ba1d1401186fd0e1223dc382897d0d2633346d68767126a1ed42ed86cf11e2237c420886d0d0219e44878d950112) (q (ReplayFast.packedGroup 6 0x5804b278639103e086442291a30bc633a2163c2c7103612ae2ee85e11af1051e02185e10bae178c0a38c7126ae317a1bdc01706f612ac2f085d70bc62d0c5a69357166d12ae00b84ab095a12cc2f18ae489671d542e7876b04be26942ac89ce895b178c59d44ab90360b1c21bc5e10bba2d021bdc017008617842f18147058e2be2169c2d30c662e741bd84370d32005c40d82c7175e575c5d144378d062b521bdc0170da21b5440d82c71b46575c6c142d386f60e2c3a283df17360b4c34c8b7117722e04c0f834f105621149f3919685a7010c1c58017158e2b641a787631eb24454568814105a6292a1c5c04316ee1a64564437b8eb2010c1cd8269002e1d141ef80bb08da0dec1c588150c9e1d8c19c93e712490e2eb278259104e395c3b7437b80861d641cd83df002e02ec236838b15da2d741a78763222a3d640a08b4306f629621c5c0430eb20e6c1ef8017086e02ec23682690e8a12ac40a8ae50ec64c14055886d1ece196c27684a9095e2ba42568ae706f60e2a256c58b259218ba255d12f04be395a236c269008612ac34c8b6708da317a255cadd15fe2be412f846d81563d9a21bc269122e209c12b87552c4e1d8c72b881504be577212bc257002d0f7e37293ec858f10dcb0c9357058d0e2e3a288c5225e238c526909f15d61bdc99891db2d390dee02182d38ea2008c2a184670ff247dc355817112bd0a8e1a7814b08420bca150c7550d32589c3b1838a84af09a402180bb04ae010c34c8b6712462f3212bcadd15fe2be412f80ab1ed5051e021855f18cd04fe781870b2a26442c1a586352f0e11b2091c6d70d9e2ef2024c04911c61d7439182a118d1012643f8745118a0f7c3b18d86802f13bc09f84ab040e12b427780170dce163c09188951386178c12b86cf028e17ac02441478bc622541a787552e8e051cbc6893e84af13bc59786931a85051e44a97712b4e081c3a2802310f643fc4c195e3088e095401b88b330c1048e37388ed12e624fc44a97470eaa5eba00bc4b3002e178c25584ef1385005e259858f095a005c2f582a309561fdc10380498e8a21ecb7290ff0e7a577caf140178956051c3498b2f095612cc4b882a3069e1fdc256858f0dc65dc40a38753040e15542778745118a21ec88a93e9105643fc09d81230a720decaf193410ae2095402484d308324fe46a7897d0c9254dc2fa859b002e05044598a60802f081c3a288df10da095c00b82d32a55166e0a088b3152d0a8e25581470d260a8a259c9290b1d051e2558207095a13bc021874518b2350c5c789c1069e051c37184b31a32178c88a813b02824d0454f8d2f130612bc20c81608967010c27784ad0956350c4948147971e31641038d3d028e173c4d244ab89de04fc348869d095a13bc021802309661b9c25585eb0b1e569cbb88973137e15245b08b01167227243b187550d9e178c49f859b2c4d12ae27782dd11ee266c348869d0086231c5b08b01167217743b18755095523de3738934896712b4277858f120625cc2598493091a1a4434e8b610ec626da259c4ef095a163c48188f712e61d54348869d09de2d8456b8b390ec61b4425949738dc61104a8990b3229a556a481c4ef11ee1d54481492982c612b2481c6910d3a231c5b08ad70ec64faa47bc6910d3a010c58048b382e2234a256c4ef116612b4b4348b389de04fa256c4ad040e13bc45988f70d262254597834f10363d643678b2291ef12b4459820709de010c62c8d43069e206c7ac86cf1a3122ce25684ef116523be2f0814b1011163e27782dc895b13bc09f84ef2d0e13bc021869d0d22163c8938b0080df14ec037414798b2051c69e4017895e12b400b48b3827e5a1c17b95d72e8a26c244ac04315ee1a4c62c4821821e0c0a277d79509dd1fde3fb8b850d9e2e423fbc6d10dae346a395c5430e6113be27781c286ef1bb41bb46978ea22612277c73509dd17ee7b08f0b090a417a2e2c965265d13bebca84ee88cb150c2f385c50b961194309892889df5bc434b80430e8a4fb489886cb0dca0f44b0085fb0eaa1cac24684930b2a2ebc6d184ef1ab51caeb1389170ec6212c68488211b4517ee6408c4d18ee1d8cae844ef8ec613ba2e1c74f0dd2424a1efc3df054115860ab800687bf1cac2b0433f93120bfa151c04315ed0a1e1f28458849704441fe4075af8a49bc38784cc80cf4f344e5404380ea019c2a1874f0eb2008c3719771050e432c021874f088e198419f40438eb201d403382870dc6010c9a584a71306481a021c07528ea1cfc3a7875900ce0a1c37197710a86092c0118043160a05f44349336850f1b8c12585430e9e556c6a7897d08761cfc0be80431609092e2a1874f0046190c4779719050d069e49596ac818b24bc34989b280cf275403380750e9e1d6401186e30d02620c1f585fb01ea1c7c3ef910b022a1ff406281a7087e19842e19719112a092c1d041a780ea019c37183eb00461a0438f988301ea045425340c58dc6008c38b85fb1a9e26e439e817d072a1dfc2c0406780ea1d3c4ea806707ca069c062817707120a8c03092b113ba240a151c07500ce2754c4186e30cca1cf4323846f05450e0e38f910b140d0a8e0ce857e818b069c03383e513aa008c41b80752d0e03143a782a308321984030881517c60e0c3a1974f256216cc29c89dd2b4e5d2463d88b30da2) (ReplayFast.packedGroup 6 0x133249ec20f0f090f4e54483d314f9033601f80cc8ff71fec487493b86da1b0a49cc0a501b606c249ac5dd1579249607782c5124924a66a38d1d095e34ca492c3c3041a0f2248bd35124961b02485c925122e242a492d0671e1e120c8344917891e11d478844799dae11e4802464fb1520bfa289c5131b0a106c20f8d668a27107420f8d50898f193c2f389170a26131ca864923843e08746824921957a088c54a447988f2401a48fc5d70bba354a48bc0330bce132c289491193662a4a485cf1508f241aa387c70f15f5240e26192948c1f132430748f7a56e160a476c57b07252396052809f12ce2762471d0e32df600ccab444d3ab4200cc26948d78156514a469c7d916c9231e7cc92610913122424c848d09263c6244ad351286e4c9241ec64b2a29113e019844e907715b43bb866a8feb06dca1c44898fea12242488f2285531bec154902c90731b8c324866a8fef1fdc777483183da070a40dc0610899063e823818f1f911ff670a91c901f23dea3fbd04108fe41123fad077092e3c6a3f3c05f089d03ee07d87e68fdf040411347d790721f5ca448f0a8fb32cf42578b528faf41642398f068f134ed46b646e9ae760e4a26ac92b130d0066a5b8c0d088217bc374975b0a06016400c98a5016e038c26a8788897b17b415a84bd0a3f147c8cc44bd897a565a3e8d36f12c224f23dac76710f51eae09d948a8f53152c3d547998c2259a23b5c3b70a96616a3aec0a3013e0c123add4191ddd1bfe93d86ff293d1d6637390568eab01e43e4458b8a76162a3a9c10500f91c8e1e690290e4625921c6cc0d314a0e34ad14745879a1c8a392c44100d51c8e1ae82bb0792251c0084721a1920eda382c28f2ffa0cb619687828d771b9c070834912ae0bfa12dcacd125a096c5b446b5a9de4d444d746b38c3625aa1f1c64311a507a61f181e885bb0b7435a45b1821616c20f7c50b03dd05b6120816c8ab304242ac45ff820217fa355c68b11c91aa610687208d3b0f343fa46918c122512345c64712411a0e1dd86a88c9f151c4fd426b8bc209aa326c3bf30e518d63a596428c671d8c50a43dd87ba1b0a208c767082118a62838dd0884f00fc21341618bc605822fac3110d75173604f894a8b9703bc49d45af86421ff2296c5e90a59041e0838e26801b07d400641ef83ea07ba0b6c01f02d9166e2f18f8e8b3317547ab45939ec624e22c7c6e13155162e3a595f08ab3142493c45538ece4fda277c6dd23690cee19d971c88fb1b54b66446d8bbe247a224c5dd2c3d0e2ec64894286cf59bc488433bae4a0d9c2ca8ba085631b9c3e442ad8e86102c2b49790850b119c2a186f1266d09d621d949e83974fccb4f96a28293164c2c5859914f1051e2f0960680930d3c4774017802e012409fc6e700465a8438f91b3069202ee2a180ba824710ecaad40c58c361e0200bc0490562005c02486e72d4100960e580250b921d04bac40258396172a00bc0490dce005c0218023004a4fb4013837b07a204fc150861b02461e0413a86ef028e13bc23682ad018a1f4460c87990d2631fa0a3c023055e114c1938033099e154c2f8413f8dce008c44d894e8247012437393ed002e009409f8027024504fe0138023055e114c193854f02e21eac2f841238ab613bc23681230d261a2c3a9875b15d9048e277855b06761a6457797f5168902ee1bd80f52546242a024c01700925e642af814708da005c024927b0f521d145ce813f09de2004091876f109620f42a187f90ea2010cc4180bb0eb2008c1cd838b050a0a84b7580f5011262ecb7e81d10bea23fc9df814907f10a163a2846d09de1acc2d7413f828e005c024927b027d095e15081d0827f010c3ac839b1d061ea45ce919b04ad048e3b287631b2e1a2c6cd4049804e005c09f80430eb2163c0a386e32d420c9c13a95d507e64d2c088839f04625d3402486930ea624bc2ac84488093055c021812308fa0a1402480071f661384605458f802e04fc02187590736163c044934b022e129c0dd81bd087e05c40ad458f87e604fa2a9c5530c2e07242e643f380460dec950934a86f7617c4878782864f1b8c28c84390f0e544c8a6864708b5009e01186073106481494f864d004e18da163cdcd2d050a861f4985e827f0a843eb82a1027e166c1bd814708da2e7438f91b322165e1c163858f0f6a1f446cb8326858f166c163828518450dee0a3801708da1d64021839b027e2e743a2802301760e2c1bd87ef0b5d0dee3b383d307e61dba150c14706f60a82163c0432c4e1c943aa875318d20b1caab8c7e85432e7427785dd0ab6095c3aa82a12c4e1d8c5b0868b16b90deea8983330dca46cc021814709de17742ad87590e8a11b41cd910b0bea0fe48d88e41108a1d541bd88c48beb088c236412382462e6c3688d688b2729ec2c98c648b5f16bc587868b162116be34c86931999166e3ac85ae8b1f1a2c34c8b450b26296a236c8310d161a6458f438b88da0e2a2afd7ab08764ce432488d72ab5095e5ce82570715156e41d87590fb213ba2acd5d516da2dccaeb8b9689df156c38244b388ce150c378932e895b042c314437b86f62ddc3668b7886f71b4436a8c8085a7017401b42c78086588462f4147802e46341698147058e1a642ee85e3175e206c5cc42c78bba178c569881b159d051e2e7801706f61a640a382c71812))) (q (ReplayFast.packedGroup 6 0xc5443f821704aa069431885cf0e4e565c31b82190d36565c3938631034a159c10b82550b9e18dc10c83871a3a16440ab8369104a1f8c0f584e507423ed22c8c9f5110618da1c3d5970e4e18c42f281a50ace1f7c10b86370836280c1c3888712d216444418aa88fbf35dc6ac841b1a65159e10b81a50c6217942e787270c6e1f7c6bb8d33145a052c1c388870ace164455b8883928a08ac48747df8e4e085c0d286312b2e18dc3ef887f9b8e25140a58dc70456287448747df84aa173c10c8387110e5dac34dcd2906d220943f181eb129615961328121118d0e1e12a94ac862b144c6cc8d85060b14ec0a5953a842f069431885e50b9e1dec3bb87272b2e18dc10c86ef042e1d7c28983151ace30c46cc8d850a76052c9fd85652816029c441888717760c1446087e5054e44a484a8ccf049236c218ad5970e4e069410b875f0fbe0c5434d8af2862b18dcacb87270c62069410b875f0fbe144c2f285cf0ef61ddc10c86ef0d362cf45a48b5302960c5429d93fb0b9a2c5405389a511060e1c18288c12f422d923efcc011a822cc41038d1d1a521b4c12e84b0842f069431887772d1e556c333924b2b0d069631b8217034a38443c241a5928a18dc10b83252216069429187de8bb300f43c644838b825fa223fc747143d0f761ee847f1dba11ec76f447f88fe120c80f43dda02a3b6c24a9016849b60e412698372c662dd2126cb5f306e2eea063c6eb0c8a0afc12683dd018e270a1b2c5d9028a16344ed881f10fe0d9232ec87f103e4f5c2f0865c843f050410f978e86cb0d943998c3285c30ce412c82e124165cba4b0c01b12c1293e1328263006d0526527814918da163463e4a61893616120c0c9070301297e47f83ca94b70f3c49983ca94af4e9c38c4a538e86432c09a8952936704040414947a61a1e1430896ae925b049c205886884b7096c4968bf104b22e0225dc1831366087c681448589763dfc7c04477890a11dc2488eda84d7108413546a58a8610d422386a48f171d3c0588645057e55443c588ff264e251c845874294a31d2caf04a4f829229f2526c5772195292e29896ef29a1255607080df07dd03f607e82fc8a63141c26c88fa88e711cc29845158f82215c28a89551d51274e020807d3116040480048f59d8a274c52588f503263af2525c9d31c263aba242d013090a3b622b8c6e70ae1113e00e844e948317b49194571a426273c04945498a9215c218dcce315460c6c600435384fe054c4828352947b52cc53247f1887e10bc3f888e094771d3c39e864713c928e6ad3803704ca1aaa4f2c90513ca00da3f8c17d141a1fc41454a358dd61924131866a9043208419f4a33a19627ca515d85708c22592512c6e30b5d288e1ad9570944317ac11b49dd8832095412646698e96237c44286690b1a51bc12a89dc8b3319042cc48dd8dc65eac99c977111b924ee9d2893a888b1d243a58bf6886710cc2228904943f1d243a58c149437325c1708d0e942f06fc50ac3cd2ca5284e0a58d8a9423052c6c449e793ce292c12e8a5e941f07146124a0d86b65de2505cf650b992806934844d0ae127f61ab931293f719441b949f3a782193a48fc35707ca4c4a2f1c5e3123d279e12f96c484b7195c12d49c18146027c1814503a832140a44bc6ed0d02620c44b498790d222ae01a95548e1b1bf498680c5130e0fba1bbc07906ed189638691310c4a20f234ec84d246902c626280cb0d3a1cf4058458f80660742264c837002d0926a6184c900520922264c4c90b1e1cfc01089e68cfb01e41e7460393825d7a2e6c4210ac913e63a888aa89930e1c2c793272626530c2e6801d041a0744c2884f90c06132433e49f1a6264494a61465d82960da432e95b48547178c36982a292074b54977849e881300cc204417986b605e23c5c6511205151e2a3878a8c9b1d2c92343b98772193205dd883017516d62eb85b493df1d4456549ed82122bd2314c3ff0c5127ae3b693c49167190c459462587761892213c491084d173608885cc92ef179c4bb934093d328ec3c249e7819613e426642a98c960aa2472d8cb08ad1fb63f688f88233022408c45c9814202942e447d78fae23922c3d74f0a96161a4f2c17d0d7117de07f85f69383015c4e049df8a8616b24eec4192ab5161e1c4858686ab0f941aa44d5888e10d426a483b8a86613cc2b81772e720f8c21a883a937b150c997984504fe26f24ecc17707c527560a596d12f61273e08a830693971bf4be249c987a249aa1eec3cd057e0f72276c54f09d9270e2c7805b070d13b6b83874286db178c2764229845208ac1b649c18c9e0ff407082ca937f53d400b48db83fe236a250c1ed0942070a4dcc40b131915464958550936f17a488849b1a3b61292017c02d005e195233fc3ed0cfd05e61f681790729269e55b84af1551269659e80ab15b5266e6b38d99095e36c24c6d0cb1f990aae155895b2b2218ca415c8c510565e924c4d5c32fb90ca69e08328930f1b9c392c3470e3500663928018930b36941118d0a864f1b8cb508326930717746d5497d8bc2362a0e4c61703925c024b9c5dd1b4925c629d878e8823175c208496b866656ea4b0c0db011920a62f18d6a8a27144c414495f8e8e48c203ac075080e49ba4abc54f2205252e5d480ab1aa1250e3b3876319a524fe92f840b0ca91b1636186c50ca2) (q (ReplayFast.packedGroup 6 0x101424d803708de19ecb85416b854a271203dd037066612ec8228e67021a043c7778fff1462040c430807b0316408c7d882ef02d50c5625d904501ee14bc26e8f6d0222381c81d407fa08a4124285807f1eda043408780871dde3ffc82284bb01ee0dd406cc06310e621bc3d0800d000601f2043c4bb208a03dc29a407fa08a412428584bb01ee025c03f8fc900ca07fc06c407fa08a412428584bb01ee038c07080db010e3ffc0898e0b1dde40ec01d8315161601fa18ac3151ddd10de777803b00c640ec04b90450a1612ec07b80e109ba17dc297943b059a0b444378f01206e0ebc02693a51fbe0efc81e4087a09207d404b90450a1612ec07b808701b322bc06c886f0b4a14bc26b84dd086d021e10c84bb01b6399c0318eef022a136c044849b010e411c31b8915126e064cc1e96dd08c215ec7d890cb13ca274226dc63713c112ee8228493208d12ae7d8848587ae410a21bd0a52085106e2be904087af076c7ef812921d10f566ea94b1059a0b4481183b5907e40da1c3cfdf023654421bac197208d0db60ed8fde867302b416893b1206d0c56152903a860b07847d842f79ffe3bbc0c58191247a3ec2171c86f29c10a661f580f4844b19f430883b4828f10dc2e782990956114cbca8225028d0a66aea86e527da051c3478436844b5754c5f869505ed0886573814114a906be4b684df0c5a47ec09c41a589762442090cd0d044233440d282251b1217841718da9044630d450881212b563724abe81bf014e285464295672d360ccc3b184db1b6504860d781a50442334409082bf139504861128c35142234341718da9044606940d786eb1b1217841108cd1079a36cc3678d6b16c60c1412a826506d2209440f87e3108a55f4a9c83f907ea029c0df833307a20c0ca22944311d64f341cd873f155654cc7d8878702420a647594305844a30d45088d0d05c636a411181a5035e1bac6c485e1044233441e685191a8a16241828887116225a42b1947b1b3a14e42f985e9310d0c16111884b0fca0fe44b5957c835f06940d78daf1b5208946c485e1034a34341108cd1186a28441828db3123e3214bd89567104a0ccc3f184db014e55f2182c225142234346d482231b1217843a481a5044233443b186cd1d725a6c6e483d1190a06fca2242e3835e0692112d7991b5208946ce85d70eca30d43a58751034a34341108cd12bb617bc6b5845d1b661b3c25788f11d7221041e887830f0a1bbc2f986ad0e5e1e3a112c751034a088466885e72bb506960d288290bba175c2f08da91b3a1bfc6c441a5986a2efc68682251b12284417181a50c6a07ac3f087e32b560ad687f884906d20b6c1fc41a5977e08946c48c3514220b8c15a8db30da2069425842b59a1a088c6d48219177e08946c48c3514220b8c11f8daf060a1b5c15a8d6a860b09d44ee84b085c734343b287690ec63674ad58db305c6086411197871b510b8e2cd86731ad508a631a9646844b2d8c5df8d0d044a468c10c82230dee36a2112cbbf186a09646868339108a202c40f88d706d21eac6b54221845208842ee822484430c146d982211ad61b3c11482cd186a0d443a58d0d0ece29141718a47035e36a41118eb91b821dbc88a83d107aa0f5c4138a1102821e1456185f3223214a4293852b1a8a44fc46e8ea31b5d08861828db3045230d40d78da9062a1b346d7832716c635141108ac3071a34341118c35074636246f382971b390c561148c3506a21d9c88a837714210c1698683d1045230d468681af1b52088c1fa89a1108a071440f8d9d105e04ec9a08a1084532d8c61a8bbf1a1a0b8441b8db2844b06bc6d4421780521b220d7d3cf240a08946c485e104520f340d786fd0efe56dc61a8db3190a052c3b1969b0d9e1b3410b42758e921a9a114c2251b1230d41828cd0844b1b9c3aa41af8dce06bc6c487510bd64c2c61a8cd1044a207490f422590265eb40df81c51b3a1514bff41af84ea35141148555186a052c1828cd1044a1d3c73b8e0d1556055c0d787e7286e242a112c3cd02961784373822506ea36746b5853b08362754bb58c8510fa27f4a22910d212236ca182d793103a204cbd681bf038a517c6ce427584ea36242f0830484eb09d46d78b630dce1d4437b85eb04324c2c6688c351a1a0974b84430584ea36bc3a38d0d0dce1c7c199802900f208946ce876521421b4c3668d6b148236ca13ac07904ea36242f08a47055e00749a583490e9e08a437382251b3a14ec22985ed1ad6251c05c84850ff630d44ea8c8484531b9c38c8a470452226c30687808453182c3c042179b5e170c6b541a584b22d8a06ec4c90ebe085c12a81a50c6217942e787272b2e0c5432b8513045203746ac83051aa1037611487272b2e069418a86570a26553410b82550c6217942e7838702961b4c6948d7701ba0db22b2c14b18d90e1e369934d070e173439788b90cbd0e1e6948ff906db4e843468d8b0df63622114c315042e09540d286310bca173c3939597184a303c60d8c01045214ec50588150df61a3461a4315842e069431885e50e4e565c31b8219062a30c46128c0f1836300429d841b0452502c2b28b748453565c607872718360694600841b0c621794612853b0eca25fcaa685cf0c6e371c11488150d9e12bc48e88df03be21b41b643158e4e085c12a81a50c6217942e795970c6e) (ReplayFast.packedGroup 6 0x411407b80630076411c006827b0f3a1f04457831907b2076c83f8fdf1f920f0496740038976411407b810d0222043c777903b1ffe0fc40f99047001a000c07e400d8c4e065c3f4827a800b411400680771eda021c81f80051cce1434284850720964104821857709e25052002c0771eda411c0698eef021e3ffc0cb90450c4e1e34043903f00ee3db40878fff01a63bbc006904501b6399c002803d007e3ec48118107208217fc7e485791259041e03b8f6d021e3ffc08880d31dde411c00684bb01ee15f47e48a3103e2138a07ec063020e0b8a043d04701a63bbc03b8f6d021e3ffc0cb90450c4e044481d800d0976274c3d187a70fd621e42d8904b010e03543f783f105f901de0698eef208e00348228077207e03f40c794bb083503f603b903f0302036c071800d01c203f47ff88cd2076034c7779047097641144f18dd50f3a1e9c16682d905a2213443c9023206e485c464904b0d461af44ff904280ef060406d80e3001a038407e8fff119a40ec0698eef208e12ec822827713c637543d382cd05b20b4443c9023206e485c464904b0d7a01dc1d7c507208509de0c080db01c6003407080fd1ffe23340698eef208e4114733818f032a3ec4093857d0af2102c43480cd2081060606d80e3001a038407e8fff119a40ec0698eef0976411426b84dd09ca410c81f8407300646ec35183af20961434188818113c609dc3ce418181a63bbc82380db1cce060c0c781951f62017c0c081270fb90ebe26b800d208a137482185bd1cce50520c0c0df01b6017c093818081fb034c777803b208e003425d90450c4e09ec3d3887903b63f7c1d7903f076a135c26e80fc876b12ec82280f701be07842978fb10a0e12121d7c0d31dde411c01d84bb04f61e9c43c90450c4e003406f853103c212aa069d047001a12ec82280f701be04340898f6d1ffe189c069903f09ca07840ed8fb11fbe0f5c0088339a0861694283869d29a10c562be8fc881a7034c8208115001a399c202849b2e7215dc95f871c81a704347b681131ffe411c0069045062a40fc06984d709ba410c203848306d9034e82281131ffe411c006855910e221940868f6d02263ffc0f08fb101be034c0ed85a5066b00447ef431582263ffc0868f6d208a13946f6855885ab045438e8069208a142427282d505fb1dfc81e42d582263ffc08a903b012e12ec82280f7061e07cc3d842d3a08a03dc239887322fe13f2066d03b204603348d494b082d71e840b540fdb05a410a069c0df03c22814255407b90ae13f203bc4bb208a03dc9c3816a801b0034822804da092187c823400da08a412428584bb00f641040068f6d00ee3ffc08981171dde40ec01d804d2086137421b85f7066a50ea026c1131dde00ec08b903b009a411428584bb01ee034c297943b10e23c048c088d9059a0b441da40d3822e40ec0898eef012e01a4822850b097603dc07180df01b6399c26b84e50502504c81f9037080e50c418584cf0d46034c4029179100e1e843d9942513c603340fd8fc9030601847ef812f0301034e168830b00d20acc9b58239002a408c4a994a701fa07ec0ff8fdf025e3f2203bc09700d2411425d89ed009a411428584bb01a63bbc08a903b061e0c2c81e9037010e21cc438917f230201dcbe7904280ef411414094b12046090c03b83bf06d90a0626b84e507ee101c81f40d383ea411428584bb01ee038c03f8873114214bc26b84dd09ca410c81f8281286101fe01d84bb0f42136a026d04b009a40ec08b8fff0976411447c886f113e07ba026c09700d2411428584bb01ee038c7338333062216c44f6887310e221bc7ff87a1230222bc02683af022603340ff903d1fbe3bbc21b8fc90076410c097833909ae139481f985d2196254a006c07b208241240069043022240ec0868eef208a412425d80d300fe40fa069c50b00821364975943a80ff410c200810f1ffe07d4088903b00d2411428584bb01ee01fc81b94a705f901fe02d90430222043482280e100fe033417788c909de536a066ceef1e020334811407f8802411428584bb28e100360878fff03ea044481d8069208a142c25d80f7001a1e743d387a110ae21e417e807f0a5e16c481b83fb09ae0fdc825400da08a142c25d80f7001a14d203fc4bb208a142c22b400d821e3ffc03490450a1612ec439886f22fe01fca7b800c80ff044481d80e31cce0c44185904b206e1af403f9421099d01fe088903b061640dc188904b021a3bbc169904480f74114824850b00fe01ec821840d01a63db408681111dde40ec188830b010e412c81b887307ee1e84169c0b309e220fc81f8f0105a9034e82490450a16034c3d78879010d034e824807f00f6410c20680db01a63bbc08a811320763ffc188830b209640dc1fb86bd09ae438ca5881e10bd2408c7d8984904860b4a069c07b2086411428583152076045c0694315881a12ec188830b010e412c81b887307ee1e8426b89c5066a2362069c07b2086034c822850b097603dc18a879d0f4e227c43c8480862b3ffc01d84bb09b501ee822850b09760c5443988710f4221948c0807b2076044408b81151eda3ffc777803b09b709ec823407b89764114733830f06220c2c81e904b206e01ec7b684dd2962408c12184df207e01840b58eef0226136c1828ffe89bf53442d285ab0d523f7a26dc0e301b6))))) (q (q (q (ReplayFast.packedGroup 6 0x824c054047a4763f7a00ac015208900fe0ab8153025a15b200ac03f1ffe060c001822d002a060c909803f1ffe08140494015802a011c049c18f1ddd005600a903f0306000c0eb407f89ba42aa023c03f1ffe08140c18003045901167d38986802b060c001801508e2122c0498eee802b3db401f8fff0306005402280e523dd011601f8fff010e139407f8045059a26549614045830600fc9ea8ffe802b0054777903b1eda011427287ad10ce21cc46c94b1144e0b341689023209640dc121883f06560b1482186a31c11011681d816b1ddd00567b684e5008e01fc00d805300a2408c7d8865b013240ecc1e94b1008a1eb400a842481331394023803f1ffe021c04c885308521574823409989ca03fc01f8fff030621cc29781df0c3a09c47ef407b80f6213a03fc18300fd021e286850b20962424824403f8306000c1ba8eef007e3f240c291c51f6101fe0019158807f0dd47778003208e064c0458fb0801b054c02b81db1ed9001626e852e8007036c06f800d1ffe00fc7b6810d1dde000c0c1819105ee3ec402b8352800700fc7b6810d1dde044481d8003209200347ff9045097601fc81b800505de3c044d9820b0f4d01fe031809b061627b2002c03f1eda04347778063022240ec0019049001a3ffc0fa90450c46142c002873f0e8203dc0708e67049e0b0c35b83bb1fbe40f404c83f1305500fe03f8fb1001a3ffc01f80df03b60cd203fc00d00ef07847ff400d81c6037c0708899022e3db481d80771f6201fc00681df1fbd01fe03f87ad01be038407188991eda044c777803b007e411407b92c3076202b481f904309ae50c203fc0771f62037c07080e311323db40898eef09761e844f18195208d01de0898117007e000c824840f1fbe07ec518800500ee091406f80e101c622647b6809702263bbc01d81172076411400190490a1612ec4e287fd0f3e0c3c188830b230240f482590370d060eec16186bd059a0ec4821407781be038407188991eda025c0898eef0076045c81d90450006412428584bb01ee3c0481189c50ffa0b643cf8311061646048259037076202b41409042807f000c0028741208a00fc7ef85c70eee1dec2f480771eda076c0ef8fff1f62044c08b903b00fe017402f8f0120460c1c81f82d909ca2b3a03fc005007e3f7c03b8f6d03be3ec4095800329b2056a03bc003000a00fca6c8fdf021e3ffc0ec8fb1025636d201fd04500064124285800501be04d41d681cf207a0f041ab8201206e00fc7b6810d0222043c777903b1ffe28a431183f10fd61fbc0c182f6807f00141d6903d026a037c0e783c1206e000c8248201208a142c07b803f2076045c08a8fff1dde018c03f8e24807f001409a80df039e0f0481b809b075a40f418c80032092080482280f706660b4403b8eef02263ffc311803f07e207841138fb10306014492d4077a08a000c824850b000a1cfc3a084bb01ee399c0398063007638544d1908d1e02410c2728a53207d00fe0019049208a12ec3f6400d800a1cfc3a080e11cce0b3416880cc80070014822800d207e000c01f8eef31161e743d388570f82213443c84fd208215f48238fc900ee48ec81e8fdf311a04d47d880871ffe034e20785a50b82534482140878c4e14c4a889042807f000c006903f0976411408a810d022600fc81d8f6d1ffe410404b84e50afa411c7e4862700ca07c40f085f51f62412c02880870f5a45c4445923b0b3a3f7c2aa9520810f411473392c303b60b341688fdf206e0ee4a6b40038006044c7ff803f208215f4823818d1f9100fe006903f021a0b547b640038306003481f8005208a3bbc01f90410a12021c0989297208e0e24a5d903d00063db2043c00d207e4114777803f2082038c06f80e1031622647b684e505a500fe2be818e801b411400680d701aa14242839041208615f48238fc9007e034c777818f010d034e202849b22625ce2043c0050e7e1d0425d80f701c6037c07080db1cce3bbc0438fff113223347b6903b146200ec2719467024a0b341688fdf019b1adc81b40879dde021c3ce87c102ca48ec1c340879dde12ec4f189b31eda0444518403fa08a0034286877f20950036823800d000a021c777803f032e063c0ca8fff0712452c7d84087800a1d0425d9045022a044c81d8fff0c4e021c2c1840509365ce4337877f095a412a043c1131ffe04347b680050e820e24098857d2df60684182403f801a001425d90451dde00fc7ff8627010e3f241c481310afa4b1c820805f289622342ce855502b5021e822803f1ffe01dc3e5887929c101de002923b26f23f7a01fc0050976038c06f80e111323db44f1879d10ae1f0401f8fc924760eb47ef403f800a1cfc25d904501c60e24098857d252e410411582352f9e10543bf83fb20860eeca77823a801b001439f87410976411407180e101b6399c81e80031eda00347ff8113119a3bbc81d830f208e00fc0fc81fd1fbe3f242be904100ee278c3ce8857046a5f3c1fd90430906294c26b80cc80ef060c0ca97431f620d5c962403f9dde00ec81d8097097603dc15291c8801b40f40068eef00aa411c0068eef022a40ec1f8830f03e6000c7b68097000a12ec82280df01b6189c01f8183032606347d88fc90afa48f4820890500d20fec472403f812e03ec4e389b502322432006c1f300063db404b80050976) (q (ReplayFast.packedGroup 6 0x21e43cf918101f2000430e852f0a16143428390492096410ca8880a507aa3f7c81d81db010e3ffa041d047002a41140478eef020a125406988730f4251840419023229a28c2047c05f0006126c047406d8002187400a80030236049c0948fc91fbe07dc0368f6d07fa411406691850f9621e406984eb1ddd034e822800307fa411c000861d020a125404c40cd802a11c424d8eef020a026443987a101ee020a036c1271f9204a47ef8015019a11c424d806d1ddd03360938fc902523f7c0fb811b208e00548c290d30f46076c7ff90d71dde12644f140c98002187400a816a8133135c27883af0a5d024e0938db48027135c27092d51ed9001677780150102278c08340018126411482380d3207e017c00086271ffe42d40118fc9208e001404c90450002189c4d88ffe800b026482280d3207e000482386271ffe004c238801501ae032428685090a0e149c043904b2082410c81d849b14623bbc081879f0f4a460440c83d5068246447b6400181b24124069903f208a02640498003000a03347e480010a1a1424283904b2082410c24d80a504e6021c51890af0e02005c5ac40cd80be42d2000c00501a640fc02f80930026410400081f70199026e26e8f6c80270364824820901a640fc8228099002a000c24d85211dde008c08280f50612026a000d047208a02642388015000200243ce80130ea63bba009d1db000b034c81f9047208a0264238801500063ffc002849b011641047e4850903e2002443782528013215c3e0845700264612002d0451ffe042406c904901a640fc02f9047013211c400a8eef00123db409689e303761e9c109887907ae410c28380048013042400a8003013e44ec1fe84d709e2410c04e85070a5e21cc43887a110ca09eca308009204612dc8a682ef27ea40ec44980fd20790366822850b208e187c2f980d3207e017c04c809301b23ffc85a8fc902aa043c5308eee821f11c4087415583fe00543e0889f247617e47ef85a5081d043e082850b0c3e47a206cd0450be6034c81f805f013211c40498015021203647e4816502aa16147ef849b021e48ea0b2c2190be629840dd412d812605541b640d9a08a411c30f809908e2000c0458eef11f207d4084801510e621d406c87a10fd6278c04194610fde3db419b9023229a40ea069d047208a026423880d3209204b40b28ffe82d7622c3d38879022623ea0b2c50b0c3e07bc08488a310ea044c297412da08a034c824850b208e187c00a8003025a3f240b281ff1fbe103c10185a5045e17e40d588a11dde1e84c45416581a641248239045025a3f24285861f083202642388093002a07ec91d81190f96434c8208891114a1e8c2d085f9311616942d58eef208606ac87196dd12f20e9a096c003033e604a069c12d1ffe476c0018099083204b47ff81651f92411400a8eef31161e743e0884d01a6011a096c4190132000c0968fc902cb022cc4d412da08a411c3138109013211c4089812d1fbe04a4107951106720742096d045022602648238627021211c4092c01524761f2c43c853682330c0427e41138006135c27283fd1ed9043e777801521a61e8c4f18083020f3db407bca31229a254204cd047013240fc07b8eef091e070c04990af208e546c09d8093215e411c7348107021e0cec00186f92276408c16f8f6c821f1b2c04c903f208e03dc777848f012642bc5178015059a043c33588b31b6a385c7b6410fa08e024c8578a2f1cce53ac29e812b11661d0a083ca2f028e4454b4d834d2256314207dc6591ddd026604c80931b950336a908fde815b278c6da8f6c813302648208093002a049c09490ef1f923f7c26b923b0f96434c43c9047015a3bbc86b8fff0ab24112056c0152896411204cc05f0126399c91384050896135c04c8fdf1b9600c408d812b024e3f2405686432ae502b60fb8405002a4d4423797392496225482180f30a0a412491d85ab0f861f4c43281c709720e8c16593f48133024c02f9520812704ec00a8555208a411c04980cd1f92039407d8eef020a026454d81bb17f608642ce8889111a1f043d1923b13c65184aa181e28133026482080ad080a15ac2b4904501f63bbc0829047012603347e480e5002a000c73386270c3e3ffc82482092e72041c7ef923b21a61e8c4f194611eda408c04f8a4d0b8a08ba083c05f014204a447494d6815b03ec7779045208e024c0668fc901ca155400a903f2c3a622c3ce87c1020e189c0564107802a609cc4540fb812603de001865881cb000c2438495207e3bbc02f808e819b411c8228493208e411404c90410126155400a857d2092187c54d859d033e222c40b8ffe8133411c8228003019a0264313861f1ffe4124104819f045d03362a184550b0502b67ff923b081e3f7a04dd2d32a3e3f7a04cd047208a11ec0498555002a2a6c2ce81a1111a512c777409388e2411c8228555002a000c049927b215e0ff47b6809b015a22343d189e31dde126c0d5961d1ffe189c04c40ad802a13242cf409ba08a000c93d83fd1eda03fc23890470aaa005482084a50a1206ac7ff86270b3a222c1304099a5aa42944b384c91ac1024e93d8093208e41142aa80032df2000c9778f6d08e2005424d8eef13c61e8c446859d0c4e187c7ff90a32091024e8239045002a40fc253961d093a429482184d9154e189c30f8fff2092) (ReplayFast.packedGroup 6 0x25e0849044802701b4821809d03e60c7403f8eef07fe00047d8855d0096216c4298013084501fe031848f020244f403f409389ae4b52043d04700023ec400a90450c4e021c2ec8eee810f411c82280032092011c7b6809f1126412c10c80830212189c043904100da410c200936922fe21cc12940878006027c449904b042a01b48218521010e03d44618309064640dc81d85b110ee18a4468903f0de6101424d92748107411c000847108f650e40419040810f01b400190c1042a230c9fa407b83c23db203bc0471ed901ce07790451dde0414031800300e640f40fe9775010e2354712903680e70cc445a871c80db01b47b68093009e01cc82480771fbe411c0008fb1002a000c05c84f1208a40fc243861f0aba16740008fb111121f044d681d900f5024e0398093209101ee7e492111ffd01ce039806d1eda13c427a807b00ee3f7c04b80011f62408c823903f0aba52d433690af0cb6361465a8017038a43d46b8409780e601b47b6809709e6399c17c409780023ec40368f6d00e613c481f9045296a135c03b8fdf023e000c05b80011f62411c2ae804b090e005402780591dde408cc45879f10a21ef4214960329fd01ce0368f6d000602f40008fb100e640fc03b8fdf00da3db400a8003059a025c010804f00b25a9477790230d4607647ff827306120ae481b823d056620143d080ac812f01b47b68003017101ce03680731ed901ee04b807b0b6e01dc0368f6d00023ec4001804b207e13c49e386d93005025e0008fb100ee3f7c0368f6d000607647ff80970faa1e840549641207d02a6001827300f601dc0368f6d002a02a477780adb1164112054c0a5009e1e4c96a82b7098223fc86c40978412000c03d85a5074600047d880771fbe047c8238015038e03540fb8fc9218e08cc8228eef0c3a1e3203dc51d00ee3f7c0368f6d208e00047d88003286640fc0ec8fff04e6025c87184d12082411426b807b2f91025e0368f6d0006025c05c80212fd1025e0008fb100ee01b47b682c1206e411c28e9433207e157405284f5296a130c04b873f11fe0f8402780b500b240ec8118f01059e2b4204bc2c100060f2c44983230e3501de0368f6d014a000c03b90490a3a170410780f52a22074c018801d006604d405c80b710be4c4c27a82b7079a224c19193ff038101de0368f6d208a024c823861f0a1600047d8801525aa135c278903f0aba121c03b852f10e6222c26485a280ef4114823806d1eda12a404992d509e240fc24380011f62012c26b87930c3e142c0df801501860304084810b1ffe40ec86382eb229a3f2481b9023047a236c29f85b480db00047d8807700da024c82482090006029400080971fbe170484581d12f9a04d40dc81ae812f00040ef8fb080db025c28d80011f62000c82281df1fbe431c3168fc900da41246f185c10e22086a036c0ff0a1601b204dc0031be5025e8239041208a11ec820904700023ec400a904501fe077c7ef90c71f92026c824861f012d026ea878582812f142428a91e88127411c0008fb11dde00f400a899f2089023e8e7807c810715f40db407380065902036c09700023ec400a8003023a07fc8a783090c5a01da023c001060901060008fb10412083c7ff800d83b23f7a004d88b0f2214c2000c00900020104a4f800d1f92049c004903f208e5374777848f010501060068fc9001240fc82380010c3a00543d1888d293e5374777848f00d90036004903f002a00340948fdf008e01cc777804124ce0012039c00d0006000400491c503563ffc8228109207e044c02381291fbe18740924047801240fc2469046801b002481f904700060034238848f01f500360af80090002011c7ef808f001a3bbc028949f02b500367ff807303760032047c0471fbe411c000861d002a000c91d87cb21a622443d1859d0aaa020c8e98eee810700540564047801240fc02390490106103cb0e815703563bbc822850b0191020e02386370001011e0508065008e4104004903f0002000c290820f2a22543c00880f520864d6c2d28309013a055c0418fff03e2411428381092d8d020e004903f000218740d5904514963bba03fc04104f5011e00080470012527a023c0471eda01fc0498fc880ff057c22a8009207e000400a85850c0218240088fdf02324112036c4c90b41011e8229047001240fc23a80010c3a142408980ff1bda14ba01dd04708f64112004d0450076410482380150006142423d804710e621bc3d0806d208601fc7b689e31dde022c8e281ab1f923ffc0f8800880ff13c41fe404780764104023807f208e11ec28480010c3a020c77781050a5e135c2529790810700ec8209047000647140d582531ffd01fe823847b0a12000c20380ed208601b4439807f1dde13ac0d5842b1ffe4bbc04d855880ff000430e810501a6026c297406da08e11ec0544047a082411c23d8509000218740018047080e151c82192ef1eda03fc03f40478ad21554820904708f61424000861d002a1674444888b10ae21ccbe790430afe180428e97e92866135c7b680ff0a5d00ee02f90470002187400a800300da00ec777849b011a435c6e581a10aaa3f24822863701ca167444486910c021f040088046807741140418f6d007601b482380010c3a005404784d709ba410c852878d0a161804824408f802a411c24a89e30f4e))) (q (ReplayFast.packedGroup 6 0x14001875f0e9e11c41b58a0d0002008c00980430f8a048433b803d00822bcc01d8f6f1d4a3ddc8f9801522b600dc3ce803900ba020499c8007028a2d22020c00f00021d7c9f98043024219dc0118003000a1d3c14e8f09002a1fc4253403d801e2834002802327e61f1452782430fe225e416490eb2a0500ee0078003008600041b5865708e200ec77d91f30ffe229c350403b8086195c2388ece802b091447690ca8027000c0078005004628343a780591256258c89a8267120a432c27d8392801f008c3a7800f0c86001412081cb2e322384b0d400f800a4f249a54009829609d2002c0051a9e192439f873d2ab610fc371968f00061d7c4dd89510e2e0024011892b02fa0e841ca800d8efe4c72004c00500061b8cb478d4f0c9226ec9008950800b556c21f8d4f0ebe14644df89491256048c5a494f516ca1cf437180050e2e181c06e400596b22cf42ef87490d9e1d8c579866914ba05c43d4858116a61f642f989708007000caad8d4f093610fca498023125605c400291588007008c0018005822a4d2a001c00300a624ac4b183f280071d3c001849b0cc213b2001c14d27e61d7c32b847112f2000c002818302e2022400b812128ea42f400481b70252053408d802b002619d400a803b001a003c831403b8056003c83240158056403c007c77f06f5003608486270b42223c444888b117a1f0443986a10a6e09e426b81672ba6003a004c6e300561c4a002c14d000628344bc803327e6014c3af921322b2038c97a86eb08b6133c90980170242004c4b38b3d04f23182001c54f006600ac018814d00a61d7c24e8463000605f44828517072a08543bf83a1011203d4191871c80071d7c00181710739000e8e1875f073e5d5c5a84001801a3ffc00084d7000640fc822806d0076410a000c01500263bbc004847100023ec401e9045020a01f43d3887900da5fc48214003801211c40008fb100263bbc01e80030f3e0012001c0011f62411c2ae801500263bbc036904307fe002401e8471084e408c00188510846135c27095d31ed900260098eef001240fc2488009207e00047d89047266e157485784c91a51002682280011f62004c777803d001201b482180150a0e041424b807d0f4e21e40208fc90afa013429a4041802a004c777849700023ec401e810500fa1e743e087a100460024202800d1ffe000c75a923b03fe3f7c82485212e7201cc31640138012026c823904500da410c0008fb1002a40fc02583ff090e13642ae8423109e2154426888d13fe1a8c00b859e8013004c820800d1ffe01b482180011f620054822800921723bbc3fb803d020a023a004c00d1ffe004c10280030c3a4314822806d208641042878eef0fee00347ff806d208600047d88015007a0414004807d207e1e9c43c852f09ae00ee26e88cf1ed9004e0098fc900da410c820804100765f3a020c0011f62047403690430802143c00a800310b2217443290d3096e6274754923b311a0dac8248fdf207a0284449936527e9004e82284d700da410c0068fff09ba13647b688cf207d003600180471eda010481f800d09ae4bba006c0471eda004c00680630eb500360069045021201b4821851103ea02740008fb1009e216c3d9917903b23f7c03b8041207e4114084806d2086003428881f5013a00047d88015080a0194a2b8fc880cb000c0238f6d008240fc02d80b7059a027c0979583259e00dc1c583a3077e08e48d29036809f011c7b68041207e016c009809f001a17cc00080031cce0c240278fc900ca01dc034904b06220c5c81d94bf206d01de822904100ee11ec823407780da410c200917f046a4112034c4052496148c33d80f50af61d0c2a0817b02e623fc122836080cb00348228623021201b482188732175013e0008fb1001a4114311810900da410c2888533120221ca020c013008e3db400690450c4601b4821801500121d6a009c00d208a188c084806d208614440008fb108e2004c81f804b07fe1364297887310a65f1c8234013802641040238f6d001a41143118003019a4bba009c471008e3db400690450c460424036904300061004020903f046a45fc009404180da410c200800d208a188c084851109b214bc439917f0469004e439807e801b01b4821800d0a0e4112006d047001a126477780a900ed0036009904b010e40f40f99047209201b4821809d00023ec4001800d1dde00f4080807b063201041ed400d8026412c043903d209200047d88003012e0194027831907b6083c0064065a09201a482080650629013e824801320961494043903d03e601b4821809d00023ec400187b91032011c7b6809f009e076405b8fdf059a083c07a832520760fc41a1407b80c601ea009c077208e412410c801301263bbc0419044812712548224013810e40f418e81f3208e01b4821809d00023ec40098eef00c600f4080807ba27a09ea009c013207e021c81e831d208e412410c800100f64104034904500da410c04e80030212189cc20887900ff0264977407b893615f43fa4013810e40f418e81f3208e01b4821809d00023ec42ae807f1dde004c0328fc903c23db4054809300da410c1ff80011f62012c211884f109a12d42d281d92b063f7a009c06d208602748238087207a07cc18e807f1dde00047d8801300f602a623894188027411c043903d0026) (q (ReplayFast.packedGroup 6 0xde409b40dd89365f92002c143000902760be835b00620274074404381ba010c0be80310a9e47dc1ad81450ebe02720a2c17d06b64ab41c841339246248206ec043006603743f3981b02fa1d44bf285ef137a4ab4097c54f06b62b2c50640dd8e9e010c0be835b02ae11041f182ac808700cc015803112ca04bc877844f01ba00740158031008504be097813302871d3c3309718826700c400e826d025f05f4bf296a70a9e16040158031003a16a40198965000a480c097835b2ea61dfc781412f85165b8419640dd806600740b7840880871d3c21989cc80830104c418043017a0374b2f812f0c225e9cadb863a825f008c34098830076008c3408075008202f409997950dc61c5c6a7873f0c9243ec0a1875f088e20ec0974143a1de17c42298287079d04ce34098830e9e0184330934b2e32226c26a913281bb620c55694312f4502f602080232ab6037455680bc81bb556c1f580232f2a0374371868131061d7c099934b113624ccba94133a6960f9433e845300460104021875f2ab6044c34098830e9e040c44d8111226a5d3497a81cf201a17c42a1985710d20e8450340bd8c8a198c4c987bb05ce02f2075c647082d037614593bb1071010ebca988300ea04cc237864728e9010601181132f2a1b8cc418075106e1a2c9a5871708de04442d7845b086601040bb80eb2d150106345802307d61a04c4186e3106e044c9a5811108b6110420c8897020638a4bca807508de03740218143021601045bf8be719b6335c12c858d08bd010603a810b088a01040a2875f1801010610381470082349c4218b86828b0d943af8d3a82871a540d283dc80eb008c03a413d8c865a5203ac0750006129a097c3a114750436086849e80eb10fc217890500ea1d7c898934b144a5d4a03ad34b07ca1d3c0979719087e10bc48285b3120e0f4421d84390ebe0ccc6a78255149e090c03a80170e0e55340a3965b119642844068a1b170504be3308004825b543cc2295a90add04962a193370b0606642c0411f8062007487e89268237046cc0d4103916a0cf206ec2310206037208ec41d12bd046e018802b09ce113a01fc09f09ce4b5200cc441003204f402e803e82331d7c0874113b1061a0414c410f89922a2201fc03f0ae9042e085875f00862a8a085c75f020a2a8c0858aa105521a4c54f410b8ebe1a8c00b8aa28213050c110410782d23c04082c75f09922972081c92f07b904061748fe6815b62b405640938126266207fc1872f7903f632589fa81e3151407840fb8ba65daa07cc6e5097903de3a7855081e7153447b40f18066131a076c14b0a7607141d996ab149103962ee82d905b6592206ec75f01b31324598406986ae01a420940d78e9621ec13a90ff08325a641b4407780ee53d2065c645315a032c4a9878b315d0356b818c7c81a719041cb40cf871e15c2062d8830dfa031444d87ba819b0abc0bc803a819313243af8c2a81870e6c02940c187ca0d5cb3192cd2ca502f632286dd2e4e3d5426680f301c603c449d40b78dfa272c99282a71392251a05ac05f2ab502ce3579591075102b603480c681531a2c51c40a3815a2c34054875f19961a6466280a32f3e0102051c0a9161a1d7c6658699198a586c32180ad2b0a028c2aa81cb02da4fc2054cb0d198e1d7c05440a38086028a058c05b126102b664f875f053e332a054c6931995028e3af8cca81430e6c000409d87421ba204dc017024102666cc825d16a5025e12e8a5c81270094390408f8c8a5eaa044c5ed0fb5021e4d38ac481071b3c2a9407f8aca2f4203ec6470cd501eec118aa880ef1b6c52b97c4801f003c59040258bd219cc1978077004a17a4134845300f64bcc030826704d21d3c2a590ca80f717a403b80250dca09a42298673226a217c03d819d14b501ee121953680ef01dc03d85e929d901ee0e680a10d5501de012807b073201dc00b807e80ef01f42f486e500f60e6403b83b70982217c01280832db63c0c3bf8a5f00be1c4c16b407d804a1b9403d839900ee021c1db808300fa0444423407d8dca01ec1cc80770bd20edc260885f00fa49743be408780f60e6403b8613076d020e37285e9127100e64f38038810318bc111825a80ff1d7c126407d8eea1cec1e4407b80ee131403d85c1076d01ee372802500ee1314a9b8251049e0edc6fc86e50e2e1dfc1e287750e8501de3728a09004a17a437291cd0361009637285e9079a01ec03b80250efa00a403e830705fe02cc1ed871a80fb01dc37285e9079a1df4229807b00fa0bbc504407d80521cec1e687590dca0c0c31080b311261c6a03bc07b079a1b942f485c1097e01f43be83cd0e7600a4bac94430792230c059807680fb01ec26084bf0b8202941e686e5006200741af85932eb20f24461889b01660c1c2f4845329f901ee2f485c901621daa03bc3cd0dca0c0c18396db0576254a039cdc70ac101b647f974e80d31914065826304ca62bc265803680cb0f941ab845880c71b9438d405384f20002027c04f0ebe010c53b404f89924e5453b404db0ea28c2025c73d0cc215ca023c02d0146006c052826f0dc21b1a020cb410ebe35fc34c86931af25e546bd403d8e96033a01dc89b269500e65318a7104b2296200acb591a0a36ac5da8ccb05c230aa009cadb16ca2c54126974115e5003e5b287631d722d62003c00f27e6) (ReplayFast.packedGroup 6 0x10c02589c1011a277c51a8745008a011a046c77700f2118407588ab060e0434481408b9292014c4cb404b8a861fe493d98a7000e4abc3bb800500f206a40258467266e58740158043002e1d7c02ac39b0242259c59e805318c1012e003933728c606842514043a14a5abc268849f005f1614071808a805701e4047875900560d1c1a480ba8057001c99b927b2c3a002c04780790eb20e944ef96b108c24abc3bb802b0d7a4894086833e8057001c30292ae801700d40054007800e263c3af927b085a001c01585e7001615ac2a187f9000a00dc0b88b51085a150c3fc927b000e00ac2f3800b006e05c42f58005102250c401782bf0e1900be370807924da1b1441089092179002e3708653001500ae27c800680231b84136824700170af404e4007a4f6002c00385430ff201e43a880a4801710b421d807900161d642e2400b800e10b421d85430ff249ec03c87510eee15ac3ae864f011a05c48fb811f0eee5d7c16580e109ed001e21d85430ff21d4417d4005800a1d44005802b000e004401780430a861ac2021d33700ba54542d3854303ba47da017c7510a86002c0158007000a00bc455898c805f150c015875126de0014003802f0bde206c00380050022239c99b402f8ea200142a190cb000e57dc1364011800a001c0158011005e615c23585430ea2432c7d394fd12ba277a017d84f30ae14843a88e728023615c0bb8005000e00ac00585430ea247dc230898c800b001c015800b00f2150c3a8801102ee010c02a804b23ee00143fc802f1456029637389f280ab010c0088177005601e42a18751266e15b40a887770eba193c07993c112c9012e0218011309e615c2908177000e00ac03c854324be606c1498405046e259401b97390eee27bc02d80552d160c1c45a81b4808700440bb854324f61bb4a4692690886010a017c02f0e8500460258011000b49ec003802b001601e42a18751265e04dc99b95150eee10f4002875d0d2e0142046c079265e4cdc3bb843d0eba00da025c011266e012c015801126621d7c2a1875126de08c42648173026601541d08067a0160c6c24c8ed6809700442a19269000e012c0e1405f826611da025c011000e00ac00580790a861d44a8a893f0ae6012c3bb92b700a1012e01595150022001c00580790a861d442b981ed0eee0234010805080231b9c00880070056002c2a187512a2a012c02f912d0caa2b2c2c1405f80565454008875f07424dd2025c02b00221d44079404380f21d7401585430b06160420297390a861d4402187d08023004402f80a4808f011c301401182fe01e4005961d0022077400f8057142a5d7a003c02b2a2a012c4ec92ad000d012e2a1843b26b601d2003c0070056545432386490a863fac375875f001601e43a886b92e7a05f402585eb0bde179c1be80b113ca13545278067019e02d402b812e816b01e401595150c92150c7f5973d0ea21ae40be804b0bde02c426a933681631bac00d89610eba23cc33087d680971d4401585431fd61ae40be95150dd601e4058857300961d7426a40b18ea200ac2a18feb0d7205f4a8a86492e7a054c02e80b4814b010c0a940518caa2634023c01f13e500ae39f802b302a00ac1ad835906ae002c03c85430ea2523499b856d008a1ddc301402b80560d641ad8047013e00dc26a88ab08620d5c00580790d7602e2023c02b06b60d6403c80472662054c51080db01ce4144a6487c8808f01041ac800b06ae01e4498826d00570d641ab800b00f20184058400b80560d641ad800b008e01440528037081a615c0a940518dc200ac39f86fd0d81011e3af800b00ba132402f805702a2250402883a1046204cc7fe90051eba17f476b400ba682002c01580470e7e150c1a286e1214a4cdc21e8975122d027636189910d8d002e023802b0992002c0a29331266e615c1ab8543087a015404e858306fe17ea005c02b06ae011c00d835b06b21cfc37080790bce1194338806b0c1e57e400580f191360c1a023c02b06b20d6c03c86e1008e1d7401b80fd080a0514c2b813726620d5c26480f1046202740998142828b150cb95876082871b841ee808da872273c04640fd80560d6403c86e1008e1d742a4404780561cfc02380fc826f10b499b4047b15a011a07ec02b06b20d6c07e84d504d903f601583590a9100ae01595150ca2191432986e100f24cdc07e817d02fe55b43ae803700b60c1c387889a81fb00ac2a193372a2a191403c875101fa001421e8759100500aea8a86530ca200ac322883d0dc201e42a18751008a019c3ae89651006017c0288057128258d43ca86bf0ebe04be2648231074204cc00090051ffa3b5c8048f5d052a138459e409d9a66042c6008ca7043e34ea015d5150c8a05f4019802b0062150c09780050b5a47dc3af809c825f1d7c00e8031005600cc09b89df0122527c1188751013a0e8409784c9026611e40e14137806600742a18043140103a6590822316b103766e38fa4800b05f406e80050a9e16040218a23006600748fb80e90ee21d443a68773240604dc42f84ff042e508c0da809c826f03a410b800501d21d44901873702fa00c42a791f70086288c2c0835b026e4d843bf937a826f1cdc3b88211072903a60be854f23ee00140218a230b02083c09b80e9265e079c3bd83e513d203043c140e9800a480c0be854f23ee)))) (q (q (ReplayFast.packedGroup 6 0xdbc15390a514ca1b5c3b7880f21be2b0423e8a5c808b1b6c00d810f00862aa4003891b0242011436986d71582299432280c700d2002c10881050742014c53e4045809e010c0038ab70036043cb7b87650cc6117453e8a65007a297200dc00700865bdc554804f00362b0436980970aa5006e3228007156e071400d804f2aa60a9c4c9404380861bf49f2804f02320d440038ab7038a018c199879b0755010e0218ab50bde1d440038ab70bae1d9402795db14ca01143958ac0808b17bc36f864508821f1c3c380272f02042c281823100bd010e0038ab70eca013c29d814b00862b0411f8a6506de048431e864d0cc629f2021c0430aaa19143c38027145d010e027814b000e2adc080896914fa221c1ab884b104e0da412a89f100862992003c045021e0094022810f000e2b043a78835157a013c3a5891b1552176c0238ac50ec61b3c3b787e500a2015cba7834d222a04ec352806a80af179c5548835157a5fac0df813f08922992028c83500970e840194047906a0114087800715821914023804b06ae0e7c019404b800e2b043a7974e808f0114087800715821b74322874f1236179c2a287cd00da179c13f975a808b001c5608835157a013c0228047027620bc40e881300962aa42ed95990d9e02dc562404b8746013c220852d158a5fe409f81bf30ee2992022c04f06a20e8c0038ac1106a2ad40a38dc72b3218440258aa90bd24ed402281bf1012292420c80bd07a5012e3678aad1589011e41a8abd009e179c0358419087611040858aa9135e04fc29485db09522994a0386d710d6541a022c835145e1ea4a7680752e85001e41a8abd009e001c55485db0da6011455a84211b8e09d2022c5e7000e2aa43698835157a176c027865700564d044bb812d0276218cad5957d025601ec99395990231001e02785e9000e151401281190ece0114398813f14c9011641a8934800f001c3398ac4800f013c3a58835028e1d8c366876f104e1f9455a81331b8e00cc11f81e5000e0e7c50b8a648087096452e403f8ede212c09991a314b900de135813f156900ce0ab823102660372017ca9502660fd2015caa915822b14017802b156900be5608747158a1b3455e8aa90bb61d8c3b788270c7e04fc51e83691066257a015c09708d9008660780ab16e90076013804080370954a7a40119eaa024a003c04f105e0462002c0172f32001403c801d000e25fc51b89d7132e59bc1a7822307a20d8c37382550eb9001e008801d0056139c4008007069201e42a1801b02ea172c359898b01e9006e2a185810c36186444d40078022007401584e7100200bc03c85430042001c01985810c36006c359403380f205d40b8803700361acc07a84690afd006e1f382b70035001e3738011005e00740158021000e139c40080e309a200cc03c953e806700ac0108171006e01e4375892b086a03ac18195150afa5582003c011005e0074015802109ce001c2a187510b0600cc20288ff124e11347f583728067150c008801d005600bc01080790ada16b43bb83072ee209b2010c0790a860084c2289df0eee54b2017c09f002200740158043000e1d44017803f006622cc493403f8dd6027c01580432ee200da017c011003a027c0158043000e00fc0174043813e008402d89de807f00cc08d89de805f027c008801d0056001c0e1803f006e00bc2028488805f004400e809f005600fc0038f99038500ae0038543003e00c401a965d06ba280439186970bce1ad200ec01100f2150c3a8802f003a007c0158a32803b00140228043013e00bc00380790a861d4401f84e700964cdc2d68047003a1bd4418404b813e139c01f87512e22016c46789652b1101162a187510651010e0178007000a01e42a187510f2a0c0c86590ad00864cdca4580610f9e19841cd951531760d82017c6ed005d010e0a885430ea2432c136801d8ea2150c002814f21960544011801c805f001c00285430ea21ddc37598450f9e15b200ec751006e0d840d3401b86ce163c1e34011af32001c00280790a860e7c11880112e8600741bb86e70036614c09484d3156200ba00ec01d003701e4373985304ae0752008d799026608c4002839f0a865fe47ea801100363e941a2804509a600bc0a080428037006c00f807900ba015c49882a100f21b9cc4180f0808b004400d9799046200141cf86e731060a8444d894f015e281a021ca0f17c900463a885432ff25e64002800700f20044015c5ef222100460998231073e134c017900912520244a2a88d2800f001400380110d1212ca008c079056249ec01584c90086004421d80790eb21b9c0038005073e10f421685430ea208c4099900b008a15ac7d2804b0e1a238c194802f0c9e062486589b91f8a04c401b404b8dce01e447f845d00a21d0a022c0790dce1d443be404380f21b9cc29402b800e00149ca401180224cdc01580072696239a008d3372c3a001c01582e7240e0174002949f24f608c49ca839f04fe054c228812702d200bc9378010805f0e7c1188017010e04cc804402b800e00149ca8005000e0a14957877724f64cdc015824b0f2a4204b0e827f00864294bf484cd005e1142021c24b09920152015c079255e1ddc93d9337000a001c14282ff060e420496a83fd0806037c91e939d020d001e93d80790a861d4400392af266e58743bb814f0056) (q (ReplayFast.packedGroup 6 0xc401a802f070a442c2c085832e7211c401f815911ea27e401c8e391c3603fc702403f8ea20c84017910b070a5ea2017c73b0ea225ec0ac97f725524ca2012c75f099200fc0e1802f008a2e4c0128d33004e34ec2e88c5b2f2a015c01e8047180204846a38d29069e01ba022d5a70006031c06589788087015c001402f805e2e4c65380251a6630040e180271a76338c0e2822313420f4402b80450f0900be0e1801d194e30041a8874b004a34cc0e1896f004e34ec2e8895b00ae351a012cc01005e2e4c10380271a76177401f8c5b069e010c0128d1d0dae44547ac813b268234a2021c03f18b6009c69d85dd005e2e4c3a58207052e347436b90cd069e2e4cb2c80d8807f00740e1402f805e010c01f81c28087010c0e1402f805e00ec0e1402f805e02b40e1402f93ea17a40e180a90392185402f4009801213243af8d8a80570094b3340098ebe00ac0048769102a195c2648dab1a1e321c11197b10cba207442283f507a244c498b81211b3e019c2c5402b80121da440a84c90ebe36ac68796d90446197442288a906ca0fd400c83d10f0a17cca4285890cf2001c017831319a5002640a8147099201a4422875f1b56343c50982230012321c1a78f591b920a8cb338611037e1e22004c81509920024acc95ab1b920fd420c842119a607ac0df83d11ada029cb298a152aba1de43ba877b0a0256dc3c18df9005501a640a8747103e2314396954680cf18f43208db080b71e142928782808f00f4aa64043803a000e00b80450076569c375839b00ce0484146808b0f0a2554030800300861cf42a7854d149e199a001c6eb2b4e00ec02280670f0a0e6c00b828d0242022c4aa8061041a620c02392a3027e016c3a792b708de0abc001854f02720b1c0ab405bab4e1d0402d836080cf0114a04405b82621602022c0790076569c01386eb008e0114020861b3106005c900828907de42bc89881210116226ca8982ff002e016a02fc89b2a2500ee00b86eb079a0a84c41805f0e2e1dfcb37803a80bf007490090af31060a8437580472b4e0a24a048121011600ea02ed3172e9e0ef4806405bac1e048412a94f907360004026805900b6310c6308083190d016e13c834f16425d9c58a405997a209e4579404d809a03a202ac6170f09013609080d504f2088c62740498b2a16246bb40438c3656c4c2f4011803a00f402b80110832005c90090af008601345a48b0300922bca026c043003a015c00b9201215e0174bca81210002009c008841900be00f40a3895104f209546368bd100fe54f2021c01d00ae005c90090af00ba5e54090808b004e0004c4180110832017c01e81470dc6010c026895104f2040c330814918da2f445bd8c87037a1b443b1813b01ad010e00b8b4916062d9456d8af30eae1d8c32086d1069e525c2ab82f28023017c00e80570dc61d3c336866513021cf4b50805b002203bc06f985f1b9a4a8c00b9201215e010a008c6e30cda260433292f5125601643a7873d00b65a8400e805700c2038403381d1039e0044012805480cf48041c14061ad4203d4487871906461e0a02fc6e30006017c47e871e80bf1d3c33686650e7a1fca02ec6e30d3e5e544dd405580ae009c01e874f0082152c7be931731464034bca83d10e1608341d680f507de59740e6829101ee005c90090af0066596caa68085001e25444ae80bf00a900f6371803d0bce0894c29403d80ae009c020801702c61d7cb2d963d2cce01744cb895912fe00f44a4405d8dc6017402f843500f9017e2a1802700825e542af805d0ebe620c237805f0de2259441c965d0ad619f4229405f8abe5e5402e8057004e010400b86e3266e0494223805f02e224ac333405fa66e0e6cbc282310266019a02ec5430e9e432c97a805b12324cda02ac01700a9016e02e965480af1bf4ae6404f89922c52021d45d03660062003c8370992001c021875f1b3230943738bad04be1b946ac8d9f009e30943738bad04be367c3bb932f2c2e4aba027c46d1aed010e26480070ebe010c6cc404b9b2625346804043a7da00de090868f16a5001e003875f1a65001e41b80270096010c3af88bf184a364c5d696671b3e3404368804f000e23740a38d77260a1f8c01b80511ab1014e368835105550146055957e809f009c6c98c2506ca35dc091927b04aa178c0a08a5080971d7c5164043827a1b8c02198750ebe04845a9839b00a631d2023c70b0e490116ad386e32b2660fc3924043ab4e1b8cb5089bb019900fe37e8076806f068c193402f879a59441ab83e50e6a4f34ba9402b86561af4c34401b906a369200cca95000f006c562801915821b3401f8007156e1d94027874b0bae21ec440802b006e2aa2015c02b000e006c07c402b809e1d2c00d8ac500322b043668007156e1d942eb876f10962af40158133005e135c1fc830f008a17bcb1d874b0ede1f940218a50808b013c3a5801b158a006456086cd000e2adc3b285d70ede212c017813307f20c3c01584d7157a1f9455a8dc70962010eabe825d04f9006600d802700862aa402585ef0031010e00d8ac5000e2adc2578027157a1744027874b0eca1b3c3b7884b09ae04cc118802f07420f444a39008807f013c3a5801b158a29943688007156e1d940138abd0ba200fa00dc01b021e001c02196f715522adc3b2804f0e96011481689750df6) (ReplayFast.packedGroup 6 0x1c0c38e4025804a44c49f683230d0e5322012c70331465e54012833307be44c41e88027000e1d949f686cb0db61b9c3af80050046020c00594a10c7e047485080728133428401540978aa61a3c027400b8992002a00bc4c9002d0136264804c80b3132402c402189920082048c4c901d10056264801480271324009400f8992003a047c4c911a502362648120811713244d2408989925ca2043c4c912850216264819a81071324b1e407f8992583a03ec4c918c101ee2648b9e80eb13246074073899233ba038c4c917e501ae2648be480bb13245e8405189922d62025c4c9195d01162648b7c8073132459e403789922b6a019c4c915e500ae2648b208013132458140058992343c2648033000a0f948988121003a002c3478b64800b132400280271b5500162648815190e00146c597b1104a1f8c509897d0066088c0048bc10b3602140158d6c80131324002861d0012002c0228032800b13246439799130600142648815178200f4264834f0016066c017825f2bca1ca4b338823116e01c432f4033899200cc01c8daa806713246698815044600cc6c597931bce207c00388450c2220b2019c4c9128600dc01984c90446177440a82cd010a00f450940378992205466983511286002c01b8bc10072260c0174039899200e466940378992334c01b8dab00735e642648835000e20540768d8a806f1324005861d000a0022019c0051781006e264801d0335006633f805501e9002e0198039003230c40a08d0b043a002c1188973006e006cad5807303ca1d9470181bf000e5fe40ab401b8016369401c801918620504685821d00362eec09f807e806f002c01c8019186205046858ccf006e0bb43cc8006801700cc01c801918620504685821d294220d4005800708221d942eb8073199d00ce01c839f003230c40a08d0b043a012c1e8929f1b4a08c44b980331c82021403a404b986200e400c8c831fe6207c4228d0b043a0fd201cc05d130a012c01c8d671b4a176c6858c31294201446d88763027e20045dd899b010a20cc0b0405180ba012c6d280391a16528409f930d155a06b41e880070eca3ae2025cd8500ba00e4028804b131226ac30880790be201aa025cd8500a230c40a58d0b00ba369411180391ace176c6e49599037e333c02585f10c222ab41db900c80a330c40a580391ace01746d285db1a162eec0d695ab00a1017601c9799186220d40038083199e361429d814b1ace17543b2805d08ba36c44c4807d2d3601ea02ec1ad049a12c201cca3f061a017401c4075827e2eea02ec5e9044a01d201ccc311a163694b1b80070eca261401c8d85029602145dd86ed00ba0f3429d8a3f31060a84062889b1b621c6c381812106aa19043268c82810b006c31a96488073261400387652c6e30c468585ef027e4cbc5dd8039027608a202ec0071862333c4c280371bce0172041cc3101da3612039c74b244256ac1e881e503d606fc31a9445177501763d58d84807336945dd81ad0bde342c4c2963b00371db44f5957d0fc21f8c87f884906d203941fc400b958205043b6800b0bd6006c01c8ccf1a1608740258bbb13d607ac3f087e3056900e600381412f1e0874685401b8c3a006a005c61d00362b040038083199e050400580390bda2eec685821d13d60174039400b9582001c0418ccf1b0a05043658d67035a262400583cd057e092412a8369104a221407d84e900e60bd40e040839b0a1efc68540818e9623c203fcd8506ca30c203ed1310f0a1e0c09085f30dde166203dc3e5190501de03b81051f163ada03bc1091175017628f8638801b003402e4075801a26da037c00d018101b6006983280d700343db4069801a161a033c00d12ad018600692c080bf00341dc404b801a576a024c00d2259011e00692b6808300343be403f801a1d0a01bc98518625e3c667402f8daa4fba003c0270ebe001c2648d00800f001c2648d92800f001c02b8007099200fc6619631117e599c6cf803b175a1b4402040078992001cb338d991b3e22fc3668eb907a244c401b400789923664264803f1986001c01740418f2e012a003c6db000e18943468120805f30946bb8041175a08fc396802e808328b4062403f807e1324612403f86a200fc12a9193104a22b426496310446154c1b1800707a21e1498685f31b3e18ac36686cf0da2165c0248d991ab22eb41c68018807f132402083512c6200fc11185531b320d8c36683d1261a367a020c4c9013200feb1888bf2d1e048402b8d9f0c82014c0208003175900e60068088805f001c024841f11dd00a633b809a801b00343644017abe62c0a006c00d00521d341cd874f04d2008c72a400d933a1cec3a6800d06460c84ba9400d8e9e00a48f0826922165d5471498a1001a36fc0408dbc801b00a4885975523c238a400b81770e9e09a43a6800d1c72008e264824c801b1ce400691f7004a1d3c13480231cbe12547304023a21662843a78080802f1d3c134874d074226a450c8e3f005e00e2006c023001a04543b8899d00c10036006874d00521d3c1348a1913520e841268039002e045c71f802f832e3a0200bc7370ee20d2cba58016801b0034014877123661d3c3a6875104d20e6c8858e55314209342ad89f6801b1cec017968b0ee21ce40068716805f00a4af393c9064200a43a787510e720a3c145836b003e))) (q (ReplayFast.packedGroup 5 0x1d7c007401184d242bc00a802305e1003e0008003003a09a43c283d1004e021c00d801506e20262006c71f0002000c7be83490c2a19fc02a889a8003000401d86e70e2e1c2438f82a1113500060128031001a1d040158027106e004413480010d961b9400b875f000a008c007807f0ec60a0c01940178f2609a490090af011a002c011868f01163d9a000c0312dd60094006874100561c7c0088269004a009c885875f00460e6c7fe804d0001003e5ce8269000a008c1cd807f0ec63d9c4a8801700410036b758031106e0094007828d063e0044134801f0e2e5a8438f834b235e045408b8029008e50dc9008067012619543af8951007e0034a8a857b007a06ec342807705ca023a014c837001e00441348031004a0a343af8023073640bc0148000803f004441b800f004a1de4b1689250072007c38a98a2803f1de40078837124a0094008962d00720c7c1e187770e3a1dfc197400f805a5bac0188837004a009c1478011003e1e04955878507a20fa401a871f1c52480413490af12a25284042800e806b20dc013801104d200c401296eb051e1b2c38a9201215e60f401a401f802209a401880252dd60a3c0168027106e007c1e883e90efe1c7438b91e11c521b2c90090af12a200d6a50800e803f1e0c00f87790081007e01a801f0786017c47540418e3e00441348031004a5bac1478837006a024c013877b069646bc08a84ff173a184490080070bc642bc00089510eca0234011801700b100c641b802507d600741f283572b6e1e0c0f4806f0ef21dec92e80410062010c87b80d100da16fc03240439dc20fac1f2805b106e56dc0f480f5022200d404984ff022a0d5c1ca857d0942129492f404187ca20dcadb81e9003a009418f955d262e00e201ec041007a0f242dd80388067025400b8032807b0fa4077893d148500e60e8908b026a00e201dc98f00760f343ac40038ebe000a01cd0fd007d00ae024828c8013097c8c98823103a230440983510165000e01287050056010c001839b004a023401380010072002c0a380590e960de400286cd0d1e002201cc13f005700ac1bc800280570094046802b00b20282015c025000a000c015927b007a0b72015c74b004a02343208027028e00ac0278053006d00ae012808d0d1e00440054003804a0234001803900fa030c0128704800700ac02b8003002100ae012808d00165284369805100e6002412e805d00d601c43b3882a8013009c0278009005602446dd405180161b4c012808d2942009c04190ff0d1e014402785db0f69020e0058025011a020c04dc68f0065020e0058025011a1a3c8c9804e80e7009c03f4025804a) (q (ReplayFast.packedGroup 3 0x18cca9386ef095e018c009401180060a6a007c0010029000e0008003003a1d7c0088027001e051c41b800100060094046800b0036008c04b809a802701ec025800900e900460008003069201e43ac8112801f20dc09f875f00020034003802500160234347804f038a004a006c001000600342f38913001e628c0088349079e018200ac01d00050046a8993170002000c00698a31226003c06f88370bce18543bf94d9113a0574a86400d8c220004001800d0dca1b6c3bb8785135e16e49b68068801f18541f58018801b184400080030c2a1c7c7be8103001a007423f8333261e009c0a383eb0f0a0fb471480110702) (ReplayFast.packedGroup 2 0xebe000c41b800d000e1d940008025004e0234002800f001652843668011002a002405180450ba200bc04087331082544c00980d32b964272004c837000a003c0058011002a0024012808d0d1e00da00ac00d000e009c06485d10022000441b8089001e001400586cd2942009404686410006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41214 : (runProg 6 (evenMask 217) (s41214,get4 s41214 0) p41214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h78 h84 h90 h96 h104 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7418 u104 104),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),Z4540,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5361 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),Z6110,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z165,Z3710,Z165,Z165⟩,⟨Z942,Z4814,Z942,Z942⟩,⟨(R u52 Z1826 52),Z5495,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2658,(R (R Z6554 u28 28) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z3918,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,(R Z5097 u84 84),Z1125,Z1125⟩,⟨Z1975,(R Z5630 u96 96),Z1975,Z1975⟩,⟨(R u120 Z2855 120),(R Z6829 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z540,Z4316,Z540,Z540⟩,⟨Z1372,(R Z5241 u96 96),Z1372,Z1372⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5774,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7004 u104 104),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3566,Z7490,(R u65 Z23 65)⟩,⟨(R u14 Z773 14),Z4628,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1729,(R Z5392 u90 90),Z1729,Z1729⟩,⟨Z2461,(R Z6194 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z983 52),Z4845,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5526,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u52 Z2692 52) u56 56),Z6715,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4128 u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),(R (R Z5125 u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5665,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2937 57),(R Z6865 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z574,Z4382,Z574,Z574⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5270,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2267 u43 43),Z5838,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3353,Z7069,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5425,Z1755,Z1755⟩,⟨(R u57 Z2518 57),(R Z6311 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3801,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,Z4892,Z1064,Z1064⟩,⟨Z1902,Z5562,Z1902,Z1902⟩,⟨(R Z2766 u125 125),Z6755,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4170 u84 84),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1205 u56 56),(R Z5150 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2105 u43 43),Z5696,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4431 u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1490,Z5308,Z1490,Z1490⟩,⟨Z2336,Z5977,Z2336,Z2336⟩,⟨Z3422,Z7182,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R Z7754 u28 28) u104 104),(R u65 Z71 65)⟩,⟨Z887,Z4772,Z887,Z887⟩,⟨(R u107 Z1793 107),Z5462,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2596,(R Z6386 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,(R Z5594 u96 96),Z1931,Z1931⟩,⟨(R u126 Z2807 126),Z6793,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z499,(R (R Z4262 u90 90) u96 96),Z499,Z499⟩,⟨(R Z1282 u90 90),(R Z5183 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2157,Z5736,Z2157,Z2157⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),Z6939,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4485,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1579 u63 63),(R Z5335 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6038,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3454,Z7326,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R Z7447 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4562,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5367 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2434 107),Z6122,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z185,Z3725,Z185,Z185⟩,⟨(R Z964 u84 84),Z4824,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1830 52),(R Z5509 u96 96),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6586 u108 108),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3987 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,(R Z5105 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z5639 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6841 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z550,Z4329,Z550,Z550⟩,⟨Z1379,Z5250,Z1379,Z1379⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨Z3317,(R Z7043 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7506,(R u65 Z27 65)⟩,⟨Z791,Z4636,Z791,Z791⟩,⟨Z1738,(R Z5398 u90 90),Z1738,Z1738⟩,⟨(R Z2475 u64 64),(R Z6218 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z3759,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1030,Z4857,Z1030,Z1030⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨Z2729,Z6724,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4140 u84 84) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5131 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨(R u57 Z2942 57),Z6886,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z580,Z4400,Z580,Z580⟩,⟨(R Z1469 u30 30),Z5275,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2306,Z5845,Z2306,Z2306⟩,⟨Z3372,Z7075,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7594 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4716,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5433 u96 96),Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z6330 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3809,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,(R Z5058 u84 84),Z1074,Z1074⟩,⟨Z1911,Z5568,Z1911,Z1911⟩,⟨(R Z2771 u125 125),Z6766,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4184 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u120 Z1224 120),(R Z5155 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),Z5710,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6918,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z638,(R Z4444 u96 96),Z638,Z638⟩,⟨(R Z1498 u125 125),(R Z5319 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z5994,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,(R Z7217 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R Z7772 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4786 u90 90) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1802 107),Z5468,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2610 u116 116),(R Z6411 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,(R (R Z5080 u84 84) u90 90),Z1104,Z1104⟩,⟨Z1943,(R Z5602 u96 96),Z1943,Z1943⟩,⟨(R u126 Z2815 126),Z6803,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4276 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5195 u90 90) u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2171,Z5743,Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z6953,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4490,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u127 Z1595 127),(R (R Z5341 u90 90) u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),Z6054,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,(R Z7355 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7458,(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z4567,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5374 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6142,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3732,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z969,(R Z4832 u96 96),Z969,Z969⟩,⟨(R u52 Z1834 52),(R Z5515 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2674 52),(R Z6634 u104 104),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4010,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5110 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5653,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),Z6849,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z557,Z4348,Z557,Z557⟩,⟨(R Z1390 u123 123),Z5254,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2257,Z5819,Z2257,Z2257⟩,⟨Z3322,Z7055,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7525 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4654,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1743,(R Z5406 u90 90),Z1743,Z1743⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6262,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨Z1044,Z4863,Z1044,Z1044⟩,⟨Z1885,Z5543,Z1885,Z1885⟩,⟨Z2743,Z6735,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z427 65),(R Z4150 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5136 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),Z5683,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2946 57),Z6890,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z589,Z4414,Z589,Z589⟩,⟨Z1474,Z5293,Z1474,Z1474⟩,⟨Z2318,Z5858,Z2318,Z2318⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7648 u28 28) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z4755 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5444,Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6350,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3823,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1079,(R Z5063 u84 84),Z1079,Z1079⟩,⟨Z1921,Z5579,Z1921,Z1921⟩,⟨(R u62 Z2781 62),(R Z6775 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z481,Z4232,Z481,Z481⟩,⟨(R u57 Z1242 57),(R Z5168 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6923,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4452 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1553,(R Z5325 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6006,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3437,Z7294,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R Z7799 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4793 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,Z5482,Z1818,Z1818⟩,⟨(R u52 Z2618 52),Z6466,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,(R (R Z5084 u84 84) u90 90),Z1110,Z1110⟩,⟨Z1957,(R Z5609 u96 96),Z1957,Z1957⟩,⟨(R (R Z2847 u56 56) u63 63),Z6809,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4284 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R Z5202 u90 90),Z1358,Z1358⟩,⟨(R Z2186 u108 108),Z5762,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3204 126),Z6976,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4496,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R Z5346 u90 90) u96 96),Z1614,Z1614⟩,⟨(R Z2396 u78 78),Z6074,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3489,(R Z7359 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z7474 u104 104),(R u65 Z19 65)⟩,⟨Z758,Z4582,Z758,Z758⟩,⟨Z1712,(R Z5378 u90 90),Z1712,Z1712⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6174,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3738,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4839,Z976,Z976⟩,⟨(R u52 Z1838 52),Z5521,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2681 52),(R Z6678 u104 104),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z386 u104 104),Z4032,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1146 7),(R (R Z5117 u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5658,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6858 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4370 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5262,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2261,Z5826,Z2261,Z2261⟩,⟨Z3337,Z7061,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3606,Z7572,Z35⟩,⟨Z811,Z4675,Z811,Z811⟩,⟨Z1750,(R Z5418 u96 96),Z1750,Z1750⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6294,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3782,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1053,Z4883,Z1053,Z1053⟩,⟨Z1895,Z5547,Z1895,Z1895⟩,⟨Z2757,(R Z6743 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z436,(R Z4162 u84 84),Z436,Z436⟩,⟨Z1193,(R Z5143 u84 84),Z1193,Z1193⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4424 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1481,Z5299,Z1481,Z1481⟩,⟨Z2325,Z5962,Z2325,Z2325⟩,⟨Z3388,(R Z7154 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7741 u28 28),(R u65 Z67 65)⟩,⟨Z875,(R Z4762 u84 84),Z875,Z875⟩,⟨Z1788,Z5449,Z1788,Z1788⟩,⟨(R u52 Z2573 52),Z6370,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5069 u84 84),Z1088,Z1088⟩,⟨Z1925,(R Z5590 u96 96),Z1925,Z1925⟩,⟨(R Z2795 u56 56),Z6785,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R Z490 u90 90),Z4248,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5176 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,Z5730,Z2147,Z2147⟩,⟨Z3071,Z6933,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z653 14),Z4472,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1558,(R Z5330 u90 90),Z1558,Z1558⟩,⟨(R u62 Z2360 62),Z6029,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z7300,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z161,Z3696,(R Z7814 u108 108),Z161⟩,⟨Z926,Z4803,Z926,Z926⟩,⟨Z1822,Z5489,Z1822,Z1822⟩,⟨Z2632,(R Z6538 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z3877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R Z5091 u84 84),Z1119,Z1119⟩,⟨(R Z1971 u104 104),(R Z5613 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2851 u63 63),Z6818,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z531,(R Z4296 u90 90),Z531,Z531⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2228 107),Z5768,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),(R Z6995 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4524,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6090,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,(R (R Z7388 u104 104) u108 108),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7444 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4548,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R Z5363 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2429,Z6111,Z2429,Z2429⟩⟩,⟨⟨Z166,Z3712,Z166,Z166⟩,⟨Z943,Z4816,Z943,Z943⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z6555 u28 28) u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,(R Z5100 u84 84),Z1126,Z1126⟩,⟨(R Z1976 u104 104),(R Z5633 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6830,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z546,(R Z4320 u96 96),Z546,Z546⟩,⟨Z1373,(R Z5245 u96 96),Z1373,Z1373⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5775,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7022 u104 104),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7491 u28 28),(R u65 Z24 65)⟩,⟨(R u14 Z774 14),Z4630,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1734,(R Z5393 u90 90),Z1734,Z1734⟩,⟨Z2463,Z6202,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z986 52),Z4847,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5527,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2719,Z6716,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z396 1),(R Z4131 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z5127 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5666,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),(R (R Z6874 u104 104) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z575,Z4384,Z575,Z575⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨Z2268,Z5839,Z2268,Z2268⟩,⟨Z3355,Z7070,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5429,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6314,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3805,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1070,Z4896,Z1070,Z1070⟩,⟨Z1903,Z5564,Z1903,Z1903⟩,⟨(R Z2767 u125 125),Z6757,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4171 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1206 u56 56),(R Z5151 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5698,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6900,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4432 u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1495 u125 125),(R Z5313 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨Z3424,(R Z7184 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4778,Z897,Z897⟩,⟨(R u107 Z1796 107),Z5465,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2605,Z6390,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u30 30),(R (R Z5076 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1934,(R Z5596 u96 96),Z1934,Z1934⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6795,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z514,(R (R Z4264 u90 90) u96 96),Z514,Z514⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5185 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6940,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4487,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1591,(R Z5336 u90 90),Z1591,Z1591⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6042,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3456,(R Z7328 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R (R Z7449 u28 28) u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4564,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5368 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2435 127),(R Z6130 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3727,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R Z4826 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,(R Z5510 u96 96),Z1831,Z1831⟩,⟨(R u52 Z2668 52),(R Z6610 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3988 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5107 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z5641 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z6843 u28 28) u104 104),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z551,Z4332,Z551,Z551⟩,⟨Z1381,Z5251,Z1381,Z1381⟩,⟨Z2254,Z5784,Z2254,Z2254⟩,⟨Z3318,Z7047,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7512 u28 28),(R u65 Z28 65)⟩,⟨Z802,Z4641,Z802,Z802⟩,⟨Z1739,(R Z5401 u90 90),Z1739,Z1739⟩,⟨(R Z2477 u64 64),Z6234,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3760,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1032,Z4860,Z1032,Z1032⟩,⟨Z1874,Z5535,Z1874,Z1874⟩,⟨Z2735,Z6731,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),(R Z4142 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5132 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,Z5680,Z2045,Z2045⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z583,Z4403,Z583,Z583⟩,⟨(R Z1470 u30 30),Z5287,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z5848,Z2310,Z2310⟩,⟨Z3373,Z7076,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4751 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R Z5436 u96 96),Z1760,Z1760⟩,⟨(R u121 Z2544 121),(R Z6334 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3816,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1075,(R Z5059 u84 84),Z1075,Z1075⟩,⟨Z1914,Z5570,Z1914,Z1914⟩,⟨Z2772,(R Z6769 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z459 14),Z4196,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5165 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5711,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6919,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z641,(R Z4448 u96 96),Z641,Z641⟩,⟨(R Z1499 u125 125),(R Z5320 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z5998,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R (R Z7253 u28 28) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3675,(R Z7778 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u84 84),(R Z4787 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),Z5469,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2611,(R Z6430 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R (R Z5081 u84 84) u90 90),Z1105,Z1105⟩,⟨Z1945,(R Z5603 u96 96),Z1945,Z1945⟩,⟨(R u126 Z2816 126),Z6806,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4281 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,(R Z5196 u90 90),Z1341,Z1341⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨(R u62 Z3182 62),(R Z6955 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4491,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u127 Z1597 127),(R (R Z5342 u90 90) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2386 126),(R Z6062 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7461,(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z4568,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5375 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2440 107),Z6146,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3733,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z971,(R Z4833 u96 96),Z971,Z971⟩,⟨(R u52 Z1835 52),(R Z5516 u96 96),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2675 52),(R Z6638 u108 108),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4012,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5111 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5655,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),Z6850,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z559,Z4352,Z559,Z559⟩,⟨(R Z1391 u123 123),Z5256,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2258,Z5821,Z2258,Z2258⟩,⟨Z3326,Z7056,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R (R Z7526 u28 28) u104 104),(R u65 Z32 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4655,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1744,(R Z5408 u90 90),Z1744,Z1744⟩,⟨(R (R Z2503 u108 108) u128 128),Z6266,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨Z1046,Z4864,Z1046,Z1046⟩,⟨Z1888,Z5544,Z1888,Z1888⟩,⟨Z2744,(R Z6738 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z428 65),(R Z4152 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5138 u84 84),Z1182,Z1182⟩,⟨(R Z2054 u56 56),Z5685,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6891 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z593,Z4416,Z593,Z593⟩,⟨Z1475,Z5294,Z1475,Z1475⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨Z3384,(R Z7131 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7663 u108 108),(R u65 Z64 65)⟩,⟨Z859,(R Z4756 u84 84),Z859,Z859⟩,⟨Z1764,Z5446,Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6354,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5066 u84 84),Z1082,Z1082⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨(R u62 Z2789 62),Z6779,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4235,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u57 Z1245 57),(R Z5170 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z5725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4456 u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1554,(R (R Z5327 u90 90) u96 96),Z1554,Z1554⟩,⟨(R u62 Z2354 62),(R Z6010 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z7295,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7803 u104 104),Z141⟩,⟨Z917,(R Z4794 u90 90),Z917,Z917⟩,⟨Z1819,Z5483,Z1819,Z1819⟩,⟨(R u52 Z2619 52),(R Z6474 u104 104),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3874,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,(R (R Z5086 u84 84) u90 90),Z1113,Z1113⟩,⟨Z1959,(R Z5610 u96 96),Z1959,Z1959⟩,⟨(R Z2848 u56 56),Z6811,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z525,(R Z4288 u90 90),Z525,Z525⟩,⟨Z1359,(R Z5204 u90 90),Z1359,Z1359⟩,⟨Z2187,Z5763,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6992 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4506,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5350 u90 90) u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,⟨Z3491,(R Z7379 u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R Z7475 u108 108),(R u65 Z20 65)⟩,⟨(R u14 Z762 14),Z4583,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1723,(R Z5380 u90 90),Z1723,Z1723⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6178,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z977 52),Z4842,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1848,Z5522,Z1848,Z1848⟩,⟨(R u52 Z2682 52),(R Z6686 u104 104),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,⟨(R u7 Z1148 7),(R (R Z5120 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5659,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6859 u108 108),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4372 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5263,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2262,Z5828,Z2262,Z2262⟩,⟨Z3341,Z7062,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R Z7578 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z5419,Z1752,Z1752⟩,⟨Z2507,Z6298,Z2507,Z2507⟩⟩,⟨⟨Z296,Z3783,Z296,Z296⟩,⟨Z1054,Z4884,Z1054,Z1054⟩,⟨Z1897,Z5549,Z1897,Z1897⟩,⟨Z2758,(R Z6744 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z440,(R Z4164 u84 84),Z440,Z440⟩,⟨Z1196,(R Z5144 u84 84),Z1196,Z1196⟩,⟨(R u57 Z2089 57),Z5691,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4428 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1484,Z5301,Z1484,Z1484⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨Z3390,(R Z7158 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨Z877,(R Z4763 u84 84),Z877,Z877⟩,⟨(R Z1789 u43 43),Z5452,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u52 Z2576 52),Z6374,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3835,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1089,(R Z5071 u84 84),Z1089,Z1089⟩,⟨Z1927,(R Z5591 u96 96),Z1927,Z1927⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6786,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4256 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u121 Z1277 121),(R Z5178 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z5732,Z2149,Z2149⟩,⟨(R u52 Z3079 52),Z6934,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u14 Z654 14),Z4473,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1564,(R Z5332 u90 90),Z1564,Z1564⟩,⟨(R u62 Z2362 62),Z6030,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,Z7301,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z162,Z3706,(R (R Z7823 u104 104) u108 108),Z162⟩,⟨Z935,Z4806,Z935,Z935⟩,⟨Z1823,Z5490,Z1823,Z1823⟩,⟨Z2651,(R Z6542 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R Z5092 u84 84),Z1121,Z1121⟩,⟨(R Z1972 u104 104),(R Z5615 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2852 120),(R Z6819 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4300 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1365 u28 28),Z5220,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2230 107),Z5769,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4532,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5356 u90 90),Z1659,Z1659⟩,⟨(R Z2425 u63 63),Z6098,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3503,Z7398,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R Z7445 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4558,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5365 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2430 127),Z6114,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z178,Z3713,Z178,Z178⟩,⟨Z958,Z4820,Z958,Z958⟩,⟨(R u52 Z1828 52),Z5501,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6574,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3985 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,(R (R Z5102 u84 84) u96 96),Z1127,Z1127⟩,⟨Z1977,(R Z5636 u96 96),Z1977,Z1977⟩,⟨(R u120 Z2857 120),Z6832,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z547,Z4322,Z547,Z547⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5777,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7023 u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R Z7496 u104 104),(R u65 Z25 65)⟩,⟨Z777,Z4631,Z777,Z777⟩,⟨Z1735,(R Z5395 u90 90),Z1735,Z1735⟩,⟨Z2465,Z6206,Z2465,Z2465⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z989 52),Z4849,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5528,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2725,(R Z6721 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5128 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5667,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z577,Z4392,Z577,Z577⟩,⟨Z1461,Z5272,Z1461,Z1461⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3357,(R Z7072 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7592 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4701,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5431 u96 96),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6318,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z4899,Z1072,Z1072⟩,⟨Z1905,Z5566,Z1905,Z1905⟩,⟨(R Z2769 u125 125),(R Z6760 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z456,(R Z4172 u84 84),Z456,Z456⟩,⟨(R Z1207 u56 56),(R Z5152 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2115 121),Z5700,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6901,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4440 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1496 u125 125),(R (R Z5314 u90 90) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),Z5982,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R Z7192 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4782,Z909,Z909⟩,⟨Z1797,Z5466,Z1797,Z1797⟩,⟨(R Z2607 u116 116),Z6398,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1102 u30 30),(R (R Z5077 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1937,(R Z5598 u96 96),Z1937,Z1937⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6796 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4266 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5188 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2161,Z5739,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6942 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4488,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u127 Z1592 127),(R Z5338 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),Z6046,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R Z7333 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R Z7450 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),Z4565,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5369 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2437 127),Z6134,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z189,Z3729,Z189,Z189⟩,⟨(R Z967 u84 84),(R Z4827 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u52 Z1832 52),(R Z5511 u96 96),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2669 52),(R Z6614 u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3997 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5108 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z5645 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2862 127),(R (R Z6844 u28 28) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z553,Z4340,Z553,Z553⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨Z2255,Z5817,Z2255,Z2255⟩,⟨Z3319,(R Z7049 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7516,(R u65 Z29 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4644,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1740,(R Z5403 u90 90),Z1740,Z1740⟩,⟨(R Z2478 u64 64),Z6238,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1038,Z4861,Z1038,Z1038⟩,⟨Z1877,Z5536,Z1877,Z1877⟩,⟨Z2740,Z6732,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z422 65),(R Z4144 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5133 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2051 u56 56),Z5681,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z584,Z4404,Z584,Z584⟩,⟨(R Z1471 u30 30),Z5290,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2313,Z5853,Z2313,Z2313⟩,⟨Z3375,(R Z7078 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7637,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R Z4752 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5437 u96 96),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6338,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3818,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R (R Z5060 u84 84) u96 96),Z1076,Z1076⟩,⟨Z1919,Z5572,Z1919,Z1919⟩,⟨(R u62 Z2777 62),Z6770,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z464,(R Z4204 u96 96),Z464,Z464⟩,⟨Z1235,(R Z5166 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5712,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R Z4450 u96 96),Z644,Z644⟩,⟨(R u126 Z1535 126),(R Z5321 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),Z6001,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,(R Z7279 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,(R Z7782 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4791 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5471,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2612 u116 116),(R Z6434 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R (R Z5082 u84 84) u90 90),Z1107,Z1107⟩,⟨Z1949,(R Z5604 u96 96),Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z6807,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z520,(R Z4282 u90 90),Z520,Z520⟩,⟨Z1352,(R Z5197 u90 90),Z1352,Z1352⟩,⟨(R Z2183 u108 108),Z5748,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z3191 62),(R Z6961 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨(R u127 Z1598 127),(R (R Z5344 u90 90) u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2388 126),Z6066,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,(R (R Z7357 u28 28) u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R Z7469 u104 104),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z4571,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5376 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2441 127),(R Z6150 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z973,(R Z4836 u96 96),Z973,Z973⟩,⟨Z1836,(R Z5517 u96 96),Z1836,Z1836⟩,⟨(R u52 Z2676 52),(R Z6654 u104 104),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4021,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5113 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5656,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2908 120),(R Z6852 u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z561,Z4356,Z561,Z561⟩,⟨(R Z1393 u123 123),Z5258,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2259,Z5823,Z2259,Z2259⟩,⟨Z3327,(R Z7058 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R Z7528 u28 28),(R u65 Z33 65)⟩,⟨(R Z809 u96 96),Z4666,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1746,(R Z5410 u90 90),Z1746,Z1746⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6274 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z292,Z3778,Z292,Z292⟩,⟨Z1049,Z4866,Z1049,Z1049⟩,⟨Z1893,Z5545,Z1893,Z1893⟩,⟨Z2745,Z6741,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z430 65),(R Z4160 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1183,(R Z5141 u84 84),Z1183,Z1183⟩,⟨(R Z2055 u56 56),Z5687,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4421 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨Z2320,Z5954,Z2320,Z2320⟩,⟨Z3385,(R (R Z7132 u28 28) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨Z864,(R Z4758 u84 84),Z864,Z864⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨Z2556,(R Z6362 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),Z3825,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1083,(R Z5067 u84 84),Z1083,Z1083⟩,⟨Z1923,(R Z5587 u96 96),Z1923,Z1923⟩,⟨(R u62 Z2790 62),Z6780,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4236,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5172 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5726,Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6928 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4462 u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1555,(R Z5328 u90 90),Z1555,Z1555⟩,⟨(R u62 Z2356 62),(R Z6014 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R Z7297 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z153,Z3692,(R Z7804 u108 108),Z153⟩,⟨Z922,(R Z4795 u90 90),Z922,Z922⟩,⟨Z1820,Z5486,Z1820,Z1820⟩,⟨(R u52 Z2620 52),(R Z6478 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5088 u84 84),Z1114,Z1114⟩,⟨Z1960,(R Z5611 u96 96),Z1960,Z1960⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6813 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4292 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1360,(R Z5206 u90 90),Z1360,Z1360⟩,⟨(R Z2188 u108 108),Z5764,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3206 126),(R Z6993 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4508,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5352 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z6082 u104 104),Z2403,Z2403⟩,⟨Z3498,(R Z7383 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7476,(R u65 Z21 65)⟩,⟨(R u14 Z770 14),Z4584,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1724,(R Z5390 u90 90),Z1724,Z1724⟩,⟨Z2454,Z6182,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z980 52),Z4843,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5524,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2686 52),(R Z6690 u108 108),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4124 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R (R Z5121 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5661,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6863,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),Z4376,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5264,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z5830,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3351,(R Z7064 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4680,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z5421,Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6302,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1056,Z4887,Z1056,Z1056⟩,⟨Z1898,Z5559,Z1898,Z1898⟩,⟨Z2761,Z6749,Z2761,Z2761⟩⟩,⟨⟨(R u14 Z446 14),(R Z4168 u84 84),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1199,(R Z5146 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2100 57),Z5693,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),(R Z6896 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4429 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨Z2332,Z5970,Z2332,Z2332⟩,⟨Z3413,(R Z7159 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R (R Z7743 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z879,(R Z4766 u84 84),Z879,Z879⟩,⟨(R Z1790 u43 43),Z5457,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2579,Z6378,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z319 71),Z3837,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1092,(R (R Z5073 u84 84) u90 90),Z1092,Z1092⟩,⟨Z1928,(R Z5592 u96 96),Z1928,Z1928⟩,⟨(R u126 Z2803 126),(R Z6788 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4258 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u121 Z1279 121),(R Z5179 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5733,Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4475,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1574,(R Z5333 u90 90),Z1574,Z1574⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6031,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3451,(R Z7303 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z163,Z3707,(R (R Z7833 u104 104) u108 108),Z163⟩,⟨Z938,Z4811,Z938,Z938⟩,⟨(R u52 Z1824 52),Z5492,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2652,(R Z6546 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R Z5095 u84 84),Z1123,Z1123⟩,⟨(R Z1973 u104 104),(R Z5625 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6820,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4306 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1369,Z5233,Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z5770,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z6997 u28 28) u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4535,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6102,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3505,(R Z7401 u28 28),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7446 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z4560,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5366 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6118,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨Z180,Z3715,Z180,Z180⟩,⟨Z961,Z4821,Z961,Z961⟩,⟨Z1829,Z5504,Z1829,Z1829⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6582 u104 104),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3986 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R Z5103 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R Z5638 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2858 120),(R Z6840 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z548,Z4328,Z548,Z548⟩,⟨Z1378,Z5248,Z1378,Z1378⟩,⟨(R (R u107 Z2241 107) u123 123),Z5779,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7038,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,Z7498,(R u65 Z26 65)⟩,⟨Z783,Z4632,Z783,Z783⟩,⟨Z1736,(R Z5397 u90 90),Z1736,Z1736⟩,⟨Z2472,(R Z6214 u104 104),Z2472,Z2472⟩⟩,⟨⟨Z247,Z3757,Z247,Z247⟩,⟨Z1023,Z4852,Z1023,Z1023⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5530,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2726,Z6722,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5130 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,Z5668,Z2032,Z2032⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z578,Z4396,Z578,Z578⟩,⟨Z1464,Z5273,Z1464,Z1464⟩,⟨Z2304,Z5843,Z2304,Z2304⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7593 u28 28) u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5432 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6326,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3808,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R (R Z5057 u84 84) u90 90),Z1073,Z1073⟩,⟨Z1908,Z5567,Z1908,Z1908⟩,⟨(R Z2770 u125 125),Z6764,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4176 u84 84),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u120 Z1212 120),(R Z5153 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z5703,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z625,(R Z4441 u96 96),Z625,Z625⟩,⟨(R Z1497 u125 125),(R Z5315 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R Z5990 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,(R Z7198 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4785 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5467,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2608 u116 116),(R Z6410 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R (R Z5078 u84 84) u90 90),Z1103,Z1103⟩,⟨Z1940,(R Z5600 u96 96),Z1940,Z1940⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6801 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4274 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1312 u28 28),(R Z5193 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2162,Z5741,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4489,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u127 Z1594 127),(R (R Z5340 u90 90) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),Z6050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,(R Z7353 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R Z7452 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),Z4566,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5371 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2438 107),Z6138,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3730,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R Z4828 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,(R Z5513 u96 96),Z1833,Z1833⟩,⟨(R u52 Z2670 52),Z6630,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z5109 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5648 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),Z6848,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z555,Z4344,Z555,Z555⟩,⟨(R Z1389 u123 123),Z5253,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2256,Z5818,Z2256,Z2256⟩,⟨Z3321,Z7054,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7524 u28 28),(R u65 Z30 65)⟩,⟨(R Z806 u78 78),Z4652,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1741,(R Z5404 u90 90),Z1741,Z1741⟩,⟨(R Z2480 u64 64),(R Z6254 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨Z1041,Z4862,Z1041,Z1041⟩,⟨Z1879,Z5540,Z1879,Z1879⟩,⟨Z2741,Z6733,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5134 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z5682,Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z586,Z4408,Z586,Z586⟩,⟨(R Z1472 u30 30),Z5292,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,Z5855,Z2316,Z2316⟩,⟨Z3380,(R Z7091 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7645 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4754 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z5441 u96 96),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6346,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3822,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,(R Z5062 u84 84),Z1077,Z1077⟩,⟨Z1920,Z5575,Z1920,Z1920⟩,⟨(R u62 Z2780 62),Z6772,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z470,Z4224,Z470,Z470⟩,⟨(R u57 Z1239 57),(R Z5167 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5713,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4451 u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5322 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2348,Z6002,Z2348,Z2348⟩,⟨Z3434,Z7293,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R Z7798 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u90 90),(R Z4792 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨Z2613,(R Z6454 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5083 u84 84) u90 90),Z1108,Z1108⟩,⟨Z1950,(R Z5606 u96 96),Z1950,Z1950⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z522,(R Z4283 u90 90),Z522,Z522⟩,⟨Z1353,(R Z5201 u90 90),Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z5761,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6972 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4494,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),(R (R Z5345 u90 90) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2391 126),Z6070,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,(R (R Z7358 u28 28) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R Z7470 u108 108),(R u1 Z18 1)⟩,⟨Z754,Z4581,Z754,Z754⟩,⟨Z1706,(R Z5377 u90 90),Z1706,Z1706⟩,⟨(R u127 Z2443 127),(R Z6154 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z974 52),Z4838,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 Z1837 52),(R Z5519 u96 96),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2680 52),(R (R Z6674 u104 104) u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4022,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R (R Z5115 u84 84) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5657,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6856,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z564,Z4364,Z564,Z564⟩,⟨Z1430,Z5261,Z1430,Z1430⟩,⟨Z2260,Z5824,Z2260,Z2260⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7568 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4668,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1749,(R Z5413 u90 90),Z1749,Z1749⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6278 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R Z294 u78 78),Z3780,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1051,Z4881,Z1051,Z1051⟩,⟨Z1894,Z5546,Z1894,Z1894⟩,⟨Z2748,Z6742,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z431 65),(R Z4161 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1187,(R Z5142 u84 84),Z1187,Z1187⟩,⟨(R Z2056 u56 56),Z5688,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4422 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1479,Z5298,Z1479,Z1479⟩,⟨Z2323,Z5958,Z2323,Z2323⟩,⟨Z3386,(R (R Z7133 u28 28) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R (R Z7737 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z869,(R Z4761 u84 84),Z869,Z869⟩,⟨(R Z1787 u43 43),Z5448,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,(R Z6363 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1086,(R Z5068 u84 84),Z1086,Z1086⟩,⟨Z1924,(R Z5588 u96 96),Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z6783 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4240,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u121 Z1274 121),(R Z5173 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z5728,Z2140,Z2140⟩,⟨(R u57 Z3033 57),Z6932,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,(R Z4464 u96 96),Z651,Z651⟩,⟨Z1556,(R Z5329 u90 90),Z1556,Z1556⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6018,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3446,Z7298,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z158,Z3694,(R (R Z7808 u104 104) u108 108),Z158⟩,⟨Z924,(R Z4797 u90 90),Z924,Z924⟩,⟨(R u52 Z1821 52),Z5488,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2623 52),(R Z6534 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1116,(R Z5090 u84 84),Z1116,Z1116⟩,⟨Z1968,(R Z5612 u96 96),Z1968,Z1968⟩,⟨(R (R Z2850 u56 56) u63 63),Z6815,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4295 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1363 u28 28),Z5216,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),Z5766,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),(R Z6994 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4516,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5353 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2405,(R Z6086 u108 108),Z2405,Z2405⟩,⟨Z3500,(R Z7384 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R Z7479 u104 104) u108 108),(R u65 Z22 65)⟩,⟨(R u14 Z771 14),Z4624,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1726,(R Z5391 u90 90),Z1726,Z1726⟩,⟨Z2459,Z6186,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3750,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,Z4844,Z982,Z982⟩,⟨(R (R Z1866 u104 104) u108 108),Z5525,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R u52 Z2689 52) u56 56),Z6713,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4126 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6864 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z573,Z4380,Z573,Z573⟩,⟨(R (R Z1445 u84 84) u96 96),Z5266,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2266 u43 43),Z5833,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3352,Z7068,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5424,Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z6310 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1058,Z4889,Z1058,Z1058⟩,⟨Z1899,Z5561,Z1899,Z1899⟩,⟨Z2764,(R Z6754 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z447 14),(R Z4169 u84 84),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1203,(R Z5149 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2102 57),Z5694,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),(R Z6897 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4430 u96 96),Z599,Z599⟩,⟨Z1487,Z5305,Z1487,Z1487⟩,⟨Z2334,Z5974,Z2334,Z2334⟩,⟨Z3418,(R Z7178 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R (R Z7749 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z882,(R Z4768 u90 90),Z882,Z882⟩,⟨(R Z1791 u43 43),Z5458,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2585,(R Z6382 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z320 71),Z3841,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1095,(R (R Z5074 u84 84) u90 90),Z1095,Z1095⟩,⟨Z1930,(R Z5593 u96 96),Z1930,Z1930⟩,⟨(R u126 Z2806 126),(R Z6789 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,(R Z4260 u90 90),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5181 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z5734,Z2154,Z2154⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),Z6937,(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4484,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1578 u63 63),(R Z5334 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2365 62),Z6034,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z164,Z3708,(R Z7837 u108 108),Z164⟩,⟨Z940,(R Z4813 u96 96),Z940,Z940⟩,⟨Z1825,Z5494,Z1825,Z1825⟩,⟨Z2655,(R (R Z6550 u28 28) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R Z5096 u84 84),Z1124,Z1124⟩,⟨(R Z1974 u104 104),(R Z5626 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2854 120),Z6822,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4308 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1370,(R Z5235 u96 96),Z1370,Z1370⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5772,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u127 Z3257 127),Z7003,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4536,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5358 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6106,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3506,(R Z7413 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41214 ok41214)
