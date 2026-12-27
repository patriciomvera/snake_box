import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s33998 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 7379562415175108132908) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1103496269055787046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1712305) (lf 7010483408616565243930) (lf 1712305) (lf 1712305))) (node (node (lf 918813498284261508) (lf 981884783653765174) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132681310224) (lf 9371972910223507357750) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 7010456377123196321800) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529086) (lf 7453250305681208459296) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282175639) (lf 15301927012) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956063) (lf 9372062992111659581512) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 909801897425715208) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 7453250308979743342630) (lf 3309861) (lf 3309861))) (node (node (lf 123705863905425) (lf 864785690750451752) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7674701295563557027852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 8781560002974881234992) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 109961363914763) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 139649520484396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301387) (lf 134703329247300) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 7010510430214329516058) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1105978) (lf 1302673) (lf 1302673)) (node (lf 417829) (lf 1008918473160097850) (lf 417829) (lf 417829)) (node (lf 14698569923) (lf 828752500516749320) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 882793493800976416) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107389979) (lf 1026943867054456839) (lf 6107389979) (lf 6107389979)) (node (lf 140200551833759) (lf 9372062994310682837068) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 6493947545257412608012) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 7305793449980110340134) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1144014369366392872) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1103475377260806166) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 7305604289999667413014) (lf 1892581) (lf 1892581)) (node (lf 3162463) (lf 936857586492899398) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 1105960) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 1116992771199549494) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 1103503967784779846) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 909828290133966874) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 12886040640) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 7527172407557188288576) (lf 135802102669479) (lf 135802102669479)) (node (lf 189122443157576) (lf 7305676339897124077576) (lf 189122443157576) (lf 189122443157576)) (node (lf 3211529) (lf 7010528450110397169700) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 123155503644712) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8412724223781565628506) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 6125057699778824273932) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 936849888971980842) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 981896874993221672) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 134700509888538) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 6494019608349008805910) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 7674737351848366751806) (lf 3424615) (lf 3424615)))) (node (node (node (lf 900803498022609030) (lf 11543085067) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040468655) (lf 9150503894947532996662) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 7453115184498247565320) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 8781559990880253329434) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 1026930675263766600) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 9150566950839874437184) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 936849886690279432) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 1071957877390688292) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 13423018056) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 1103469878763061256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 7674611223571009454092) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 101166881636400) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 1144039658134208552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 134702523777060) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 855766398478565398) (lf 17114718415) (lf 17114718415)) (node (lf 3375481) (lf 1071967769371279434) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 7527172396562072010796) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 134701583630378) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 1026920777309929483) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 900825483422728250) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 693629115311538184) (lf 15101206733) (lf 15101206733)) (node (lf 140204310388959) (lf 7453277327278972731424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929289) (lf 15435874315) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705583) (lf 126457528238156) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756454942) (lf 999873890375893000) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 7453277330577507614758) (lf 3260711) (lf 3260711))) (node (node (lf 1008894837821472912) (lf 981879282806915112) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1459221259950293061) (lf 134702523580428) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 13208400242012120989734) (lf 7674737324360576057356) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244369) (lf 891817192172601406) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 136349643497592) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511147) (lf 9371927868729675431980) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 16443179096) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 6494019610548032061466) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 123154362794042) (lf 1433739) (lf 1433739)) (node (lf 11437260579116744491030) (lf 15033172026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14161600663) (lf 7674584199774221926408) (lf 14161600663) (lf 14161600663)) (node (lf 3162371) (lf 7674755349754201849888) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 1035953267681312868) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287591070) (lf 136354072559706) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587295) (lf 7305604284502109274124) (lf 17114587295) (lf 17114587295)) (node (lf 3260721) (lf 7674737338654227218470) (lf 3260721) (lf 3260721))) (node (node (lf 15235080355) (lf 475176) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 1103490770423824406) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892553) (lf 7453205264187376533526) (lf 1892553) (lf 1892553)) (node (lf 3318163) (lf 111063023157322) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 123154362794024) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 8043645207327418089526) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 134704133767248) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 7453340374375221149722) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957257) (lf 1026926277217255488) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 112163071557696) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905947) (lf 8191120055436793167880) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1026915283241828396) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 9150621008329054142554) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942032) (lf 7305649320498383061004) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 882798991359115306) (lf 3506491) (lf 3506491))) (node (node (lf 1026915284114751620) (lf 14630469672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 134702523744288) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 765694405930991638) (lf 1957999) (lf 1957999)) (node (lf 3195245) (lf 8191264200311683235902) (lf 3195245) (lf 3195245)))) (node (node (node (lf 352267) (lf 1026915279751708683) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412365) (lf 5903633718300100444168) (lf 53331750412365) (lf 53331750412365)) (node (lf 893021) (lf 6125057710773940551712) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 13690830855) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 9372062987713613070400) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 7305766411889671651336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 7305793448880598712356) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 14630977626) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 7305703363693911605260) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 7453340386469849055280) (lf 3211591) (lf 3211591))) (node (node (lf 819750800901554310) (lf 7084369473998944649260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 1103492970386636836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911023) (lf 7453376400973216923670) (lf 16040911023) (lf 16040911023)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 9328607239) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 8043699245025388494892) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140365) (lf 1103489672657010736) (lf 51132727140365) (lf 51132727140365)) (node (lf 811059) (lf 6493992588950267789338) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 1144014369366392843) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1116998268757737530) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027399313) (lf 6493974564656153624584) (lf 14027399313) (lf 14027399313)) (node (lf 1153061708849987774) (lf 909828290536620064) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 828750302635278472) (lf 16644137080) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96111964126363120197550110) (lf 8486484170782192386124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 6493929530858903093260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453030032) (lf 1144008871808172072) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342661) (lf 1103492968776024076) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 909804096448970764) (lf 16040911047) (lf 16040911047)) (node (lf 3211609) (lf 1071961177267748926) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221798021) (lf 100064886702120) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 9372062976718496792620) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 134702925807678) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 765696604954247194) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 136347495383047) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503480342) (lf 17046683706) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577519767) (lf 7231871349203642138632) (lf 16577519767) (lf 16577519767)) (node (lf 3252619) (lf 936836689329520672) (lf 3252619) (lf 3252619))) (node (node (lf 270363) (lf 1117019160754192486) (lf 270363) (lf 270363)) (node (lf 35738356162593) (lf 136354475212896) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 6272613637970259607564) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 8781559997477323096102) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 139646432919592) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 1103472078994309146) (lf 13490512067) (lf 13490512067)) (node (lf 136354878750920) (lf 828752501456273430) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490145) (lf 999913478834339920) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188989886728839174) (lf 126452897726504) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 134706147213400) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7305793443383040573466) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 1116998269764829248) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 123158187999296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 7305703361494888349704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 7453277329477995986980) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1144014371111813174) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 9150621011627589025888) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564843680) (lf 8781388846397831544844) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277119) (lf 936842186887659562) (lf 3277119) (lf 3277119))) (node (node (lf 30239724216359) (lf 16643981352) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 1103492970118201376) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648386740299874350) (lf 7305703369191469744150) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3309935) (lf 7674737355146901635140) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 100064886734902) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8265123229802647207990) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 7231799291609604079624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 738678305724858400) (lf 2105533) (lf 2105533))) (node (node (lf 1237015) (lf 1117004866834595916) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 119860189937736) (lf 12953559213) (lf 12953559213)) (node (lf 761947) (lf 7305793433487435923464) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 891802892078989348) (lf 3391773) (lf 3391773))) (node (node (lf 6509830175) (lf 16644243576) (lf 6509830175) (lf 6509830175)) (node (lf 14161584323) (lf 1103490769484300296) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 855785093665898508) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 7674728336952530599984) (lf 3342663) (lf 3342663))) (node (node (lf 8486322024707295297670) (lf 8412535047308448284716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1103512761596231716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105583) (lf 909809594007109654) (lf 2105583) (lf 2105583)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 94568200896523) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 123156845821996) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 134701986283568) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007267) (lf 7453223280784909303834) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 105562444922938) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 1026930672914726970) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 7674566185375712411656) (lf 6107586627) (lf 6107586627)) (node (lf 17249067233) (lf 855771896036704288) (lf 17249067233) (lf 17249067233))) (node (node (lf 828750302635278472) (lf 1026940568519524363) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200686117047) (lf 9150593979034708475980) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 5903651734897633214476) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 12214255656) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1103512759985618956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 1071933684510818316) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 107764488273988) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 105557411561483) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 12214288438) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1103503967650562116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 7453277323980437848090) (lf 8523800679) (lf 8523800679))) (node (node (lf 7600842271574581133446) (lf 918839886428602432) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 1144034160575987770) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254024700054) (lf 747672310840082440) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251))) (node (node (lf 270349) (lf 109961363914792) (lf 270349) (lf 270349)) (node (lf 1441187619047604256) (lf 139653278580836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600517664) (lf 7305631306099873546252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359031) (lf 7453277332776530870314) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 1103486372645683226) (lf 15503843527) (lf 15503843527)) (node (lf 15973761226) (lf 828753600967917590) (lf 15973761226) (lf 15973761226)) (node (lf 3457381) (lf 7305793463174249873470) (lf 3457381) (lf 3457381)))) (node (node (node (lf 684626317392527492) (lf 94567328596012) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600047) (lf 8043699250522946633782) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 6051162634893771505672) (lf 16040730831) (lf 16040730831)) (node (lf 25233924184) (lf 891797394520850458) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184567) (lf 139650862661696) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 855785093397463048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 882806693040783396) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 139648178307130) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 134701181263908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 7453232280287582666764) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 882806693846089776) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 1117012562409111592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 1103512761327796256) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958095) (lf 909828289865531414) (lf 1958095) (lf 1958095)) (node (lf 3391859) (lf 999906875724726340) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9887797121270329483274) (lf 900819985864507403) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416572945) (lf 9371927874227233570870) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632368042000) (lf 8191029983444245594120) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753864720572) (lf 7305658338692754096160) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1252030385236402182) (lf 15033171975) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 35738356244511) (lf 136352864600136) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 7674737322161552801800) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 936838888352776228) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910169) (lf 1144034162321113178) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235342531) (lf 1103512759717183496) (lf 15235342531) (lf 15235342531)) (node (lf 15369789605) (lf 936849886958714892) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 891809489148756016) (lf 3244363) (lf 3244363))) (node (node (lf 26940786647049) (lf 11543199788) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 1103486373450989606) (lf 13758980291) (lf 13758980291)) (node (lf 17248936113) (lf 1071939182068957206) (lf 17248936113) (lf 17248936113)) (lf 3441021))))) (node (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 134701315194918) (lf 1679437) (lf 1679437)) (node (lf 140753461969072) (lf 7231844337501482516506) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7527046280383705464964) (lf 1008906378532012043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 9150620988537844842550) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206735) (lf 7305604282303086018568) (lf 15101206735) (lf 15101206735)) (node (lf 14093884496544902398014) (lf 765699903489130528) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282159251) (lf 15301640203) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 119860458373196) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 8191264170624869285896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 765703202024013862) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454617) (lf 900814488306286632) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505183301) (lf 738667312957390860) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 855760900920426508) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 936845485422542896) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 1245319) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 8412697176895033917484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 134703463465030) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 7305658335394219212826) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 475147) (lf 1433745) (lf 1433745)) (node (lf 20669939748) (lf 1026932871938015290) (lf 20669939748) (lf 20669939748)) (node (lf 14698569875) (lf 7231862342004387381256) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 7453376406470775062560) (lf 2105569) (lf 2105569))) (node (node (lf 10404369013426501148682) (lf 1026943869403299936) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 864796144030826654) (lf 123159932829786) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 828747003226963980) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 7453367402570055188518) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 105557411708968) (lf 15235063971) (lf 15235063971)) (node (lf 43435608825923) (lf 1103478675795738646) (lf 43435608825923) (lf 43435608825923)) (node (lf 16711999717) (lf 7453178242589612261398) (lf 16711999717) (lf 16711999717)) (node (lf 3211615) (lf 108863999901766) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 327691) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 1144014369366425654) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 1103512763877933126) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 101165405241370) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 189124053827673) (lf 7453250292487068925960) (lf 189124053827673) (lf 189124053827673)) (node (lf 3227913) (lf 7305676355290286866468) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 125354526933032) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 9150593986731289870426) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490593) (lf 6272631652368769122316) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 7453340383171314171946) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 1008918473160097832) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1103472079396962336) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 7010528442413815775254) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 891817185730150462) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 11543863340) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 9371864823832450269238) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 7674476113383164837896) (lf 16040714439) (lf 16040714439)) (node (lf 1007707) (lf 936833390794637338) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 1035937874518523976) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475160) (lf 9150593972437638709312) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867162) (lf 101164197281800) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 7305766427282834440228) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1117002668952191048) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1103472077786349576) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 765688908372852748) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 999900284157935664) (lf 3227973) (lf 3227973))) (node (node (lf 100617059360931) (lf 1117019159478976552) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455598217) (lf 1103486373316771876) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 8191210135125922136086) (lf 17114718383) (lf 17114718383)) (node (lf 3408249) (lf 999913472794493008) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 109962706092076) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 1103512761998884906) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 720660608680460314) (lf 974899) (lf 974899))) (node (node (lf 139271) (lf 1026920779927552054) (lf 139271) (lf 139271)) (node (lf 12953460909) (lf 12885426234) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 6051252706886319079432) (lf 14027432081) (lf 14027432081)) (node (lf 140203773386943) (lf 792721501253402656) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715631349911) (lf 15436177510) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705567) (lf 136353133035596) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357932668928030) (lf 1071931485487562760) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 792724799788285990) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079192) (lf 1008900880973791272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 112713432342723) (lf 101164466003980) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040911075) (lf 891789697939456012) (lf 16040911075) (lf 16040911075)) (node (lf 3293521) (lf 909831590682116158) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 94560953106443) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 134705074077790) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108019663920054450) (lf 7010528444612839030810) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 125351036928011) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 15301640250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 738665111585325064) (lf 16577716423) (lf 16577716423)) (node (lf 3187075) (lf 909815091565248544) (lf 3187075) (lf 3187075))) (node (node (lf 119857371897994) (lf 1035953267949748324) (lf 119857371897994) (lf 119857371897994)) (node (lf 9371810785588483047582) (lf 139652607492186) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 7453178237092054122508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 891803991590617126) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 119852807700520) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1103496267982045206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 720658409657204758) (lf 2040037) (lf 2040037)) (node (lf 3342687) (lf 999910180299456586) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1188972292932182022) (lf 125353386082344) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 4228259887) (lf 8412580088802280210486) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1103503968455868496) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 7674701303260138422298) (lf 2023655) (lf 2023655))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 8043699256020504772672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 828759097586614280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 100065759150134) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 9371981937213971415130) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714698912) (lf 7453223273088327909388) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522875) (lf 891806190613872682) (lf 3522875) (lf 3522875))) (node (node (lf 125355399856260) (lf 15033172008) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 1103486373048336416) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 8191120063133374562326) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309933) (lf 8781560010671462629438) (lf 3309933) (lf 3309933)))) (node (node (node (lf 614411) (lf 1116987274648551468) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 6272568599774962565128) (lf 53331750412361) (lf 53331750412361)) (node (lf 208915397443676) (lf 6272631663363885400096) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013756563) (lf 13690830859) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 112163608428616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 7453340364479616499720) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 15033630816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 134702523547656) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 7453277316283856453644) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 855780692129726512) (lf 3227975) (lf 3227975))) (node (node (lf 1035923583015338118) (lf 7527091331768779194412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1103496268921569316) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7674737329858134196246) (lf 17114718415) (lf 17114718415)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 1138695) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1103490772168654896) (lf 59928820162573) (lf 59928820162573)) (node (lf 679987) (lf 828752501724708890) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 1144014370239397942) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 1144019866924613690) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 828750301493461000) (lf 15101206673) (lf 15101206673)) (node (lf 1153061708313116862) (lf 936849888300892192) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 87971199107208) (lf 17046757502) (lf 87971199107208) (lf 87971199107208)) (node (lf 96114251527134608588390430) (lf 9150566957436944203852) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 7305586270103599759372) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 100059450884136) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1103496267310956556) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 8781559983183671934988) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 891820490707484740) (lf 3277145) (lf 3277145)))) (node (node (node (lf 882795696314450053) (lf 9060171816) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915728511141) (lf 864791188308705334) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989769924) (lf 1103490773510832196) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523817079) (lf 828759098794573850) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 136348502523962) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 1026940568519524410) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104774) (lf 7305658325498614562824) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260675) (lf 6272640672762163413028) (lf 3260675) (lf 3260675))) (node (node (lf 2214813709) (lf 1144050654123114616) (lf 2214813709) (lf 2214813709)) (node (lf 1441187619047604256) (lf 139653010145376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 828750301761896460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 936839987864404006) (lf 3473717) (lf 3473717))) (node (node (lf 2751766563) (lf 918839882200645672) (lf 2751766563) (lf 2751766563)) (node (lf 13893181639) (lf 1103473178505953306) (lf 13893181639) (lf 13893181639)) (node (lf 16040878283) (lf 7305649325995941199894) (lf 16040878283) (lf 16040878283)) (node (lf 3514795) (lf 1071971072872398928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083120300038) (lf 136348502523944) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 9150485880549023481910) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 5534653800828964536328) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 7674728324857902694426) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 1116998270033264704) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 125357211287616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 7453277314084833198088) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 7674638258362913259556) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 105563317338170) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 9372063005305799114848) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214430625952) (lf 6272640659568023879692) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3350935) (lf 999892582073565226) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 17046683688) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095304) (lf 1103496268653133856) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13503584176538181550126) (lf 7453277321781414592534) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342703) (lf 891820484265033796) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1663115) (lf 864791188308672523) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 8412697182392592056374) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396576851988690042896) (lf 7453160220494521352200) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 6272640670563140157472) (lf 2007261) (lf 2007261))) (node (node (lf 1252030385236402182) (lf 14630838362) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12886450348) (lf 123158724870216) (lf 12886450348) (lf 12886450348)) (node (lf 6510321741) (lf 7674728314962298044424) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 7674755351953225105444) (lf 3440925) (lf 3440925))) (node (node (lf 6509830161) (lf 17046896766) (lf 6509830161) (lf 6509830161)) (node (lf 15235326147) (lf 1103492968507588616) (lf 15235326147) (lf 15235326147)) (node (lf 13134568224772871192612) (lf 882806691430170636) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457353) (lf 882802289893998640) (lf 3457353) (lf 3457353))) (node (node (lf 26940786663461) (lf 9150404810258172526636) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 1103478676869480486) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958097) (lf 8781559988681230073878) (lf 1958097) (lf 1958097)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 10201686074) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 1103503966308384816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007251) (lf 738675007189975066) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 112159246352442) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1117002666804314170) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 720650713075810312) (lf 1794259) (lf 1794259)) (node (lf 17249067201) (lf 7305793446681575456800) (lf 17249067201) (lf 17249067201))) (node (node (lf 101165808427144) (lf 1117012563684425818) (lf 101165808427144) (lf 101165808427144)) (node (lf 140200686117039) (lf 9150611993433217990732) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 6051225687487578062860) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 1071957877524906022) (lf 3326251) (lf 3326251))) (node (node (lf 3422871587) (lf 981884780365135912) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 1103466581167652886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 6051225692985136201750) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 999906881764573252) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 105562444922920) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 981884780365168694) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989720716) (lf 1103492972668338246) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800631) (lf 792718202718519322) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 12885426183) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1144039658134208570) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830006422) (lf 6494019600652427411464) (lf 135254830006422) (lf 135254830006422)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))) (node (node (lf 761889) (lf 112160387203112) (lf 761889) (lf 761889)) (node (lf 175926222913568) (lf 136354877866086) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600452128) (lf 7453205258689818394636) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408183) (lf 7674638261661448142890) (lf 3408183) (lf 3408183))) (node (node (lf 6778331173) (lf 1144019866924613672) (lf 6778331173) (lf 6778331173)) (node (lf 8486430125394151096454) (lf 1103490770692259866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973761194) (lf 7305658333195195957270) (lf 15973761194) (lf 15973761194)) (node (lf 3539301) (lf 7674728344649111994430) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7379382255801213173892) (lf 864785690750451723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702699) (lf 8265060179407863906358) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 6272523563778688778248) (lf 13893198023) (lf 13893198023)) (node (lf 16712130745) (lf 7674755346455666966554) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456905) (lf 13422911560) (lf 11879456905) (lf 11879456905)) (node (lf 136901614297241) (lf 8265123235300205346880) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066955) (lf 882806691161735176) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 909828290805055524) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 12886147136) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 1103458883646619656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876195) (lf 7674593209172499939340) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 891813893100847152) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 1144034160575987752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1103473179177041956) (lf 14027399367) (lf 14027399367)) (node (lf 1958063) (lf 936849887629803542) (lf 1958063) (lf 1958063)) (node (lf 3424627) (lf 1071964470836396100) (lf 3424627) (lf 3424627)))) (node (node (node (lf 112711552868493) (lf 12214919222) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 8412724203990356328502) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 5903651732698609958920) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089087) (lf 7453232291282698944544) (lf 2089087) (lf 2089087))) (node (node (lf 100615582834835) (lf 15033491552) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956091) (lf 139651399532616) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 891787498916200456) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 999889283538681892) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954585) (lf 1117015863091724384) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 1103464381473275916) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 101164465717260) (lf 15369543845) (lf 15369543845)) (node (lf 3293515) (lf 7674755358550294872112) (lf 3293515) (lf 3293515))) (node (node (lf 1333091880732508196) (lf 1026915279751823404) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698520779) (lf 1103489671985922086) (lf 14698520779) (lf 14698520779)) (node (lf 16040730801) (lf 6125039693076896153626) (lf 16040730801) (lf 16040730801)) (lf 3473789))))) (node (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 8043645201829859950636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 134702523826218) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 7305631313796454940698) (lf 1007735) (lf 1007735))) (node (node (lf 918828891648401546) (lf 1008906381418037302) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702701) (lf 9371981917422762115126) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 7453178234893030866952) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544365527102) (lf 828759099197227040) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282224791) (lf 15301959780) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 123158993305676) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 8781559980984648679432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 828759099599880230) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 918828887084204072) (lf 123708011454609) (lf 123708011454609)) (node (lf 1459208065542299714) (lf 1103473177566429196) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 13208400242012121219110) (lf 7674728317161321299980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 999895880608448560) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 1245195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 8486484153190006341676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849541) (lf 134703731900490) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 7453232287984164061210) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1138746) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 1117004865827602490) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 7305649318299359805448) (lf 14967005383) (lf 14967005383)) (node (lf 2105537) (lf 7674737335355692335136) (lf 2105537) (lf 2105537))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019871287656622) (lf 125358956118106) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612367) (lf 7010456379322219577356) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 7674728331454972461094) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 109955995090984) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1103486372377247766) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023753) (lf 693636811892932630) (lf 15504023753) (lf 15504023753)) (node (lf 3244383) (lf 1071965575314260038) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1630343) (lf 1138728) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1103496271471706186) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 7231979445490303877146) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731785) (lf 981890281211904064) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 9150485886046581620800) (lf 105015642841255) (lf 105015642841255)) (node (lf 189124053770312) (lf 7674611221371986198536) (lf 189124053770312) (lf 189124053770312)) (node (lf 3260681) (lf 7453250307880231714852) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 11543969836) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 8486529214475047567450) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 828752500785184780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391803) (lf 855777393594843178) (lf 3391803) (lf 3391803))) (node (node (lf 94569074278532) (lf 1026932871938015272) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1103473178908606496) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 7453250300183650320406) (lf 7315497005) (lf 7315497005)) (node (lf 3539303) (lf 7674755366246876266558) (lf 3539303) (lf 3539303)))) (node (node (node (lf 106507) (lf 981879282806915079) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 630578720528236552) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 999883785980543002) (lf 1007675) (lf 1007675))) (node (node (lf 7674638256168252833928) (lf 1117002667811340360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261784) (lf 9150611986836148224064) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 1071957875511640072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 7453340379872779288612) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 13691453516) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1103473177297993736) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 828759097855049740) (lf 15504007331) (lf 15504007331)) (node (lf 3293509) (lf 1071957878195994672) (lf 3293509) (lf 3293509))) (node (node (lf 127005875298467) (lf 1144050653250650152) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 1103489671851704356) (lf 13490495625) (lf 13490495625)) (node (lf 17114718439) (lf 7305793441184017317910) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 1071971067906162768) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 10201653259) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 8412616112101741101100) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 134702523875376) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007715) (lf 6125057707475405668378) (lf 1007715) (lf 1007715))) (node (node (lf 253969) (lf 1116992772206690358) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 981890277923356730) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 6125039683181291503624) (lf 15101206729) (lf 15101206729)) (node (lf 1153061708850118878) (lf 882806692772347936) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 101715094462601) (lf 16644104312) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672815) (lf 139651667968076) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357382577569822) (lf 5682272791614206427148) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408169) (lf 855785095410728998) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880453079184) (lf 1026915279751708712) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1103489670241091596) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007367) (lf 8191246158425383026700) (lf 15504007367) (lf 15504007367)) (node (lf 3342673) (lf 936853188446388286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 94567328481320) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 9150611975841031946284) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 134706147819630) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 7305676349792728727578) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 125353654517818) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 15435874362) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 6272640657369000624136) (lf 14966907031) (lf 14966907031)) (node (lf 3195139) (lf 8191264183819008819232) (lf 3195139) (lf 3195139))) (node (node (lf 119857170497674) (lf 1117018060974129252) (lf 119857170497674) (lf 119857170497674)) (node (lf 1144019320927797406) (lf 125359358771296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 7674539165976971395084) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7674755353052736733222) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 125351036928040) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 134700241453078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876169) (lf 6272631657866327261206) (lf 1876169) (lf 1876169)) (node (lf 3408225) (lf 1071967774337515594) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989885118226438) (lf 125351036780555) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449485359) (lf 9150449851752004452406) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1103512764549021776) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 855768597501820954) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 1035933476472012864) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 9150503900445091135552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 7010555456314998652936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 7231916400593078714404) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 864791194214334518) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 9372063002007264231514) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 7674584201973245181964) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211583) (lf 7674755355251759988778) (lf 3211583) (lf 3211583))) (node (node (lf 125355869642884) (lf 15301640232) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 1103489671583268896) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 828759098526138390) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162479) (lf 936853182003937342) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 136351656640566) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 6493929528659879837704) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 6493992592248802672672) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 13691347020) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 8412634141893413404744) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 7674701293364533772296) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 882795692824231972) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 15302066276) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1103486371437723656) (lf 13356277955) (lf 13356277955)) (node (lf 1603340847750594628) (lf 7674638245168773726220) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260743) (lf 7305793455477668479024) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 134701180977188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773452495) (lf 891795195497594902) (lf 140203773452495) (lf 140203773452495)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 10201653288) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9371864818334892130348) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 1103492971191943216) (lf 59928551661581) (lf 59928551661581)) (node (lf 13651140118577370775602) (lf 7010501423015074758682) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 385035) (lf 105562176487482) (lf 385035) (lf 385035)) (node (lf 450611) (lf 918844280247222330) (lf 450611) (lf 450611)) (node (lf 8265082710607389065360) (lf 7231844327605877866504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249067257) (lf 101165807894560) (lf 17249067257) (lf 17249067257))) (node (node (lf 101165808427158) (lf 17046683659) (lf 101165808427158) (lf 101165808427158)) (node (lf 106115691372719) (lf 9371927886321861476428) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 7453160222693544607756) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 864791188308672552) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649893058) (lf 134699570364428) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 936825694213242892) (lf 16577781959) (lf 16577781959)) (node (lf 3342681) (lf 909834889216999492) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1105927) (lf 9328607272) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 900819985864540214) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1103496271069052996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 7010555466210603302938) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 139646432919563) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 1035947767908483130) (lf 101717107957927) (lf 101717107957927)) (node (lf 122059885166742) (lf 7453232278088559411208) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293443) (lf 6494001601647080685604) (lf 3293443) (lf 3293443))) (node (node (lf 221197) (lf 94568200896552) (lf 221197) (lf 221197)) (node (lf 175926223028272) (lf 126459138850916) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 999890383050309670) (lf 3506485) (lf 3506485))) (node (node (lf 6778298403) (lf 12885426216) (lf 6778298403) (lf 6778298403)) (node (lf 15503794375) (lf 1103478676064174106) (lf 15503794375) (lf 15503794375)) (node (lf 16040878251) (lf 7453223278585886048278) (lf 16040878251) (lf 16040878251)) (node (lf 3391845) (lf 122058139484248) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187370117) (lf 136348770959400) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243495) (lf 9371846809433940754486) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 5682227753418909384712) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 7453376403172240179226) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 1144019866924613643) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 126456722931776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 7674638242969750470664) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 792723700276658212) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 109961363914810) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 9371981942711529554020) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 1071950177185234986) (lf 3375425) (lf 3375425))) (node (node (lf 30239724199971) (lf 1026940568519524392) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614661) (lf 134700912541728) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958119) (lf 7674638250666331865110) (lf 1958119) (lf 1958119)) (node (lf 3482023) (lf 8191246189211708604484) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 864791193341919286) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 8486484158687564480566) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292496) (lf 7674521149379438624776) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007229) (lf 6494001599448057430048) (lf 2007229) (lf 2007229))) (node (node (lf 152834129715206) (lf 14630469643) (lf 152834129715206) (lf 152834129715206)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 882780299661443080) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 909817290588504100) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 1026940572009267290) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 1103496267042521096) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750348836) (lf 891813890684928012) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3162443) (lf 7453376415266868084784) (lf 3162443) (lf 3162443))) (node (node (lf 22542605918217) (lf 9371765739143089799212) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 134702523793446) (lf 13893214411) (lf 13893214411)) (node (lf 1958065) (lf 936831191771381782) (lf 1958065) (lf 1958065)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 105563317338123) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1103512762401538096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 6272640667264605274138) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 112155286781963) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 1144024264971190330) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 6272631650169745866760) (lf 1728707) (lf 1728707)) (node (lf 2105593) (lf 7453367399271520305184) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 1144034160575987723) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 9371972922318135263308) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 6125012663782550487052) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 7453340380972290916390) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 1026920777309929512) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1103472078725873686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 6272586621870053474326) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 1071964475802632260) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 109960223064104) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1008906378532044854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1103496271203270726) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 855785094605422618) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 1144040757645852730) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 7010528434717234380808) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 747687704002871332) (lf 3383707) (lf 3383707))) (node (node (lf 6241394701) (lf 1245224) (lf 6241394701) (lf 6241394701)) (node (lf 106115691421881) (lf 139653412798566) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944727638820388896) (lf 7674566187574735667212) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 792726998811541546) (lf 3424567) (lf 3424567))) (node (node (lf 6778363941) (lf 13422362664) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 909811795379175450) (lf 1646665) (lf 1646665)) (node (lf 15973564586) (lf 7453232285785140805654) (lf 15973564586) (lf 15973564586)) (node (lf 3359079) (lf 882809986475393086) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 900814492534374444) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 8412634131997808754742) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 6493884492663606050824) (lf 14966972619) (lf 14966972619)) (node (lf 17249018041) (lf 909811793030365210) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940553) (lf 1008916274136809479) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184537) (lf 8412697187890150195264) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 891813890416492552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 936849888569327652) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 981890282084319296) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 1103464381204840456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789635) (lf 747674509863337996) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 909828291610361904) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 1026943867054456872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 1103475378200330276) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 101165136805910) (lf 17114718439) (lf 17114718439)) (node (lf 3539315) (lf 936857580050448454) (lf 3539315) (lf 3539315)))) (node (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 9150593966940080570422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 6272586614173472079880) (lf 14027448525) (lf 14027448525)) (node (lf 69826438225983) (lf 747685504979615776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893331) (lf 15033171979) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956087) (lf 9150566955237920948296) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 8191246156226359771144) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 6494019617145101828134) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 819749693805658152) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1103466580496564236) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 7305766414088694906892) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 909823887658270768) (lf 3342667) (lf 3342667))) (node (node (lf 1333088032240467976) (lf 1116987273641410604) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698537163) (lf 1103490771497566246) (lf 14698537163) (lf 14698537163)) (node (lf 2105553) (lf 6272613645666841002010) (lf 2105553) (lf 2105553)) (lf 3506557))))) (node (node (node (node (node (lf 1161964990027087878) (lf 3441023) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 10994520702001000833034) (lf 8412580083304722071596) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 59928820162635) (lf 1103492970789290026) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947))) (node (node (lf 918828891447050372) (lf 1026920779659116598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460911) (lf 9372062982216054931510) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 7674539163777948139528) (lf 14027432137) (lf 14027432137)) (node (lf 141304358887615) (lf 7305703374689027883040) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6715326495144419672198) (lf 15436144742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 125358016593996) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 936823495189987336) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745617040) (lf 11543085096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1459221259950268482) (lf 1103478675124649996) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 13208400238163494748198) (lf 7453376395475658784780) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211601) (lf 882809992917844030) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 1245323) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 9150566939844758159404) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 134704134553680) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 747682206444732442) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 119852807700491) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 14630469690) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 7453223270889304653832) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 891800693055733792) (lf 17248821441) (lf 17248821441))) (node (node (lf 86871821664394) (lf 1117015861950873696) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019871287656606) (lf 126458467762266) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17114587343) (lf 7231817308207136849932) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 882796792335859750) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 112155286781992) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 1103489670912180246) (lf 56630151012419) (lf 56630151012419)) (node (lf 2040039) (lf 8191048005539336503318) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 936859785516154954) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 119852807553035) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 105565330604086) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 134703731114058) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 7305766421785276301338) (lf 2089207) (lf 2089207))) (node (node (lf 3288473609) (lf 1008911878976176192) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 9371846814931498893376) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 765686709349597192) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 765702102512386084) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 981879286968041516) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 9150612001129799385178) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 7010501415318493364236) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 7305793452179133595690) (lf 3440955) (lf 3440955))) (node (node (lf 125355869642914) (lf 1117004865827602472) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 1103478676466827296) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194458083372) (lf 7674611229068567592982) (lf 1639370194458083372) (lf 1639370194458083372)) (node (lf 3178861) (lf 909831584239665214) (lf 3178861) (lf 3178861)))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 5682272789415183171592) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 1071941381092212762) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 1144024265575612488) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 9371972915721065496640) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 7231979435594699227144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 855774095059959844) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 1026932875427872844) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1103475376321282056) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 7010555458514021908492) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 7305766433879904206896) (lf 3162439) (lf 3162439))) (node (node (lf 127005875364007) (lf 819749694074175532) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 1103490771363348516) (lf 14027399305) (lf 14027399305)) (node (lf 16040911055) (lf 882787996242837526) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 1071978764487606360) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 100064618266635) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 112161729380396) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1103486374122078256) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 6272631660065350516762) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 1116992772475125814) (lf 385041) (lf 385041)) (node (lf 12953460881) (lf 1026926274868150330) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 6272613635771236352008) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153061708850118846) (lf 891813892027105312) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 101715631349897) (lf 16643981323) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216672799) (lf 8412697194487219961932) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321435) (lf 6051207673089068548108) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 8265006124671624741008) (lf 1116987273641295912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840344261) (lf 1103490769752735756) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 7674755338759085572108) (lf 15504007335) (lf 15504007335)) (node (lf 3178841) (lf 104465953390654) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 100064618266664) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 9371972904725949218860) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1103492972131467326) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 7453250302382673575962) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 126453166161978) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 16643981370) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 828753600028393480) (lf 16577716375) (lf 16577716375)) (node (lf 3227907) (lf 8781559994178788212768) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 1144039659006836836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 693631314334793740) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 909818390100131878) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 136347495383080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 1103469879971020826) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040009) (lf 6493992586751244533782) (lf 2040009) (lf 2040009)) (node (lf 3440993) (lf 114361558040656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205152083120300038) (lf 125353654517800) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 9371810780636921724982) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 134705073340504) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 8191210137324945391642) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 1035933476740448320) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 119859653066816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 7231916385199915925512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 12215058486) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 9150612004428334268512) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005126304) (lf 738667310608580620) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244351) (lf 909820589123387434) (lf 3244351) (lf 3244351))) (node (node (lf 1368103) (lf 15435874344) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1103490771094913056) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648378493358686254) (lf 7010555464011580047382) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3285391) (lf 999903577189843006) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 100059450884107) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 828744803935240200) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 7453223284083444187168) (lf 2105565) (lf 2105565))) (node (node (lf 945853788618670227) (lf 981896878281670732) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11585104749883086422042) (lf 9371864833728054919240) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 855758701897170952) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))) (node (node (lf 4362346527) (lf 15436284006) (lf 4362346527) (lf 4362346527)) (node (lf 13624713411) (lf 1103489669972656136) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594596) (lf 792710506137124876) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293511) (lf 7453367408067613327408) (lf 3293511) (lf 3293511))) (node (node (lf 1035927981531652230) (lf 8043600165833586163756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 1103503965503078436) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203773452463) (lf 7674755344256643710998) (lf 140203773452463) (lf 140203773452463)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 10200875019) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 1103496269726875696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 7305649328194964455450) (lf 2023669) (lf 2023669))) (node (node (lf 647179) (lf 105557411708939) (lf 647179) (lf 647179)) (node (lf 483379) (lf 13422362682) (lf 483379) (lf 483379)) (node (lf 1728595) (lf 7453205256490795139080) (lf 1728595) (lf 1728595)) (node (lf 2105599) (lf 7453340377673756033056) (lf 2105599) (lf 2105599))) (node (node (lf 101165338640520) (lf 17046790270) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691372703) (lf 8412724216084984234060) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 675616915825278988) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 101166210547750) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 918834384642424872) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 1103503963892465676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 999876089399148556) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 936856486981271620) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 105562176487464) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 918834384642457654) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769868) (lf 134703328460868) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 7305703371390492999706) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 1117012562409111610) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830104726) (lf 7674593206973476683784) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 761883) (lf 105563317338152) (lf 761883) (lf 761883)) (node (lf 175926223028256) (lf 136354743648356) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517712) (lf 7231844329804901122060) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 1071947978161979430) (lf 3522869) (lf 3522869))) (node (node (lf 3020234789) (lf 1026926274868150312) (lf 3020234789) (lf 3020234789)) (node (lf 15503777987) (lf 134702523695130) (lf 15503777987) (lf 15503777987)) (node (lf 16040681643) (lf 738672808166719510) (lf 16040681643) (lf 16040681643)) (node (lf 3424613) (lf 130854232637528) (lf 3424613) (lf 3424613)))) (node (node (node (lf 110511187435657) (lf 819749693805658123) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 5903588682303826657288) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 7674737332057157451802) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940557) (lf 1144019867797536832) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733439179) (lf 792708307113869320) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 855785095276511268) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 1245242) (lf 10805829787) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 9372063007504822370404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913040483) (lf 7305658327697637818380) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 855785096081817648) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 1035947767908483112) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1103503965234642976) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 792716003695263766) (lf 2089199) (lf 2089199)) (node (lf 3359091) (lf 936856480538820676) (lf 3359091) (lf 3359091)))) (node (node (node (lf 5167751181) (lf 900819990092513334) (lf 5167751181) (lf 5167751181)) (node (lf 26941055115281) (lf 9150566945342316298294) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396644407632502259728) (lf 675614716802023432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1810621) (lf 828753601639006240) (lf 1810621) (lf 1810621))) (node (node (lf 152835740327942) (lf 14630871130) (lf 152835740327942) (lf 152835740327942)) (node (lf 35738356244535) (lf 126457259802696) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 7453376393276635529224) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 8781559996377811468324) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516225552) (lf 1035947771264024666) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 134699301928968) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 909828289194442764) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 7674737344151785357360) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663433) (lf 900814488306401324) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 101166210834470) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248936145) (lf 999881586957287446) (lf 17248936145) (lf 17248936145)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 109961364430920) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 136350985551916) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 134702926594110) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 112159514787898) (lf 1187975) (lf 1187975)) (node (lf 100067571941522) (lf 13690830906) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 7674728328156437577760) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959676955) (lf 1144034161448697946) (lf 3959676955) (lf 3959676955)) (node (lf 140200551833775) (lf 9371981929517390020684) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070927) (lf 6272586616372495335436) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 855775194571587622) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1116992771199516712) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 1103473178237517846) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 7010456384819777716246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 909835988728627270) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 327687) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 1026920777309962294) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 134703462678598) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 891813891624452122) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 12885426187) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1144050653250650170) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 7231889363602151653384) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 6494019616045590200356) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873855795212) (lf 119856968712232) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115691421857) (lf 139654620758136) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212065) (lf 720652912099065868) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473719) (lf 909828291207708714) (lf 3473719) (lf 3473719))) (node (node (lf 10773348923201055662114) (lf 13690830888) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535120453701) (lf 1103496268250480666) (lf 44535120453701) (lf 44535120453701)) (node (lf 15168258218) (lf 747680007421476886) (lf 15168258218) (lf 15168258218)) (node (lf 3408231) (lf 7453376422963449479230) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900803497552822404) (lf 11543085063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 8486421108292781178934) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 828739306377019400) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284664) (lf 8191264180520473935898) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879587985) (lf 1008916276754251848) (lf 11879587985) (lf 11879587985)) (node (lf 105565532897432) (lf 8486484164185122619456) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245001371) (lf 909828288926007304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 101166076330020) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1144019868669952064) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 1103466580228128776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 936849889374634032) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952419553286) (lf 1117015860944044072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 1103478676735262756) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 7453340372176197894166) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 999907975236354118) (lf 3252619) (lf 3252619)))) (node (node (node (lf 774698310208405636) (lf 12214951990) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132681342992) (lf 9150611981338590085174) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 828747002958528520) (lf 123709085573321) (lf 123709085573321)) (node (lf 14093884496544902529118) (lf 828755800662294560) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671562903) (lf 15033524320) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956079) (lf 9371981927318366765128) (lf 69823350956079) (lf 69823350956079)) (node (lf 123160135155916) (lf 7674755336560062316552) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227941) (lf 828755801064947750) (lf 3227941) (lf 3227941))) (node (node (lf 106113677861009) (lf 94561892663336) (lf 106113677861009) (lf 106113677861009)) (node (lf 8338874188302428700867) (lf 1103469879031496716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7453340366678639755276) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 8191264192615101841456) (lf 3391821) (lf 3391821))) (node (node (lf 1333091880732491784) (lf 1144008871808286764) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698504387) (lf 1103492970520854566) (lf 14698504387) (lf 14698504387)) (node (lf 2105521) (lf 828750302701420570) (lf 2105521) (lf 2105521)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p33998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fe1e68470a2fb0a9c85b517b8216061a36ec09b0dba1ea43e885d2a2f309743015177a2021c52822c1f7208a42b236cc6d9013545d63f7878508e545ce24580b8a2e3035c12146d98db2440402746df8dbe026a07ac03701e945be2d081caa2db07bc14882a5065e0c42808c533202145ae36a809a839b07340ed5045a08a0a023ecc7f70fb218528b4c1d90e161ea437480f88da31b44385499385f6264a8b3c2490501459601b81f50095458e1738310a2c3440439350cba1961afa8afc0c522bb07dc85b515b86620a028acc53308ed42de01b90b6a2af00dc363804a8ea31f3c3a8515586ca1104862c0070136431435647198f521c623b1c7df0ec5454e0cf823e8ee31d4c3b85151805a08bc8a7c19f0389453636b809aa023026c23b90110da9452e898833aa29303541485147851608fa8a2d1010d9d080e1738202a287097c194514180d2080a387c70f0fd11cbe3fb872ea27f09d419d513d85f60cd2387c7d50e1e07ea89dc8050e8b1fdc3a246f9a1ba1be2369c78d0ea61b4a368c7a90da144e606a8235052144de109827ea26b01b406a8235217544ce0c18552a2631f943ac512f8fc60c9a896c7a90d6944ae12e81e8a2531954893c66b0fc61fdc3fa51258e66448e3ea870ea243081485ed0bd0e291e663fb8798a23f437438a47e58fce1f92878c6dd0135410e24685528e231c44821827aa10b066487890ac8e870cd48428742a23b1224301511b852e0a8a88cc1610659445e14c830705d5200640188012125425e14b9096a22b03640848058a227116405c511188ca14aa887c0d10e05443602081650576041a881c10f2205428608790a0a1f30a5c87c510b840a026c8628712a2131fbc388510781a20162882c7df0e0d440e1a180d9030d44063ef86c2a1ff00ec0fb804aa1fb00e407a50fb8072436a87cc2a320e20baa87bc8030e8543d61519091a1221952855c71321c609f2397c72f05451b363f886cc8d7b42ac13e46838d7a1a0a879c6bd212543c6102870521df1fc438950ed8076439a869c0c1043a09f2381c06d21a51aae38186ab0d7e013a875c6d901351dae3ef876a8edf1c2c3d4876ea1d31adc13e50e78332076a872c0292039438e3f88724a1c301cc86fc453017143763ef86e4a1b7026c36c86b18d62436637280f8a1af026c36e872b84fe1ade35b872aa1ab1fbc37050d3804e01fa868c039217d42a604d90a90d7d42ce8598702a19f052c07950cd84d20b42865c6ab0dc203d2864c7ef0e05431e01f80588ddb1fc437647678fde1d9a862c7f10dad430e1a28328a183028414850bf81361b6485ec6b10dca03d285dc02d00fd42e637387cf0e1142de079804b216b1b84859c7ef0d7d42c635b870aa15f009c02c41cd8e16026c35b86dc838f071c00781cc825701bc095412f80de04ba856c19903b104be073812ea157026c39190a98fde1b52853c0a101460cb2852c03f00bd428e00880230389401e01590068d7b200435e87f38fe619aa850c0d900b1427e037812ea13b0e8425c4ff38c663fca84dc4610a910c9e3198654864b0c9c0598324a1331a5c2ee868e8e83193c16b810105360b3a35dc6bb0e81425e17587430d7a1f8432a5071a0e21d0a0d3c1a7035218aa32bc6571001425608082d0a12718cc83b5065a0ca1d0a848c7e3211f1fdc39746b98fca1ae43ac83348caf1af43f08656a11b09c419a508b88ce180a83dc66b0a7641ec3fa42d98c8618b435082d90cbd42263198656a10f068401250858d7a1d52841c19f005a0722840c63b0d0541fe19b82ad20fb1d5439cc8030e7141ee3fb87aca0f305d419b50778cc21a0a83ac6370ca91cc639883370d721d62839c80120e3200c39641a38cd6068c398506f852a074c15547db8fb61852836c48b0c051e5e3cb88030ddd41ae31f868ea0d31e743d98748a0cf200c3cb506590061f82831c0df0521418635c873d0559417e3f38730a0bb0d7482dc28f050e02e282cc2650421415e1c280070ebe1fbc354505589f60fec21950538a6e41463f287e70f5d413e31d82fd055541360068021072d412e0cf822d0421412601f80db00b1403e1ba900ea08f09f4822c70320871fbc39150418d3640fe1788678a06740cc25c503d808a192c1dd503b8eda40e63e786e6a06f011422d9035877616342ca862aa0670574323852aa06315d4817c66b0f6e068e3f387f8834306840d1862a896b192c25a804508b60eea816c0d902b204240c3502b88ca02e2814c4fd086d409e30f8625096d11d621f8474a04b03640ac81090311408e06c803f021e01623d0c7ef0f41408627e843aa03f027c0c8c0ad0319062e0c880a10315407601f83e700b9406e316863f0cbd4066059818ca02f00fc06d805ca02b00fc1f2805ca02711c43b390118fde1e12807c07308b6100225dc4bb0c4212d2806c5470a8a19e2805c15d030e0624353853f0cf13ffe039836f1ffd402622a804507aa0db41dd5007807e03741f1805ca00b05742a0900388ae14aa800c03f08aa0f741dd4fff883e114c2004ffd8cd60cd43fa87f70ead3fee0d282109ff319542b787e30f6b1fdc3da4ff78c363fd627e8678891f13b4267447f88fe123c05c4ff38caa1a047f8c7e10253200c40040ed81da04a27f7c4bf0cb13fb631b86569fd7199414c82f705d13fa60d2826303e1) (ReplayFast.packedGroup 6 0x389464291c91a55013e03481590496010417387230332082438a87df009e041c08591ee809f092c03482e70332082438987f10dae1c543ef87070d861abc01d814d004247ac06381f70136439c21e857f026a001c02783a7077a0eec6c351eb826a318202fc0f500be38e47ae91eb23ef04c474451eb8082056408591ea80bf03d402f8e2f23ee47f60988e80a3f7159c01251f7a3ee47e60858f3ea3ef056460391f58082041c00691e8a3e71b0c3ef8727050147b6399871f8faa1c7a02fc05901ea017c8f691f121ff321470381f7018e092c87f86c30fbe1c9c8ad51f18082092c034819905ce082438987f10dae1c543ef87070d861abc0a6803b0262325c06381f70136439c003804f087a15fc1b183a5077a0eec75151eda37e389202fc0690496016407a805f033247b408591ef0fbe1c5410482e71c8147be36186b119bd47b60ac804123d7041c00691e4a3d3034c036807f030e463c8f3c2f104754796069806d010201fc0c481870d4e13f417891e38cf2466e30c85be80bf016407a8cb51c4a017c8c8c10b1e25017e0ac80d30082041c02f81592335017e0068bff00be07e48c8405f801a031c5ff80d300be065c8c8cebb231f034c036808100fe06240c382390d4e3fd202fc00d05ce01a4125806d04121c4c3f8807f0e4a463a02cc0f500b238e402f8d6b826a35aa381c04102b20424083405fa1c63d7202cc0f50e06016471791911d02017c0998d5e80bf438c79f40598076092c0208069033246448ed91dd1a56381c0608217028e081438987f10dae1c9404d91cf03e6390470c810d0052016402f80dd07be396c2208e54a3c304cc74851df842e35da8eec131026a34ea8e7c24b239d476e8ed90e31c81476e87191d782623a428e7c0cb066209ea8c8c04102b204248c851c7840a1c4c3f8872504f6466e1978186a243085c10a8d4a8e0738943818e7b220e35660998d58a20f3c4c871c0270082441a86cd0e30e251c0e02081590212041c00c800d0e4603645ff902d204a1c0c04086a705e23fd207ac0f521b23c747b48e491e86377c8508e97224204cc6bf51219c92052c033912122d303448cd51218332092401d9120a14342846bf91691dca00a48118f8aa2d309240338199042e081438987f10e4a03040f9827ca14300fc01390a11f15436686c8e391e123ce46e98067029a0b9c01d825503320a9c8e350d984961b8486c91d71c5e37146af814d054e45a476291cf23b304cc74051cf8052473a8b4c03b032a07cc8b451d7849601a40cc91d71b46345417382090e261fc43928dd923b204cc6d451d9842e03048ce810f1b6a07cc13d832f05bd475e0cc8069049642b489b8d2b1c0e030410b8331040a1c4c3f8872504fd1b963ef86e522c542b6153819900d200ec12591371a56085c10287150fbe1c1c85681f323ab47440148e18a26f0a9c0a8819900d200ec12582e7238d43667128723826a3562370d0bb21b238bc6e2802701a2092c8b186e10fde1c8c8e78e8101960cc489b8702a39f408c79f50d9a39e368c15381510332092c8ea87df21b1475603480d10e2a466c10250d9807643628e9c02723a300fc8508e40a39f0664034824b05ce082438a87df0dca458c6ec91a1239704c46d45163829a432e01d82a701e542ee85d8e24a17b00e485e50bb9b7a00e40a68f0105ce034412590ba81eb03d478e8f691c9233ac6ef80f98296031c01d90cb21fd03d607a80f91e123c0465a8e251b7a0b9c0a69163237f04c473d5163806e092c06990bba17a4216034806d0412081c0cb821321763aea373c14d018e00dc1738069049603cc37086e70dca1fbc3e787df0d7e012c38b874f040e09d48b1404b806e012a07cc25501f20a9c6d18dd318e6371403382e70332082438a87df0d861ac606390fe81f303e46428e391b46031c0fb8151216d03d68e586b1210a3c247808cb51c4a36f46ac824b00d20b9c0a68217040e1c543ef86e501e9421615391bf1b451ac68e590852396019c0a680f91e123c0465a8dbd1ab2092c1738037042e1ac410340f9829a019c01d825501f23ce46e982e70332471e10486b18d621c5207cc2550076053403391c705ce066410487150fbe1b9438390ad03ee03e463951c7829a371466181f7238d473686e874ea3973c747b48e491e8633ac6bf824900ce47260cc81f7018e085c8558204a10b38946428e391a5638bc01d825503ee019410b9084a38f031c85b51c58a56470e24d84e6a383175c349c6970d2546fe0338255054e374c6398dc51a2a07dc06382e70332085c8558208a37b19bc33b835886bf3d740fb8cde86af0d7c33883568efb1d4c3be512d80524122385c007225a1c2a8ddc021073946e62d782e0a36f06748dac26b0086164c0f551b382b202e28d8c19d039546be1da84b88db7026c36d87cf0f4e14228d5c03f235546b62958167097146ae014805ca353034c0c351a788ae180a8d2c027234716a402e51a1804e408a8cfc6db0135441e0869106a33b00a4811519b84261c0a8ccc159096d465e1ef805ca32b038c8c9c45701714646083800d222945d63b386be8dab026c8ba86d4a08b00dc822518f842609ea37cc6f902ed463612790aca3171da43bbc7f10eed4626038825b0171461e14680b8a30b026c36a87ef0d7e01328c1c78508ed4606021825d0171)) (q (ReplayFast.packedGroup 6 0x43e60278bff062232d485781f91d763c4c879c343005a034c0ad807f0102063411c84fd0cf2197417050afa15e3c4a85dc44508e5406e34a901aa15f0c4465a80c7009e42b408590851b7942b61a180d302b6061a850c6990c8e145c34650858296012c7b4c6bf21aa43f2370c7390e590c468d08f1285a71bfc38a404f85a61c4c169804f0622357c74081331c5d0c46027831104920b4c0cc86e121de1c947b48e491c0e34ac19880bf042e09fa7b4c2d3009e4772370c2050dc2085c695404f809e38bc169809a980f038424a47178e1240e43e8404f86220924169804f054a066460387171a56085c1028715220a07640f981f71c3239048ce8c848e2f066412486e10e2a1c5c882875103b207cc0fb8f6919d63b9401490d89ed307dc88a832f205a47aa603c31103320924169804f054a0b2c6038e491a56368c10b90ad040a321438a81f7220a440a603c19904921b8438a90dd220a07640fb8c07214233aa603c1f703e6053460387d118e5301e8ce91371b691b86104820505ce085c6bf42d38622013c16986e11c7247dc66982a51e7206647b482511c720b9c1048715220a07640fa8ed1005a3d74603815902164792603c14d1e720b9c128819904121c5486e87d11ba51b861698311009e1b847178cc3180e47f26acc0d700fd301e06381f71ab247e40fb80c71ab2056460382a5210a0654762802d231d42160fb8249210a07626accf43029a0a9485b8dc48e0b193c16a46e186220b4c02786e10e0a35623a6c1311d2d1c160cc8249054a1c140fb8c97190a0cc41739115041243bc3a647058332092415291030e0a43bc10482e721fd1b8615286e119d607dc84bd103210b42c436386b08dc30a943708159210a07cc0fb8ca706be2dcc016810b23d1421606981990492440c38290ef041208141738213042a3864840c02d00fd1b860cc82490dc207dc6428c7305ce053410487151d1343743e846e1833209248818705216243bc10482e7190a031c8ab42d385a61b8474481311c711b8616991db06220924169802701a200ec02782a50dc2377c7a18e491d2e052c03480cb0ede07cc02e8ee51ad60f7c3e88fc51f7e40e4220919e8edf440c3849039219d0b4e013804f20464364165c2cb0c460b4a373c76f07550c4671287231c4a3c747808f09009e0a948408cb5237e38943738dbd232238943738dbd02b2053417380d304a2061c842832f0e2e1d4418850819e3a3c2488390baa0af010c8b64711848e1c420e6c03b03991a0e3308682a08b18dc84b50378932415a81ac04520693fce12490448d5700f435544b5896a12da401c375206d080e03482028fff03248bf47fd888645623fdc24b22b51fe633090f28fef19847f940f3828a03ca3f8c03f23491fbe01f91a28fcf01148cb47df81b642ba3eec14522bd1f6e33290f88fab199488b47d38cc24202028c03700a1013601b804c80a700dc02944d18cc61342266c6630999076601d81d880f3019403c420580d20812091c06702450eb601e83ac875700f41d543ef80d60fba1d4c03d07510ebe01e83ae83bb00ec0ee41e1807607820edc03b03b5077e01d81de81ef00e407b47d1807203ca1f6c06b07d90826034820887e301ac1f8467f8cc219fa174c66505d1134e33184d2899f198c267448f8cc6123a177c66505dd0bb633282ec85d7199417546818cc21a02342c6610d09081e03482068f9b1f9c3ed47c18fce1f0239ec7e70e791ede3f387b68f931fdc3ee477f8fee1dfa38ec7f70e391bc63fb86f08d5f1f7c35746ff8fbe1bfa3d9c7ef22d51aa63f786a88eeb1fbc3e6475d8fde1dd23adc75d0eb51d2e3ae874a8e6f1d7439b47218eba1c8237bc75d0ded1ec63d987b08f3b1ecc3ce47838f661e0a37ac7b30de91f0e3ea87c28f031f543c047738faa1dca3dcc7d50f711f1e40187c68f7b200c3de47538ea61f4a3d5c7530f551e563a987948f1b1d4c3c647a98f521f223e7c7a90fa11c063d487008f4f1f3c3d347938f9e1e4a37dc7cf0df51ad63f886b48d5b1fc435647618fe21d8237ec7f10df919ae3ff866a8feb1ff433547dd8fea19aa3ebc7fb0cd51f2e3fc866a8c2b1f7430a47c78fae18522e3c7c70b8d1f263e585c68d6b1f242e340078d6a001a359c6b3000d1abe35780068d5b1ab400346a98d52001a88ac2e7029a0944188510380764632867c039219d439e0688027218d4396021912aa1b300fc88a505982b6440a825c07120b1405e038904a9ff700c480a440180e61002043c06d010d020e036808283d3010c0f441f1808607c20f6c04303d907ae02181ea83df010c0f7421180e208427f4c0711ff50eee02283ba820f0104083405b807e016a030c03f00c10206036808080ff01b403f408580da02122bec62f0af9017601f805c8cbf18b432f40ed80de03b2093c06f024d04b6037812c9cf700a480b4d6b81ba439207ac0431fd1017e1369112809f03d4027805f1ab33a5c0988e488e231c44102405f9c92017c617c1351afd017e02f810b1f15017e0ac8c2f23e9016602080272229013e07a805900be013c389cd6b1c711b5e02081590216041a027c24b009e1b5c7128c851a5638bc70381f700ca085c0cc820521b2473a36bc6d723e247646af4707992e04cc63046d79ab239ea027c04f0d8738bc04dc1351abd013e1258069009e) (q (ReplayFast.packedGroup 6 0x1c8c7128311237d3e7e12f816923293e060b4871285a7065c10282d3037d3da62b085be9ebb14d42384f2386ca0ea207cc5d90171013e02780f91eb93c26018839680bf0594020805e859315fc1dd40f9809e03e479f42c785920b1c315471384da40aa10cc55b0b7d03e60278f9f1c81013e07c871301f2013c10c8e39827234aa6afc29705d109de06e901c843305b48ee404f9e4603e402782191c5e34ac7038199042e030482c8c8503ee42aa10ccf2301f2013c13b8d5f1d02416466181f7068603048428dc50576042c16f40f9809e3e0407c8f091c72334c10c91f69e730a8c84787570669374e10990bc843338e40338f39182a056c06983431d3a374c0a582191ed207d484b8ed0a25742e40f04f7fa1fa3dbe81c86b29ed3019c0a582191ede3da40284f6f9efe00bc7b74f7f81a602042168f6f9efa0f3c7b74f7b88aa12527bac5fd0cf10866069824f007601b47bd80c90432013435f87b31efe11040228f7484333dec1e88f7c81f33e0402782191e0203e466150f39ed2459207cce2f23fa38bc74e80f91b893a761a180d302b645ea10ccf811e4608640fb8c8504ee04c464242198432035c8794bbda1ee1fca10ccf231f023a74069821903ee3214388c131192d086674e80d31e463e0402787111f3e2ef46428199048e0bd435886bf219244240ec82050412086414c82eb21ee04ec3f947118e22381a74ecf23033200ec12380691f0201b402790f303e607dc6538c8519fe00b413b8143019e3a72879cf231f023e7c6428199048e1ac489b86bf1c32442401691ee9f033e04856c02701a24072791cf231c493e068568e3921ce043c8fb4f7f88863e040b48f7e9f0310f422280b904da3e02856d0ad1c5e42fe873810f23f942b601380d100d2091c7cf8e251cb600ec0cc80cf21ce0174811810d1c0e368c0a29169040a43bc8a6844107be39527fdc0cb21553e7e09882769d3b33dc878871923dd33de21e8443088211146818cf71a0a05a4022918c86bf45b419142779e46013c388827723ba07dc1af4e898e2a052c744435f86be34ee09a8d7686bf41648f5427783ee07cc0cc803b048e01a413b8c971cde3a44068802721ce01740868d6b1ff60f7c6d48ea91d3a3a8c0a58d3a84ef09dc06981f3033200ec123806906be3b6c01390d900ba35ac7fd8dd907be3e9c7ca814b1f3e34ee067915484ef07dc0f981991a760d0c069815b048e023413b80cf040a1c5486e91a9021e329c8e48cfe9a770d0c0fb81f3215a043c0858ca718e634ec67f80d302b62dcc84bd19123b134ee0a581f303ee329c5b9834302b600ec12380691a76341413690f3054a433c81c8329233e1a2c2218d029a7700ec1238069088a42fa388cf2303321c44063918f212e47fc69d5097a31e1c44791804f212e028c89551ff842e42aa895c0c70332091c895815b018e091c1a191f9a38e1afc02551c7833243240ec91a5854a0c8a895cd77042e44aa84bd18f0e223c8c84b91ff0216469410b80f91a2946960cc824723f1425e3888f23234a0a9484b51a59e460664388804f02b6471c8c791a51aed471e063824700d2085c8e351ff8332091c6bb821723f31ac48bb8204a31f463c38891371cde00b40638f23033200ec1238069009e1ac435f90c9221207641028209054a084c08f807f0f66028c05080d7065a3aa422284431d5e1a2c756518f8e223c8c8c7804ea3eb440402951f188c647a61b683baa31f47a48c750bb818e0f4485d51e9a3d200b40698199048e1ac435f910923df477c10251e9a26e3b6c89b810b01f236d28c7c15b215a47a40168c25231d47a68568edb226f031c1238215226d479601490c6a3b70c94191864722db09b43464711809e1c44060916d1a76318406090591aed45b638880cf011a3c8c8b68c971d52476c6b58e6ea3b706641238215040a1c5474890dd21ce04348e7d0fd1b5145b605d8f23009e45b48e7802d23b6477e109807ea3b7013c791916d239e033c67f808d0176066412382050e2a43748e48cdea3b340340c651c996e6056c1a191c9232240340c751cf8332091c6538215040a1c5488281d9054a091c6538215040a1c5486e808d19be46948e4c10b21fa31ca8d2c34305bd45b68b4916d1e4545fe323868ca2db066412382050e2a437404690e70212043c840d0fd1bb11c46791804f2102477438891eaa2431d6c3354711a242467438881091aee085c0cc824722d91c468ce80d902b606640348187065e477c388512183324484855516d840a1c5486e916ca1033c8c0cc9081192e45a485550819e4645fc840468784da1a1c19451a386da0f5c1cd5191805a034c11c807ea103034c8c88213042a420465351978d1609b41955191833242ae12390aaa2ff45a48bf4573a05e15ca8c6c26d017145fe7918199048e081438a90dd2342009c86c916d9bb245ae0a590fca2bf15ec1cd515b865e0c8a791cf23237d185615586bb0c2945661e88f2ea2af0db41cd5137832e44ae10290f9a2ee012a85ed0bd04093c8e7918722a15742ac10250af8cd61d6c19b4f23809e43e48578f1322563aec01682a517fe0aec15e82b3234236f465a80c7219e40e4362804d077a3cbc1e783d11e463cb488a857b085a0e62895c1f91e26468465a511789fa063288ac37306e218aa883c14f0f6543fe02590b5219d) (ReplayFast.packedGroup 6 0xc2e0c78143029636d40fa830b01be206c5b9430b8e320c2a6dac18f029e050c0a0825f049e36d46d48ead00961afc864910321da0a94196868b1d5e16042568ea29b6b063c0a0825f049e0d148fc4d93a26a3bca38cc34104be44e46da8e9d1cdd063e12781990076063c6c98d770e32037c8f04df387ae0eea38cc25f00d237cc8788719040a084c148834523c137ce30085f51f4e11147d64d939c7202846f98d930266397a6f9c34104be01a487890eb0f9e4374840832306520a9433d90cf0ba217d46f94e5f81c6037c75484450bea3aba71cc34104be01a41488213040a43bc8a681351b2538663008ea89b2718042fa8d8f088a364a1d1c4430f65063e1d1818f23ad33de02081650171063e0c786bf049e066488482050426035412f83410521063e12f9165031e0d0418543a384be093c1a2815b07461afc8e381f5031d0e8e1a2825f22ca063a185d1351db5063e06a824f033201a401d91390522084c30085f5040a3bcc67b8ef6823f1c1c188824f0332013c08f8e49074605040a3815502a2381c72f8da301be063c35f91090412081417c83050616084c72085ff069e042c148894d12be0984161868e831f037c0268e41069e042c7728541031d0e8e383811f009e0c4470c83a31c713b9672d83d11cb938e671c8e0687473924127806900760e8c02686bf0f6618042fa8e5b088a39821d1ce4101be3b941de824f033201a401d82a70fa21b8c37490390d5a42c48cf83630746078421e82c91ca938667248e191e3a3cc435f91651e013cc61278199219244248818305041138667248f1d22fa368c1278069007644d470c91650d7e1ecc7988fc98c02396a7dfc3490cf13cc622084431caa12b472f4f1d83ea3c0689a8e189dcb206c6d14e258c8e1a6428b8690823f013c08f80d501be4772682c3d1185f01341d3c6c90f1a11da08fc7070622047c0fa804f074e30bc02783110e0e047c0fa83a723ba0c44127819905ce082438a90dd22c6013c383811f03ea0e9c5b98d3b1037056440d4b73826a34521d3cb73049e066417382090e2a43748b183a71a0a44d40988e6e9bbf17fc33c4d0582b244d476d881b869e45ea1d3d1351b69047e3838311049e06641d3804b0d7e442408f8208874f0c44383824f03320e9c87c820905ce30ba1d3c04f06221c1c40d8d050e9a01b4020824f033201a401d815900961afc86487b30d5243b421e83a701723efc1308fcb095a11447e44d05849e0664682481b849e066440d8ddf1a0b0b9c87c820896e744d4772481b9e6242dc15390f31dca44d461747078622013c40d8707190a036c5b98da31e02390267fc5eb0d192dce68280db007e097c127819900d200ec5b9829104260814877914d087a33fc78e8e5f02d2389278ec451088639842fd8e5a9c4b381c05c806d1c7133fe06d803f04be056c67f4d05828a325e64b8e0699ff02e400591d0992f41647204b7386823902383cb7301b6035406f870696e734145b98c73192e337a67bd0ef088a453264bc165068204c48bd8c9696e7337c8f583410e22052c12f824f033201a401d8b731c4a45325b9c15b00da2dcc12f843d19ee02e467f800923b208dc03f4d05826a3412780c10d221a00348634d059e3a3c0468291dca103059412f834105760c8a796c5d70b7934160b2825f049e066401d87df1d22050c6824f01a3ba3cb46d4824f03323c0410982050e2a43748404f2d804e097c127819900760d04148805d04263cb41024da98286052c6d44f2d8e361e341de80270102100c24381311b523aa40a584731a0a110c0b48eac9e3b3c7402c8d770212408c006910c9e3b056c12f90591bb2093c0cc803b029634146bb4e25852243bc10982049a0b00fc034806d221e02e4109843d2215206e027881b01b6035406f87071909206e188804f103639246428de91a56341409c8e069bd33414703824f0332443c10982050e2a43746f48da30fbe39026f4c03b054e03ca682d1d31a5634146d1902d069e3902682c2a702a2093c0cc87d10dc643bc102821b23a9206e09a881a9a0713b43e54c61888a1b523efc03f021a1f7a40dc04f0622093c0cc80690076389440d8f2d1bd233ac63082e700da082438a90ef21ba45348b1843d18e6010405c81671a06110c2288cff0bf634126f4d1dd1e5a093c0cc80690076443c109820521de45343a6803f00da10f405c8199049e443c10982050e2a437401380811bd2121c02e4de9a2c637a40b38f1d088604c47564de9804e37bc22087e71bd1206e7128311049e0664034803b103633ac63082e7029a01b4104871521de43748a69163087a31cc855c0412365206e188824f033201a401d803f215635fc173814d04121c5487790dd229a458c21e8d1502b2042440d80b8a157093c0cc80690076443c0138213040a1c5487790dd215640b48118f8b22c63762855c02700da00fc87390d902f202e421e914d1e6305340a58dde9e5b05340a18e969e3b04c47544f01a21e1c42712c04f04c216f26dec25321d51c8e05b8494862338941888722996b15040c643119c4a46fc1888cb5009e44d475d8f131e02065c06a8e25069e180479680c921563c7412f8e9d052236f42fa821302963cc412990bca15744d475d819704a20b9c10487152202013430091591e59425e22287b2a05705a419143119c4a)))) (q (q (ReplayFast.packedGroup 6 0xda487c520b80da01bc9055217824201b403792159bfe04e469152138d761fb2908c6370532483e090920d85d641843a3520b9c1604e469752098cca13b40908bbd05d5481e28b854ca3ff01cc03885c323fd481628083070ff1247e17b891ea40701cc03791c2923f2314183869b123d4806026914500f147fe10c888aa3fb230417b887e918f231c17b8884a3f718dc14c82f720fd47e6320865e9a5b04e40988d2ca3ef0bc41458360a3df175c30151eb80da01bc8e951e18f6a1f24306856ea3bb1904350865ea3b304e469251d7826a34fa8eace3d026a35c28e9ce4323a304d46bd51cf84c606940f551cb84ba46fa041c02f010547264e689bf070626f28e3c7f321ee0ba20d5c1ab035a18aa8dfc19d03d537ce1b68df2a367037c1a78290a35301ac22487b2a34b031c0648ed2a327058409351918c721a028c7c0df231b056c05c518781be45ee0ae80b8a2ef3e641e68faea2db096c1139169833e0842400c8010fc1458e24e84ab06f218aa8aac04122a935fe6bf83a8a2b30b7c32f5155808a12ea158c4630d190aa6154860b056144de26583eca24f0f441e68de6a23f097c1915119801e003414f510b80e2099405c510381920f4402650f98d5a1b02879c6990d1943b628b8324a1d30a24178807b047d43661238197042a0812865c0b7014a07ac007805c873f116c1cf50bf828a436a85ec0d5010542e682f87589fe30c1c7f68ff120ed42c62ab856ea12f1a8433c439f86ea0eea1cac39500220e7a842c69d0cf14166017842706de0e5a821c50309da14e280ec2fb05d93eae27d86330ab60fec2708fab0b7140560808fcb8c9e12f27e4c64f059d3f1635385489f5b1a8c8214fab8b92140433f4f8b852a0bf41564f6d87f6206a7a6c64f02020b3a7a1c55b0b713cfe27d83fb09c13cc63278101096d3c7628184d09e03184c1774ef784ca0ca2779c6a50cf13b9624d84e29d5f0a148c34ead8bc602e2751d131066d3a763238e6e9d2f43dc3774e918f3a1342740c6650fe60a5c87b82ee9cdf175c3474e61852e0bba72fd1270ca5393e27a806700ca39260ba813e9c730bbc3a387e50ca538be22b84930171386613291189bdf01b406980b89bd300340e24de389f6139a6ecc02f0101369e6d3814b1bb1369e6d38d9f02a6393a6d3c151029a05546d34cb581c232d26ecc14f029a378a6b6c0c9017a031c6b643ab875645d40294dd382ba03848c94dc58c5e072a6dac5610b71364e060840b00f135fe8ba804c9a7734547bc83cf1ed934561e183c91ee533ae01380809987147c24d84e089bb057c073812681db137407645518c8e1a3a2a5c5510cde152a64bc0db190b00ac80a4c7382a2432a40dc49b09f2143c27047df82ae049a3b7c0c3081e01e23a6c14521fa13143ca86ea8e3343a437446e581be206a361c56923f5151e059818688f708dc33c43558c921a32161c5170a91047e15b82c301370de41bb862a80a313f4219404f809e047c028809b198603243008f4c831f0a9c8b190b903b1026e028809b1d0204c4717409b80a238bc04d805123423cfa028c11f009e063c06480511f910c4615387172205014608f818f017a032402780510c02363a028c11f031e0324188804f00a20d540fa86011b250d5606480c51c3203241aa8fa7008e056c1a2825f00da02ec0c3818d0a8a151c08b8cf708f6021411b86e486ab0d542fd85bc86ab3a740ad834504be37bc8d2876e80a3047c0c780c9018a0c440cc8089011e00ec02783551d2e3aa417382090e2a440488286af226a0d8c73781f500a243b41de83a50afe1c447514355823e063c18886c3009d0d361aa834d0cf11b0e05d808f01921804361471188aa0eea361c1991f8a0b9c104871521ba458c6f7881b1f4d063e08f8311009e063c64286c31c921c4469580bf192d1c468e98e07019a396c01380bb20391b0e05d8de91a56030c05f8e5b1c0e390408783e700c1063e08f8311009e1b0c0c746e5984a19e2361c6c323d634ec82c91dc8d87023404780bb0d861c4466f834504be066474e8c731ba60a42361c06d04be02ec01386c30dca439c02e811519ee120474880cd1f4d1b9612f8199011a023c05d83410fbe0a4410982050e2a437437280cd0c0243f46f746e5a1ba473a361c03f00da097c0ad80b9068a009c0c6808109fa11ec80a8432831f0c4408f808f0176013c0cc818f23ba1d3417382090e2a43748b191cb0e221f7c8eb418f826a1b0c0c78d7700b2337a0c7c199031e1b92361c19910361b948d08d7f0d863452372c19919d631cc361c2e722c6447c104418f9aee443c10982050e2a3e2c3728dd8823f0c44027811f031e1c643618f3e9b53097c06f834505211b0e1a0825f1b5207d476291390d8536a6717809b1c5e42146e28e9d23f91c6608f8f3f023e0c440c7804f0e3207d476291350d851c66717809b1e8638bc0a6917d0e3237125b9c19522ca42cc0ec471981aa206c8fe418f823e330c0c78f3e8e0f1a941ad418f9c5e42fc04d411f862200ec02780690332093c383811f04be063c72083410e32381c3008e5b1dca013435f90810bea368c7308145212d1c6606f82910c02084c772830b840a45dc026418f84be063c0a08143029e36d40fa830b184a3b6c7488fab01be0d1414882330bfe19e429f818c8617063c18590811b51) (ReplayFast.packedGroup 6 0x1cc76d88af102221c405480a700c60a9c76b832d029619ec2ee88311dc1227e42c807300da002c038801b1dfe3554789821704363c1475b8601039215ec21a8f151e1e101444f4c5b85ea21fe3229098894f129c43f8910977b06e42ba492f86d2431243fc33d23b9129e253887e918f13f4463489383060452431c18306c1129e25388ff10c60cf4497807300da01c40378219118e241447685c300ee13dc691812111ee224c2729205122d24ce2428552925f218c25388ff09fa0cf4039806d001601c400d8219039223b403b88cf1a89129e43f84f510c6199414c892f0b8619ac3a5893311ee048490487d505ea129c48b493380e601bc8f5849b122e48142744931a04e16fa253c8630532170c90e856b060602a4036800b003601bc34d86470d1e17940f881c9094d24be039807104322412495c4f911250cf619e885510c523be31b9128911f1cdc3f68652911713dc27888ee910b01b400580710036072c12048818ade21b63dc873290ab0bc48a3433d867a2292427c64b235d20c622586dc8b171f3c878433d8b160cf4422801b0426002c0e2884f0152006c0f48213013a002c0388eb310aa3afc0fb88311939215603780711c1e02a48d98880909f02a400d81e9042601b4038884f10aa21b46568d5303f23bf48d981331ce521b6054806d00e207d46b38c5b236604cc64748558016408c447484f813a002c038806f1c3a07d463e88318b5a017219ec33d00e201cc2de433d8426006c00581c90b160cf41818855122202a405380710b9220c4427886d0fee0cb449781b91d8121b6109801b00160724038806f10da06e47078ec106862202436c88b0c6e0a6417487470e7a0aac0e985dd1255213e109801b0016072417a88cf001601c40378e0f0bea22048118d469063084c00d800b039202a40f4866500e220c442782990b86221417482f5119e21b2442c4eb177920ee18387f68b1701cc03892190b15129e41d821b094e385241dcd0d1a3a0a9c692458b867a19dc33780a9014e162c87c835c8b17084c036800b00360d0c2c582e71a420714498458b8426002c00d883a867b0c0c42a800b00360cf41a783432046221469889330b16371468d4d318152006c0f4807100de367470e8e291c5631f41538d30910b22140c182e29acf07d40f98cba9a8f02a400d81e900e23acc75f886d193a34c60fb88309a43086c10a8d669a370d2c1a98678910b0d2c1a98343069e02a400d81e9042601cc036800b00e207144428d1b05ce08644678930910b1994418888523fe13d40db81a38346446a68dc2130016006c0e2807110da233c43ac62f0cf10cf619e86a510e9346670387e2907724cc0e2858a867b01b4038806f0692346419e883b126701b4037821b042a348219ec33d1266223a68cc33d0692084c005801b038a162c440893385ce0c12498cd47042e3b2a467c1b7037a213a463c07300da122421b489380e601bc28984e4911f37f409a8dfd00da01c40988d30910301b40388d43026639aa43ac07300e2478a436cec11b5a0a9c759485585ba209a41dcd1f043a38a22c5c06d00e201bc68d8e0f042e3842253ce0d054e366a181c0a9014e01b400c8071020e229418184a723fa390419691eb0b16420416e8855123604843ed81b1036e08f4436458ba3fa02a405388a50606129c720832d0d3647ac32391dd111e246c14c84f102420bac3a4879d0b16182431e84cf126214042ee868c8b1722942538303014e47f48ee888f053202a4720832d23d6360c48d44a78606229400c80a7020e02a404e801b00de0bd49018881024224cc44986471c4a06344638e9d0c5a1a54835869123f2129c256810d241607a414f862b0b1637ec01d883b10ea05d463d8e050792346241dc2f71076074c4674dfb80da01bc6fd81391a393a7644782f711a524ce18188a512661a8434d9216926722940538019020e0c0c17a891f111e0c1c74e8932a43b19945de82eea437371412052038032029c083920323d619bc449891f242f223c1838932923f0b748fc48819236220448f82f723f20b7446251d98fae1ee42b64303814e006418191d905ea041c039807123fa485c90cc5f50b79485e33b866f237a042c1ae4dfd80da01c40378d1f027237f28fec8a523fa4762449d21711260bec43a521785ee0c1c46b52118482483e005801b039548369098654a28f01b40389146a3d701cc037849b0a4213a28ecc0a9014e390487cc32d20c301cc0388f2c9c83006418286d700da01bc8ea4e07a11e446a182c06d00de34ac1824d8381e2483a181c303240623da69ac1351b0534ae09881351a691c0e3a2873a8607029c45280a906060c8c43f91fd01e20484036806f1a4a04e48fd88c08607029c00c88a5020e02a418186a70306481c196870310fd204e83088068e0701b40378121122e0c1c182d1d91c010c0e4528d2b10fe23fc31b8299024203c4906806f00321c0c36b807300da018c17a830706060c148f584bf1026245c323869b0d2212b463f8e411a4638fc05e804d088e42a2695c8a510fe1a940538019020e02a400d9217021a07a447f8121241603c490882f5060e204c48b86470d2212b425f8d1980e601b4031807100de381c68c8d2b1a3a315468f8d2902e643e2703c07300c601c403781391bfa381c63d8dfb1c0a02f487cc04d0332)) (q (ReplayFast.packedGroup 6 0x10c5fe81391aae1fee2178f748333320c0228043033248a430080450ff607dc09c8d688ff7031405780ad008a010401a804b0d7e1b1c86a86b70272344c6b480f30ff6092414082a522b635f2914c1391aad0666058809f077a385c24a8c83085a108c0cc50f9a452011487c81f51d9d49260228009002a37145f34e17990602b402280131c2e491e0938d289c2f04c4056809f00260024040842d0846385c716c81b213d385e0228e51079e39620ccc09f001201fc09880c5015a01140218035002608c411c81271caa385c7168e511c460d9c8b286c100d206643564c83808a00fc67d803f008a02b400991bb248e427c6415247a37623cc09088a0a377011402084bb0a02143c47dc1d7237623ea922c0ad0026049a912c017001248927dfc21d00f111ee28487ab0dd50d46057809f06a20a442ff847a86a30d447df52438af60722920c7ed0cb13e4e91f8cdd079e3e4a91fc3c90782336a91ec50122a948ee05780ad0d4e1a641955239818e09248685223808a488c91ad235079248de1e38faea46b3e8c919c3d11f4148c661e83cd186548be4368574a45b487c61b522b83ea2dca75cd229018e01140218eb91aae087403c9145009548a613881f721f145f60a8917ca44f2004193522589fa0e5a911c045007e337467183c519c133461e08cd0a443027c0048080839b07cc0e6521f802e0024317839aa43b3a4c1e38e8ea42f07d476e4f29a42e3be230ac04500863cac30a8f28a4373bc41e88eeea433084c19782f2a42f07d4424520b8c4a187c25c520982ea2342902c4df213d3f6e7eb85f31fb5480e90181f503f23ccc3008f0aa4073af477c81f70c023b5281fc659207e1faa8efcfa122bf0f0c7cb4efd802e00248af4eb39d923bf2702d1df04f934e62bd8eb29a5334a470281351a7134a609c81311a5147fe319867ea3fb0fec2dc51eb89ea14e28f1c64b0b6146ee25f890ca1330bec8494f3982964342770c72f0fc5315e0dd911a98ab315462b813518f5315609c813118a92ef64438cdc875700141d5492988060e72471c5c31779221e1e383cd1f25207e35f87670751075e0eb8887103d075e44388e303ae01140218009002a24a41e38f2b1dc22052494c3bd008a00fc00b800919f60efc8d78cf4910f238c0eb915521320b6c42080450086002400a8929110e0f1c7958ee18b5607d40e58ef0910f010c01f8009002a32e42d581cb1956169c44349298b56010c0048015039624a475e85af03762382471c84111c6247e350891f1045238e4718823008200fc16d901f0231238e2d788e299fb0a5479c48e39dc2075c05780ad008a00fc00480150b56072c47183c507a2337467e8ca50cb6197484081f319a217d4191906a91c721dc0e985a711c546be2d5839a919306ec4644ee18b5e3b8287cc045008600fc6598eb903f23c1a770c1d711b218560228043007e0f141e88cb283af0114021803f21f2455441182db03ae210477085ab235e185465b8f29079216bc46c46158c82420434a85a7092e17cc83582f50a4221ec483890111e618f42ab82950cc618528d7c6411e6f011402084b89dc33b842d389069dc3074c43d49298b4e16bc77048878376221c0e9892883af43e441182db22aa46bc2d781d69a4b07cc0fa8cd6905f21b415141d7808600fc00480150b56072c0eb8cb91e663af430085f31a4a3c2c79b81f9018e09348fa804a83af002400a85ab0396169c01f81d7105e07d48f1482f807e32ac77c81f72375075e022882f10a2075c7f285f323fe18048f591fd1ef147fe022803f1a16160467d51fd801200540e58045018e47ac7788d2522ca47d68b0827ca3d720f400b8009078616041cd8fda9fcb02b402280411bea3f7415385811f9a465c7f25081816202b40228041210214aa8f1cd07008600fc65c8009002a18042d58cd7039607cc65551bb8012005430085ab03963b528d7d0f905ba208a40fc5af103d451e3b08384a1f3455484cc0b1015a011402091f90d2a14ac3209081893612e238bc71703c141fe056809f031140fe3d884f50a6d3e9617e87d3066a3e763ad880a9ed3417c3d74efd808600fc6578f0503f23ada764c1f703ea3b22770c87703a6238a76dc1f710293ace004801503953a7633a921a9ce71b141e3804c9cd74004327809a839b09240e646ab8d56076a720c14b029a41fa715d07d066d38a61b283c1075138760ca8e1584ae076a709c4711c2347d43c44e0f804e034402d4e0d88c60eea703c69719fd37f62138dfb86de10026d8c6490d1d1dee1f785cf0f9e1dea091c4cb024536b601c815321e1330e24e837d0c550fce27d83f31985366e068805c8b17162c2e74d839d4619626b3c5b30c55351e2a4915508fd3516020803f1a63060c0894d25837a06dc4254d21808607ac00d80b88f2f1e5c09f4d1d8bba19143464d1b8c9e18aa647c5c1191d32b6353903e993b193c25b4c8f870615b2457c15b221522b61fd84388f03156c10585ba883b1f5c3c0841c913f193c259487189da140c2664859801a46ea41ac2fd066d20c60178086902301cc0388f688fdf3e7467283c31f49129e6578f0f07863c4219ec85500c5074625f84f51cbd018e19e84a710b221c418180a9013a01b4005801b03d220d444f81d103a622bc3f785a1115a07240dc8ca11a8a02f46d8806f1c26) (q (ReplayFast.packedGroup 6 0x44c40a45d3808200fc63b83c5078231d46388e2318a623ec8aa8041007e150409c8c6886a3195c33f41cd832a07320c8c1450321063e0e2857c82231a5c3464035822206641de8043006a0f241e183c7245a063c2e98f331fae48944068d4506a23e0c06386b103ee092435f90d5219234e477c8b73032a0a940ed8bbb1fca3f8a1a8c0ad00260d446ca8127026a398a406c3bd031e066401a83c707920f0c2e98fd7244a010c9168111015e1a8c2a9880d1f06377c40a91b30466480a406c0431db63cca2e9c041007e174c406480f827204c469745d39bca063e91e8199031e00d41e483c70222010401f81d71052044c2e9880f203e010c799834f1f0607dc429480f83ae0ef41e483c3245a02c404f84951eea010c6ab842b06860b5c7938fbd054e22322e9c0ad013e0d2c0c6418f831e00d40cc83c707860f240218601101e34547938fdb0d62092422785810d7e43543ba8bbb18e6489c2e9480f833200d41e483bd078e010c77e92031081063e01a8199078e0f0c1e483bd008a01047eb84bb0a0240fc0218f331dfa3ca201ac03511f6066401a83c1078a00fc4078cf3077a063c4868017001246ba0c7c3bd033200d41e083c5007e203c6798043196e02b40228041002646ec25d85170a02208c77e8913022635146549227064e05b445e909f032a0bfc3f68c87031e1d6c0f9833a901f00d44078de511f7011402084bb0a0223ea407c041007e203201ac041007e00d4406c1131045064606590d0806b04440cc83bd007e064468383bf088233d44078c83244a20346858cdf007e00d486d806500d6319468084272441342e01f8b770186033c632835119ad337e01f814b248a3222406c0ad054a044401f81911a0e0664220880d015e010c65c82a719de0cac64183bd077e33d4912923b0585320e0888199032200fc6838441101a407a407c043007e32e4124825719ae17d4685480d808600fc65c8035069e0d0c66b8cef0492033c153815121b6203416b880e832300fc0218cb9022237940c8834319de41fc15382d710f5064604f8de5032131be34b86788dfb188431482d48c2b0d2c33c4111a44600fc08881990c2a48fc6714615807e01040888c6f03321854201841f19be111c1b48c3b0dc61bf40a5924518fd30ee3bb83ee8dfb044401f804121fa31ba30ac3bd03ab005c00483968223044406380bd03320f1c1e181d51ebe3d647118d6483ab1804911411183320f1c0228043022207548ef8f1522ca34e476e41d5822206641e1804303aa3c3c35886011eb10756088804b0c0234e47594111a4461854088803f00821bf2088c6bf21aa1b040cc83c9077a010c020803f006a04444068c3b1d2a377478b8d7d01e605147d4844706d2075261dc0410d7e43540cc83c71d26376c5e7c14521f907560ea86ac9777054c87e41d583aa1eca30ac1990786010c78783c71f2e1afc3ba8045007e17cc30087ef1eb2113c2c0824d0b9d06666418041008a18540cc803f246a1bf608b8de520fd18560cc8c83008a2f3c6d086151ef20f447bb80451c4635a405e8045008237440218f07002634e409a90f91d9e38dc61d8b7323260a9c7b346159b42066464180c70dfa388c30a81f704921ac436386b7177535f600b80091a27107c1cb46fd9a26031c5e783bd008a35f430a81f70d621afc36090d50d9a1bf469c921b1b0e36241e88d8a9b0f065400b80091b1a087420181bf0ad60e626bec01700120e5c6be8d3921f135f620f8403018e0114056804b0d7e1b0486a86cd1a723ae41248c731b1a35f46c3834319693636022801500f23efc10982171c0a412c7614d87808a00d46c68d8702a646a2689c0c7008a0ef40218041001200546dd8ded03ee0f446f5804b0d821b1c36686b71c46344c71f840300f2084c10e92431b6538fe0208045008636ec124801700120e642bd827d043a36ca711c09f001210b40404e05808a01046d98c731dc536860cc8c83008a36847024de58a8245526d0cbcf1b420d0c0228043008234ec0638e23079e37947908e171f71388e0638045008601046f68f2b1f86385e0fb917c9b432f3c0228043008234ec70b8ded1e561ac435f90d5203e15049228fdf1b42396270bc04500860f3c79086b10d7e435480f8045008237942a092451faa39446d0c14f21f92f3e1de8045179e368430083bd008a005c00483971c0b38141e883cf1fa138167e983cd1fb936861a78045015e355c6ef8601236608cc30a921b03ea21026abc0ad013e445a5e7c601243e48c20cccc83008a06647478d571d0e36849108045179e0d4421784311d360f347524da1808a02b400992469aaf01140568013248e320c0cc8045008639e435886c70d6e09240fb80c71777027c0048e04833306640568045002604c45dd81271cad2eee00980ad19060f340938bba988713ec21b4c3b808a004c124825523263d9a5ddc131018a011404f8043008200d40048bbb1a52388c71f8da11ca202040a28431084e39541a8806b087e38dc358824921512ea617d9226833302b40228041002606640a28143024e36820cccc83077a02c4056809f008a004c70b84950332355c5d48c3b1eea13ec84f8d289877011409c8b8e975302c404f83bd092a01140208423085e3dd45d48c3b00d618042f98c131886112c91c4d578162027c1de8495008a) (ReplayFast.packedGroup 6 0x475a97bc1d3209d4bd64ef81d316a14bce02080ad06520b2a978c519020a12f27eacfd523fd4bbe0048017007e01141ce83e8a45f48bc15152a5837a4a9242ec03510b90cae05180a106554bb65428652a5d7097c19552e985fa0cd2973c5171bd549a60de926885871a6416147218e420892972cf9d0d01342e352835c905f20bc2b745638c9618ac2b18d0aa5c7184c26748018c662002970c6970d214b7e34b868ea5bb1a5c6d85277837a49da950c1bb25414b6e304848ea5b338dc839d07324ad4b5e2998f8ca5ab0b6c32f52d38c721a0a390c7210f7516160e98584a5a3220415152cf85be47e2966c4b70972118429552cb816a1252964c5c905ea379a963c757227d4b1624e83b106fd4996932866aa587127431552c18b422cea95fc7c9100a1a1295ec2d71e994aee2808690a573414c329470582021c1295bc00f00460e5a535c6370c6a29aa95acb33097e2bea958d2b115a14ace13a8334a56312fc5614a858c6618dc31a8a84a55f18bc63752ad836e0a8a955c1b121e94aa60db9256a54f1f243ab833aa4bf1a5492f52a5a4d60c9a417c60b105d262e0de81bb13152d0e27a84f116854a8e2368536a54306f44c4529f84ea1ae258fc6330c6a2c7a94ec1b713b94a6e27b84f516312c5e27a84f7162d4a660ba8834a52f0bf47fe5295965a28646d089caa52706f493d529189e213d459146b98d721952947c63522514a362e482710c054a2e91d8b3ca513414c844528785fa33f28a5d14b21114a162e187c8a50706f40dd8980a50307a42cf527f8f6e1d6293ec0310735498627e9260a4f706dc4e65279891a152a93bc1bb132149d600790e49ff3155c31a8ff8a4e71ccc3dc90b0a4e30a5431e87c6a4df0bd4846526d89ea2cba935c7e3211e0a8c3088ff8a4d306ec4c352678c9a0b42932c75b227d498e8c086029fdb126c44f4ee19dc23fb2930c4890a91497e31f868ca4bb119c2e48602a4b700b404352598306153292bc2950545063e0118011031d49560718290a11709c4845437d88be02e20c7c37d06de063a929c57d0b5a0e5a928c4f509ee2c12927c02d0101493627b8b0aa49713dc564524782ea42ba922c2fd215d490e138823aa47f114c2a4523b8c6a195291cc1b1054548d6229845f0c0548c67e68fc3077e3ef2916d02f0add3b8614a8ee0a45309b43014e979bbe3a5c72752258452180a911c60920ed4886323862aa25f44bc3a34ff385e23fca77ec6951df922de01a88b6a43f0484730521b82c20ca2903c62d0d3e19e2902c101097547de8a58652a3bf0b945f051d78c760bf434051bb9d5e180a8d7c69b0d1946a6325859ea32f19042595071a0e2357a832c2fb064e41946af518f8c8a167a7eacfd5100d4616312861f0965456e8398680a25f1f94844512182620cda88bc15f025d43e677086589ecf19847b350db8fca19627b1cf5f1d0a14cc7b150bf82ea0cea84bc49f0c55421606786d4a0ff140c913506b82ea0cec8988654a0a318b484250458022072a81fc3b51a893fce31690968673448419c4ff1a0a219627f4ce6120e2446a7f2ceaf04851d0e3a18d5e900320043294fe3890a15227efcea31fd93f6e1c981c30af93f563f283269f7f055c0c34f7982ae02e27bbc28b19bd3d9e3e4912e9e5300e485f4f1d85f61f6a46cc03511b13c1e05981269dfb18fc3484ee382ae063276dc2670c053b0e761852f0a6a2f5a71cc2971c713b4633086331cbd3b0e5ea8533189d3ae61708c289c270324709477b88961dea759c63b1fe13a9633290449a2b032468a4e73819239ca74dc49b1e610c460a883109d27031c7f94d8b81be362a389c06d0e25048e0a78122915b13ec4564e8784be463a73cc699240d395e2768f1c8407094410147fd819a1ff272ac44b07e1320e21f8c8298e3058c6384e5182c64812420c0d5108138fe35291f69c6f0bf43e94e2382d2465a70ac0d7010132d60ae8cb48fe303443f840f3807203ca3f3c0db0fcd381605e80789b671a6c6d948fb8b1e23ea6f6c69f23f137ae34b8d1c9b37009c6cd40ed82c603b26f3c69520d537961318fe8875716041d54ddf80ce01a47304ddb88ca334e13380b8994f334c65381f71da1334e0f981f519a537463308663123936fe33287d6844706f41114dbb8fca19526d9c3191b6136860dc85c32161363612e81ee9aff007c00681ca800746140018d7e9b170d3c0c64d89833a07b26c3c003075135f6859804a9ad318a41684d57a16a01321d6c36507591aae06b808487570eac3554d458c8e126c29084b29a7314847724d359a6a3932407c80f23ae382a389c03f01a21c4a68ac3d10a6a11da0ecc19504aa0762675c0d119d507262bd819f0391342e2b2802486a318cc1a84cdf8d4a180a641c367080a0fb2639c5911c190d561948355064531c622e84df0a55314e2b383f90b712dce063804a91f7187c30c8625034e223612e81ea908308ac414c02f00fd20561b284410ede1b3c406c76b07511b4601583e500b5195e0c48cad030d174e2ab86550fc61ed43ec86670ad906662c08e14806b02c404f804300820ef40cc80350ba60f241e183c71b7e379c6fa8e230c02345c6eb80bd03ee195c24a85f3080637e42c08d391b6e3efc3688e1c8caf010402180350332174c1e48dbf007e0f1c6fa86011bae07dc91e8df70a82))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c6f353f58a0647fa9f9c4f9213d4fc64fd81bb12fd4db6183829905d14b6e08081169bff15849b64d23a5b637fc6915047843a030482353ef8baa36d296dc1391a450eae22783aa9c07051c06686de924718f40e989228cff140c094906725b619fa69bcf9d106934ce2a480e10a992ebe6998baf02722df2699c13502622dfa693cd27026a04c469b4d279a4e04e47014d239a6604c46914d5384fe0a0410a81f31aa537fe09a8dfe8e5306ec0db89f08df71bec39453ed87923b3a160c1ef03d60b040d3420f8bd2083c2dd53eb835608429f4c45d1bf50dce1b98398a7cf06ac8255161a2c209ea9f2c1f900954f8e9f186c49c5b39440b18e2ca7c71e4c26053e185320baa9efc163024d347e03480671a3d4c26011802126111be60a286f90fa1400e0b39002834b069413181e89ebb0f147ae53dd88a2111429b53d5807200ec1574f6f855e4f5401c8f6ea7b70fec6f1523f84d607ba288c511247e1382935c101023120be9358607105d49ae9358654a7b3031c8fa8052a7af10fc23953d585560abc9e9c15121f94f46323868d0a424f3e22e8400a79b18a431184b6a79748d42ec85b8a79305e418b8356a78f127c25c4d0b85e20a2c68553c5853213d472482f70dde43dc17553c380623b1a9e0d069099d321e06380cf190d1b8631d86e0902718ec40987d2a77f374c22a84b2a1bf055c03780e121bd1ace1b386b2a187056c86146d9806e1b629dec5971be54eee2268e28a77301c413180b8a76f111c1b483a8835b08440d685b8a76b039c72853b382b2042c0c44347868e0cfc33c53b186ca0f041c253af81ae114c2118081002210029d6c55b0b7524964928756a757175c2dd52bba57614e29d4c0c700a5407e0628d5701e502c632080b1203e193c4118041007e0b8408c53a79c6e3e7499053a385ee237a9d0c4f30f91066622781950331249e1f585b8924b1d1446fc29705d50d4e14c82aa816302c432380ad22aa14ac46f882306a6010401f811286a745543238041007e208c08b834b0a02187c30b835312263f542e493a10cf1237e320890c897b191c02280410936148425e48a9995e160466e4849909222a449380350b5e237a491c29905ee0aaa454c03511be16b449193a3124a18d432a87e3211e315c45453a58bae3d0a9d1c0350b52237a9d0c4d50b714dc631484b88e17166c98f41d9832a1c2c0ec4fe389fa3f8a389c1690e254b5627c93709573198455c50578c861a7c96a4e4184ba415a373c1431c8106662c086e703314e7e1e6804c9e73019c79c50878052421a144c289050602e22f7c6450bde1a3a889c121099d3ab607091129d473a8c32a45e18bc23ab29cec51b1c0d4e6e1309186a7330c7418d80b8a3d705d48f553978a061f4a9cac02b214937962dd8de50b3d10e6036807308714e4e037807309cd4c9e98c9326a7230af4315538f8c523f229c6c29705f61cc29c5c64f09714e26313861f059d4e1e280854c92970bec4a5538582d20ca29c1c45309294d069a08a6ca703055c84f5335a66a2ba29bfcf0d03ea33629a5c55f26954df68329330a6f7156c2be5379844e180a961c64f25854dde08584baa6eb17248adc2fb22b6446a9b9c5db04b6180a9b8c50f1dc94dbe14b93689573198c3328ab8a6db17542dd536b8c1641da9a9c2011abd425e32590969d8f01cc9a94d6f9d8e3cf46b7821b1da93b1e7638215043a358a763cd4f042e3b1a9b4c2fb05d54d9e04e80a905214d96166870505c94d8e98c8d1b8936346a9b0d1c509c94d6e05b935a84b7096c13085baa6bf096c10852cb81424b2a9aec27503fd430605990c0a6b70294148415f82be039c0835359814602dc24a8602a6af058484f4de9803e37a29aacf2f1a0207dc7be535386de00929a8c36f246a10029a7c40108ba12ea998d33115514d362809226a697003c0119252a693272c0e98b2ea68f0a2c12153458a063f521bdc37b08014d0e23184baa683299c25f8a508e631cc41514a83a0ee1f4c54144c98e8a1f6426482eaa67f42048aa533d820242547e4933b84d207aa99cce3b0662382a99bc46107753e2e31d8f8aa66b2afc17b8a86a6430bec19b52d78ab63d0c2df819f264948761ff8f429ec73d8c19892d69927487464946e1a4ae1b847c5531d80d6112c0c849e38b02278a982d305263928d617d8a34932b26844d882f71375264e990899313294c2e9928f4299434c2c6508ec91d6d4cce0db81faa66312fc54b532f836e446a996cad705f62aba995c16909754ca605180a106510b4e0fa82d2a64f193c84b53258b7e176c1084e5f950a397a98cc29b26494bce02180af25e54c2e98c930aa64b0a74012532388ae1252990c2fd060e268a98fc26b03d54c6e279931aa63b2a441838a4ca63711b429e42ed85f641dc89d82eca63307e40f98caea62f193c24f829d0c554c562808fd4a56b4ad459f4b5182023cc425d849d07752d2634291911692140c5a850958c9e4252989c29721f14c4688d8ab0a61f0404165530d913e193c31482cca5634ac456b4a838c722a0a4acc2f712b14c2e7828ec919954c2614f9114800700f4001530795160c1c523530585fa0bec5205303820a3f2a980c2fb05d244ec34252ff8e7a201a97ec15b06510dfe24e837ea0e3446c17d9070a5f70a5c14a8a3ca5f334641935073a0e6) (ReplayFast.packedGroup 6 0x63405d80d301c22e2461383d1009a1afc36287670f2605cc150810b02122dac1e8813509822edc29791171856137c2568c25276e308a097c173054214b40c1817b03023cdc716810b02122dac080812f079e13043c986c5009a03240638c270c023032716c6170c3612dc280851702e60a840c1862f0c5a3ab47168b3716724be45554e2d854205cc0c1817b03023cdc30b861b096e145c25c84610a0215048ca9263241a38b2931c6190cda245c82e520d8c3219b499988a520b94656150817302f6060479b86170c3612dc25c84610a821864336941920bb4dcc05c4ead8c5e18b47568b3703762742756c62f1c5a06ec5698b39244e0bec5554e2d936a274c9138d5385f626a26a3c6372122495a5e3c4271bb104be1818ead18422f1c1de94331a8e50fc1f08c23048a143c6138441025e03240018bb7029a0c9460f4bc78c5e186430b866d0c5a16c41ca942d0912498405c84ad0bbe498c2cf4a2b93164a745154bc58c220a8a156c1bb0fb505ce15081730226010408d862f0c2e18b430d8d53178a2f1c156810105c20c0c4cc8a6d14d203fc25981bb0a0238b417a922714de35145329409147138b64cc862f14d206ec3168a6d0c2e19d4336835d1c5a1a3c537933314710ab615081730226046c6a98bc5178e0ab430d86170966140431689d10c5e2cdc0dd80ff052a0a9418182e1008203c482e82f510262cfc6a28b2928122aba82ec61b0c2e12cc280862d054a19d4336835d1c5a1a3c59f941b102538b6317846504c20a248ca81c717d614d45e142ad852a0a840b98113054a18b408d82e101e218dc32a87e30fc2423c39c82ad05ea495c6858c4b989618bca208986989718bc9494bc7808203c431786190c2e19d4336862d0c3623fc5988b2d01fe040425982e114ce0a5431b920d055e0ab40e7934905ea46a41ae84650512503450c4bc59aa60a840b98113008203c408d862f0cea19b431683a11c5a03fc08082e106062f145988b2d14ce18dc14a8bc70772483415682f520b92f1e59793490aae161c15786bb0f892f16317862d189611549f18b6117ae0f6c01b85b10be6416c6f5859717b22f1c95a8bc508a2095c06386b10a0e07dc35f88430f654f8e62584550c5e19d4336862d0a620f6c9a085b1052a416c6f5835d256a0bd44094e2d854205cc25681129aa70a840b981130cda19cc2a681670aa6010408d862f0c3219d43168101095a0b8418194430b6218042f9835d235209a471747f1a7c601320b9c2a10ce618bc30b862d0c36511c0b98bc9021a12e41ef8d9b0b622dfc2cb8bc50fe2325c3008bcd17a610ec1e5840f15d51fc65bf81b10cea2f1c121821d03e6261a0b9ce2d288e1fc4150853502e6043461383e71aa505ce30b861b09720f7c0b94d539c5a511c1508d9b02e6043409c8b8882e7366c317862d0b62185c30d84b9096e165c1dc859102e604e45bd41739b361fc429a803f0cea19b43168bcf0dd21adc5d7817302ea04e4037816325622e4c5c2905b06ba03746be8b872216354aa23c2a1289a514c5f0810d173a2f3c3758795288e0ef41f384c10a6a2faaa29d4550c5e00a40e5819f038e35aca249452a8ab18bc01481cb033e071c33a8d9b1cf608faa29c2a1077a0f94a27810d1842309c61185350882130471494518ece1e3aa27c6170c3612e2a26c62f0c2e186c5e48bc3021a071c01481cb033e512e25c94498cea0f7c3f38d9b047d511e6cd944582722e02716c6730cda154c06e854d07ce366c02e800d1c5a2ebaa20c1bb14351fc63178b2d0376272a150c2a10c5a25c2150d4411e6e24f40dd867305420e04a22896f0b52258425f8383079e0f2c4b58965091210ec3f88b74a88b18d487a829712ad0a8649e81bb288a25bc31a82a10c2643d2a22c827127a16a44b084bf12d63ab44b9933312ad510e3398faca88318bc4b6543f8ce6185c336861b09660f6c2a45175a2ea4edaa06c5c328193ab63398e2521420b0c73c826d23323ab22e9c6170c36148c08284b68543155c31a86550ba61f8c15087b50ae1351e339866d1a8e02e2a1ec169221535f612b82491839076e12481da985b15fc8ab85910b2e00bc0188c2d17ea2e245f08e1d017a35f2625cec318962f4aa1dc7670ebd404e2209013276d312e2988535189550e6213839ca86f10b46ec543587ae2dbaa19c3d718414e7e064939ea82f0074a0b543182f650be28c854ca85b19cc336851509061522a15c6190b7550a631b8ea2a84f149c70353bfa3323cdc30b861b277e02e2a12d331155d508e316862f2843287c0de8b36a83f18bc57a541d897e2cb28abc62f22ad506e3168a6d167e0c1c55751998c2e186c0ae91989a8f14546a354198c5a244279bc6170c363cdaa0bc6730c5e002c0398437073950562ef8eaca827193416a54118ac216ea999c1bb25f1161631e8584a24b4494999540f8ac217942dd4feb85ee3fac19a92438402490aa06c1bd105d07a6315859f034e07a2a05cca907923bba0f4c269058a07a2a04c1210fb5501e0dd882e9ee70f347b95327a64e00929cdc4652735501632385290d21484e183863706a6484c193540388ca11746da540189360dea1a9c1d306a54ffe06380cb019e3262634c14b028631a29fec037018e091c8cf53fba7ca07e48b052a58c66170c95253f98c9e040425c53f7a4be)) (q (ReplayFast.packedGroup 6 0x24a620293bf18761e1a239c271184510f6142828b087a031405e8bc322722dfa21ec601087a17d4239876f97d60f445f644738c32089c2dd443d8ede180431782850516084c21e8beb186a44e4113803117263a744949200887b1dbc68a942d087a2f3409c8b8c887b089c74e862f042600c41ce8403087a48045bf443d8c5e00c40e58015044e3a741ce84030426480402686c90f1a2df43fe8473172e10f40b19210a85b51145e14d158ede18bc11a8be5005e3454a15c36f2871345611a8bc317d2013421f86c90f1a34545f6476f8ede507e115941b8c324f8e2fa85ba8edf084c14582850c021dbc1c08673087604e45c98b81079a089c74e804d0d921e343fe8b97285611949df8b910802137c5bec13116f94efe20293d68edf2f0c5e99139079a2dfc3b786cf26c3440402652118c5e19d41468eaf231201b490840fb851618b407d922b85ca431e0978c2881f704bc86380470c5e35fc1458bed1d720a9407d8117175a48ac3e890390d8a4d8402680c90c0231229b0d0c70042003431783bd0736180461b83cd189148ae1528099011a05449158c310572300a75cc62d1d7134160648d04a18f0034146828b218e4a743f380fd289d4b960978c02a53b04bc5bb52938c5a0b845b550c7a18e4892931c6d308e52f46204813917a1491e1728fc8a44b18b41728b6a9d3b008c0088e9ca41b04e45ea5157805e455a8f9c17b0a9546562a28c06929b05ec2a6494b929625324a0c2fb05fa28f249bc94102ea24da8b3c52b1c5a02e28b0c0eb024d45161e08960946b0bf451a512b94de2ac417b8ad8936f4a0c4db4a098b822822864c0db20bb00ac02e4fe581b601827b4c42509aa4fa2756c1211e3923b627b84f511da231c47f4d379a6e38da716c0ab014e01cc03793609c47094487d4d8b863238926bed06909a5317627a9246925f111c4974c5989ea19940ba92a6985b30b462c821518b930b610b821b193d30ae05480a700c60c8a612c07300e216fa610c49b09d12ee633885d7244a4eaa5d5c02300420a7a5d3c4f515512e9601084a11bc64f7c2704ba189ea2b425cdc669280d2b6e27a84f115b52e26038807304312dee290917e96b70bec972932091f7473c47d85ba8f2b0bec49293208e5f19cc336855285434514702428387ea16e20eec67500e201b411f80628337186433683b320b905ce00d8071001601b474e8062825f3cdc15086170c360a0c0ee812f022e0f7c25c412f825e05cc0cd91991b151c263da86118e5e18442b8419b83ba0a0c30b861b03360eb61d984b886671704417419b82e60a8408781dd03360a0c30b866d0c36466425c84b70a020f5c1ed86030b920ccca1a8b5d075a2db49e986e30dd61b343ca84c51faa1c2403680d30bc2498a384cb750ce618bc5ad843b081e1dbca068b06875b2dd428086730c5a0bd4136868b1bde2d6c21d840f1616489c586433383ba0a0c30d861709720ed433683db0c060f5c25b81732332066c29d804d0d7e442486a870906660a941d682b904da37bc07b867308762eac5cf8ba716f607dc20789be875b05cc30b861d05aa09ac8e781eb237e37bc00f8193024e0eb49e98ba1173a2dec5cd821b04050eb65d2916b17710cce0b9862d05c248fc1978343075a0cca384c17317464f4c07b8c0f054a0d0c711453b8192031c60b43ad8d7e1b1c86a86b727a62eac5cf8ba3019207dc8b34333981e2fe40f0c0c703ee1ac412491f283bb066c141812f02e60a8430b861b1e6e466425c84b708c214041d68d8b0c5a4664a0f816d0c5e19b42d885910c06119c070818d15e60b5c4de9341037613d414a82a31ed214ea0cdc2a102e60a0c1de80350c5a04bc8cc86170c3612dc25c8461075a18bc33a85b10b2e30845c483d1033630045fd80e1092a18048d1842d0062090c6258bda83370a0c1de82a102e600d4316812f2332185c30d84b7097211841d68c2117120f440cd82d706860d3c9a081dd03ee274425f89ca83bb303c15381dc83370a0c1de82a102e600d4316812f2332185c30d84b7097211841d68c2117120f4431785b10b22165c2bf816d0c3a4ac417082a50e0a0bd4612819b0e12432481c86bf0d6203dc0eecbab0c022e8a0cdc1dd03c2077c0cd81f7054642e41994c2584ae35f43008c4c98472fac3008bde83bb06540fa81dc9713186c30b812f0c5a12e431785b10b22165c2bf81730542043c5ae8b6516f22dbc12b8b8923460b8401882a516c603dc0ca912a9843186c30b862d077a12e431785b10b2e043c25b83cf07962d745b28b75196a2e26087862d05ae0d0c9a082a716d90eb633a811701b2366ca2a805d17c2002c7f28c4a850705cc150810b021230841508173021604245b58283184e032402686bf0d8a1d9c3c98b89070213042978c2b075a12b41f443ad8c5e18b42d884ad0afe0eb46114b8982e60a84085810916d60a0c61380c9009a1afc3b38b8902fe0564020812f02020c0c61284ad286630ac2978af2984b186430b866d0c36308c25993b7184a117482e4283854205cc5c4817f021604245b5862f02020c0c9df8283038e312c5f04283848a0cbc33a866d04260a0c1ac8c0d04d2031c5fa804d03ee4582610cb6b0c5e18b41de83c907a20f3c2d88c23184e308461686010772468c9de803119412e260b982a1021604245b58159025e) (q (ReplayFast.packedGroup 6 0xe7c3888cc986f216e2662c25d1a412d261b68b48834f069c0f5459d8d1218aa2ccc5990b3a18aa65ec68d0c3e16e2185c52f061530260a48c08997707dc9d44c7d88e2100c8078c79898e142263ac0c50099000612a800098db0efc7914c6b818e4f92626c59703d530f60b2932a875f1bac3b883ae986b037c8554c2d887e302e1b383ee8e2f026c1dd400182a20a9c87d80010e2d3026221901097032e048004bd987be165c86583ba97af00fc06d80b897a317cc0724bcd80d209448754bcb8192014a5e4c0cf08ed2f0622783ae977f49d402e4bb787b241725c0c01104ed1a1e3438f810a912d261eb8c7295cf1a5c05c85e1234e381a525ca4b19ea0f1c7eb4a4b877e0f0c683497b92e2258425f896a811f292c047816902b616bc93c897a9497166c231839f07760de42df497b811e05940ad894b05720c8452584970c4a126c2df859b05ea17244bd4a8f8a6639fa4bdc11507d625cc5478969100a1e643fb887112f52a3e34086331691292e04781691732252a50ac5c30b8228524afcd5313a525665408ae705ee2aea4a8c95114960c1c547495185fa0bec51f41a7894a12ac0d345d38ba614424a5c59b247d174e4ac895e8a23252c4a84479a60a4cd2127d30705f60bf451c421b8aae161a047c24f0b3609ac2d9839f06ea029c021870b03de003c04784870435023e02180a7049e0dd42cd826b03de1c2c00785b3011e100c10dd00f0ba64d8a0b5cbeb17ca103c5c0408f8436010c053824f06ea166c13581ef020a1c2c0078bb1033a0284047816b042601fc6b1847902723a0a0b5c08f0436010c053824f06ea166c13581ef020a1c2c0078bb1033a007c050816b1732126c5df8479842646cc03f8d6e82d7084c2cd826b03de0414152870b033a05040508163094a0b046188bed17822eb4128821505ce433c60c91cd1c81023e10d8043014e093c1ba859b04d607bc082870b001e2ec41528193011e058c25282c1181230c45e08bad1d12080a047c21b0086029c12783750b3609ac0f781050e16003c5d882a503260e7c1de814108f205ac81185f50a22023c5e48dc8811f00dc034808f0fa237d46f08df71bae2f2c221824b0da914466838cef198e342463b8cd7019e110c28844798b3609ac0f781050c9e11e45c2c49b096d11e6385801f02590c2e2218d04811f1b8c81c90ef0d8a0814047804c84372edc12784630b3609ac0f78b9928020e7c243840309360414385800f054a06740c9801f077a17d41ef8bbf02ae0504050830b042601fc10d8c2d17a1086e6b684791aae1f445c2821b042a34425c2cd0f042e36ba23ccd6d170a355c3e8430b88f20c2c5c28bc997921f425c2c0371796370c6ce8dc71b963704125806708861b52185c30b17921f445e5804d0d7e442410290d904a2373a185cb85234a0c2a23ccbd108f22f345c2820488f31c5438d90dd0f1a1f446368c7518f2033c297847897a3331465e8c6b197631f466480cf0496110c79c4bcd840a43641288ccc9797031c0648dd497931b8c81c90ef0d8a013404780c70192081479d4bbf825a05aa5dbc043014e093c1ba859b04d607bc082870b001e2ec40ce8463073e028429184a5201e0b0424386750ce617d49de823b00fe10ea5d8d3191f912ebe07f81169733041464e4b938d2e50125c2cb851d7e092c7604b85848e09447654b67819238449df424f8e1606a42df40fb81f64a74127862d0516431c172810f025e2f52127c28b049e0a940978eb8849f431c316828b049e0b8415c82bf042604bc5d68b67186203cc11582350dc630245f690ef032e09441024b798c5e46c2127d2e5049e2de414580fb244a04049494b79849e0a2c5bc810d218d2de6316922a849f093c0978b6782722e52372c12f17d9093e372822b0bea093c30080fb16ce2de4a274b6796ba2d9c5ba8069019a11147944b79804e5122372c5f5045603ec30b861b16f2009ca25424f849e095c605451180d2388a21ec6e321de080a07dd41f01f604bc5ca40fb808e03ec146828b17262e64145828d170a084c37280c9087a013490086bf0cea06c4120803701f6019409c81350a222f445d78e5123262f5c5e5844302aa16dc3d9825917b11446288812f17811446038919302ae3b8c288909e973304d408d87df176d2e4e31682e5027204d45e48fbf176d1b9633a843d0362090407d828d051618040388b93027204d45e98bbf2326055c84f8ee3184e144633986170c3a19b4316861b05c21b9416a851123012e1621e862f0c5a0ef430085f50b6215fc5c28b93189a2e646008597187a0f246244b99817a2ec25c2c62d0c5e0ef42d885f5087a03241e883c7170a2e64316862f0b6245946018597187d2e661e883cd077a18bc10986c10d9a38142018395186d2e162bf8b99171e165c5c28bb183ea45948598e1c96ff00c41ce46cb817a4802239cdff0b6110f621e8227283510f6239941f17021b2c05e828b009a1b243c68213240210f4146840f17ca2dfc5f3844108ee04d42968ee317612e3631691de96ff0f5c365941f170202f43178213072a17d42018bf11c0a111493146cba83e2e0405e80650cea090401b86730c5e18b4146827104260ef42d886010bea308c5f883cd078e11145f28be724920e542cb8403086e2f6c702845b04ae1b2c8c481410f652df6017862f2855) (ReplayFast.packedGroup 6 0x4bda800c5010a1e47ac5544b4f969e31c44e98b3d124629bc4b98e9b0a02143c8f58b3298e30a5c8b24b5782624c825a7c9b515862b5456c921312b6291c74d85010a1e433c5684ae59dc219643f1908f22360a8c51c82931a3529fe2d6801292b30bec400454f8936148469c86470d2248840b0916083574b5428787df0a9d004e0d580130a1e148433882f10b8214044ac8a7f020225b253fcb3905e229fc4a8922692b303c42e08ae512a229a414a8813167125464a8895895cb170408cd13712d9004e63881ab0a3e126c33b93930a46143c2908d811d5e004c8e182f10ce20ffc57284b9077617546ff8603045a08c408c4ae58c9619042d84a7f96ae2d3c57291c914fd31c60d5851f0a46143c2908d810a0217046384d9d87b6180a6c0c0b1210131c62d7896d093619dc9c982f10ce23abc63884910c06172459c8fd5166d31c60c680f9022621661f38602802706ac291851f0a42143c2e08403093619dc63884dd20024584010885912da360426e849b109e147c29191610cee143c2908c712002008486f8013003e4e4c1788d9d022a044c17083df27153676757916109ba0bc43388ee3196a036405193290c060fa40f58d9d09560b526c0d0df23c619d46c050df8cea19042d78d81a06a12e20d5c403093619dc9c98ee509c2137425d9027279a12dc64e837508b606ac325903d080617046c084dd097645546ce81570b820bc4170811512d936762ed84dd05e23abc093801f001a07c40e582e107be328408b89429b03137481384bb22aa358633b86710b76082c1148d61017212443014d618142055c2a68ec10c05356e3238d4d89ba12da206c5d716f504666ff840307724fbc80785d510220ed42b083b7008a103407080e30926037412186750b2e169c2018395023200cc6ce440d9bfe082c20183b927de403c40883b5008a02e47bd85230d464b5427c90df0a990b4e2e285c1009e10342038d611b02318c6ad8d4d04aa0b4a158c52705612e9680084e688b3038422c43f787ee2e92841c06927f9392627a8e48985b10146164fbf807e3efa636c44118d939be34b8e6e977f08bc841456581b62efa107c565041d4b7e05e804ca3cf0a2c8f350c384be430a951c04327714a2616b93c8a4ff191ca134d1f80ca347a93cc06d282d49d606b9436899319942644f6382da3d8a922c6612489421e01f9086902b0efc40a4a83a1262a0a8acc69d22b1088e2e182229fa70bc49a34fd18c9e4bc2499c4fd126535a623d90fc99a716e42df846319a533ee0698dd899f3034c0404cf384ba461a1ccc02f06de109c1cc4cf18c4235a236ec1550cfa1b72525ccf114960f241e283c119e533c667d8cf1079e0f2c67c4cf19fa20f446784cfb99f63f4a5decbbd1f4149863519260a4c709a40f743398cca0ce21adc69b06b50d4e31e83529b6717746d95249851644249a351c982ea34da823cda124fe44fa22cc45912a540be71289532141323e2ab85c1205e323a7eed131264133ee67d8fdc9b830bc43528dc09d1b154c8038112969b04845a6493b83e6411a49cc64b097116560878060835718b432094010c55046665085b10ac204648d48595127212a41db9035035603a414f4939a3923a3493589368233046449d8937128624e41c18e8c896b137425a522f9756026a912c64305b61a7432f521185e6388a842c44521090d6e1ad8690a0fb41f41555201860e27f28f6c70d03f9477e0dd87d6a39b148474d518d89363cfa3ebc7d70cd61ee439b918ca34f170c0de87b5211e46365e2856ea30335b431293daa2f704743ca5165a64204c49b44d199a32422289ccad712b644de16d91f8934b501c4d25109838e454c0e550f58d8616fa867c4f3254517e62fc8678a1970a5c9174505897e11ac28292889aaf156c6b6937b115a00b41178d56a1674e645c985e0a14b164c91f45ed8bda1a3282ec63521e90d6e34d835b06b24e6c3475011a12620143a2879925c60baa800c127025a058c2704c0b8896302a2a3c0a30a8d3fd606980849faf175c6d94fbf81b222ba79dc44d0a620ea4794d45109810d7e1af869081231da436083a901220132563c2f7060e2b1a765c45308013b061ed8f7a9d7f112429885089d53112489b4e9d9796110440f492f80d624ba306c09d014e06322b6c7cb0c1a15b272dc5150a96115425d4d8f9d52396c0998d8e9ceb1a8c33c4e6d8bae39a632392de9bfb17142e08a22992316fc120845f1bf932365528b210f2a2b32645cc8b191a32440fa8e74991b07e40f98c8c991739b464581f71cd13a2601490a48e431c842b74e7f82d221fa720c1bb052e43d2711c6a31fe9387607c85b90b760fd410580b881f3176c07c4e118cde10ea6eac49d076e12e26e7c6710cee50c26e5c029022d0df6039804304d60df26e3c07308ba45ea242c4852041370e98f85ba9b830a2c1ac4cfb94960f3467d43739e860dcc2dc4d9da6c60b82110c22123da0a8a6b7c5c9275935b61fd85be9aaf01fc06b90549aa713d45984d1581624cfa67ac44302aa1eca4a9c26d2319174e0658cf48a2314442e982fd060e254a1d1c0cd0745344621180849a1f0fd46da450b8a66142a5b3c3cd16cd2f2e1e38bca874f0f4429783a71795014e8ba80528e0307d40ca8bcb037e1c043634d07808a02e400e83ba99eb09348754ccd87b6)))) (q (q (ReplayFast.packedGroup 6 0x56c5d480670246378469a803922d64ebc118823924ea40e47e38f451dce3ef40cb86b2824719d41788b4f027619c433b85490a9a2a0c05a815902b6004c5d49027279a12ec33d8511054a193c16a92c30b36048c09a8d97275e16e2091c0130cfa37e409a80f71b321b8c9d782310dda3f847aa82e702452ea681393cd097619ec7328e4d0cfa1444733864f05aa4b0c2cdc59b091a0eea5a7c2f10cee19c4550854d1506056ca02897292f304844bc4aa18a2e25ca541cd33030e153237ac58d1be51a0e348854f8586116473c433982da4e1a09dc6770cea19c4699854d02ae195a009c6710cee004c96a84dd0a1e206c24d84b70a9212ec325848d073d04de09d81370f29004e19c864f0c620bc4009854f169e1bd4330867709ea1fcc87b8a83049e1a0c2808ee5023a237c5454a838cc2093c62e454f95520ce432782f10a9e004c5a7864b0dea2cc45978a672426272a37acb330dea199455846f595b213d40ba912b215d0ce62a782f1169e004c24d86770dea138c2808339167e2d3c24d8aa116662ac433284f50f921d5c3d687e315b22ac454191eb21024ad4080884f25152a865a789728ff3199417b90ae86731bd43fc86770936138c2a782f115ae0bc4009854f0a0219846a9867116624cb455792bf0b92354c0ba907b21160ce23fcc2f100262a845d08ed10cee126c37a84e30a02004c2a782f1169e19845508ba10f9220148ff85c90ff2148c28f93930ce24ac41278d8112b6040425c8eaf1b392a868b284f50cee126c37a84e30a022ea433b86f52386459427b83fb154145960098f668deb004c08e91650a02472437a8f6705e213d45688ba72277426489d936e8deb2d3c6a68b4f15620bc45a78ad90cca004c5a781a30362047474082010fea1bd4541813f254e01d4910c271047947262a78b4f167e4594280811d0a9e0bc400991c8a3c70bec33087f30d0643dc3059368a39319846a987c90fe6201487b8aaf22f72b5c17d936b26d1459626e8b849d373bdc11e4d4d89ea2cca2a7cd4d169e153a6a6c64109364b542878d4c8a9f0bc4009854f1d362ac43388ba700261984335875b05e22a2c5548175106a28e486fd13712ad3a6e33886651d3644dc92881a30fe619ac87b875b0b56437c4da912f83762b4a86fd081150604c49b75081a64244ac19b4e9b8cca4944335875b12e6256c4b58d5b82ea4c8258fcba105f62e9a2a7c5a70a9d12d624d84b48a9f19dc2d783f307ee190424d83bb097213749ed40139d3616bc74d8d5b0a02153c5a7801309360bc48408b0b12ca04044278b1f153e2b2432a87e10252426458650819d36356c291851f0a9e193c24d867527b60fec84084dd097219dc6f983db08653a6e2a7864f0936437c08084b90cee0bc46ad912f23860e7c2c885010a1e19c489b8b4f00264f6ca08820122ca3a6c5855165a5624ad49be8b0aa25f148c28f864f093619d48b0809b2069437e6ad85230a9e193c24d867521be13748b084b91a36026c2c69336a1bf126c9ed801312c9420624d856127b6458468d4fdd8ca216c274dcac9161a256454f4d61a25e4dba2ccc6750b320b526adc54f093619dc77284dd193934e656c908915ad2d3e33b8802950705d45994a3d88a235a24a0cfdd211112d625a84e08a9f126c33b854f07ee0fcc5a78d391ab63db46b08941147a0fec79f93db25f62e949f78501023a13749b480eb150535865a78d391ab635842a74a83a1be1d2c4058a829ac3126c0ba8a3922f64f6a6adcd39169e153c109849b1e7e140438cce37100a201c405908f0e3134e62a7849b27b62d3c2a782f1148e0bc4545863b09ba047433b83f7093619c418387d50e96202c3e986810a02172427084b50976121c30183d7046e10ea5a7c54f07e619dc1fb82f11006126c8c6852327b6047426e916121be44ac5588a6f1d4a2cfa401c49b0a42356c69c454f8ce219d433b80130936200c2a78b0c90070bc40098ac90026295c17e821310062d3c2808e37100e202c38cc73d0eb61c625a7c013093619dc9c98ee509c2455426e84b7204e12ec325864106ea116c1dd8d610b921fdc585480385fa18ec24d86770cea19c4396908f02521ce43ab8e370d023e2c19a85010b9203c413884e10c064f3425d83db1005153e2908b7b169e153a38cc29524ae0bf47c58fa5066e413c5e780cb03e6092438c4b5784aa094477f4ae59bb208f225ac49b096a3b920f8c0f503e209ac9d641d58c4612e2009c0130b56075253fc2b30649075600981d515ca29fc2d6850f28492b960ea801314fe16b433b82f10cea156c2d085210a1e4ad495882fb0a020a5c24d8ae516ae193c98b84b9174a0dd499b4b5785f62a0c402880b0e8a1d6c5ab88de95cb25ec078810110264d0253fc49b0cee3b9427084dd097612dc1ba845b0b5a40f20eac01303aa29fc33a855b26f606c45724b4f8b66138253fc01303aa1684178867115ae2cec557840d26f62cfc0d8822d0c724dd49d641d594fe004c201849b05e219dc338904d256e07545d293c31d8e1684015840d073e2d3c2ad92c1167e18e41788ad7155e0bec4e889711d36201440590018e8a1d6c6384e9b85e21a0483b85c90a0216ec74d8229239e0b846504b4f893619643f187e10fd61fb43a287390f621d6c5a78a8b156226a455690011dca13747e58a39052a) (ReplayFast.packedGroup 6 0x34dc51c427b8a0204ec53782f71c9a3f346f08cef22d6032481c86c51ce601349cf8fc3077a3ef42528df306da168c81a9119073504ee17d93211c9a3f346f08cef0eae1d54033813b01921d14094868520ee111430590d104a60ba213bc12b15162b6452383071c9a3f3467783070c760a64409907722d6201481c87450d8a39cc174939f1f8608047de8b490dea16ea0ecc0310af6468a0bbc6711b9e080c33b855302da152428082c3025605dc13b8a9103b22a4a13bc277148629043198351251a47da13bcd37157e44ac7ef417782da05dc13b82f71fbe39349d38b4c84ef05dc13b8a79024244ac726427792b20bec53b81211c9905de0bb8a4f149a0766983880082ef2b647598ad6809f004c0918dcf0256013c72181770452004c0918dcf0256013c718823305e219dc1098277054a040413d837d03b109ee6d28e1b032e39e47059143028a39343e882510dc643bc10242778026048c6e7812b02ee08dc17886710406203c0ecc04f0246004c6e7812b02ee08a47188e4d04a208dc68f8d2f01c60bc465a810b021e45547328da50976409c6d38c8927a600e435880bd21ba09dc72e41778026048c6e7812b009e05dc0808da5054a38ec29682f10426390c13d81d9087a322406393fb08b211ee0a887d10e561ba222cce431c9a0ae471381f70fb6268a21ec10f1c16032c37c427b8496092472682b91c4d076600981231b9e04ac0278177020219dc338827b1912043c2a68e0b267204e47268d2f275e1c4c0ec427b8026048c6e7812b009e05dc0808da5054a38ec17880c704f6393415c8e270fba07dc70590b7196a054c732427b8026048c6e7812b009e05dc0808da50072193c15282f105ea054499c87d1030232d486e91551cca12ec9e6902708aa0b5435892a31cba38c42248bcc82ef048c0098dcf0256013c71d852d05e219c41018e4d0496390c0bb9339030232d4085810f22aa399425d90271b4e369464486b121fa00e40638e5d21ba01ac13bc44921d505de125821302ee09ec644810f04ee009c407427b85e20b8410980c727f607dc70d8e270b4e36220bbc24b02ee382c085810f1b4a32245b990b527a505de0a38176840743b48ed404f824619dc338827b0a9a013c101810b1ec219c4091867704f61534101810b023a08dc8e94203809e048c338867704f625348aa8d330a5a004c25d90270d621804101437da18617ec85042039f0a3df41be8dd6809f048c338867704f625348aa854d1a660474296801305e219d4101805f279a12ec813843d08aa1ac445791db258611641948269009d116685083db18e5017e080830300be4284192443da2aa12ec22a88af087a11646fb814f08921acc3d390830dd911668aa84bb08aa22bc21e82470026084c0a5916b0dc61bac87787ab0d661164090820688b311ec2258fe711ee116223dd16b0dc61ddc81c814b048e3ce484180c11a12365c675927508063f641b383ec887b3d4c6e4837d829e11ea101c1230cee19c413d854d0a5a004c178821306fa4ebc11882390a12053433e843d0df6080c7a9847b1b911bee77d8db708f7132c224847b22d5080e0cb82030e2a440486e8c6b22d61bb663b810f1bb910f67a78ef51be2065c21e916a8cfb042c0848fa9049605346718037018e3ed403384cb08921b6a284cfcf1f8e3d140a784cb089214243d287a721ba420c8b58cef205a37821bec1230ce219dc13d894d22aa1534699852d00260df47e7814f0cfa378425d902722d61ac43758fc70f561ace26584490a1119f60858f8e86fb048c338867704f625342a68d3306fa19f48e846b18ce21bea33ec0c10496053413881230ce219dc13d894d22aa1534699852d0026042c08784bb204e115435886b30cfa1bb437dd0e106ea403c7f1820b0b7617a438846eda6aa37c4680917d1e5d1ace6fb8d091c2e3cd2358c271254608f40ce870b0b7519f603384cb08921b6c79c803718ed0df61258d971af6042c0878d1718ca45ac06390391e721b1422484510d6236446cc837d1ab909ee359867d1af6048c2a0867d0ce21bb408d4177819609ec37d81768cfb1acc2a085150a2e1464091867d008e004c1788113008204042568303064a04c40338ea71d32053469f8037275e08c411c823724ea035c05c82451d563a0c7388e8b1d420d9c2238197018e431233ec1230a8219f40988c9b021a36aa33ec541024619c407881130cfa1bb667589331b351ace03a85410cfb0474407459b8c9e43345d84511817a012a09dc14d02963782091cb4f0026048c28c851502760104256812b0cf60bc44ab8969024239642cd85471bde14441948d348b37255c4b48121104e04ac17886770ce2154c40793af046208e411b80d7017209147058e5d1c7638c470d80cb032e00f44ad816f125d04ee00981230a3204ac5a7867b05e219dc338813b26520ca477b818704da154c40793af0b7904ee00981230a3204ac28a8b4f0cf60bc433b86750ce204ec2a9865701a634d4288c95705f6256a09dc01302564014407806d275e08c411c823724ea035c41180b902760c4613585bc83b3382c6d28e5d1c764c74733413b827636947268e311c3638ec71381f3062104ee03381311b563a647558e711d163a8473e803906ce0a9c0f981d882472d3c00982f10cee19d4338813b0a92153454180b502b2)) (q (ReplayFast.packedGroup 6 0x123468346e98cee19c42a484b7091a127438846c58cee19c422a909a8d67193c0ad83290a2e0b0c7038a83091a2d42356c12116511a1e19b9131064d0c16054832906091a1617891431d3519f633b86710aa61454131920b0afa35ac089454f8402488222ccaa108b1130e090896888b30bc433b86710a9a2a0c082837982b64f34923413b8ce2437c09d409b8a92026c2a642f9890a12ea131c675094a0f6c8b19034813737b465a8485279a12ec541815b013504ee45282630202116426188a10cee19c409d85530a2a044c06e80b90cee19c42a980dd0202193c009820b05f2096c2df93af060208f449991aa85f3040433a86272416158473542cb841616f2131c2f105ca0b2a09dc4c30a2e1164178813b013e09ec0c3413b85e20b2c1bc818105c9048e1788187020202e4009812b0c9e19dc105813b06020fe417c85bb0bd2048c314859b0971078e0f18263004a070c572857c86f3116417881870986145405c8101196a145c32786770ce20de425c86290246153c86186028a9f19c48bc870482471a1c09143798986116417881870a2a02e40808cb5002604ac33b854f06f2082c17c900f0b7a1a1c09d454f8986129422c82f1030e14540808cb50c9e004c33a862b0a9e334c2cdc64f06020dd41cf9319072201f4810454f898611641788515017232d4284c6711d5e177c30144c380261164165864f05e219dc33a86710a9234cc8aa8485279a409c25d86b108aa02e496184c305aa09b42dc44c383ce1234388445985960bc433b86710a32253417242cb8596255a1bec64f06f90b2e32782f10cee373c08084c30a9e116431493cd0972142428b851501720b2c08b454f807e045a284c1010229130e33b86710302154c06e926a88b33d3484a82690652153c8504177a66e482a02fc2f10cee19d433881770a92017c3208ded08b212162a6810b02b22a0a02fc2f11516004c567812102ee19dc338854d1a6615244ad8dcf0256121425d81010216017c71e8e25260e2b62242c2f115ae05dc33886770a9234cc2a6915500262b3c246895b151604844608455205e2b642428b51260e3a94523448585e205dc8aa86770ce2153446085490026256c6e79261282a403c6da409b8c8237b404d83db0e22165ca0982de88b312ec9e683db013610f62d3871082ef0bc44ad851705e22b64178801302ee2b3a203c1e7261d05de278843d0ce2101c89b81010c9e14041788459092e184c25c8ad70242404417a848509a20fac17888c10ce2101c89b8ad7087a146428b827b02ee140426182ef0e96202c8ff85c90b7a16e46da820b06f211fc38844c387d6230428c8201027638ba242c2f10ce2101c89b8ad7087a0404327817700261454280879f0f3a1d2c4048e6123fe08042e494110b7a40249d78301090a0e7a22cc43d0ce2101c89b80130a2e2ae428082f115ae18cc14b8121099e1e6c3cf879d0f9a1d2c40485551cc247fc10085c90b7510f61788a8a880f004c28b8501009e0bc456c8407087a2a2c2968a470ca20c1c56788bf117626d426184f102421e4422c87db093206cc356443d85e20b82203c5170ce22b6428c820302562a2c5678121260e38f20bbc51705e22b6433882f102ee19dc2a9840715ae37b40878a8b05e2004c02786710a32080c095852d087911669e093e0887b4c1c56784c302421e4c7258c810d8a440a203c50105e24c1c91342778ca20b820bbc6770ce2154c28b851905e209dc0bb43b1824213c480841778cee19c42a985190a2e14540c082f104f6004c09588c1017205dc05c8101041604ec1fc8e1d05f31894313920b0ac215a407783bb004a01f41c8848482ef040432780130602082c09dc5bf0b7a189c091c26b0e09013e17880130246373c02786710cee15242a982c30a2a06040bb913704f604ec17c850115b244e41a885c9050a180a180d00f06f612e217cc12b1bde02e46e38899118a234c46b90291116048476888b91cc6101c72e427b8202193c0218045015e12e419486290e0904ee0918dcf0ce219dc02785490aa60b0c28a818102ee0bc4009812b060204040b685010762043c13d8329017204ec48b427b8ce2013c13d82291db509ee091804f02ee0c041788013076210f414280a90cee19c42a9810f1b9e04ac08082a5030209ec343850905f2166c33e82e71b92331c7a884591e0519f66d28c891c4e321c8ae459b9c760b9c79e45099c9a3f346f08f6b19de3c7c22cc0c903ee43fa21ec67104d645e21d8c1231b9e19c433b804f0a92154c1618515030205dc17881010c9e045c21e82cb06fb12e49c7826919e10b2e165801107620172165c10105e20df46e58055004e4cdc0f382cb21863a6a21ec1010c9e060419480b9271e4c3c00e8bd909710df605493190b350c060918177020219c489b80130cee013c16185530a9214046e7812b05e2084c558827706fa17241808df51cc63f348b5813505fe1b8c6ca90ef046208e47a8843d1df10df65588351155d0c06109827b045208dc1198d1f06fa11141808459026a345a22cd16b026a1b8c69a8d631a9e43bc17f843d832e4502180ce4d1b4a34bc18082ff018643421becd99026a399a13dc6710c0509de8619229065105de09186770ce2013c2a9816d0a92145428082c30026373c09582f10cea080c0bb8ded0216043c13b827b1562) (q (ReplayFast.packedGroup 6 0x16a41388aad0c6a41aa137c5c90bae4d14558426b809e16b4998405f8c6e195402f804f05e22a2c55481750fda1d6c83c883505ea098e7368ab083c70e3c9bd405f809e004c178805f054a2b44567812103c6069c75241e3a60e140c1d841a785ea048e736912a80bf0bdc02f9428815304844e4405f85ee017c137409b85c2045202fc74502624f82027c01305e214b402f80a9009e069c0f182f704d6098c04d40ad8cee19c42a485530a02048a04dc26b0ce219dc05682f7013609be3f1907484c7098c3a2826f27c109ee22f840084df0a6431b86e7024204c45ad8d37147a47ea135c6710cee02b459f826b0d5a1e52135c2f702da15342808e37100a1d1435693e084c719dc3388757100a0cdc19c909884071cdc3f6907483c7017c338867705e202a4056804f034e2ac455782fd269a19dc338854d02da50a20d3c04f0152017c00982f1147219c433b80ad14de069c280813714da04c489d41a78ce219dc2a6816d026f29940908794815b191c056404f81520bc433b86710c8204dc0278a6f015b145c3488e7902b60d7a027c1370152017c00982f1009e37b433882df1b9e080c71289d305ee169c2d580ad0e76248c5a58b5502420ab2056c2f701371d149f081211655013e09b804f0136145c2d585af15762a744d881bb24ae1ccc89187c3015a169c55e40ad8c7a074c2ab8587079207f204dcded0c8202b400982f10cee19d433885491a66026c17c84851b9e0f6c25b9027093a1ac43888c731b6904de6f6864105e219dc33881370a02152417c848507b612dc24e843c826f017c10987190152017c09b82fb147104de054805f002628e414b8a65026e04849b487490e961e744059223099d02b6054805f05e219c48aa8517015a244c43d91550a02010401f8d3702da044c96740ad815a04ee020803f022e208a091c16d1a6d02b617882e101530bc405485a725ce048c05692f304f60b92091c0a90276017c0d382fb25ce048c24684930912120c327801305e2078c135826f02023cc418084b90a82044c67591ab0d0a0c142cc80b90c4e098a137c5a705e219dc3388a830a02489c4b8426b8a322e620f1c13b00be069c17d80a925ce048c24984830b4e193c17886770ce209ac13782b50a32078c2a642b58c4a2a0c05c84a503ce177c2cf426f85e219dc33a80a70cae0c12135c01302461224241837b0c4a02a42498dcf04d6006c038800b00da16840e5823d0bf616e2135c37b0c4a02e4131c5df0b71078e2a3818721560de20d3c0a902461224241864f0026069c18093ee824702a42d3812308b2048c33b86710aa60b0c054854905e2146448b851504f6060428480b8824704ec02f86770ce2154c0b685490a0202a42d3801305e24c843ab87550e8a04a484c86ad22f502a60548123034f0404338867705e204145508a82824702a408086710cee0bc40828a830a0204ec02f801305f625bc31c9077100a1d143cc84c312d213c497193688153193c09185190151048e37484ba815319c433b82f104c6048c2a386b31c4a02a409d864f00be004c54181e3030e140428a8cb5008a069c04e80df05aa180c14986270b3617242df8201260225e2131c64f05e219dc3388e790a9a154c72d85190926098c3768329097218a416a92a3198a09aa131c0131cb6193c33b86710aa61224180854d0a3239e409180a90276017c1788263056a12e4905862904de0b5215ac6770ce2154c244854d1f5a39e433a87110022458c70a8973023a0ad41598d22856b0bec69542638026396c32786770ce2154c24483010926153428c92a30621048e6e780a90c9e048c0f186e90a02145c0b68671226e04ec02f80130d5a048459593211f3a42620f1c64f05e212ec25c85170a2a32d413141238c9e19dc338855303c6048c25c41e39702044a091c6771f5a19c42a691370c523a3433e85b08153048c25d85190a2e0bc432784b90c52078c05482d50a2a482c009826309120c04137cef70b7d078e32784b9271e0df419440a9809e048c25d85190a2a193c25c851704c6124c66292a300861234244854101da127424f920b0276017c33882b904d602a40f185b10ca244dc030826f05f625ca137ce011902367c72383c90e9909ae0218e2f237e01b411e42638c520bc433b86710aa608cc16a826304ba0a346904263808619c4301826b237e37bc8e7823c84670ca412f9228824719dc338826f0aa6098c009864f0dd2146428b85010d8a011409d805f05e2048c0c388272652037c16a86030526189c2cd85c90b7e08049808972824709bc131864f0dd2145c28c86c5008a0bc433882330c06048c136832882471b1413786711be619dc2a9818104c6004c32786e90a3204ac28b80450276017c109930f021e0ad417d891702450ad67258e45190238d415a8e20846719c489b86770aa606040b680130a3204ac28b85010276017c1788229046e08cc86182851d5e4c3c6e3800b122e23b4463902305f61a1c8f182d319190ad612480cf273e07dc8fa426f84c6004c32786e90a3204ac28b85010d8a04ec02f82f10cea1504244848d0dda1c44142801122c638545c08113242a29fc2f9826f040225bc4b9863905d9098e009864f0dd2146409586c50ce2069c142826b0c061504244848d04c61c4415a80111c2a48520d3c6750c9e069c37446ed8926) (ReplayFast.packedGroup 6 0x16b446c40158b522362004c0350e0602bc04f8009002a1d3c43b883d002e21740e28291036e09d40eb4017806a1d3c43b827711ca00d400b883c83af010c0208daf19fa0a9c75a40178276197432d8703006a011402080170012004c9059155097214040eb85171fee239c96c81b10376494c47047518d4624cc3a847919c461d42046c08d00991d4624685ad25dd1d3e8dc813a84ef09dc09d474d808a01049c5472b999e334466b47198d4612343014703916e16a4466870311a216b441b88c920ba0a5c44a470ba3fa189479f470783f232e2381c5af116d1bee01f8041022d1be62ea85b08deb0c845c946f1a1664e6473446ed826a04c469e405180a233aa374c06f1ef11b9e33686730a911b4e3698d79019e3592369c0c101863d7a362c66d0cea0d82359c45b28011ac60098242894700a4251805d014646fc0ce916e875f0ebc3e846ad8c56136e26d845d06f51a1e32784b9241618a43424079887e102423886d300f11a169619326894700a40ce85ad0395128625184a100491a0e25d849b0a5519f62228476875f113c1d746098052072a242c4f90d3e126c6f686410a1e121425b45df8aa605742a445a58d321a0a2cfc4311bb1166e01681ca8b33124c30145718b82432a2a7c6610cca2afa2a3cc6918f6051463345378ad208342dd450980e2376a261c067220d123e33b91bd06c205fc4a944698aae06ec2b8417782ee409a22cd319272110f60b281590e0e43021d8d03b22d50df6034824721d50de68c593b68673170c13a81b90e410ca621b882908650c4e1898b1b0b8a28b2189c5c30b82284a169c1bb24e6315a131c5f52759048e22f8dfa80bf0fec6da404f841a15a40d74013809e017c09180131661069e31c850320ed004e0d3817500be004c0918b29155e048415a879505ea39b459f4123834e0b4c338831302ea048c4ab8aad135244dc51c82950c7a074c18882f505fa098a188d07d066d048e33882f1034e0c4c188817502420ad43ca82f5024644dc7368972824705d409082b505ea1e54091431186260b4c0d38013154e2c9c4e481750ce225a489b831114c90c4e009804f05a6069c5918aa90ce20484597896b226e299c9d1874713961cf449141a780260bc4567805f034e0bc456b41a78ce20bc402f8a8b024226d489c85ab15a606ec3ed9307034d0c4617b8e2b12450c162d5896c85f34e8c381892285df1d143cc82eb0c26123a176c16302550b4e178805f0b4e0b4c548801315c204840278ae305da2ba42ea94111b6a08041f58e6120d2395a176c2f100be169c1698a9100262b84090804f1686192c338887f05ea237c3a485e50d1a36d428083eb1d210b4e027805f0026169c5988175155e1ab43ca82b518b62cfa161c231047215f482c85be84d7191c1b682b10775094651a8a9c847b1a443d8850123d504de2f28db481e703648d5405f847a013c00982f1026e2b6c135829700be19443388ad1159e291c090864f01e64ac42d28ad50c6a19543f187450f32237c17782f505da0b4c26840f385e204dc02f8a470c9e09ac0098acf0242256c46088bd047a19d407984970c12156c12882c30c560dbc98c8fdb279e403c80a42518432080471c40f385e204dc4ad805f148e0404327826b00262b3c090804f15a208f456d86750ce2156c98b82c3025a0be43d687e3060a19ec07987490f3a133c28085d70d1903ce09088bb117e0a5c46f82ef05ea094416985370a7203340b8813906261d3c3a890dd233e03cc234843f1a1a2b242138da2860b19441788d3885f31d143cc88df099e0bd4169c5010a061a4456c42c38afa06c4989423d85e204dc009826b15a62b3c09089b503764ccc3ed82ad15b104de135804f00264a4417c8305026e08f40908b25280e272209bc013009e017c13582f9060a05d41698a65026e04841618a6e85a7004c027826b05f20c140ba83110026013c13582f9060a05d4169896d09864ccc15a82ad12e50c464e48121056a0bd4736895e85a7004c027826b05a60be4182829706222c942e09333037641745818b2b164e15842438bb8862304040ba8013009e048415a879505ea0c440dd8e6d16710c4688d87370fda0c4430486548623446c396906702423fa41009291091e134c28083eb12610c165918b2d0242272c99981bb16660ab43ed42f98b5a0b4a16fc2fb0d0d0b4e16f82d30026013c948826b00be19c40ba894105f22994595864f0cb2360c3f582f50f624aea17cc2d304d60b7c0908175052e196487c87e30fda06c437887450eb63924177833b00ea153a16fc26b009e004c16f812116450b7e1358013009e4a4416982df05ea358414b805f0ce22c8c5338b330c9e1a4428089cb0cb243e43f181bb0e8a1e6459682ef09a20bb610083eb04310b7e46f90db0e8d0b4e135804f00260b4c591812105be1f6c46f87470fca272c0dd8655165a18d42d08b2e85bf013c135865105ea0bec73692b485a71944027801304d612fc578817502421e5495a82c3855a0ad64928336847b199462c81a30cd63a0413881b10dee080411e80751c910ab617a8e6c84df1ebc3f28fee84d70bc4545826b00262a9c0278aa902ea19646c187eb05ea39b43d89043156109ae0279331135209aca0385ad155509ae027933105e22a2c0098aa7155219c41358aab0b822a7c243826f0c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c2cc467d819e19f2285c4430a152d960668b64979b05840954bb98912408234cc51923e50ac632382b087ef13ec1fb451d8d3214720cdc3db033524ee124893a976332442dd4929887e24a25d4c5011ec51c862e18720874f03241d34b81849a42125bcc3c71d392dce0a48ebe874705241d1450b8292142a1d5c25707552d962208f5c834719940d14b55943e2d3e50584bf14312d361c18964969719c411d4235846a42f25a1c6a722652c6e35381831265046e0c1811a8d2309249ec416582ca1a42294c52922fd268e17889a323cd2b9e248817f051e015c0724ae581fe213a52dc4f509ee296a571c4f716192b6e27a8a66938713dc27a89c28dbb114436e4ac789ee295a55ec4f516592aee27a89ca955b05d489f4aa181a608fa54cc0d7249d2a4e4c9868095070cb41ae4a7f934608ea53cd08f255129368e78a4c94ab01ec21b428985120614178835c863f0c7c2f192dc949f13dc4df4a4d83d6097411d4a4389e213dc5884a3d8926120c67b4a358c5e156c98b4a2d959217145014a09a39e370a4d2c1752635268e927823e9307045c079811482ef15740bb42c184ba0b024bcc48b08fa02e24acc0a5016a063228ec64906421474348489f873e227a4a9c5c12741253627c86789283473c8df823a926313dc583492f83063eb20d6c1ad0b7924b624d8523260524ae26e8c20924b0284052852a923f0bc4924491786420c7c240c481092202e2489c39100fa10d22cdc23b0b3608fa486c0fb2181241e8318552914318cc2768503257111fe23f88a101712406081868686b7143c7f6431986320d6a47bc317017123ce8eb928d25d1158e24e856291e30a5495542ef860e4e5c281812105de2012056c4890159239e9cb904305ea05b468548e58306235a470c50f1709235e35188d691b313bc57d48d7891213f42a948d38402479a468c3ff0b71218e3538862919b179c2f480b884a309445228251158e2a22128c25105ee28d452a465b8d2e175c32d8e6e9193423c99741d584ca075228dc63f0bae39bc92f81690a36175c8308e6f03aa099432e48c5851e41b245ec1b91ff11d4614a905c8a37146c3a847978f2e134a32dc65b03a90d6e32482d706b522e60519018916f029405a8186916722cc45b8409080a35ca45bcf95081e35da459cd791f4e102c7cb45ed863230ac42945278c8e149c2f648af837a260a378d27f0de122860c2855290db4ed425c450990da11a2004c0090a111ba600486e88d0f002434344a180121282342c0090d09123e004848e913700246794459801211621adc00906b5226600490f4912b00246e345638012158a07cc00901f11bc600486f091170024870487b80124f0a43bc00912a5066e004819a90d700248b3485d80124fda144c0090511214e00493988bc300242f0485180123b1a425c0092631212600488ae907b00248c448378012461a419c009221520a60048e86904700247574813801237ba404c0091ba520060048f808fbb00247cf47d18012416a05cc009017111fe004847e804b002401247cd85ea39a23e3c2651cdd1ebe2e18a088f5b13e440144ef881a13ba1d4c64909f20ea23d5c48b051e1e562eb8cde89df13bc31f8af1152e2bd409089bd03761f6c3c8c2f51cdd1d4600488c709121a5c28e8eaf23dd13be2778af1152e2bd457c8a0b024206f414b905d0fb6316c57b470395322a6c4fb85c31349182e00488550516175c3a78cdf2082122c23e84212732182c2dc44ef89de002434b85d720c21d3c3a887030c06122c2108f2d0b7232f4105861f15ce05a47374751802619e23a7c00920c2175c34b86170c3203ec737868d27564f2c301816904ca45ca3a6d3ef0b611c0e004828d0b6237ac43f93ef1bfe1174a1e46fb8ac23792361c5d7214113be2778aea8cbb002434b939d1c5e46ea32dc265035a16949f344ef8cb62bc457a84ef0b822a5c2eb925f03aa080431f8e6f05ea0a5c01f91c683ab3cb40ea93aa8cb716c40f4c0091bd621fc0b485dd0c8a1a5c2b093ef1bfe500c80785a50802442c8c78de503d200441468b790cea45c430146158ac24fbca01900f0802008c940460b8c3e39ba2d2c62106f6136c67f43f185e20d821bcc37907e1021e0438831005a4dea206c697081912f600486c287530024289892b0b4a144c879427789f619e20eac567279d06661008d6e8277148477e40b18a4212da01fc665152d002601f891f0011027e1b28384808b0d940cc40418c52075201fc8d9013e345425e890d0276002441182d710f641d4479809f007e13ac45087e30f3248f40588045008212e424b911283af07cc5b2403f813e00fc68a40af85c60d5a01fc009008200fc34d88231e6e1bec30a8112813f208c00481830ea1010e27c8e74806b19bc30140098012208a00bc44107510056317900c8013005c00a813b00120b6c01a88531096214491d86350aae1f844198665052e1f1c24b874c806b027c00b88d90276002416d8703015e24b479b80350ea21e440b68013208e21aa01ac00902760b6c057864f008601043a6862905aa0bd400b892d03761c0c04f8849006a182c9048730815f005c480809f0c6a00d204fc015120d00d600488d902760b6c022803f0aae06ec01a84690ade0e042e083e9090e23c4720889a806b1eec3dc87370fd2315c91d88b2802f) (ReplayFast.packedGroup 6 0x4dec038855b0c5e194447d81d50936004c95b904d053e18ac318864b03e20b843298daf0cf226847a1905909b2474a4d0c7e1025217242fa82431b36328454989a083ab194403888fb02ca4dec192855b209a04b417085a11b4a34fc7c78e4323a609440988d9b19f6324a0b2c16503a923ee109937b0ad60ef41f083e505c2341c76f8f171f5e1c04671421f8bae087c1b78f4286ab058c05c421f8bae0d547a140718b42156c3178071043e47f427d85f105e619e210fd37b00e219442d68a2925222c5454288fb043e4ad247dc65114524dec0388b151a0e0b8497687e102522d3c76f8f1711f607cc64b8f60969f274c4da899919e638da58ac62f0bae3d0c21282f318dd28a6317921100e106060bd818101f101c62ad937b0b5a34fc328862f00e228a46a28aad1b762d3c9a081b71a8d2ab65278b7b120f3d9c4e9425b8d46180412d8906945301c432885ad26f623cc5428b8b256a494410fcb4f25624d047b38d4705fa087a479c5d70d2e369a038d37b162a2a1432987ed0eb628a403888f31b8649447688aac91e7293c6544071945219449bd82e1269616b458a8a850ca61fb43ad87e1025241346838dc716f63724038802b194217fc30088f29b934dec58a8a850ca62dec6e387ed0eb61f8409485f30be223ce5568a2d11e627b42e28a569b8f28a46e1c62f1b770bcc0214a298ca24dec17085ad162a41344188d070ab62e2c9288a2916f636ec650802b06e536ee2ff85f51b4d2e2e9bd934b0ab61a8c6d385d91bf634ba5bdc9bf0b8a261a58ac5d70d2e2dec6d349379d2a23ec49b4a299cbe3b443318b8b162a01dc5144db78c0a36ea10fc21f0d7136ae28084d51b5536be2f885ff1e8641641214dab9faa17247a149bba0b23d0a4d8ccd91e1a3e3476b8cc50e0126863f6875b0fc61d144d089b11fd626ea1b9d2b706e52ab656c8a21155a2cca4afc95f1369369e7a18da50c064d6c6fd48fb99c63b7c0fa81f91e2e3d842fa88fa9b4b17cc7ff8f42929b1a9c4a649eb8b82170c4f549858b82170c4c24aa3954617144fd49c58c66198419391290fc6263494285c11309098e9af8262931b26342e289c49b474dfc76b4d6982a635a26cfd3ad1e86084405b8dfa9b3b08345d84d998be6292a2c6c58d241517be2fa85ee9b2f121c1f44d81a1ce36026c8c48d0b613606896823e9a3b3fd435585528bdf17cc07285e0846b00b411a41d58bae1a5c3238e6d142a0754346431b8d360c6c2f7428581460a141328a7f047e10bc30141378c8a179409b8d1d208135ee0dc922c9af3189c3118a1504164eaa18ece6d0bae0c6c18e84811eed35de27889c887fb1a5c2eb855b275a3d0c6b783fd01464dcc2d684949adf45a46b2d34b0421347626a91ae8d5b19142b08d1d0d5a04da3e3c7c71429138e13684e29a0333bc57c4b1d816a04aa50ac6970bae39bc815868c91a303e42dd4693942a2c72271d21b270a138a038cd0100e212f4468802486ab1a5c9e784010d2602d41aa4d339a6634ba6b1c4f1142d05962908647100602c4337816506bd196e34b85d70c8e103432d4d618d2e175c32dc65b0d1935762e0866a9a9f080408e9180963b2c742e28a2e95732ae43e54b0f9bfa2c3a01ac035086534fe1cf91f10b7134ce00f8ba499373a8475883cd19352c1e1cf8d3300462c1a69ec3e10aa534e69188d391f760f147dc4d3987820f2c7e04b078ace34ba576caf5283a2cda506cb070b82170c50747af8f5e2bb42e28a0c99df33bc59b4b07943617145834d3589e22ca2127c24f225533be1c18b0a99d333a46774d33877638341cf80b7035934be99285b886e7214499283729a57109433c4ab78cc6199455b43f787ee13ec71680248d0b30943424d2587062c12679c9cb0a06272266bc16906593356050832c99730f0c7774cb7996e32e2667ccd7199e0f3c1e88f70999f33541e58cce99af33cc66b4001819a0002690c163097533a67e683cd1f79339e6738ce907860f347e04ce79f76339c1e38fb88ac715842b14c559a5231541e18d268ac7425c2b180249a3f0e7c7068f429a2f00841cd4d1582ba4442676c1151c1d31de6fa912718ed33a667483bf19d934266628d089a0f069485293ac997b341c6574cb39f2632f2658ccb3078232c265bcd15196e0f3c7924d1587a20f2c6584d0d9bfe4eb42d84d099f4648dc6714d079e220f1c78a4d018b7616f403984bc8e0f1c1c6928cab03ee3b52383cf0b0e0e3af267fccab1df20f1c7784cfda40607d41e68eec99ef06142f04cf39ee63e0a66dc421270532e665c8f27079a3cca669ccd31971332e7ad8f590786332a669cf2707863caa668c0a301660622654ced113a52ef66528ca9077e328a443cbbd110e457c6704cc5998a33841e28cdc998b0f249194cbd997a3e62443c887077e336a65ecce307863e8a0ffc70d03fd2386327810111c132d627b8a0e992318d43198b3c991b1924970426f897e09bc98d43a788860e9a644d11b147515b632a87e30fca1ed42b640b18936191c0584c878cca23ba640c175097e4c6a63dcd9b195d31a60d88d4698cf288495489d298cb366c64b824298bb0bdc9d181312851316e280926098b3423c615c1bb24ad2f666c6923f0c051f3613885f50f9a0cd2134c1ef247e09a4734455983ee1a421dbc3b70b6105de2ac81768b33)) (q (ReplayFast.packedGroup 6 0x14442ce80710b4a0dcc4e1841883d310340f445a58406501a20cd40d12fe321c4be42038832080c4f5459d8b1e3f5c0388751162e16741b989ad190e26722cec071162e167431b8a5d13e21ca451f85c50345167603885a5162e44a42ce86ce8ea3163c6c585118a22163a367c66513f516965518655052e1f8c84792ad1435163e2c786cf00e21bfc5868ab10b4a06ec4e945a5852e432c82e85a50e0316a459e46ff8b822c32367c58f00e22ce22f6cb77183207e45f6458f80e2163c4b687010ea1163e367858f0bda3d9ca0389c28bdb163c2e087508b1f0c9c3f1874500e217b47e98ceb23ce08042c782d70dfd163e8f382011b82163c17a8d5f13591bfe555936d14d11b3e2f686cf0dfe25923a8ca9f266626fa37fc6ff0e031704a038a4f1ecd1bfe2f686cf00e225b2367cfd319d621548f3828b0d4e060c68582f504ca1fdc2e48603147a044a348c0a319aa0d72325d3f524ba2282318c5c91075163e7e991e705161a946e08e3f1942034c42491cf0b1e4f2a2f6c0710c6217b4349940d280e26422f6c63100e217b450694068c6301c459c80710c6619844988a0d225117b652789c48b4b0e0c46c4589897e433a0d4c1a90b7512a60dd8750883330ac4f543fd9a4a2cb21b9c98513190c5e353925880e31684038421f8c9e040c24f92cc80f3030c03c418b8b92249a091c55b0b7e048c9d640779562487c595407187fa0c5c009807700e218bc328937b0ab616b469f8daf0cf2062c0218373063e087a0c5c18b09fe126c9fc43738c5e004c9bd85ad1b5e19e4632855b0ca2010c1b98da517620b944ad8973198a0804832895487fb0ff418b8013062e01dc317865126f6156c2d6818b1b5e010c6d29373043e19643f187ed0e8a1d6c4ad895718e225ca1fec07126f60c5c2ad8b89002601dc2d68daf2696282469f8c6510ea0dcc27f840d093624b480a851f1b563da441185bf0486082c40989d315b22ccc0ba8c8a86e70404902853f02250c5e03b8651062e0dcc0c5c18b26f616b49ca82e512f624da1b9c31726f601dc1b983fd11e50dce2d68373062e4dec2ad807700e234fc17a855b171218bc3278101083218a47e593e7265220049d644198ca2346c20c8c91155a4ac494f8b548833494432c87ed0fca1d6c55c8b7b145a4acc6c1817514310dce9bd855b0b5a4d2c69f8a0900e2193c08093710e090c5e2d68316869318ac19fc5a50b710c5e9bd92b700ee0bcc2ad862f04c61a8c697804326a109be1a2930e83ab12a4a09408785ae218a03bc08700ee4dec038865103aa325c2d6897b05ae4b6a0eac08700ee01c4328855b171216b435293cb12f60b5c944810103aa0452043c5ad00e209bc2d0808683ab1a94603817f062d021e0388fd70ab64dec95b8a09209a0dcc015808683a3348484f408784c61c1c0ea407780e21a9c2ad937b0b4216b49a5826f010e34fc0e8834906b601da18bc0f90c05021e04386a70ab64dec5c485ad269641340e88d2f04c60dcc91a93510056106418a833f20960c5c9d68bd1017110661ab87df25a909be2ad937b0c5e3f4c67d802f1c7e342c92982b3057a44520eaca4f16f632a20e8c62f0d4e156c4a6826300ef4d44697407184de295c4cc8ac70b4229ac9a5807126f616b42f6883114a227b42e281b700ee3d9c5c18a6f03a20754533426f8b424d2c0f6807126f617b4418826f0b1210641938f670fc6293c53c8cb48833274c20c8b0c8b13156c35285d70b72063c9e844199442192c59e426f80e24dec2f685ad04de0a542d08a6b0ca22dec32a87e30fc2423c39c92ad24ae251450e8b5510c2282c0d981d30b120abc0788690882f074c59e426f8b4229ac32987e300e24dec2f6826f083213dc1c0855b0efe423c3528f6718ce175c30785b907d6105c23393731add10664df8631141d09be2d08a6b0ca61f8c847807126f617b43bf85ad0702156c92b82950fc21ce43348b7b0c6206cc5078a1d141621844a2858903a6172415785b901e20fac3488a1908da09bc09c84188d234dec9a585ad209a156c2e485b910a200ac69845ed8d4a0bc41458fd323ce082c6ec927519f602843ca8a8283ab183c0ea828b26bd144628b8e25214249fc03185110bda124c2a5464b83a606dc03b8d408c6318dc44792a88c1f175c9d6459d8caa1f8c84792a9255a296c30791288b13074c3f087390fd21f0c2c483a51edd144e84892a88a2305f467b438f8d4e337c2a985df0543061407c41d58d4e156c9e58b890bae1e542cc8da510a6144c8e041bf85ea357a038c56b0ca24dec038821303aa100c1c782e11a0e004c63282a10b3a1444192824f1dae3c3466c8da3032a06fc37f86cf1c0a35c493a8f8d07a21c022cec01326f60e3c3178daf04ed1446328807103aa0b84150937b071e004c6328d070ab63f6c5c4862f1762367419282010a22158c14986590fc6093c3a28da305d226a2288cd070ca20b849bd838f0c5e2a146d786530cf210944d08f4285434dec009838d0ab63f6c5c4862f0542191c5d8820b14290a861fd91fd1ada083401284a11bc63cfc075859c83e30a8428841d580e24dec2ad8b890c5e15ac328816503aa341c2d682e100260c9410992b7209a093c14f8f0d03e234fc7c48c6519b2368c4d883c90d2218047ab41f18c96158c315802f093604b48ea41d582ca) (q (ReplayFast.packedGroup 6 0x24d62f88678915f06ec457493180da01cc21b45b58b6a367a284c50918ad24b63f187e10f3204a40c540c181820df23ffc43f080a1ffa494d0d51775249e2108678920f264c4ca48fb998e3d2c1e18f4891e7003468b48f199861002391c0a30e4523be931923f1bcd237e6ba8c5f078635ca466c037007a337242ec5fb10b9231e77b9143047d1bb63768d2d1c11231699d931f1bcd22b6693880f078234a244cc8130485223e178834510ed157e2af81c10af921de5508a7e90c7366c21a486189f60fec5d2483ba2d223422dac5b50b6e4c2a418c55b1a3520be2ad91fc8f8f0674504479792f210ea1c6c38d0726212a325c19d0c951bee330866513fd17962f286fa8f2b01ec072477f89ea28623acc1bd037624d23a7c12111bd1bfe818922d0aae1d3a165c01305961bfa3a8cee91dd60f1c5de474f8efe2c22356c3fb20aa22b4697800f1ab10fd61fa81ac8d2723342dd409fa876027a346c49d004919760ae92cc8c974c7c8e586028c4350442df85e706f510e6005801d073610e2305c6970bae47bc737868d02d225e228ec6210c4a14722fbc8cd1a1d0fe61fc80248acf0fe41c5856725890a0e2959111050514462888c3e8bbf008c8224373838e0dca28ec7c727550fce2e18d7a80ef1a9417886fe80c7147403183f300ee1d3c34b85d7002639b42948c6f050a0c8a1f9c0630bbe0fcc03b85f714de18dc32a8ab115b21fb417b8ea50eb644822fbc01300c60c9c3f6875b0c1617dc12790788c17018c567824f20fe2b422fbc3270fda1d6c3f1908f25f60a8c0d8865d15510fce2ef851d00ee182c165c3fb09f638b424d83f323863cfc0b185f7086e01ec43580f9059517de2fb82cb12f1182e2ef851d00ee13ec71680130dfd177e28e806300ee194417083250026388c1278c1e8463122435185d51bfe180c07d82291c45049646384890d4613f41fd86ff20aa10dc017807b046e08c430191811132049407c40778bbe16a403b8a6b0ca901de031851d00ee175c2ef940d0d2e121c30187ed0eb61f344f492831a8d177e2ef8651281a2d5432c87e3211e27b461589868bbf1b0c03b425b8a0647aa03bc69300c6096c03b86550fda1d6c95289ed14064a6450c43298a021c2a12dc6330c6e192a03bc0770d260c9c3f6875b0fc6423c03186610ad6194428e825b0ea24a1424486a311ae49840b685011faa172430182710676260461589e884b71a8c2d4832880ef147424486a309fa018c35685d50ac2096c301406380c61474305851d05e21a9442a86ff0bbe29bc31b85df0caa1f8c3a2908f262201dc0d888d28dff13ec1fd82770c3618642708de323fa058c2ed80f912f22952356c6510ad616c2349d40d1441018e03185df0a3a50343038a208c9750344fa46078bae1b74378418ba7ea062c43845df8a3a1a9430382f10d26177c19387e30e8a423c3258d47185606c48f3820126da26a2325c28b0d4a0c9c3f081290a3a19445328a670c964fd49a085c9090e3dda349c2770c36186434946078bbe0c9c3f186610c0e1f2441784f51315177e28e85df071f231c27e828b09120e3a2efc51d0d4e13f424486ad0baa37fc9f786dd19be0fd42ef883c8d5b147433083270fc6181c3e486a70ca215ac2788329254220ba194c48909fa0fec62190550652034c69e85b08d2747f479f85c92629181e28e85c30c0e0c9c3f187451a8e15ac9f8936d0faa080408e812123024a82303c63312fa39044f342a182fa0a822b6c6610cc6276a0c2c8551eee370471f85d9030a21da28ec51d0c6e23c4054451d94ae02a40d8833289ef0fac43843a985ea323219fc69723dd0ab6312833e84071f8c80087ec815301c405483a9126213dc30382030a3a2cb4156907889ef01c405483a909ee283400988850ada2ce418f869724fe1bd441180b90486035c8f7465da0ca490c89e4607815201c41d486c3167202a4038856d864e1f8c3f687450eb631c4555451d9ece2ce227bc3a9015201c45068a69002618dc32a87e30fda1d143ad8feb15550ea61b9807101522b4a15ac01305e5080e3ab87591b6e1f22054c4f7075202a41018373161a192473782f515922a7c582817512ca0ad409091cd16050ea6054820306e61474925856d15c613c41d48b028a3b02a4101807109ee14745868a9f0cca4a3c9738b088a3b181c37f84198d46192428e85d720c21062303c6c30d2513de19387ed0eb61f8c3a280a906e613dc564456d864e1fb43ad87e30e8a13de6388a9e815313dc30385c1280e15b41c1807109de080c4d48665251e19744e7940f040202a4740465da07e47344b7460789ee1704a0385c1120d106618f865d0d19080e3ca86070f2e10641b9865105c206eca038be104061a5c6bc8a370d5a0a5c82e8a5e8f2f1e5430387970832298a3cbc6070f2a0c9c3f1908f1856181c9998a368f2b1704a0386078c0e265c31b8373136619543f1874518ba269a303c4f70b82266447786651351181610090648adb15b4303860523b11dfe1c18af686b7206c1cf835a8ea350346b146dd8d4a231230ac5d50c290a2604e82888cdf13c43cb448f8cde123a0d5c4f903550b0e2ad82c28d9f096436e45a5819a30222cec3671251163e14589a28a230f0c61b42c185820b5220cc1bb1a8d0dce2c783730bae3f4c42a8f7701ae1bc21b9c58f1fae) (ReplayFast.packedGroup 6 0x1dfc78a8f1908861ebc6aa80d111ba32bc4d380bb26c21e2246ec9a70efe3c5405d84768f5f1dfc78a8f190886269c05d80650f5e36e401c8153132d1ebe032877f1e2a3c6422180bb014a028c04e88dd1cee036461a8caf1e0a00dc4d984c319ea387c3d78f0c9367269c3bf8f1501761e14238867d081e3c6c4d8cb491e1d01e66578f050efe3c5422189a70146102403c8e130426085c65091691dfd237678c814900ca1dfc78a8443134e02ec46e89978f661b6c3c284c708e2100c204899691bb05b44d3877f006e32bc1ef854b11b9269e3bf8f151e2e0f4465789a381b239dc06889a1827235524cbd00f1e2524461e783c91e1e2d2478848ed842e238e2db8efe91b717cc78d48039b721ebe07391928eff035c6aa80e10e3b04e473b46ad8262387a340c6950c7e497c815868e8b470c7c05c422589d608942d18abd00c6354c82887af157608942d18abd00c6354c56d8c2b0e661ee46d085a724d9168e1128adb0b46353431d929124a22e9c18386ad0d0220143a2936d1a9e1f52356d2512522172441745a389d6200c948422589d608948288d530b461dfc3568d4d255e236a356c5a30efe13ac11290511aa60c9c31987e102521c742809077163e1a9443a86ac91b7503455e471da5224944275822520a2354c79f870b0c361724779871c8b47236c55e84eb044a41442d18d5291b74a4492884eb044a41446a988ed255e353419387e102521c866ab855b1ada08347d5839309411c7658f87f68d5b4a9455e45a397362aea112c7af11b6168c9368abb04ea06dc1128abd0aae368439088e30f7508962d1926d044a1f8c35642258b4649b455d88db036e09d4334871d044a238c3f686ada4761ab2471c75b027244fa46dc5a317420bc45d38abb052e1dfc93692ad0e661cdc3dc87ed1b4248ec55e86ad8b56354a2d1c8db17420bc42d18db31a99168e5d3877f0d5a2af42d18d5325f206dc55d46ad974e1dfc92892910cd206f488d87330f722aec471856f0702155435648dba4321ebe009877e8dcf156c27d83fb093634ca311c6a504ed165633092968a9303642ca4463896612ec24f86d6872f16ac27741078c7a18e4543400b8c46259c930810701521bfc2a592610d4615240838967015203cc0058d9909f2403c2c88463127606c4328801d1166351c4b28b5114ad00760c082a105c9002e005801d072e31cc6cc462392ce236c4b387af0a95041e4b386a324c2152c373811f0c4603cc08385ab241e1ebe0c08960820f041c37fc57b0729041e0838d988c47152c4888970823f188c08f8b370a9649844b38623023e2be468083950dfe27440dd8ed91dd63bb42d882e5078a0f442c8810f19491bfe2a5818312e1047e2d389670d461524275867724c2152c37385f5020e047c8cb91f90976127c08586d702b20b640c380d304861ebc4b6893d007e06ec37f411f8dce152c3518967020e49841ca8a4b01b2018408791f8820f31cc8fc86410042127425b810b02b2047c08346238b56498435185a112ce152433b854b0bea2be44cb8cfb23e2188c12189d1130206dc50f499792ce15f42ae8c732309259e2a5899724c2259c05485af122324440c04997a4c2259c05485af12e1259e2fa81b10d46152433b92610a9616b490785df038e16bc2d48b7f10ee16dc5df818104ce473c10086c305420b9497e88b3132a25cc19389670fc6018c847864f059a0a4c151499596422a948388acc9323137c9e740ef8c4a189c077469f80d236f232fc69f0cbd1f4e31d82ab25fe1f4a4c6c1d3255209d4892483b907637024c5c30706a5260667f88b7a8160f441e28ca4910f327c40acecf07923b52311c0d919090eae3ad874b18e102de88d8a9c802b02dc73685ab0b5a262c2bd81b10b420e7c3178015075617cc54c8d6b275a08b47ba91951a164654149862318aa0a8c39b87ed0caa0c9c443462398aa227a1d5c0b7002a205412886230c5239b42d585ad0af616841cf83ab116e180c35191ac916f14041cf85c90b6e22dc7ea93f912e522de009823f27f2366c5258962913f2b1457e8b011d5a2a6a1d5c629113d005612880b70b5616b44c585a1073e029422e80150755221e31a8afe875702949278629202a0b9445b8d22816f01cc0c784010ab602dc05280b511a245a40c78401014a156c03980b511a202dc6b2425180e60eac2bc82512146117e20080b7014a117a128c5ab04a20b8441d801484a3084c1d5857b1cda16b42d0839f1b8209448d5898d102b17d411393ac84a3370410983ab0af639b44c585ad0b420e7c146899104a23e1c7c68f89130220546758d7084a3094444380f3132733ac6914991851a3704109857b0b5a35ac4c6c981196609424c0cf871e1a3e2466c8f5704920f0c0fb93d890770b8c170817f1a15117e05a883a802b16b4352858f05160bc468585b7246a337c00a8c06875739b42d585ad0b420e7c038937b1bf63ffc052845f190a37644c68fd305c211e44c08f911e1a3e2466c8d711b46030c1e383aa931b4dec091934b0b69262e4c580210259262e58e84008c3f070c0e080248583187c31382c12711261690089f293033b746708f151f423ecc0fa89e292ff342c17888769277034c92741db8b4216b41cf4195832a24ec0f981da92ab4a0c4db81b7140d253625c84bb0936249249bd27b1435)))) (q (q (ReplayFast.packedGroup 6 0x3adc01b83cf026239dc44a824504163bfc0cb82050e2a4404357939f009a0d9478a85a51e2103ae04f8d55000a0202073c09f09b6355204cc099276101e603c82ec81171d8c3c48b6480f3027c6aa83eb01d63c5409a8f170a5e110c6758403084e3c3c1e5808b08e21e2486e8078811703ac78a8f17013e35541f5813519d6109c78783cb0806443c2978443023a022c04480cd019e39dc78280e7045644d46dc8eff1d6e065c6b490370cdd04d665780c9061503ae04f8d5507d600145fa842301d63c6409a84d919d61aac657830b018e03147828e77069a08dc8068ee2826b027c9d78d5481d7137c9d7409f8e3a0fac04f85d11e32057409a8e1f09be04aa04fcbf5013e0dbc1ee8495014a03ac9c0436f813e116c78a81351c3e039c6dc82ed0186110c26140eb873e01cc00f800d01d6158a076c005176d027e78b8f11013e3c3c1b78f15078a03b204fcf111e2e14c40158db902da2fdc1b283c1096a027c20a80ed1c52113c46d402b9e2e0014084805b005645147874531877a0f9c07644158ed21db43b08793070a1304279841520f512d65dd903b277503b67888f171e2a030c09a8e1f01ce36e429880ed1e3214bc25a40ed89be117407690328a6314b425a82ed9e32137c17644b5888224a48c140e782ae4ed4816902501ce4fcc7e24495800a125420f837508b640f41cf8075093612d42988b848ba332bc05e830a8a633c6478b8f0f1772169c2d0897b15da3cc40318af916620f3c2988caf021239da25ac4df014912561ba845b201e125428784f9096916962d28e77000a2fd41ed8423201e116c24a91950d46010c0098d1c8b4b031405f8caf08a742b46aa430b9e2e3c4c657845306163c52229cf17195e001422985a50ba212541de804d0d7e1d9c1f080051e2e3c3c9dd8ec11e211746211841f1aaa3c3c1e7804d0d7e04d486a8e1f00f32eec03c45a5995e020c2968f171e1e0f3c3f8450ba2ea0132041ccaf0a163adc0028601091217cc7828ca11e36031c1268c6b0d8e1adc869827d1aaa084c041450b87c215ec244839489c712b408a44db800a2f1a261c065000a054c86882450dd21c72255cbcf1b710dbe1b7802b07c6344a23bc15d02c61ab473b414d8806109c0a6847088273c6c1268f04882318042f98f051e360934869440f8806102c6758d5487630f5c78843a3876231b206fc5b10c02037a04fcc6d081e027a1a3d39f080a0d9c8a386c085cf514426242179d6e32bc3008f051942081e10e81f083930f241b48447103e4b7a060c657221d026604c875e814b04d470f4005800a387c05281351aa902960028e1f01a604c473b4005800a02848b0407989ba36e2002c77f1e2a001403c8bf5088a110421f8f1b1e223c4c25284ab1acd01e603c8d551e2e268c65780d31cee1dfc78a85351a0901e603c8f0f018202740528005014604e473b88371e0a268c6578f17134e1dfc78a92df0d961afc36482170eba1e3477f90bb1e3616dc6168f1280f3030404e80a5000a028c09c8e77106e3c144d18caf134e01e4365414d887e3c4a060c09d014a001405181391cee20dc78289a3195e019401b8501134e1dfc78a80bb080610242088413081e3c4c787836f1322387c0608f1b088a093496f86bf0eea1ecc2e885cf029a4b4a060c403000a1dfc78a84091e26103c787836f1322387c9f484db1ed2027405280a3027239dc41b8f05134632bc4d38bf50b6e16cc77f862b048e085c34481c90182081a0e4cbf505ce3c341a384e2829f12b46dc40df8af6328204cc76718d900163bf8f151e3200142978f1680f3084c10e82171d6e3bfc01881c8800b3c6404c8f11074635542618e7701b2037c00280791e25001606c8caf01be3c1423b877f1e2a110c4d380bb000a11c43c386cd11da3812002c0df1e0a0364657877f1e2a110c4d3840f0b6e3c3c77f800501831c5488092de800b085c123803d040a43640c980051d6e21ec40680c1029e054c70f80e71b71130e032803d0efe3c544d385a508ee1dfc78a8443134e130c65780db1e0a091c77f88dd0f121dac2db93b71e25130e0a4877f1e2a110c4d380bb014a130c3c487a508e2100c204840f1e263c3c63c8dfa8987269c8808c7488ef3c6c23b8f0501be39dc01e89a70efe3c5426187fd0f121e143ff87a10b9a142a3ffc9a70ed62f02261ce7700ca1dfc78a89a70b4911de032803d0efe3c5422189a70176093433e87850f6633d426181531e1a200c70f43a381323c4478c83a31e260344657877f1e2a3c643d784771e1d1ebe3ff87870eee30b223bcf1306d2034c73b814901aa3c1401e877f1e2a110c4d380bb08ee3bfc406837c88ef00bc78980d501a21dfc78a84770f5e08bc0e447af995e32845e5447786d21dfc78a8443134e207a1d1c77f1e2a110c4d380bb08ee034c73b803d0efe3c5422189a70f121e143b587af1b0e0e8a3d7c0d511c5026678c87af132e3c4c04c8caf01b6238e4718f048133265c78988e31e0a037c04c48e3849a091c4718f1a8133265c78980990efe3c5422189a7017626c435f86c90f421e3463e49b19cee269c63a49978efe3c5422189a7132e1e243c391010eee26c478280df01b639dc63a8cae93631dfc78a824b049a3c3478d89b11906131c2658bcd1c3d265e4d3877f1e2a02ec23884091aaa03545e48f048f5f) (ReplayFast.packedGroup 6 0x1446aa80c30812404c1de802a80a333ac060843100a102360428f1500b23c4c7888447195e32f402d4085804e3c4400b8e7700b23c4c042852d0a823c5c78c808d0122042465783c91e524eda048c0591e26057c40d8e1f099625a2046c0171cee02142a08005004e05640468187261a209c18a8a3c811b04040134085802e39dc01380591e263c441b48005204a32bc78b81c9079235549db809124ea1db43b08f0f0f264ec420184c5249e02a202dc0171cee016478980c90f5e013478786c90f1a11c4201803d881233ec6aa40279e2201647898369088e009c01e8c3b0dc500f602c8f131e2236e40138085276e0ef41b4844700b600f400b8e7700d6001487e80f7177645ac9e98141054a3c6470f8f0d23563adc1f787790d5e065c77f88491c321494095408580b23c4c1b4844718761da202dcdb91e2201647898caf010a016c9db4085995e3c441e48f16804f36e402c8f131e22111c20180271e1e102c6aa8ceb195e129c791805b8eda1dc481c86c9011a43f2013c0271e2a100c78880171cee001402d8d55010a32bc1f184bb01171504991408580b23c4c0e48f1680b70b24013c40300b23c4c00b8e77081210146aa8cfb1e1d005e00281391aaa021478780170806376200bc0170262387c02d8f15019a016478980270892052403584dd21a236e200bc1391aaa0214787808b002e2d2478d824d04a63c144208efe802f016c78a8f11002e0f1478b401780b23c4c1b4876b00b6005c78a408b80b6009c78a8533019a0164789878908e90216042805b027235540138f150a66016478987af18f50216013805b1e2a14cc06680591e2611241de80851e1e0d9c20284710f121d8c1c2408587620ef402d81391aaa009c78a8533019a0164789800506d2022c78780170ed60212045c0591e260da4013805b1e2a14cc0668449080a11c43c4876b002d02163c4814c80b7016c02c8f1301ce3c3c0138449029201ac78b814b195e04c470f808b098e027c88b8084813f0164789806b01ce3c3c01384490292016c0a58caf06ce0ef41ee8f3b1e21022e78b80591e26009c0738f0f00d611240a4805b029632bc1b38b730f461ddc20783ec80b718042f98412804f05b402c8f131e32009c223844b1e223c6c02d808b195e31d435f90d5095a12aa045cf1900b23c4c01384471e2210fc78a83dd095a02160b681151c1e268202dcf17000a0ef44888caf18e612b4008811500b5009e04f8f1b1e2e009c4888235195d009e04f8f1b010a3c340a38f1900b23c4c0358005004e32bc062808b16ae11dc0044027813e3c6c0428f0d1e32001405f80eb004e2d5c00481630d5903ae78c803d1e2200e40a740bf819a032c05f40279e32027c78d8465010a3c340a380591e2601ac00290f10d6e04e46aa806d004e04c403f8e1f0426058c05c82611e0a0cc413f40bf9e0a17ec78a408b806e022a04fc9a1017e3c3c78b8f1902da03ac09a8caf013e0b2209ac3d1059103ae0428f0d04b2051c02c8f1300d604d4657803701d504d605f8f0f010a3c3412c8f171e3205b409a8f11007a0814164d2751e29081602c8f1300d6001406685351c061e340a6c14d1bb104d61ec84ad19d902fe0428f0d04b2051c78b80591e2601ac0a58caf017e00e46dc81391aaa081409a80591e260d9c1c2875f0eba0fb42638131222e387a05fc0591e2601ac78b80851e1a051c12c814b195e02fc11ac9a1040b0ef46cd40bf80b23c4c0358f17010a3c340a38259029632bc10280cd017e114c78a420580b23c4c035814704b2052c657836721d61d8c2078384829700dc1e780eb818a022e8548c74810b3c5c78c80591e2600140b4808b08ae20cc77f80eb1e1e0d9c0a58caf006e0f3c0628c750d7e1b04880875d0ec20e142058d5500da200478d869f1caa050c0a284c7010a387a0a5cf1902963c6c38989a0829703ac78c8169000a022c22b883302da052c3ee806f00da348a0a5c0591e263bfc7878f051ad63adc86c81390e3635543be8c0b026b100c67540eb8116039e93a89a081173c5c78a853501163414657408b8272355478b8f150a6a033478c816d00b23c4c04f80e71e2203ac7878405011604d2075c3e501d504d620293b081d704e404c40e7800a01b44008f1b02d2016478984610172091412f8f050cfa1e2c2ce87cf1e1e173c1b683d90591027e78b83bd078a383c2718f108133366c6aa4085a22e36e203cc3bf08822eec37587711e45016604f8d550132009c0428f1900f2387c78b80050102108c2138f151e1e0f2c29784c10f1e43545dd813100b102660428f19013e355478b83eb195e0c2c09a80c71e2a3c1421185a5046a3c441e4927501523c3c17393ba810b01e470f809f1aaa3c5c0028bf5010a100c211842708523c5478780e7013232bc9cf86c10ec204c49d88e771e22057432b84ad022d0266042809f1aaa109c78784231e2a100c78b80eb01323c4202ccdb900b239da075c085013e3554073807d084e108c21480791c3e0dd47878f171e2a0f2c2018067000a2fd40988e7702ba195c0848db90072052c1ef87e718e63c145c08f1a81cf027c6aa8085084e3c3c2118f150806001403f8f170796009c0168caf1d6e4e7c360876124d20e22042c09f1aaa001404280e71e1e01e470f8067013e355478b8005042603ac013802d195e)) (q (ReplayFast.packedGroup 6 0x3d0c8b6839f27961664a008fd10c5620cc00a401d8b5a16ac2d080a706b628d409680af0ab615f45c4862f0be617d405a8d1f160e403c1bb92c3002616fc73a915101da0074691853f001500762f985c906b606c436182e5003a3cc428080f7113e203c37683cb1a4d03de7ea880f0dda349c1e58afa81db1a8c150835d0566061205ac55b015e17d42ed85d90b5a1b0c35185a1014e0d6c51a864f0afa1f1c5c4862f016a50042db84011fa218ac0c780b9002a004c994888f05660d8205ac55b0afa2e2496b837f0c3d029e2ad80af0afa16843e381b10d8616ac2d6862f014e0ad41708325008609442df8f43040245442e485f31166265405a824f1a721fdc57740b58be616843178d1f1756458c00540a78ab602bc2be85a10f8e02d424184930be64eb47a18ccd014e094461e8832814f18bc27c804325aa029c80b8de91e0d02d62ad80af0afa1a8c05a84f90356029c6f440b58ab61a8c9b980af0afa16ac07680b502fa1a641718e3f25ae428c20040ed8ab602bc2be86a30b421f1c3618b89065a09447a192d70bb20a2407c40af8ab61a8c2bd80af1b4a4dcc09180710b4216b469f86c30b562e24317934b0b6a004c63280f70a3214549f4882301723d0c121802f24a60dc407e832d107611e417080ed19b103f696193f90d0e0adc684896281ef02bc091857b269616d4009855b0b5a1b0c2d585a1239e01c469f80f70bea21041458f431bf602d44638251240a25c207bc0af0af61a8c6d28071023e180a057c57b0b5616b42d0862f09f20d6c287804325aa4d2c82682b500261f7c0938263062e058405740ef8c9e4d92076d0a50bea001476489d081d701440ba8a0281cf1ca44be81bd1339031693b89e1036e28ba01ec7590079030e515817512a90306574817516a502fe0f18070814f18bc65640a582ea360c32c82f5047a1faa04fc31f0dea25e204cc1d3000902469ad90c11079023627e9206810b22a4672405180a2027c5964051811a2bcc041808515a2169c597809100a2272c18f81bb0106190c47f8e6f15520bd488d8509211e34943ab908d0c15024604189cb15e6021456885a7165e06ec1128b330cc2323c5828aa920e23c74100811d02424604591408581060b64028c0511432020c53380a505e202649a4828b010a08ec0d280910009029604185a7013e2cb453389cb014a316439d40a595a2299c4e58b2f12462aa204fc5ab010502662d3808281230b744b54085810a0b640414085810a25aa046c5af0105021653393491b12020c16e8004810702140418b2c810b2cc40428071036201646a38a66810b2cc402c8a6700a228640428b330c6e23fc32a87e30fc21d14094872115522c8c09087d4810b2cc402c8a670c6e014450c8083165a18bc55480851a8e19540d887e30e8a3174568904109f62c8c09088d31cc102160418b2d00b2299c5988c6900e1020e598806300b32cc402c8ad11552020c2e480850bae2cca042c2fb0fed020e598805915a22aa40418b33010a2cb40468201281e2cbc31a8e4113950236598805915a22aa40418b33010a2cb432488ff011a1704582831f25ba182c17a82710e850236598805915a22aa40418b33010a2cb4a0389ca810b19249d68201010a3d0c1f593ad0402156c3178051143223fc112882f18a63f6c591884b024218ac73084971af9021603881b122361cb496e90f7037d020e5548083165a18149d6408395520b7c17d922702921fdc19387ed0eb60cd447c805108a223f412680cb0d7a1f8c02dd08f18ad01665548b311fae2ccc19387e30e8a423c0288a19052e446c0d891e704020ba417a8dc105ae25aa028caa9042601444e58297255a1ccc3dc85a70b564a5459740519662503459685a1165e18d432a87e3211e4cbc4e5404d879e0f4476690091da500f64a481b7128500e627e80a8805718d408340198032007c480402793a6105c5374017814e058c0778024800b005c73b802b080600e47878027000a0f5478a8059007a3c4a015c02b195e00141de802700723c3c1ea8f1501920134364878d00b24f5c7894039800a0ef40158caf004e0164789834707b63c52002c02b195e00e47878005079e3c5a002c0391e1e00ac01380171cee0164789800512c2045c25880510806102c6aa805b080a3dec78a405b8806197c57c893b0151014601c8f0f12c200ac08b80fd175e016478980511e3211241b383850ebe1d741f68ea9098e427c70f405180723c3c0158caf004e12b408b8f17079e258201cc0391e2a0164789802716923c6c225802b195e3c5c1e880511e3214bc02d40518056014401380171cee00140ae84ad022e0622028c52d005632bc01c8f1500b23c4c0138b491e36112c6828f16807300ac01380050072020c7bd4039800a009ca1b8d550806076410b802b804e03b401383df1e1e0164789802b1e2a101478b83cb10c62baa015d007004e0f7400b8e7700b200ac6dc8109204a383c40d8d55222e0292015cf0f004e0f7400291ab1d6e026401c80591e260d9c035840b00560e1c02880070d6e06ec208405180b23c4c1b3840b005606d41c3402b80720164789836700d61d943af86b70d5206cc2084027804e3c4400b8e7700b23c4c0428f15005640946578cbd0192142a015c0851e2a005c73b802702b23c4402c8f13000a2fd4296808d0212) (q (ReplayFast.packedGroup 6 0x1ee489187c308d207f42c383c3000501ae421806b015e21f2035c90f0b5601ac0de81b7109901ae48782ad0b4e02340e3890f00d6019403489090122350c6a591cf1a8216dc6a885811a9216bc1cf4091811a071c09f821b00d601a4887823d02c23b148e78ebb102e02446534161811a443c0b08220847b16bc487422187320e7c0848820827f489448740af852a01940348275036e0882046c825121e023434a9137015e086c033806500a222fc43e93c5114502be15080af09e223d2057c0af0dde43dc07bcddf114502be15088f5104a0234487806700d6019409f816d01ee134428080af24bd03de48790570f36417c421887d18560054481408d922a08f402880150542086c0338069011a230c48c88a7203a1d1c82f8c57108d02361508dd1011a240c278806700d601942e08d5d0fe61fd437b90670f0604fc268841b02da140407b408d8026243c04688ea847b13d410d82a104f62354727823d0ddd09ee150821b04f6393c37784f5047909ee150821b00ce01ac4618e570f3e1d2c13d42a191460aac15087ad00a10a86150891485573a5c10d88be8543086c45f82a10cc2019c03484f51c9e1bbc37b90f7203a0aac44e8d5d11560ab62d5890e8557004c48784fb20a10a86487821b090a014206ac01500a1024606a80908447088c2d588ca84fb2a3c7a0427b9bbe225a131c16910d508f6033806921ee08f4461891d203a229a11ed0f720ce019c03580691cae134c78088b48437003448741db8626271c0ed8acd24ca284a0f6c28b19be00242c741e381ba036419f90a706ad077e18a88f683b72b340ba8b188287050c0e540f181e2326c1e5823c81e303c464a41a9851621dc71f4177a2a6090a0a1c0230ad2083407a4127851625fa084c751177a0f3465c407380e60fe207ac5bb04f616fa078cc9b07a208f2071c9b902ea277a06bc1030c9e0f5c9e340b59eb63e241988e8e810b03c4025927f081a37ec9d2404b81e22e24025937b081a156c9d5833f044e041a025c5ad171203c407a860f03c6038406b80e301ba02ec2d086970c9218bc15291cf1cda156c51a840d024e175c156935705660b1c32d8005042602d44de87ef1996093413e8727220244140ef804b010902d61528109016a38cc7428f5b1b9a3d940a18581075d02d646681f7049231fc2a38cdd19ca019c05a4109919a237c3f78ccb00ca09340fb8547016a337207ac5a124fe16b41dd81db0aba03d42f985b881eb1a5c5c485a10b5a49fc1dd8023002209ac2ae857d038a1bd4411833e81e33f5c15a810881d3155c1f9409d8142028c04e828f01a7120419f408187664f1c34684b8801b00348ee82dd127900362d3800c805b0e6c0178242801b16bc8ee82dd05b203d40068e89005a01fc4b78961129e074c65b82a104c501fe2bd8031123e071a016c00d005a01fc2bd85df073501fe8ee800d05ba3a2407a82d912de25844a781d3196e035c016924f00fe10bc7f9400d83520a2c0bb80f523ba0b740f681a905b225bc4b0894f01e21a8432091dd05ba439c00982d90c5a074c31e800d06ba0bd488682a9093e03a439d873f0c5631643e1855512da161c2bb83a104c5003600980d30dae4ecc006808d010105de0d480130d42477416e81ed05b225bc4a781d3052a18f410d87bf0f8a316435d896d055605dc43a82f50afa0d742188cfa8437477416e896f05b21a844a7863d052a074c0d4801304360d7417a82ab0e763164182421ba3ba0b740f6896f01a6477416e85ab0562086c4b641ed9fa606a68ee82dd128a255c99787330f7225bc6d0830481eb0b6491f80f5035207b2164c07f002608ea158c64123ba0b7416c862d08c60d2c80542afa45e0eea150c7110b56177a14fc49b0d664d3a144c2950c7a1ce43de9271055e161c24b80f121390a1687391e50485098e6698cb1079e0f24790426190020d7212cc5e101721a3c12f860284a7485c670421b8742086a128c2b10e2d08f664d8c99079e3a7a11ac5f51bce097c34041f3852a4b6417e8fa503e61f4a114c7371789085e69d872a840b36146ca83cf18c507fe361805083c749fc37a85a28393155c61581bb110104964a2893d0b4e25840e48125169a25bc2848956824b24f40dd895712b605f409289731d5a25a20e4c961127a06ec178808d169a25942b88956827b04f419c41bf9ffa068c335827103621d2c9a9823a83571ed40dd8610834b170c3eb4019801a00620cbd0610c0d061e05585f680ef215403b4185984a23420bec7ad0a35058606b8d1081170384045415f8bce343a0acc1cf19f9053e353847e829b09b4142414b8c6e0bf435c4135a5ea29f2096c57b0b3e3f4a095d27f00261a5c2eb8e6f0a520a14411860a824f18bc34b855b0bae0d22091c3211045047e737926f0c1504562f9843a821318bc34b85d70c1e4abc7a18927084a0cfc8b6937a820f156c96b818f08bd03f60dd8275234e07fa07bc4670a9503b614f862a815f17cc2a540158d46005424480ed0c0613f43178679015e2e2415082b481db03b4057801509fa18bc1a6855b0d4612249b9906281db18bc00a84fd0d4619e42ad822927c502d622785810b1502be46b8014814f2a6ca048afc80431a8c2a2853f0016180a00ec00d004237a492940158ab618bc35185a10b5a02bc2be87c7014e193c1ad801d275a) (ReplayFast.packedGroup 6 0x337c03f852302ae16dc610407f8516005435282f10c5e09dc6e08d0b0b5a0c1409385a1239e16ac1978213061e147c0f68813017620ec0bf80d90ab63f4c03f82a512f6346c15b8961196e33a46678c7704aa11ea187c28b002a1a94178862f04ee370468585ad060a337c2d5849b024e2154185883b0b6e24ac64e430ba7664d0c05c4305a59603840458f7b26ee0622176c40d10aa1bc400a862f20821eac27f42e79fa649d49bd424f8d4a0bc431780a91fa619e4218937a839b475c71b845105fa0a543ad87370d760cd419b9257209e032c0a481cc83f74aa485c913e837b198c68141a5837a06920cbc9b5032e2b4c2d580938126291c4da819715a60b9c56a82e11a0e0262049c093136a065c0428ad2812707ec56b809314060b9c56a8a8b136a48ec46487e2812707ec56b8ad9012606c497c8a8a8127024c0288ad9049e140c56781fb15ae230416580a8849f07ec56b8ad905ce2b544da923b1faa489c3f185c9211e14dc545824f223606c4897937b1e8628d4038839310a107ee4da85ab15a6065e0dd82e715aa065c523806315ae07ec92b872d0e7226d431e824f20dd07ee1738ad505be26d20cbc19715ae1a7489c419781a61f8c847911b1515024e4da809315ae065c523801515a60c1420c82ec832f024c56b801515a60b9c2548ad48127065c00a8ad3136a0b9c182895b20ae2b5452381d3037618f4109855711760b7c0498c5915b20124386873b0f7e07ec8378585049a0c3c2e5821a860b00545698a03060a2b5c1738ad5136a36843dd87372552291c82b895a860b2b4c50185c305ce2b5445e89b485db2b649998a8a85cf168456982ed1516169c56b80d30fc6423c173911a85db168456980630b4e2b5a173c1bb13690b7e2ab863d18b21cec3df906f259216120cbc5af1585063e9d2818f0bae183c34b86471cda02149e88265032e285216dce89272a15f214fc4bf00a1034e16d82dd05b6034c351832727de15842ea881112e6040416f82ed053e122493088d702be0b9a176c8e1102217542b093ef0d464fe4798900f0772122446b82e7a23a4dcc41b42df893a0dd49fc42dd8caa18d41938b3c85b71b0c069c0d30cb2195431a83270ca21c0495a40d380a21bd493f8085063e196432a8635064e12fc46c85a912160b6c41180d285b72cd4a068a1c8007000c63042d980063dfa163c00321f50ac600186ce855f000c2e942ad800633d2155c0030db50a860018e028513000c36c41cd800607320c8c003032109ee0018dac84d7000c868425980061b52128c0030dbd08f6001919e8447000c8a640078006001a110c0030d79086e00190d683fb25ec671897112c202a437f917682e308c42d840b7816e4be44fb4139802a16c207ec4f90a1e0c5a023c56b02e2071c2d392a1008e275c0b880471312170c85887bb0e6e446c4d54047808e19ec006817126ce43049ad809501fa217434a863f04b2036c4c040fd808e05c4006935b0cf6025407e83bd0d2a09ac1dd8023002223143f38ebd02b232aa07ec047001a05c433d8095077a1a5431f856b0b4e17d430081c726ce4d6c860825901b622dc1dd839f1991013602693ec808f011c2ab800d02e24a8410d85c301fa4b4414a8a4913360ce409c904681fb406c16d867b012a0ef42d381712542011c10d85c321621eec39b82a3052607f488d856b038e0034546893f04ea205407e421b843605c480d82db128d086e33d817113124a842b581c7008e155c04a85a711de27bc62c863d0126074c3df858707923af20fec6950c7e18b412840478b4e00340b8867b012a15ac56f8a25037a071c4eb80fd04ea011c76a804d110d074673f8dea82e318fc830813b0bae39bc0b4925e827704ec0b0d27f0c7e208c30588230d2a18fc31680a30bc609646f3826500261fec11f413fa4fe2e4c1578c3c82771b0c00984ff20a103de0069158817f1cb43338288812b2cac04a813b09de16bc5a385af013a02fc11290610b522cec2eb8697156e49fc7368529027e0cfc48b80f6813b418404e86f081ef09a407b413f9236208c51380e913b104ee2d6839715f903de59d89d905c2026453b40bf891a428428b8966812b02fc27780f7156616a455a8635012a025a07bc297164a27242d481bb20ba2c9a05fc5ad15e102c60e380a8815f495c64440978caa1f8c847911b154d02560dd89aa8127074c62c81bb23d902462db8434811b0afc4a5408982ee1822035d01b01620aec09d406788ae0d52032c4f502e2141c29c400380d6022400180650fc6195431a890925ce019c2d484ee8113000c03287e3064e2452033c00300ce01943f18659097e01a6328805880cf01943f18003011a022403287e3000641d403287e30006019c03488911fd206c432a86590c6a2424973888300c612fc44480bf10f1023603287e30119022683a886e8033445c00c81d080d701ac0448002811b000c3198655000502262d0923b121101ae45187e30e8a377a032c74501ed000e10d8003103a000c10d88390006086c09f8873011a216c487806500d24aa4399871f0445000e035808d10320234035882b011a01ac487869d000644dc42b4003811a01ac00188671c9e1bcc82f890f185616ac434400380d602344878089012e024c04a801510d2206482b88570b4e20ac4848c2b0376074c31e85570e66))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1c1df83c31f1a35ac66c403f837e00fc57b40b78f9219ac40281cc807f00fc0b28afa807f26f40e180b7151200fc2d58af5038606ec05b911b0e5a1ce44c581a91489070e4de803f0b562bd434e81bb12c244dc52880a7a50e41cc0f986e104e609e42e580a6835300fc34e81a9007d06460dd863903a60a5417e81c30dc24a1c0c8831083870bf414a86390aae46448398805100e202c0da87d90e7a1f043ad85831f160cdc1b5814505b107063e488050e76475c17e8f8b215e16540c8c5cd0b96064209ec13d208d06fe2d3803e835344dc4b040b7801a00fe0d48af515f2018c0d48af9037e02dc0e180d30fca00fc0f687cb03822bd42e087ed040a12240fe8a0107561c0a102cac107562a520fecaf90d4604e411885d51bfe4de405441c195ea014457c80d30fda1d6c0e08d5b152d070657c81c1151107b657c8af5173626f20e1c1a911b102de05b828b03521a944b082d70b62370471f93ef1bfe05fc91a8848816f2be40d484ef15ea06fc06987e3211e22bc05b41c1a66626f20dfd40d15e906a60d481bf15f2034c3f1908f137a4cbc54b41a9835206fe0258a0a83532be452886370a2626f20ccc72d0cfe06647f4416581be13ba0b0cf6d0595047e0528b37037e065c0d4811f077a29a44e6862d120a191c2d3813f166a263450d816102c906fe052800d166d047e052811f166d06a60528b370d2a046208fc5af09dd029605286c3013a191c06f811f00a2065c59a81750c6a1e44751411f8d86014403180d30fda1d6c3f1908f013a191c0cb81a90cca315c4a98845023e26fa0d4c09d032e018c06987ed0eb626a4a0385c10c8e229408f8a9e831319441518d470e6e4d0492040a581be1b0c2d484ef053e02743238051032e1a5c052411f863e047a0abc5eb07e902760ab807f0139055e0c7809c829b414c32c41239fe214e204ec09d024500b693e802c82473f740a681571bd60c6c32281230c29055e0a68fdd067a1774322869b0a4e04ca0a6cdb31fb9050688e80a882671a6c34786dd10a504b632987e3211e24dc88d8ee1147d048e29086470bae46ba070c211003e218206fc04b031d035617d8013037d029e0a9826a8097037c053857b0b5a01fc00a80d50c1e39b4113820b067e4b2c025832281ab035406f85ab00fe029c0d885ad0b4200540708b3b155e065c88d87350f62048c5908b01256a2692091c63922b641c42e482011a19038603f80d50b42029c0e080df0af2070c0d885ad05ba1fac3d887e3211e18bc6a3911b05460a4c3428a51146e320451940df81c2037c2ed878081c3029c2bd862f01c2089c11780911e8603c408ac5fd1c2103c64938602812317cc04840e1814e15e431785bb043217d449a8429047d037e053857b0af219dc80b8239022a16ea053c0df014e18bc00986b126f617d42ff8d2b1e85037e05385ad0c5e4dec2188427058624d47a140bb8d2e36c40918602814f004c2d080a70b5a005403885ab12e2040406f862f0ab64dec33c8d3f008202ea06fc5ad0ce217c42ff824313764dea05dcd1b09fd029e2d5807f05c200542d085ad01764dec05390c91b361ac205dd1cf214a07bc6c68b4b26b1029e2d6801500e216ac2d0937b000a04d405380051676074c06f8a5314c211b412940a780e216ac4e840a181a61f8c847931080ff028403f82f1002a18bc27f8ef281430a2c0538cdf014243a403d85b71fa615ec21a40a18d4a18bc17886790142215405d828b014e337c176807f002a077c0968dc11a16157c16b8d1519a242ac8da81890dfa2e6205dc28b014e176466f40a785161a942f980bb014e48d47a140a78b5a005460380a71c7d02ee2f986a505e218bc4938f42814f17cc2d680a100fe00543178c071a160af415988f11e8502860508f770b5600542d686a505e218bc33c80a7107602ea053c6a50c5e0bc433c80a11eee16b417680151e86429c66d40a185e218bc77980a105da16ac09690a7107502862d686a5014216dc2f9807f05e2005431780a71b3610d427f8678814f16b42d5814d014e0a2c17680a10b4216dc13385f3239e0054028807f065e084c6cc8c7301c215745e683430afa08bc1968141196e03c4667803b27fe092413f821b0e4a11ac36682051b1e04cc6c98e52829b0bb405082671b8238fc0ad832c824f366c7e940a78b9202842d091cf0b5616b417689bd14a2029c6e0800505ea074c59d87f715fd029e2d582ed0142099c03f801501c20bd42d682ed14a216ac03f82f10c5e156c77990a7025a15f40d88d47014d038617188551a1620ec68a817906150286176828b05e2479c11f80a1249e429c4bf40a185e20a2c11f86a50c5e19e4214821880ff16b4352862f05e219e403f814d04ee0bb442a80e123ce06a42c781c3038215e405084a104320cb41ff845881c3038409385f30d4a18bc17886790b5638fc03f82770516215400a85d91f7e123c0fe41278c5e01fc09382b31061049e070849b05da01fc70c86a50c5e0bc433c814d19ae16dc27440e18d4a18bc178801504ee3ddc96580e11c7e3ddc352862f05e219e403f814d05da21542ad921d1e860cb417384d703861162070c6a505e218bc00a8f770cf2038405dccdb1e8501fe35282f10c5e09dc00a81270b5a01fc13387231eed01fe2d686a505e218bc13b81271a1637041458015060a) (ReplayFast.packedGroup 6 0x33404583bd00a6054601180cd01160ef40008c1517fe2fa45c88249029b08749ec41478002022c1f0833f011a058c8cd866d0c06002401180cd253a0ef4339862f005e33e41ce855306c62494263814716f231120a3c44706f104162ef9151086e2dfa061c001025e3062011c08b004612440468457018a186430b861b0972059c9518184806f18bc31680c28047031404583bd011a1404000862f0cea19b430185a9236e172498f8bd9239e08ec0078023017a2d8c5f58bdf17ce46945ee8be1006e110412382bf05722e745f1815106fa09643b58403073a31b45f240bd8c5e18b4a1080a50179031694e808b07b6031207fc68b04da098a073c2e1183d031604583d7025e30dc62480ff17da039c5b380c5188d03fe0008c19011616a41de862f0cda071c32582130ab2300a062c0010cda180c2e4808d0a0218bc33a862d0bae16dc11d9421017b3f54062408b825e2ddc04680010c5e02f4230808b183230dc1ca915706da47a42018b9524fa051c1038bec8117000460c80bd007e0f34624862f0116100c07f839f084615fc2cb8b95180607dc0ca8bed038e084c0f840ff807e0f34624808b0be6314412684030c5e18b462383670b6215fc3bd408b807e0f3404680bd08c2140430b808b17aa17cc2568c51175a093407f850f06024c7462340ff8c5e18b40828cee817b00fc31780ff01790416112814d07f902f61ca80bc81ff00fc05e8c3f0c5e23cc3398439007e0f1c04686730c2e186c6248489083e03fc25c8ba5200503fe2f9808d08ae185c099809f1d71023630b861b011a12ca05ec511079e0f24619408d817a023494e80ff0be6431c082845502b218bc31683b682b3185c30d83bb096e15fc2cb812f018e00dc3168c0318a20ac461882bb05c20cbc0f040bd81fe00fc94e808d08ce0004317867518320f2405e8c13072a0db40ec8c23091200b402241478b2e0332082cc4f0002306c07f803f253a023431783cf079230e46208395085a11540ec93bd08062e5c5f780cd040d03fe30b861b09660f6c046d29d025e000433686030c2e186c29d810501fe31240a380010c5a05ac60c8c4f1852110c171808d0576300c0ac8c3082d7185c30d84b282b3055412581f7051104260008bf903ee303a07fc12f189200040828101060603fc29d812f0c2e186c0ac803f09663ae4084819b02fe1b120acc0010cda180c09786170c36051e1e68c37169212ca084cc4f0886042c7618c2e820b185c30d84b681f716442d840e7800217b2066c0cd01ce2d8c0fb8bda81cf07e40eb40cd80022da45ef81f517e502f60008b69079e3042022c03f053e508a01ecc1d000230446098bdf008a2fca00dc001018e02f45c34003975a2f546248c03186230fc15380cd04aa11041634001807a000c30c80fb028e006c000861d007a185c08482cd069e039c0828101000619cc317866d0c5a0ee41da84ad007e0a2c2a681c70c021f444bd8bed119e20b493c81591805051e00d80010c3a00f430b8109059a0d3c0738101000619cc336862d028e0ed42568fe50a9a25ec5bb4147807a000c30c80fa8213006c1a090c681f717d48d440e7807a000400d80030c2e18741688341282500f600081cf003609c4317862d01f6040401e80e681f7000c2cb861b1271039e4b8893d0e1e034a064c34f068a3f2201ec28b0079000600d80030afe09c431786190c5a03ec143828f038e05cc37885a90bea18040a38341069e039c8d483b901720324000942100c60422000cbc318462e745f18bf117b6111400041098c5e24da073c01b068200fc31781c7000618b487285650b2e003c011839b0212339ca1080e7018a0c1c03189fb036e26b20a3c62f01f6071c3168be12842018c49b40c388f2018c4a8401b803603ec486862d05c218bc0e38be12842255407380a525d6031417e8c1e8037243430b861d0c5a006c12f825d26c9006e31780fb26b649540e3906326ce2f5c397801b16c6030c5b0401b81f64954831801b0c36000c080884f007e18bc0e382710c5a051c5e18bd3284225541e880a5229603120a3c61b0006213c01f862f038e49543b7906324aa1cbc31780c2826b19cc3369199285d000e00180fb0ce618bc30b862d0c36180464b85b107be12e4863810d21c60b9421d812d86e625c2064c6750c5a03fc08282e30879000e096800301f6006e31781c7007a2e32001c62d025a25c407d801b0c5a18bc0e3828704e20dcc201813516c62f6c6118be1006e17d42d880c923660d045f883bd17862f8c12b8002826b03ec6254003828e000a096c62f0c5a16c431780fb0352071c0b58173051e1bc4143801b04e219cc316892f0bea04b459d942117b6308c5f88bed026a160429a852f17ce2f0c5f783b3106d04b607d8063150a18bc097812c835305ac00d80fb04e21804317862d038e0b849498005184e2f84a1080e703ea255475c80a5074e3e94062416b803603ec339862f0c3a186c84a8705038e0b5c6d4825f26ce43048a4925526b61cbc9fc8df30f2e0894317862d015250845ac816b03b5006e07d81a904ba185c30d888d01b6003c00d805d209207bc14881010e820eb40ef41a9a396097407d862f0c2e186c0f781eb054a008c86382bf236612dc25c9337077a06a494e803d1786407c5ce41a984ba431c8d982bf022505967c4803f0dfe)) (q (ReplayFast.packedGroup 6 0xf6004803120ae006c0e482d31475006e0188009007a014c02b905700de006c03c85c315ba29cc46b89d502da07ea03cc05300de0024018805720ae199c01e8a2313de281443280470b4e2cac5128191131101be02985ab00af01140048a270b86015a029c045007a014c5708079000200f400485c1011a2b2a029c001008a00240378053168e17040468b1280df16ac037408d8026388a037c009011a00c482b806f012a169c5a28a750b8207cc62d8b10812b002404a808c80df0024046806f012b0004004803120ae27544cd85c1138202b4711406f8062002482b806f14760254559408d82fa2caa037c0090062415c1d582fb0c72202c83b850124c2023403785c114b1023631c82fb052e023204ac1bb014d023617c81d302620c42018c04512e200c4022800912e224f401e895d008e2cac33085af0b4e04944bb81a50aae04f2045c5af02490116052804500c2034c5958203154d01160048015008901e62d58adc80df16ac5394057802a2d1a029c015001325a403080570b5600245a08175244a29cc14a85ab13aa169c5a2863d03a60c4417b80528013015c34e913700ae011c595866100de1cdc00482250cd50026037908f0eae1cb439c812900ae011c595866100c2170c03c829505fa18ec71b91d71f16413c19b833527aa11440a982570196002411081910b9d01e6595806114e2356c51d406f80de02bc0dd899a80df30ac4e44067838202da030c03d032d015e01e819700a22a9c59480570b42029416e82031655015e02280d30406015c25f809480af034c3f6875b0fd61ec410191eb20f22cac28083a8807b015c0068b29013a2cac319803d012d015e0068b29013a2cac31980970362093c59281bb1391014e2d58ab2808b018c592403d942e06dc4e44037897e16b401f40318b5625d2011c1b926b9006e5878dfd0b862842001c197014a0a940318b3900060bf431b86550fee489c3f087ed0e721d6c19a824d08a20bf441a81490196173c004c7530f9e094413d803b0551000e17e82a50ca215fc001814b04e21a8c3fb85c91b22180a001c0630c6e19543f6875b253218dc32a87ed0eb61f8439c82fd0fee172c9138921106a0cd40b782af21ba27740e98bbb055100060048003004600dc37286750012000c000866d1b3600dc121801b0c5e18b4a1081410089008e000866d10b1006e004801b01ba0f9c00480611b3630a4087920d1729006e00180010cda180a001c0090cea431c001862f038e00a46e2861b000205dc8718617096e00248638675000618bc0e380291b8a067c6c0800102ee438c068920f233a128c01186170c3a200416a8030800704bc00d94190046431c00480010c5e19d43168bed07ce0f7c1f28c49187e30dca108243047603448d090e304ce2f545d6814500f2313c40080030b26250201bd4550011006e86380090036043c06c80010ce618bc33a862d006e0a1487386d105ca0dcc1f3843a806f431c0048549003702942e4801b0a023f544b98619184a006c0118031218e0b5c00480570b9214047ea80a510022b640978001186230641988bd48063002402b90c7021a000433a866d0c5a026c0ee8260804704bc00480010c5e18b460c85b11b3651542bf8593172a2fb40ca8c028037006c00486170c360f7c259401b803600fc2f9829f18923b0c028401b8ce619b42a64009800219cc336862d011a022c062801b02d200242468fad0a2a180c1f4826d24f2053c0c0922a8013023400d81690116000430c866d0012180c22b8491106616ea004c08d003605a40048023000219cc23280ff0d1609b42f991c50b6e0cb499482a5065e00c45b58c0d000a3a4c60240318c3603149fc801b001200041a182bb01ca2df401b8031182e304c6088bb507462e8a01bc009018a2dc45ae8b7516de0e8c5af40318012008c062803117fa2fec6008b9f07462eca018c1f71279006e00d80230c3a18b401880ef01cd00c6000801b181e008c5fc824916da031c084808b077a0cbc1408727220232ea00dc0311cd217cc00d4031811619d406280010c5e19b401b848d026a180c1f49279007a071c2ef8b7f0062442403d80f8807b022c01b848d004619cc0668053168600f2029c61d004618b40778906807b008c066893c806f022c00480c50c32185c011808d000219cc317861d0cea19b4316861b006e0b549b293f902ce040c01e8d97090e24c41c8838b0c06009423291c516fa16dc88481ae807b000433a866d06ba02340b3808b00120314339862f0c3230949e591c50a560ffc01e805316fe0fa4248880904160612029c0010cea090c11d820b102500f6317862d025900de33a80c50002185c336862d0c3600dc1ae835905c6042c25c401b80020cfa004c08d0012031430b861b10d9002600d808b001203141f4401b8116002405e8023019a4a74046806f018a0ef40008491090e019c2f9824500361aac10993d90079006e01180cd018a022c1de8001003605440298c1317ce05345c740bd81164a7401183bd0c5e071c10980c30ab24b92004c08b23360f84339862f020a0004336808b07c2180c2e4929d0046033406283bd011a14040048c1317fa2f9c12493d9042602f2004c00101160f8419f808d02c6466c33686030012099c232929d0a7619cc30c861b02b2204c0a3855305061e5407041598046) (q (ReplayFast.packedGroup 6 0x90c1388197217e016203cc487014a018c06987e308760e040d58077832e274c10189a880d7018c01c848700d601e403b828b19be00242e480a501a61f84094865112e64fd402c4079814a018c328895b12e6016402082fb12ad01ae01c804d89fa03141c782b48083034c3f081290fee424c83f85c900d500e6a06926900c6005e06987e3211e446c4fc400f89c20022005c00f001614fc2a1818301fa0bcc00b40198c4a0382005c109014a003c0c1817b0202481479882b50d46498403c80a90466002c37e8603033a09746264017801e071c01c80c4801f003c0478109020205b402080170032499c67893cd109e1404087803e80330d140bc808f014a042408082c5009a37747b0858d0b2e164c05384bb1f4600647db90051c8609342278faf019e3ce2026c1e50202193c14f804d007e02ac0408055022d005e0648101257a1d0400b930e81930c542034041801e023c05281090202193c0b688b925fa0b3c987938f0536213c01f8c4d202a14040874017989a0102007c08f014a042408082d70c9e256411280d30fd61ec40b6800f170a14040ae804d0a720142007c64f001e18a432e93cc801f183445c92fd0c9e005c0079413019206340ae8c4d09750326626894c802f193c6ea884b002e504c0f28024811f023c06488b903d6029406488b925fa04244ac81230222004c06987e3211e040438286fd052632740ae88371026049691c8242811f032445c80a502120a6c047819d25fa1c12047c1090536032445c8959024604440098101024a1c148e789411046226c25d808f0a6d04960ad882911310326088810902020b5c0bf8125001e0a6c84a80c9239e46c416486b0824b042416b8111020204946e582d7002602a403e8a4d04de090a092c10905ae049414e933c824b05e40848123014a04043278025093a072c05483f72599048e0888013110904460528109022250345108987266627e2088c0d30fc6423c50d89cd265e2aaa087c225053e048c028410980c6041e5348063020e000e2d48002820f27340528b39166a484c555406b86520022026c0a5053e00fc42783b50d05008e0ff800d032e16ac08f85a70d86041c11281c70d2a01ac89b8023143a0b7c4f640238b8609d48f0870d0eae008c3e6804c80d700342d5811f0b4e18fc8ac894512de01ac6d085c300121edc0de41078376047a082cd450026221409d41039226009207fc01309fe01ba046c08d039503f6009806e81e7121400440f181e203cc07e82151dd20f2477640fd9e8e0f2447d40f381e20f3c1e188fb042a3bc2078c0f301e2085466383c1198103ce6518215197d03c665283c1195503b652583e9007d000600080f08033000400c40e7800204fa072c001245d038600082c081bb000477940d9800204da021c001008503460008c6e819b00046b040cb800209da063c0011c4503160008e74818700042fc40bd80024c2205bc00127cd02d600093ea815f000484340ad80024c5a053c0011a35026e0008cac812f00041a6409580023dd2046c001034101e6000900c80df000433c405d800218aa00bc001003e4c5c10f8017204d015e90f8ab0807713ec004401d8006012c01f8003002a0a7c2d080a514d6194c3f587b10fc204a43f18799211e007400480510076015c0db805d24ae29ba02ec003007e005414f855b0b4229ac32987eb0f6200743f1800900a21e643f081290076015c0db892d0c26062202bc0a513da217c02b8a208077002405289d3107e015c4cc401d80061b9c00180710dfe000c0388b890096041c000800300e2156c025801d093600ec0d080ec8077000c038804b0076453c01485a12146347c00a803f14961c8c8b4403b80061684038855b0096428c68f803f275a00ec16d8d988077000c9d685f30432131c01f85a100e2156c02590a31a3e496c00e8a4b01e600ec08684bb1ca222b201dc00300e24eb42f985a10096428c68f803f149600a401d84af130500ee0018d07000a00ec2d08071014a012c8518d1f275a17cc01f85f524b61b4c07985c914d607140c9805d03c60cac0b28b57032e02d40378fb1077e3e6a037c155089a08f411182ab0f4e43bc13e8ba90a1a2d6c10440678be63b2c7a140618fd61ec412d400380c6000a029c5d70221000e029800314d1014e029806312d9015e2768503272e4fd445090430b120c349ee82a10efa04c472b84cf09320fba029c057007e014c07e829e80a7018c04e806100a62aac7598b3880a71404030805700c6014c04e870b155618c459c406180c629a202bc03f013a018c02b8b390c660a7c02880090a06194432983510fc61fac2e487990f6201141f58db50b61015e472805386e6018c01f805300ae02a40d88061097e351c53d4061815206c404e806300c23b845404061815206c403190890fc6423c92b8a6880af00fc029805100020a7c04e806316720bc453480570c46002202bd0890fd61ec43f0812911cd014e00086a705e219e401c81b100c6351c53440478cb21fac3d887e30f320144022cb39208604c472b403d8cc2019a018c29505fa1cc200dc5c10cc215cc1148d5c8013002400a8b250012018400d8031008a00f44ec9057008e266c2d38b2b0ada275c6bb81c0807b00f40228b28807b06ec030801b0062002482b80470b4e2cac330803d14ea02dc96c8c5b1485) (ReplayFast.packedGroup 6 0x1ee46d080df0005005e01682688017037c00185c100da02a403781bb00221b0c01c800b002e02cc3fc406d8006170401680ab24e6000c0368c2b00fd01b600185c1005a02ac2ab856f0f721b0c036803909e636fa03fd11b009100b601681e880df1b0c044402d90fe00b412f81d100de0a3400985a1110a061c05c406f90fe00b412f86451bd637fc05a84a50bc900b643f81d10bba1a5c301847d091620cc6ff402988da00fa010c04b00050046008838f00220a2c0148d0b0042026a014c28b0d4a00a4301807f010e1be2014c01105e221541458483092629fc0ef8265109228f414582f10022124c53f84830182021c01480a68023021c03f828b0d4a031400880870e464b2c35282f100fe01bc27f8097051616c406c93ef246a222c8ca83f105ae1a42008c08700520bc4145807f0d4a004405d806f08421d32008c08705e20a2c03f86a5005a004448f9275018b1be4301402985e201fc0148126818337044248e3e8177180c07d80ec814f044c1714087812e01fc00180bb0b82021c038807f0006001c0e485a90155021e03f8003000e06ec05d85c105e221541458319010e028405387d681770bc442a828b0d4a01ec58d848700a2180c06e80cb063a176400480bb05ae123a05dc07100ba0bbc022400380062cda059c00301c502c600180c0815f000c4c240ab80062cea054c0032841029e0018d52814b000c68040a3800634d2050c0030a9d0276001924c812f000c4b84091800611e2047c00326590226001929a8103000c548407b80062c2a03cc00314c101ce0018a1280e3000c536406d8006277a035c00313c901a60018a1e80cf000c518406580062ba2031c003157d017e0018a8680bb000c59f4057800627f2024c003148101160018aae8087000c4584041800627ca01cc003135d00de00189c6806b000c4c74017800626e2005c003133d001e4e88003802e00d408380070026221401a864f000600dc0548d7f0bbe25b40058055015e126c0a14037806a25b400180d3000e029400988850202002c1ef8161018e4fe49058009092e0172014cd9b1cf60222005c1010016044a00ec50300b1005e0258007800e0442001c651000616c2003c037000e06dc2ad80df002a007401c80d30fc6423c15180510c261b9c004892d2621001e00380a90362005c01c40078052027401c86fb01a61f942d6803f002a100c01a82250f961ad43d48225053e034c3f587b10fd21dcc001803700a2287442f8a2113f21414020806525f20c240d9800704460e94237804907a500a600a801d0b5a037c00182dd0fda1d6c3f587b1080600dc01a8651044a2d5450e8a0310be014451080eb0c6a47ac83c906b1ece14f417f8279055a171a00ec0a90362156c00190a301be0b743f1908f05460a4c2d68f091a3e007407a8067229e00a4076401d8ab6029c00e40038086168400140438b42015c0588057008a16846ff85d527de1a8c021806880af011402b829b008f08c46ff85d50d464d7c88e404580c6057c2b08c250baa011c022809f017501162d080d30fc6015c03185d500be0024023805127de0fac0af8561184a18a43f587b10f3201ac41180350ca201144b68ae515d901ae0318057053a0a6c9f78073008e01f42ea829301a61f8c847806b00260002035c6710249011e03185d500be002402b93ef07d637fc314864d0b42014405b85a925ba00fc25f8035008d01a605485df044e3b2c301406380ae0a4c06987e3211e48e40544043808608b4054405780ae01b202ec0a50fc204a43f1879900d5015e031823100c61584053864d00ba125c038806900ee1584612864d00ba028c059820f03ce015c349904b03a901de27e85d50d46122488e8553012e418a038c5610012029406985a1006a24b459c406380c601b62b080a700120294326805d092e034c3f081290fc61e642d0806b806a2ce40c5805080c71584053864d00ba1884054916d27de1a8c91a837a80af15842f481e7235100de01a89cd0b5a00dc4d480631a3206c400e893d21121fb41d58197108a01c402b937b00820e3417a92bc80c702944e94037806e015a030c50100b34634004405780a2005401a89cc807316b400e403580c6034c3f180570362423c01a83330071015e01a80a88073446c54f40358072004c01c80630ad6015c06987e303621c241c080350ca2016411782270b6202449f781150001016601a856b0ca211ca02bc06b006a00e42b5865102e200d401f829f014a018c06987e30e8a15ac32884730b6208049f783fb0012065c02c806100ad01ae01a80390ad619441788fd301ba10a43a64035807201e4036806b00c6034c3f1908f090e01dc384838120aa01ec15186130102002405280d30fc204a43f1879900a202849fa85c909ee00d203dc2370456031c052800901a61f8409487e30f32423c02880a127ea0a8c2e4861309ee16f203bc039014a018c06981bb00f60a2c03b407b80f201b4035807b010313f47d681810e3101ee031803900d601e4036807b090e023c0408cde811f06ec052806301a61fb43ad8651032e01644af907880f301ac01c8063090e01e442a828b19be2b9c040d28901f101e603c8487014a018c06987e30f32423c328867709fa13ec00480810e120e0421a83eb00b20a8c30988712621020603180d30fda1d6c01c86510362)))) (q (q (ReplayFast.packedGroup 5 0x47428081210011006631c8045052e0004175874b1016020c0d3806120ed0006000804d0272011c10780768003000400285a9015600ac00f801100260244063801900be01ac031829900ca074c05883108033007c0008005002202442d480ab005602ac00780030cce006402180810072064402440198156003c0018557000e0064038401f800a000400780030b5202ac01585570b86015c03380af008200d400cc29903a60d4c3e9873b0a02132402c40018002004400bc00f002e000a000c00f0006170c034800f002622142438567003202b400085bf041a040a000c01300da000429b820d003e0674120823b0852030a00fc29b009e03bc0d882f5007e1cb487b874f008900060078013003202b404b8885090e159c012807d0722015470880010b6e17d42cd4001802601f42dd800122da00ca00cc6250026031c2d48487000a025c9fc8f3102020ecc00f807d072210d4708807f0b6601cc00081690031007e31293f907663cc42b486270026221406385a9090e0014327808d097a293406b80ef00fe05a4039400f8096003c022802d002a014400f8121033200fa007c55b001d00fe88d8044801f00fc007407f807601b42194079834a000a037c2950c760c42029c00d012e01bc029800d00fe01c4022812100f2007c3ed8307005901be497806e80ff01bc353818312660b5c449811b09ba264a03cc00d002101be037800d030600540088003015201a40e385c311ae0e5405285751db21eec16b873724ae01c2037c00d012d007e03481b7000d003e036803b1a5e01bc007801f27bd002601d806d001101ce263852a80131394004406f89ce0022036c3fb0011014e27c8008807f126c00440378c7a41ba017c11f16710076280801c805b001402e400b813a08947b680a2800b002c0024023870600fa005c00b010a0c7c324802d0bae41847eb8e6f00a606b4179816908ba034405c84eb1ed2135400480cd0c16027c06d80230b5e2c1c07640238cc602ac00180a90aae48b400bc5c300d1002e34b80fd0016418409586c30d2e103407f400b8c920016002863f01ee00142d7803f002e18fc2d5802d0d2e47e4477802301ce0d7c01b810500da12e4181810d0216002c1ca80bd073600bc2f782b50c0610ac04a400b8b56071c005863f1b32085c6f380b701e2261a036c0170a3900de07293368047005c11a8004802f0034002400b80461c1a002c02d0d2e001491f92630aa1001601680ab001600441708005000e074c038400b8c8e41842eb818f001600b40298e6f02d216c4243833f04be447c0ab8132801700b4055800b006e01e400b809905c2004403992a90e66) (ReplayFast.packedGroup 4 0x29bc4e98b3d004e30ac2ab80bf0391000e0038661032e05d4001800b0376003c018800d13d9003e94292c6801b000434e91370b4e2514074896e8017000434e800b226e24f2005c003000e065c0ba800b000e15ac0cb85c3141a27b400e8d36801749144cc4003800e065c0ba800b000600340dd938d1471003600080070d3a065c0ba913712ae001c0cb932100b61d5a001c0070002065c0ba85af001a000c4df400d800e000400990510b4e19ec0cb81750076003419b87550252069c4e7400d800e257a001c661004600a42e08d5d083a000c3ad807503620cec13886b08017001c0cb8175106a34dc92287570b82423c615801d137d00262d58000800f00340004003804613cc00d40018006001c0088069001206dc000400980a6000a000c2250002068c0224003832e000c005806900120144002806900160174330801500f10026000800500ba19843e4875702ea44fc0034003800a02840058001008a035402e4001800600042e280688003000403d4003800201ec2e080208003001402e8045052e00043348009000602ac6ff93ef04020fac036805105d2140c3a4874b0f3a202c91184cc8013005c008808e800718e400b8011008a003c00185c30032002483b88051016423c3a2875b007e357c0498335264206d40dd8ffa8013)) (q (ReplayFast.packedGroup 2 0x482b800d0cc606940458000800b0014005400d8002001c0794005800601440038001032e19840d2800d0b82001452b88e9137e169c0c88b08801b001c0cb8661007a477c4cc4005800e000427e819711ae49840b685011a6e27b4009905080070004001800b000a1a7489b89728017000432080050b4e) (q (ReplayFast.packedGroup 1 0x14004800b000e0004017819714d20bf42d38b3503a600dc037873b02621d149b78aaa8017000434e8118800b000c00085ab1399000e0018051000a) (ReplayFast.packedGroup 0 0x1044a13c400640018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33998 : (runProg 6 (evenMask 217) (s33998,get4 s33998 0) p33998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33998 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5235,Z1023,Z1023⟩,⟨Z1919,Z6430,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7298,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4340,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1207 u56 56),Z5498,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2062 120),Z6770,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3233 u64 64),Z7428,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4566 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1563,Z5707,Z1563,Z1563⟩,⟨Z2401,(R Z6870 u108 108),Z2401,Z2401⟩,⟨Z3495,Z7572,Z3495,Z3495⟩⟩,⟨⟨Z802,(R Z5060 u84 84),Z802,Z802⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨Z2632,Z7004,Z2632,Z2632⟩,⟨Z3675,Z7722,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4003 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R (R Z5276 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1952,(R Z6538 u28 28),Z1952,Z1952⟩,⟨(R u121 Z2956 121),Z7323,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R Z5535 u93 93),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨(R u121 Z2126 121),(R Z6796 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R Z7464 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4649,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1598,Z5752,Z1598,Z1598⟩,⟨(R u107 Z2439 107),Z6921,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3534,Z7605,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z5101 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6186,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7181,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3750,(R Z7749 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5429 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),Z6642,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7356 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4432 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z5587,Z1376,Z1376⟩,⟨(R (R (R Z2264 u12 12) u42 42) u43 43),Z6822,(R (R (R Z2264 u12 12) u42 42) u43 43),(R (R (R Z2264 u12 12) u42 42) u43 43)⟩,⟨Z3352,Z7503,Z3352,Z3352⟩⟩,⟨⟨Z705,(R (R Z4761 u12 12) u84 84),Z705,Z705⟩,⟨Z1637,Z5817,Z1637,Z1637⟩,⟨Z2489,Z6946,Z2489,Z2489⟩,⟨Z3579,(R Z7647 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z897,(R Z5140 u84 84),Z897,Z897⟩,⟨Z1820,(R Z6278 u108 108),Z1820,Z1820⟩,⟨(R u62 Z2789 62),Z7227,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3787,Z7777,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4215 u42 42) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1165 71),Z5462,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7387,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4490,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5630,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z6843 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R Z7530 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4839 u12 12) u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,Z5970,Z1658,Z1658⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6977,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,(R (R Z7693 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z943,(R Z5182 u84 84),Z943,Z943⟩,⟨(R u116 Z1856 116),(R Z6362 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 Z2859 120),(R Z7261 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3858,(R Z7839 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u53 53),Z5247,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,(R Z6478 u108 108),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7302,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4347,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R Z5509 u93 93),Z1222,Z1222⟩,⟨(R u120 Z2070 120),(R Z6775 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3254,Z7438,Z3254,Z3254⟩⟩,⟨⟨Z577,(R (R Z4571 u42 42) u106 106),Z577,Z577⟩,⟨Z1568,(R (R Z5712 u42 42) u106 106),Z1568,Z1568⟩,⟨(R Z2423 u43 43),(R Z6878 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,Z7582,Z3503,Z3503⟩⟩,⟨⟨(R Z806 u78 78),(R Z5065 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1738 u2 2) u42 42),(R Z6062 u28 28),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨(R Z2638 u52 52),Z7017,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3691,(R Z7734 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,Z5291,Z1104,Z1104⟩,⟨Z1959,(R (R Z6554 u28 28) u108 108),Z1959,Z1959⟩,⟨(R u121 Z2963 121),Z7332,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4394 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3317,Z7474,Z3317,Z3317⟩⟩,⟨⟨(R Z647 u78 78),Z4674,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1603 u93 93),(R (R Z5766 u42 42) u106 106),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2446 107),Z6925,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3548,Z7613,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5105 u42 42) u84 84) u93 93) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z6206,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7196,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3756,(R (R Z7755 u28 28) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,(R Z4162 u84 84),Z160,Z160⟩,⟨(R u7 Z1135 7),Z5435,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6674 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),Z7364,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4446,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,(R (R Z5598 u42 42) u106 106),Z1386,Z1386⟩,⟨Z2308,Z6826,Z2308,Z2308⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z4778 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z5830,Z1643,Z1643⟩,⟨(R Z2501 u108 108),Z6952,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3595,(R Z7663 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5149 u42 42) u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z6310 u28 28),Z1827,Z1827⟩,⟨Z2825,(R Z7234 u108 108),Z2825,Z2825⟩,⟨Z3811,Z7784,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5467 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2032,Z6749,Z2032,Z2032⟩,⟨(R u62 Z3191 62),Z7398,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4513 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z5652,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z6849,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z7539,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4860 u12 12) u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6985,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩,⟨⟨(R Z964 u84 84),Z5209,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1866 u108 108),Z6378,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2864 117),Z7272,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3918 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z5260,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1939,Z6502,Z1939,Z1939⟩,⟨(R u57 Z2946 57),Z7309,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4367,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z5519 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2075 120),Z6782,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3260 u125 125),(R Z7447 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z4584 u42 42) u106 106),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1574,Z5727,Z1574,Z1574⟩,⟨Z2429,Z6906,Z2429,Z2429⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z810 u78 78),(R Z5072 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1751,Z6078,Z1751,Z1751⟩,⟨(R u116 Z2645 116),(R Z7023 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3726,(R Z7740 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5312,Z1110,Z1110⟩,⟨Z1968,(R Z6586 u108 108),Z1968,Z1968⟩,⟨Z3018,(R Z7339 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4413 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5550 u42 42) u93 93) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2235 107),Z6810,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R Z7479 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4704,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1614,(R (R Z5772 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2461,Z6934,Z2461,Z2461⟩,⟨Z3566,Z7622,Z3566,Z3566⟩⟩,⟨⟨Z864,(R (R Z5114 u84 84) u93 93),Z864,Z864⟩,⟨(R u107 Z1793 107),Z6238,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7205 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3762,(R Z7760 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R Z4170 u84 84),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5444 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z6698 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7370,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4462,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R Z5610 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2319,Z6832,Z2319,Z2319⟩,⟨Z3378,Z7516,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4812 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,Z5845,Z1650,Z1650⟩,⟨(R Z2505 u108 108),Z6958,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3610,(R Z7678 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z922,(R (R (R Z5155 u42 42) u84 84) u106 106),Z922,Z922⟩,⟨Z1836,Z6326,Z1836,Z1836⟩,⟨(R (R Z2849 u53 53) u56 56),Z7241,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3824,Z7798,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5481,Z1182,Z1182⟩,⟨Z2052,Z6756,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R Z7407 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R Z5664 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6856,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3452,(R Z7548 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z4866 u12 12) u42 42) u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6992 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,Z7707,Z3651,Z3651⟩⟩,⟨⟨Z969,Z5216,Z969,Z969⟩,⟨(R Z1897 u53 53),Z6398,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7279 u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3983 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1080,(R (R Z5270 u42 42) u106 106),Z1080,Z1080⟩,⟨Z1946,(R Z6518 u108 108),Z1946,Z1946⟩,⟨(R u121 Z2951 121),Z7314,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4372 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R Z5526 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z6788,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3293 126),(R Z7457 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4627,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1586,Z5736,Z1586,Z1586⟩,⟨(R u107 Z2434 107),Z6917,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6098,Z1761,Z1761⟩,⟨Z2655,(R Z7033 u108 108),Z2655,Z2655⟩,⟨Z3735,(R (R Z7744 u28 28) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1119,Z1119⟩,⟨(R Z1975 u118 118),Z6618,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z7347,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4428,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R Z5565 u93 93),Z1372,Z1372⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6814 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,Z7494,Z3333,Z3333⟩⟩,⟨⟨(R u14 (R u10 Z663 10) 14),(R (R Z4756 u12 12) u84 84),(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5778 u42 42) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6939,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3572,Z7637,Z3572,Z3572⟩⟩,⟨⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨(R u107 Z1808 107),Z6258,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3780,Z7769,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4200 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),Z5456,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z6717,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7379 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4474 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1427,(R (R Z5616 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2330,(R Z6839 u28 28),Z2330,Z2330⟩,⟨Z3385,(R Z7523 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4825 u12 12) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,Z5899,Z1654,Z1654⟩,⟨(R u121 Z2535 121),Z6965,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7689 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z938,(R Z5170 u84 84),Z938,Z938⟩,⟨Z1848,Z6346,Z1848,Z1848⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7251 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3835,(R Z7812 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4323,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1199,Z5487,Z1199,Z1199⟩,⟨(R Z2056 u56 56),Z6761,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7416,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z519 u9 9) u43 43),(R (R Z4561 u42 42) u106 106),(R (R Z519 u9 9) u43 43),(R (R Z519 u9 9) u43 43)⟩,⟨Z1556,(R (R Z5670 u42 42) u106 106),Z1556,Z1556⟩,⟨(R u126 Z2377 126),Z6864,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,(R Z7557 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z790,(R Z4882 u12 12),Z790,Z790⟩,⟨(R u65 Z1701 65),Z6026,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2590 116),(R Z6996 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,(R Z7714 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z982,(R (R (R Z5225 u42 42) u93 93) u106 106),Z982,Z982⟩,⟨(R u117 Z1903 117),Z6414,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2913 120),(R Z7289 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R (R Z5237 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1924,(R Z6434 u108 108),Z1924,Z1924⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7299,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z296,Z4343,Z296,Z296⟩,⟨Z1210,Z5501,Z1210,Z1210⟩,⟨(R u120 Z2064 120),Z6772,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3234 u64 64),(R Z7430 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4567 u42 42) u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1564,(R (R Z5709 u42 42) u106 106),Z1564,Z1564⟩,⟨Z2404,Z6871,Z2404,Z2404⟩,⟨Z3498,(R Z7574 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z803,(R Z5061 u84 84),Z803,Z803⟩,⟨Z1724,Z6047,Z1724,Z1724⟩,⟨(R Z2634 u52 52),(R Z7005 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R Z7723 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4010 u12 12) u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5286,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1954,(R Z6542 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7325,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5536 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6798,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7468,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z625 u9 9),Z4650,(R Z625 u9 9),(R Z625 u9 9)⟩,⟨(R Z1600 u93 93),(R (R Z5761 u42 42) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2440 107),(R Z6922 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,Z7606,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5102 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1766,Z6190,Z1766,Z1766⟩,⟨(R u116 Z2694 116),Z7182,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3752,(R (R Z7750 u28 28) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4151 u42 42) u84 84) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5430 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z6650,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R (R Z7358 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,(R (R Z5588 u42 42) u106 106),Z1377,Z1377⟩,⟨(R (R (R Z2265 u12 12) u42 42) u43 43),Z6823,(R (R (R Z2265 u12 12) u42 42) u43 43),(R (R (R Z2265 u12 12) u42 42) u43 43)⟩,⟨Z3353,Z7505,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4762 u12 12) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5821,Z1638,Z1638⟩,⟨Z2490,Z6947,Z2490,Z2490⟩,⟨Z3589,Z7654,Z3589,Z3589⟩⟩,⟨⟨Z909,(R Z5141 u84 84),Z909,Z909⟩,⟨Z1822,Z6294,Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z7229,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,(R Z7778 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4216 u42 42) u106 106),Z194,Z194⟩,⟨(R u71 Z1167 71),Z5463,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7388 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4494,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5636,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z7532,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4847 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6978 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7694 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z954,(R Z5185 u84 84),Z954,Z954⟩,⟨Z1857,Z6366,Z1857,Z1857⟩,⟨(R u120 Z2860 120),Z7262,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3859,(R Z7843 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R (R Z5248 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z6490,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7303 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4348,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2072 120),Z6779,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3257,(R Z7440 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z578,(R (R Z4572 u42 42) u106 106),Z578,Z578⟩,⟨Z1569,(R (R Z5715 u42 42) u106 106),Z1569,Z1569⟩,⟨(R Z2426 u43 43),(R Z6880 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,(R Z7584 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z807 u78 78),(R Z5066 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1739,(R Z6063 u28 28),Z1739,Z1739⟩,⟨(R u116 Z2640 116),(R Z7018 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3694,(R Z7735 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4123 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨Z1961,(R Z6558 u28 28),Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u125 125),Z7334,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4399 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5545 u42 42) u93 93) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6802 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,(R Z7475 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4676,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1604,(R (R Z5767 u42 42) u106 106),Z1604,Z1604⟩,⟨Z2451,Z6926,Z2451,Z2451⟩,⟨Z3550,(R Z7614 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5107 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6214,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7198 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3757,(R Z7756 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z4166 u84 84),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨(R u7 Z1137 7),Z5437,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6678,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7365,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5600,Z1388,Z1388⟩,⟨Z2310,(R Z6829 u28 28),Z2310,Z2310⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4799 u12 12) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,Z5831,Z1644,Z1644⟩,⟨(R Z2502 u108 108),Z6953,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3596,(R Z7669 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5150 u42 42) u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,Z6314,Z1829,Z1829⟩,⟨Z2842,Z7235,Z2842,Z2842⟩,⟨Z3816,Z7786,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4246,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5468 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z6752,Z2035,Z2035⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7399,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4515 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R Z5653 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,Z6850,Z2348,Z2348⟩,⟨Z3430,Z7541,Z3430,Z3430⟩⟩,⟨⟨Z754,(R (R (R Z4861 u12 12) u42 42) u106 106),Z754,Z754⟩,⟨(R u1 Z1674 1),(R Z5990 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,⟨Z3645,(R Z7701 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z966 u84 84),Z5211,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6382,Z1871,Z1871⟩,⟨(R u117 Z2865 117),Z7273,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3934 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨Z1940,Z6506,Z1940,Z1940⟩,⟨(R u57 Z2947 57),(R Z7310 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4368,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z5520 u93 93),Z1235,Z1235⟩,⟨(R u120 Z2076 120),(R Z6783 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3261 u125 125),(R Z7448 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4586 u42 42) u106 106),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1578,Z5730,Z1578,Z1578⟩,⟨Z2430,Z6910,Z2430,Z2430⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z811,(R (R Z5088 u84 84) u93 93),Z811,Z811⟩,⟨Z1757,Z6082,Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z7026,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3729,(R Z7741 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4134 u84 84) u93 93),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1113,(R Z5418 u93 93),Z1113,Z1113⟩,⟨(R Z1971 u118 118),Z6602,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3019 57),(R Z7343 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4414 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R Z5560 u93 93),Z1368,Z1368⟩,⟨(R (R u107 Z2236 107) u108 108),Z6811,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3323,Z7489,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z654 14),Z4732,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5773 u42 42) u106 106),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2463,(R Z6936 u28 28),Z2463,Z2463⟩,⟨Z3568,(R Z7623 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z866 26),(R Z5116 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1796 107),Z6242,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2757 117),Z7208,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3763,(R Z7762 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4182 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),Z5452,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z6714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7372,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4464,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R (R Z5611 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2320,Z6833,Z2320,Z2320⟩,⟨Z3380,Z7517,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4813 u12 12) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,Z5852,Z1651,Z1651⟩,⟨(R Z2506 u108 108),Z6959,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3613,(R Z7682 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z926,(R (R (R Z5156 u42 42) u84 84) u106 106),Z926,Z926⟩,⟨(R Z1843 u52 52),Z6330,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2850 u56 56),Z7242,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3825,(R Z7799 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4319,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,Z5482,Z1187,Z1187⟩,⟨(R Z2053 u56 56),Z6758,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3205 126),Z7411,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R (R Z4558 u42 42) u106 106),(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z5665 u42 42) u106 106),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2362 62),Z6858,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z773 14),(R (R (R Z4867 u12 12) u42 42) u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1695 65),Z6006,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u58 58),(R Z6993 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3656,(R Z7708 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z971,Z5220,Z971,Z971⟩,⟨Z1899,Z6406,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7282,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3996 u12 12) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5271 u42 42) u106 106),Z1082,Z1082⟩,⟨Z1948,Z6522,Z1948,Z1948⟩,⟨(R u121 Z2952 121),(R Z7316 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4378 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5530 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6789 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3294 126),Z7461,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4644,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1588,Z5741,Z1588,Z1588⟩,⟨Z2435,Z6918,Z2435,Z2435⟩,⟨Z3525,(R Z7596 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z825 1),(R Z5094 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u106 106),Z6170,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z7174,Z2658,Z2658⟩,⟨Z3737,(R Z7745 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4140 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5423 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1976 u118 118),Z6630,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3031 57),(R Z7349 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R (R Z4429 u42 42) u106 106),Z334,Z334⟩,⟨Z1373,(R Z5576 u93 93),Z1373,Z1373⟩,⟨(R (R u107 Z2240 107) u108 108),Z6818,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R (R Z4757 u12 12) u84 84),(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5781 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z6940,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3574,Z7638,Z3574,Z3574⟩⟩,⟨⟨(R u26 Z879 26),(R Z5126 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1814,Z6266,Z1814,Z1814⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7220,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3783,Z7771,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z189,Z4203,Z189,Z189⟩,⟨(R u71 Z1158 71),Z5457,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6719,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3106 116),Z7383,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4476 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1430,Z5625,Z1430,Z1430⟩,⟨Z2332,(R Z6840 u28 28),Z2332,Z2332⟩,⟨Z3386,(R Z7525 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4828 u12 12) u42 42) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,Z5954,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6966,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3619,(R Z7690 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z940,(R Z5171 u84 84),Z940,Z940⟩,⟨(R u116 Z1850 116),Z6350,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7252 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3837,(R Z7814 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4330 u42 42) u106 106),Z289,Z289⟩,⟨Z1203,Z5488,Z1203,Z1203⟩,⟨Z2058,Z6764,Z2058,Z2058⟩,⟨Z3211,Z7417,Z3211,Z3211⟩⟩,⟨⟨Z522,(R (R Z4562 u42 42) u106 106),Z522,Z522⟩,⟨Z1557,(R (R Z5671 u42 42) u106 106),Z1557,Z1557⟩,⟨(R u126 Z2382 126),(R Z6865 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R Z7561 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z791,(R Z4887 u12 12),Z791,Z791⟩,⟨(R u65 Z1703 65),Z6034,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3668,Z7718,Z3668,Z3668⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5229 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1905 117),Z6418,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2914 120),Z7294,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u53 53),Z5239,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,(R Z6454 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z7300,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4344,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1212 120),Z5502,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2067,Z6773,Z2067,Z2067⟩,⟨(R Z3235 u64 64),(R Z7434 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4568 u42 42) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1565,(R (R Z5710 u42 42) u106 106),Z1565,Z1565⟩,⟨Z2409,Z6873,Z2409,Z2409⟩,⟨Z3500,(R Z7578 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z804,(R Z5062 u84 84),Z804,Z804⟩,⟨(R (R Z1734 u2 2) u42 42),Z6050,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R Z2635 u52 52),Z7011,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,(R Z7727 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4011 u12 12) u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),Z5287,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1955,(R Z6546 u28 28),Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z7326,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z5540 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6799,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7469,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨(R Z1601 u93 93),(R (R Z5762 u42 42) u106 106),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2441,Z6923,Z2441,Z2441⟩,⟨Z3546,Z7607,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5103 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z6198,Z1768,Z1768⟩,⟨(R u116 Z2695 116),(R Z7184 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3753,(R Z7753 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4152 u42 42) u84 84) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z6654,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),Z7362,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4440,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,Z5596,Z1378,Z1378⟩,⟨(R (R (R Z2266 u12 12) u42 42) u43 43),Z6824,(R (R (R Z2266 u12 12) u42 42) u43 43),(R (R (R Z2266 u12 12) u42 42) u43 43)⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4774 u12 12) u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5823,Z1640,Z1640⟩,⟨Z2495,(R Z6949 u28 28),Z2495,Z2495⟩,⟨Z3591,(R Z7656 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5142 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,Z6298,Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z7232,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3792,Z7782,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4221,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5465 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R Z6727 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7392 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z386,Z4506,Z386,Z386⟩,⟨(R (R Z1446 u84 84) u90 90),Z5641,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),(R Z6847 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z7533,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4849 u12 12) u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6982 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3639,(R Z7696 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z958,(R Z5192 u84 84),Z958,Z958⟩,⟨(R u116 Z1860 116),Z6370,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u117 Z2862 117),Z7265,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3860,(R Z7845 u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3895 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5252,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,(R Z6494 u28 28),Z1934,Z1934⟩,⟨(R u57 Z2942 57),Z7307,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4362,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1224 120),(R Z5513 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2073 120),Z6780,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3258 u125 125),(R Z7445 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z580,(R (R Z4582 u42 42) u106 106),Z580,Z580⟩,⟨Z1571,(R (R Z5716 u42 42) u106 106),Z1571,Z1571⟩,⟨(R Z2427 u43 43),Z6901,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3509,(R Z7588 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z808 u78 78),(R Z5067 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1744,Z6070,Z1744,Z1744⟩,⟨(R u116 Z2642 116),Z7019,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3696,(R Z7736 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨Z1963,(R Z6566 u28 28),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7336,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4400 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5546 u42 42) u93 93) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),Z6806,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,Z7476,Z3319,Z3319⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4686,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1605 u93 93),(R (R Z5768 u42 42) u106 106),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2454,Z6927,Z2454,Z2454⟩,⟨Z3563,Z7618,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5109 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),(R Z6218 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7203,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3759,(R Z7758 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z4167 u84 84),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R u7 Z1139 7),Z5441,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6686,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),(R Z7366 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4450,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z5606,Z1389,Z1389⟩,⟨Z2316,Z6830,Z2316,Z2316⟩,⟨Z3373,Z7514,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R Z4800 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z5837,Z1646,Z1646⟩,⟨(R Z2503 u108 108),Z6954,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3608,Z7673,Z3608,Z3608⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5151 u42 42) u84 84) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z6318,Z1831,Z1831⟩,⟨Z2843,(R Z7238 u28 28),Z2843,Z2843⟩,⟨Z3818,(R Z7787 u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5471 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6753,Z2041,Z2041⟩,⟨(R u126 Z3200 126),Z7400,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4516 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z5657,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),Z6851,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7542 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R (R Z4862 u12 12) u42 42) u106 106),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6987,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3647,Z7705,Z3647,Z3647⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5212 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z6386 u108 108),Z1893,Z1893⟩,⟨Z2868,(R Z7274 u108 108),Z2868,Z2868⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u12 12) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5267,Z1077,Z1077⟩,⟨Z1943,Z6510,Z1943,Z1943⟩,⟨(R (R u57 Z2948 57) u58 58),Z7311,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4370 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5521 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2078,Z6785,Z2078,Z2078⟩,⟨(R u126 Z3291 126),(R (R Z7449 u28 28) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z4587 u42 42) u106 106),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1584,Z5731,Z1584,Z1584⟩,⟨(R u107 Z2432 107),Z6911,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R Z5089 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u106 106),(R Z6086 u108 108),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2647 116),(R Z7027 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3732,(R Z7742 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4136 u84 84) u93 93),Z88,Z88⟩,⟨Z1114,(R Z5419 u93 93),Z1114,Z1114⟩,⟨(R Z1973 u118 118),Z6610,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),Z7344,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R Z5561 u93 93),Z1369,Z1369⟩,⟨(R (R u107 Z2237 107) u108 108),Z6812,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3325,Z7490,Z3325,Z3325⟩⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R (R Z4751 u12 12) u84 84),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5774 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6937,Z2472,Z2472⟩,⟨Z3569,(R Z7627 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1799 107),Z6250,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2758 117),Z7209,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3776,(R (R Z7763 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z182,(R Z4184 u84 84),Z182,Z182⟩,⟨(R u7 Z1146 7),Z5453,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z6715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7377,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4467,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5612 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2323,Z6834,Z2323,Z2323⟩,⟨Z3382,(R Z7518 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4814 u12 12) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,Z5856,Z1652,Z1652⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,⟨Z3614,(R Z7684 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z928,(R Z5166 u84 84),Z928,Z928⟩,⟨Z1845,(R Z6334 u108 108),Z1845,Z1845⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7243,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3830,Z7800,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4320,Z247,Z247⟩,⟨Z1193,Z5483,Z1193,Z1193⟩,⟨(R Z2054 u56 56),Z6759,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3206 126),Z7412,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z515 u9 9) u12 12) u43 43),(R (R Z4559 u42 42) u106 106),(R (R (R Z515 u9 9) u12 12) u43 43),(R (R (R Z515 u9 9) u12 12) u43 43)⟩,⟨Z1553,(R (R Z5666 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6859 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,(R Z7553 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z774 14),(R Z4877 u12 12),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1698 65),Z6010,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6994 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3661,Z7712,Z3661,Z3661⟩⟩,⟨⟨Z973,Z5221,Z973,Z973⟩,⟨(R u117 Z1900 117),(R Z6410 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7283 u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3999 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5272 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1950,Z6530,Z1950,Z1950⟩,⟨(R u121 Z2953 121),Z7320,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4379 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5531 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6794,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7462,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z599,Z4647,Z599,Z599⟩,⟨Z1589,Z5742,Z1589,Z1589⟩,⟨Z2437,Z6919,Z2437,Z2437⟩,⟨Z3528,Z7599,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R Z5096 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z6178,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z7176,Z2659,Z2659⟩,⟨Z3739,(R Z7747 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5424 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z6634,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7353 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4430 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1374,(R Z5580 u93 93),Z1374,Z1374⟩,⟨(R u107 Z2241 107),Z6820,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,(R Z7497 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R (R Z4758 u12 12) u42 42) u84 84) u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1633,(R (R Z5782 u42 42) u106 106),Z1633,Z1633⟩,⟨(R Z2480 u64 64),Z6941,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,(R Z7639 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1818,Z6271,Z1818,Z1818⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7221,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3784,(R Z7772 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4206,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z5458,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6720,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3115 116),(R Z7384 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4485,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1439,Z5626,Z1439,Z1439⟩,⟨Z2334,(R Z6841 u28 28),Z2334,Z2334⟩,⟨Z3388,(R Z7526 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R Z4830 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,Z5962,Z1656,Z1656⟩,⟨(R u121 Z2541 121),(R Z6967 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7691 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z941,(R Z5172 u84 84),Z941,Z941⟩,⟨Z1851,Z6354,Z1851,Z1851⟩,⟨(R u120 Z2856 120),(R (R Z7253 u28 28) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3841,(R Z7823 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4331 u42 42) u106 106),Z292,Z292⟩,⟨(R Z1205 u56 56),Z5492,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z6767,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3231,(R Z7419 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4563 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1560,Z5685,Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩,⟨⟨Z794,(R Z5058 u84 84),Z794,Z794⟩,⟨(R u65 Z1704 65),Z6038,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u118 118),Z7002,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3670,(R Z7719 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5233 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u117 Z1911 117),Z6422,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7295,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3883,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R Z1047 u53 53),Z5241,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1927,Z6470,Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4346,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1217 120),Z5508,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2068 120),Z6774,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3246,Z7437,Z3246,Z3246⟩⟩,⟨⟨Z540,(R (R Z4570 u42 42) u106 106),Z540,Z540⟩,⟨Z1566,(R (R Z5711 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2411,(R Z6874 u108 108),Z2411,Z2411⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5063 u42 42) u84 84) u106 106),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1737 u2 2) u42 42),Z6058,(R (R Z1737 u2 2) u42 42),(R (R Z1737 u2 2) u42 42)⟩,⟨(R Z2637 u52 52),Z7016,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3690,(R Z7733 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4012 u12 12) u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5290,Z1103,Z1103⟩,⟨Z1957,(R Z6550 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7328 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1358,Z1358⟩,⟨(R u107 Z2228 107),Z6800,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R Z7470 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4666,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1602 u93 93),(R (R Z5763 u42 42) u106 106),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2444 107),Z6924,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3547,(R Z7608 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5104 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,Z6202,Z1777,Z1777⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7185,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3754,(R Z7754 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,(R Z4159 u84 84),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5433 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z6658 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7363,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4444,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z5597,Z1379,Z1379⟩,⟨Z2295,(R Z6825 u108 108),Z2295,Z2295⟩,⟨Z3357,(R Z7508 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R Z4776 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1642,Z5826,Z1642,Z1642⟩,⟨Z2500,Z6950,Z2500,Z2500⟩,⟨Z3593,Z7660,Z3593,Z3593⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5146 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z6306,Z1825,Z1825⟩,⟨(R (R Z2795 u53 53) u56 56),Z7233,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,⟨Z3810,(R Z7783 u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5466 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6748,Z2030,Z2030⟩,⟨(R u62 Z3181 62),(R Z7394 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5642,Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z6848,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7535 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4853 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5982,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6983,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,Z7698,Z3642,Z3642⟩⟩,⟨⟨Z961,(R Z5208 u93 93),Z961,Z961⟩,⟨(R u116 Z1863 116),Z6374,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u117 Z2863 117),(R Z7268 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3861,(R Z7850 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5258 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z6498,Z1937,Z1937⟩,⟨(R u57 Z2944 57),Z7308,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1228 120),(R Z5515 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2074,Z6781,Z2074,Z2074⟩,⟨(R Z3259 u125 125),(R Z7446 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z589,(R (R Z4583 u42 42) u106 106),Z589,Z589⟩,⟨Z1572,Z5726,Z1572,Z1572⟩,⟨(R u107 Z2428 107),Z6903,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z809,(R Z5071 u84 84),Z809,Z809⟩,⟨Z1750,Z6074,Z1750,Z1750⟩,⟨(R u116 Z2643 116),Z7022,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3725,(R (R Z7737 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5302,Z1108,Z1108⟩,⟨Z1965,Z6578,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7337,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4404 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5549 u42 42) u93 93) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6808 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,Z7478,Z3321,Z3321⟩⟩,⟨⟨(R Z651 u93 93),Z4692,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1606,(R (R Z5769 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2459,(R Z6928 u108 108),Z2459,Z2459⟩,⟨Z3564,(R Z7619 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z859,(R (R Z5113 u84 84) u93 93),Z859,Z859⟩,⟨(R Z1790 u43 43),Z6234,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7204,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3760,(R (R Z7759 u28 28) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4168 u84 84),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u7 Z1141 7),Z5442,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z6690 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7367,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4452,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R Z5609 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2318,Z6831,Z2318,Z2318⟩,⟨Z3375,Z7515,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4803 u12 12) u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨Z2504,(R Z6955 u108 108),Z2504,Z2504⟩,⟨Z3609,(R Z7674 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z917,(R (R (R Z5152 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨Z1833,Z6322,Z1833,Z1833⟩,⟨(R (R Z2848 u53 53) u56 56),Z7239,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3823,(R Z7791 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R (R Z5472 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2048,(R Z6754 u28 28),Z2048,Z2048⟩,⟨(R u126 Z3202 126),Z7405,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z436 u74 74),Z4524,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1472 u30 30),Z5662,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),(R Z6852 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,Z7547,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z761 14),(R (R (R Z4863 u12 12) u42 42) u106 106),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6988 u108 108),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3649,Z7706,Z3649,Z3649⟩⟩,⟨⟨(R Z968 u84 84),Z5214,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1894 u53 53),Z6390,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2869,Z7278,Z2869,Z2869⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3979 u12 12) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z5269 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1945,Z6514,Z1945,Z1945⟩,⟨(R u121 Z2949 121),Z7313,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4371 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2083,Z6787,Z2083,Z2083⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7455,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R Z4588 u42 42) u106 106),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1585,Z5732,Z1585,Z1585⟩,⟨(R u107 Z2433 107),(R Z6913 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3522,(R (R Z7593 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),(R Z5091 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),Z6090,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2649 116),(R Z7031 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3733,(R Z7743 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z5420 u93 93),Z1116,Z1116⟩,⟨(R Z1974 u118 118),(R Z6614 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),Z7346,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,(R Z5564 u93 93),Z1370,Z1370⟩,⟨(R (R u107 Z2238 107) u108 108),Z6813,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u14 (R u10 Z659 10) 14),(R (R Z4755 u12 12) u84 84),(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5777 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z6938,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,(R Z7629 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u26 Z875 26),(R Z5121 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1805 107),(R Z6254 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2761 117),(R Z7211 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3778,(R (R Z7765 u28 28) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z185,Z4195,Z185,Z185⟩,⟨(R u7 Z1148 7),(R (R Z5454 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z6716,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7378,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4468,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1426,(R (R Z5615 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2326,(R Z6835 u108 108),Z2326,Z2326⟩,⟨Z3384,(R Z7522 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4816 u12 12) u42 42) u93 93) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1653,Z5862,Z1653,Z1653⟩,⟨(R u57 Z2509 57),Z6964,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7688 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z935,(R Z5167 u84 84),Z935,Z935⟩,⟨(R u116 Z1847 116),Z6338,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7244 u108 108),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3833,(R Z7808 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4322,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1194,Z5486,Z1194,Z1194⟩,⟨(R Z2055 u56 56),(R Z6760 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3209 126),(R Z7413 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z517 u9 9) u12 12) u43 43),(R (R Z4560 u42 42) u106 106),(R (R (R Z517 u9 9) u12 12) u43 43),(R (R (R Z517 u9 9) u12 12) u43 43)⟩,⟨Z1554,(R (R Z5667 u42 42) u106 106),Z1554,Z1554⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6863,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3458,Z7556,Z3458,Z3458⟩⟩,⟨⟨(R Z783 u12 12),(R Z4878 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),(R Z6014 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),(R Z6995 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,Z7713,Z3663,Z3663⟩⟩,⟨⟨Z976,(R Z5223 u93 93),Z976,Z976⟩,⟨Z1902,(R Z6411 u28 28),Z1902,Z1902⟩,⟨(R u120 Z2912 120),(R Z7287 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4002 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R Z5275 u42 42) u106 106),Z1089,Z1089⟩,⟨Z1951,(R Z6534 u28 28),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4380 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5532 u42 42) u93 93) u106 106),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6795,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),Z7463,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4648,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1597,Z5746,Z1597,Z1597⟩,⟨(R u107 Z2438 107),Z6920,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3531,(R Z7601 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z5100 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z6182,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z7179,Z2665,Z2665⟩,⟨Z3741,(R Z7748 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4149 u42 42) u84 84) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5425 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),(R Z6638 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),(R Z7355 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4431 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z5586 u93 93),Z1375,Z1375⟩,⟨Z2259,Z6821,Z2259,Z2259⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z4760 u12 12) u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1635,(R (R Z5788 u42 42) u106 106),Z1635,Z1635⟩,⟨Z2484,(R Z6942 u108 108),Z2484,Z2484⟩,⟨Z3577,(R Z7646 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z887 u2 2),(R (R (R Z5138 u42 42) u84 84) u106 106),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1819,Z6274,Z1819,Z1819⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7223 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3786,Z7776,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4213 u42 42) u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1163 71),Z5459,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z6721 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u108 108),Z7385,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z368 71),Z4486,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5627,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2336,(R Z6842 u28 28),Z2336,Z2336⟩,⟨Z3390,(R (R Z7527 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R Z4837 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1657,Z5966,Z1657,Z1657⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7692 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z942,(R Z5176 u84 84),Z942,Z942⟩,⟨(R u116 Z1854 116),Z6358,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2858 120),Z7259,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3854,(R Z7827 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4332 u42 42) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1206 u56 56),Z5497,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2061,(R Z6769 u28 28),Z2061,Z2061⟩,⟨(R Z3232 u64 64),(R Z7424 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4564 u42 42) u106 106),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1562,Z5701,Z1562,Z1562⟩,⟨(R (R Z2396 u78 78) u106 106),Z6869,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3491,(R Z7568 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z801,(R (R Z5059 u84 84) u93 93),Z801,Z801⟩,⟨Z1706,Z6042,Z1706,Z1706⟩,⟨Z2613,Z7003,Z2613,Z2613⟩,⟨Z3672,Z7720,Z3672,Z3672⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5234 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1914 117),Z6426,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7297 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33998 ok33998)
