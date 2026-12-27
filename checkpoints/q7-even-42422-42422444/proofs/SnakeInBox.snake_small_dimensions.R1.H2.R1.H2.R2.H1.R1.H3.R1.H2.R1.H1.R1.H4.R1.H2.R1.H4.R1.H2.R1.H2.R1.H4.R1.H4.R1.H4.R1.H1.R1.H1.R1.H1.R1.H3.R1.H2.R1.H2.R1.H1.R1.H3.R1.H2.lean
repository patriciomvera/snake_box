import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s30650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682527755) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 1035940071326973980) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301325) (lf 1103492968776024076) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 891813892429758502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9740061023700435124228) (lf 1035927979182309430) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 125352379449384) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 134705745018918) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 1543675923) (lf 100059182235672) (lf 1543675923) (lf 1543675923)) (node (lf 483357) (lf 119854821228596) (lf 483357) (lf 483357)) (node (lf 990912328639266970) (lf 1044923083607244808) (lf 990912328639266970) (lf 990912328639266970)) (lf 3350935)) (node (node (lf 102815008776339) (lf 1026943867054456856) (lf 102815008776339) (lf 102815008776339)) (node (lf 14430036163) (lf 1080969471739166784) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041038983332) (lf 891813891221798932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3285391))) (node (node (node (lf 1335429) (lf 123154362794024) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008926169741606940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 134705744871444) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 108863999754302) (lf 2023669) (lf 2023669))) (node (node (lf 9887797105876965343236) (lf 981886982677020730) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 918836583665713204) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 134703329247300) (lf 48934106488855) (lf 48934106488855)) (lf 3195157)) (node (node (lf 46731190542357) (lf 100059182432280) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288670369) (lf 837769594302578742) (lf 106115288670369) (lf 106115288670369)) (node (lf 1794207) (lf 5682263784414951669772) (lf 1794207) (lf 1794207)) (lf 3195211)) (node (node (lf 2214846487) (lf 8053391388) (lf 2214846487) (lf 2214846487)) (node (lf 14564335813) (lf 1026937271326900308) (lf 14564335813) (lf 14564335813)) (node (lf 127008828350631) (lf 1044931880639922198) (lf 127008828350631) (lf 127008828350631)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 105562444922932) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 1080990361923141660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448525) (lf 1103473178908606496) (lf 14027448525) (lf 14027448525)) (node (lf 8121147447) (lf 1044953874094030918) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 112157300195339) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1035933474257109044) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1103500669115629636) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 47832447000599) (lf 963870381587218456) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 8412697182392592056374) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1044917586317459468) (lf 123709890961569) (lf 123709890961569)) (lf 3359063)) (node (node (lf 53328528777233) (lf 918834384642424860) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 125352379498596) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1044953871141240858) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060122648))) (node (node (node (lf 13221798021) (lf 126450682724363) (lf 13221798021) (lf 13221798021)) (node (lf 129754184630436) (lf 1035927976698888232) (lf 129754184630436) (lf 129754184630436)) (node (lf 5839167571) (lf 1103489671851704356) (lf 5839167571) (lf 5839167571)) (lf 1941725)) (node (node (lf 5435957257) (lf 1026943867054456843) (lf 5435957257) (lf 5435957257)) (node (lf 1107986125593821334) (lf 1035944469373550644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272279) (lf 134706148212846) (lf 15101272279) (lf 15101272279)) (lf 3244331)) (node (node (lf 18143619768329) (lf 1008918473160097816) (lf 18143619768329) (lf 18143619768329)) (node (lf 14295867589) (lf 1080966173204283450) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 2885984291) (lf 1026922976333217820) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1103492968507588616) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1044926384021225508) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131950455947288)))) (node (node (node (node (lf 548869) (lf 9060679708) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 981901273039798300) (lf 15369281699) (lf 15369281699)) (node (lf 8117504253868195217548) (lf 1103512759985618956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 127555698212902) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1138699) (lf 1080963975456096310) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 864791188308672564) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 1103490771766001706) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149)) (node (node (lf 10403094675) (lf 117653515763736) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1080987063388209204) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 828753600028393480) (lf 15101305045) (lf 15101305045)) (lf 3195205)) (node (node (lf 981886983952621706) (lf 3489988636) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15503909063) (lf 8043744303011894837332) (lf 15503909063) (lf 15503909063)) (node (lf 13208400242012121219110) (lf 1044943975133790228) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241))) (node (node (node (lf 1597575) (lf 131950724382760) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 1080983764853276700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 909834889216999492) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 102261695397899) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 1008908577555300404) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 134704671424600) (lf 119311441748119) (lf 119311441748119)) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 116553870114840) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953452704) (lf 7822338321638029361206) (lf 12953452704) (lf 12953452704)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 4228112407) (lf 112155286732828) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 981902374564741206) (lf 14564237449) (lf 14564237449)) (node (lf 9076870068535266394310) (lf 972878684648833046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 116553870114827) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 131949449314332) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353743) (lf 1103489671583268896) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023655) (lf 1044953874765119568) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 116557561659476) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 1103500669249847366) (lf 53332287348761) (lf 53332287348761)) (lf 3195173)) (node (node (lf 84023517546408279848181766) (lf 100062672109592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8338874188302428700867) (lf 100063612059702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (lf 3277145)) (node (node (lf 87045020344130017658339344) (lf 1008906378532012060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 1103463281693196296) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 828755800662294560) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 102263641554968))) (node (node (node (lf 319495) (lf 9329000500) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1008911876090232872) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1103500666968145956) (lf 5839151171) (lf 5839151171)) (lf 3162371)) (node (node (lf 9731940489) (lf 123154362990688) (lf 9731940489) (lf 9731940489)) (node (lf 12886417590) (lf 981902372551442484) (lf 12886417590) (lf 12886417590)) (node (lf 190221619183690) (lf 5682263782215928414216) (lf 190221619183690) (lf 190221619183690)) (lf 3178801)) (node (node (lf 48930482233365) (lf 1008922871206674456) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369543813) (lf 954868682172563520) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 1044917586854330388) (lf 195719848296484) (lf 195719848296484)) (lf 3457381)) (node (node (lf 11476967587) (lf 102262634922012) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1103512759717183496) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 891813892295540772) (lf 16175194343) (lf 16175194343)) (lf 9060122652)))) (node (node (node (node (lf 548875) (lf 3489988619) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 116555346771996) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854109071898083468) (lf 1103473178103300116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 1044943976610185258) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 614411) (lf 864793392365174842) (lf 614411) (lf 614411)) (node (lf 11216124826914795094032) (lf 981884780365135924) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510599237781) (lf 1103489672657010736) (lf 121510599237781) (lf 121510599237781)) (lf 3326221)) (node (node (lf 12013723795) (lf 7113768984) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148511) (lf 125352379449396) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101288663) (lf 828759097586614280) (lf 15101288663) (lf 15101288663)) (lf 3342661)) (node (node (lf 2214830107) (lf 112155286634524) (lf 2214830107) (lf 2214830107)) (node (lf 15637995717) (lf 963886875604074580) (lf 15637995717) (lf 15637995717)) (node (lf 135805726957799) (lf 1044919786011836438) (lf 135805726957799) (lf 135805726957799)) (lf 3506545))) (node (node (node (lf 1335443) (lf 100059182432267) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 123152416636956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 1103490770423824406) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 936859785516154954) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 1008911878707740736) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 1080966172666970164) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 134703462531134) (lf 135804250415255) (lf 135804250415255)) (lf 3326231)) (node (node (lf 14228299922) (lf 125351036878872) (lf 14228299922) (lf 14228299922)) (node (lf 5033730115) (lf 7896161326730020814902) (lf 5033730115) (lf 5033730115)) (node (lf 193520556703776) (lf 7231790286609372577804) (lf 193520556703776) (lf 193520556703776)) (lf 3178833)) (node (node (lf 10671579287) (lf 123151745187868) (lf 10671579287) (lf 10671579287)) (node (lf 15638077577) (lf 1035945570093285462) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266164902) (lf 1044943975268007958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 119852807651339) (lf 10000343173) (lf 10000343173)) (node (lf 11476967565) (lf 112155286732840) (lf 11476967565) (lf 11476967565)) (node (lf 132506252353741) (lf 1103500666699710496) (lf 132506252353741) (lf 132506252353741)) (lf 16577781943)) (node (node (lf 7600842271574581133446) (lf 1026938371845161046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 1035940071326974004) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 1103500669518282826) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 819742003734659206) (lf 954865381221548056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505150469) (lf 8412580091001303466042) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913024067) (lf 882806691430170636) (lf 6913024067) (lf 6913024067)) (lf 3440987)) (node (node (lf 123708011454609) (lf 1080963973643681820) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 909828290536620064) (lf 15906676941) (lf 15906676941)) (lf 112159246352408))) (node (node (node (lf 1368199) (lf 8053489675) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 1008922871206674472) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1103478676869480486) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 10805715081) (lf 126452897874022) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 117654858416180) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 7969660047360073564168) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 10330573011789929414664) (lf 1080980466318344216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 8855419045659984740416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 6125039689778361270292) (lf 125909316706469) (lf 125909316706469)) (lf 3457383)) (node (node (lf 12013854883) (lf 981890277923356700) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 1103469879031496716) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 1071957877390688292) (lf 16040911023) (lf 16040911023)) (lf 102263641554972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176487464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1008923970718318620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1103489670777962516) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 127555698294832) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 963872583899070522) (lf 1663115) (lf 1663115)) (node (lf 16174686383) (lf 100062672109620) (lf 16174686383) (lf 16174686383)) (node (lf 9002984002601856041108) (lf 1103500667773452336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 102258474024984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732412989545260630046) (lf 131948912394292) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843407) (lf 972878683709308936) (lf 1843407) (lf 1843407)) (lf 3260743)) (node (node (lf 2214830093) (lf 123151745089564) (lf 2214830093) (lf 2214830093)) (node (lf 14027382921) (lf 1008922872817385556) (lf 14027382921) (lf 14027382921)) (node (lf 135805324288167) (lf 828752501456273430) (lf 135805324288167) (lf 135805324288167)) (lf 3506547))) (node (node (node (lf 1089541) (lf 102263909990452) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 125351439925276) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292496) (lf 134705744887830) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 130857454469230) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 1080969472745799744) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 963875879145439284) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 16443572286) (lf 14430036119) (lf 14430036119)) (lf 3244315)) (node (node (lf 1237015) (lf 8053489688) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 8043744286519220420662) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 7969660049559096819724) (lf 15101304993) (lf 15101304993)) (lf 3375445)) (node (node (lf 53328528793629) (lf 131948911951900) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044949476048404616) (lf 8486529214475047567450) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145191) (lf 6051252716781923729434) (lf 16175145191) (lf 16175145191)) (lf 119855827861515))) (node (node (node (lf 11074117765) (lf 123154631229492) (lf 11074117765) (lf 11074117765)) (node (lf 15906250917) (lf 126450682724392) (lf 15906250917) (lf 15906250917)) (node (lf 16174948497) (lf 1103475378200330276) (lf 16174948497) (lf 16174948497)) (lf 206716307161176)) (node (node (lf 3288473613) (lf 117657073287254) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685277862) (lf 963886874261880884) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691900407449987498008) (lf 134705745363024) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3408169)) (node (node (lf 7896026205551422750854) (lf 105560230330392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940565910645915652) (lf 7896161328929044070458) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789603) (lf 7674737324360576057356) (lf 15369789603) (lf 15369789603)) (lf 3408225)) (node (node (lf 1008911880453079184) (lf 954865381221548060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927853687049044106) (lf 134702523547656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929895) (lf 1044943975939096608) (lf 62129856929895) (lf 62129856929895)) (lf 125353386082328))) (node (node (node (lf 22541666164741) (lf 954863185621057590) (lf 22541666164741) (lf 22541666164741)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1103490771497566246) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 14027071633) (lf 9329115242) (lf 14027071633) (lf 14027071633)) (node (lf 102816283967642) (lf 1026940568519524404) (lf 102816283967642) (lf 102816283967642)) (node (lf 14698569931) (lf 7969669054559328321544) (lf 14698569931) (lf 14698569931)) (lf 3162431)) (node (node (lf 85231410240267290920763402) (lf 1035945568885194776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 1026926275271098432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229124) (lf 6125057704176870785044) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457387)) (node (node (lf 8338730055520019054755) (lf 105560230330396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 134702523580428) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713616) (lf 7969786164642314584102) (lf 202317723713616) (lf 202317723713616)) (lf 116557292929052))))) (node (node (node (node (node (lf 90117) (lf 9060565020) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 112157300195356) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 1103496267310956556) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 909828290939273254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9740061028098481635332) (lf 100062672109579) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040468655) (lf 8053932072) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 1103512761730449446) (lf 48933972369477) (lf 48933972369477)) (lf 3293449)) (node (node (lf 1812111379) (lf 102258473926680) (lf 1812111379) (lf 1812111379)) (node (lf 532533) (lf 1026943867054456884) (lf 532533) (lf 532533)) (node (lf 15101305051) (lf 828752500516749320) (lf 15101305051) (lf 15101305051)) (lf 3522881)) (node (node (lf 120409073868947) (lf 123153356161048) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503777987) (lf 7896161338824648720460) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 936849887495585812) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 1597573) (lf 123151745089547) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 1026940568519524380) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 1103512760522489876) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 111063023042622) (lf 2007267) (lf 2007267))) (node (node (lf 13758505101) (lf 1008908580172857402) (lf 13758505101) (lf 13758505101)) (node (lf 132504104607889) (lf 954865381221548084) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 134703463465030) (lf 47834326425623) (lf 47834326425623)) (lf 3227925)) (node (node (lf 46732801155093) (lf 102258474123288) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115221553312) (lf 7896071254737473241142) (lf 106115221553312) (lf 106115221553312)) (node (lf 1761487) (lf 5903624713299868942348) (lf 1761487) (lf 1761487)) (lf 3244363)) (node (node (lf 4228128799) (lf 100059182432284) (lf 4228128799) (lf 4228128799)) (node (lf 15638077637) (lf 1035944470581657684) (lf 15638077637) (lf 15638077637)) (node (lf 135805726941383) (lf 101165136592918) (lf 135805726941383) (lf 135805726941383)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 112155286732811) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 126451891093532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595533) (lf 1103475377931894816) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798679) (lf 1071984267951456326) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 963886877550231636) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 105560230330420) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 134705745264708) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 84022336846697872777953286) (lf 981884780365135896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 8486511180285328752694) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 6051225687487578062860) (lf 123709890896033) (lf 123709890896033)) (lf 3424599)) (node (node (lf 53330676293661) (lf 954863182198259740) (lf 53330676293661) (lf 53330676293661)) (node (lf 50033081294923) (lf 1080989262948466788) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 828752502127362080) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3489857547))) (node (node (node (lf 7231862348606289805445) (lf 126453166161972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129754184630412) (lf 1080966172666970152) (lf 129754184630412) (lf 129754184630412)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (lf 16376496348)) (node (node (lf 3288604689) (lf 1035951068658057312) (lf 3288604689) (lf 3288604689)) (node (lf 12886417590) (lf 116555346772020) (lf 12886417590) (lf 12886417590)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (lf 3260715)) (node (node (lf 48930482233367) (lf 112158239719448) (lf 48930482233367) (lf 48930482233367)) (node (lf 15369609413) (lf 918839885153534016) (lf 15369609413) (lf 15369609413)) (node (lf 55531981545509) (lf 6051207677487115059220) (lf 55531981545509) (lf 55531981545509)) (lf 3375461)) (node (node (lf 2886000675) (lf 1035930175722176540) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 828759099465662500) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 131948911722507)))) (node (node (node (node (lf 155655) (lf 8053293067) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 1008922871206674460) (lf 15369281669) (lf 15369281669)) (node (lf 8707800064226900869260) (lf 1103464382010146836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587536) (lf 1071957877524906022) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 106507) (lf 100064618807350) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 918834384642424884) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 134705745051690) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301)) (node (node (lf 12013707411) (lf 123151744991256) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 123153356161076) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 7969741112153366380552) (lf 15101305037) (lf 15101305037)) (lf 3227973)) (node (node (lf 8043618172539877081226) (lf 100059182333980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8486466157489704943750) (lf 8265105231896812109908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 7674755343157132083220) (lf 131407277777123) (lf 131407277777123)) (lf 3441009))) (node (node (node (lf 1204363) (lf 9060679720) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 119854821228572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 1103478675795738646) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 936856486981271620) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 102263910383674) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 1026922976333217844) (lf 3959857203) (lf 3959857203)) (node (lf 14564384967) (lf 16443572408) (lf 14564384967) (lf 14564384967)) (lf 3227927)) (node (node (lf 83418980732527781374738436) (lf 117653515960344) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115221553312) (lf 7896125297933001785398) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 6493920523659648335884) (lf 53332287299617) (lf 53332287299617)) (lf 3391821)) (node (node (lf 10805829787) (lf 116553870114844) (lf 10805829787) (lf 10805829787)) (node (lf 15637979273) (lf 8412724221582542372950) (lf 15637979273) (lf 15637979273)) (node (lf 9076870068535266394278) (lf 127555698081814) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 116557561364532) (lf 4630683653) (lf 4630683653)) (node (lf 11879669925) (lf 100059182432296) (lf 11879669925) (lf 11879669925)) (node (lf 15101206733) (lf 1103490771094913056) (lf 15101206733) (lf 15101206733)) (node (lf 2023639) (lf 1071984268622544976) (lf 2023639) (lf 2023639))) (node (node (lf 1433759) (lf 981902375571374166) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 963882476215304244) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 134705745281094) (lf 66526426882073) (lf 66526426882073)) (lf 3309861)) (node (node (lf 84023517546408279781031942) (lf 1080963973643681816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 1080963974181027894) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (lf 3342681)) (node (node (lf 87046200935750735069642768) (lf 1026920777309929500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 1103464381204840456) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 828759099197227040) (lf 16175177957) (lf 16175177957)) (lf 102263909990424))) (node (node (node (lf 581639) (lf 131948911951883) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1035940071326973992) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 134705745002532) (lf 5839151123) (lf 5839151123)) (lf 3187075)) (node (node (lf 10805715085) (lf 1080989262411497483) (lf 10805715085) (lf 10805715085)) (node (lf 1573049) (lf 1008923970718318644) (lf 1573049) (lf 1573049)) (node (lf 190221619183642) (lf 5903624711100845686792) (lf 190221619183642) (lf 190221619183642)) (lf 3211569)) (node (node (lf 48929945329673) (lf 1026937269984591896) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289221) (lf 8043744292016778559552) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 6051225691885624573972) (lf 128108474425541) (lf 128108474425541)) (lf 3506533)) (node (node (lf 12013838499) (lf 918839882200645660) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104460) (lf 1103463281961631756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194319) (lf 909828290805055524) (lf 16175194319) (lf 16175194319)) (lf 3489890315)))) (node (node (node (node (lf 286739) (lf 9328558120) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 1080980466318344220) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 1103478675661520916) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 1044949474168406058) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 918836587893719098) (lf 1155211) (lf 1155211)) (node (lf 11216124835161333678096) (lf 1008906378532012084) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 1103490772168654896) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 14161207443) (lf 131948911755288) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 126450951569460) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843419) (lf 7969786148149640167432) (lf 1843419) (lf 1843419)) (lf 3162439)) (node (node (lf 15944730714125) (lf 116553870016540) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277897) (lf 963886876543598676) (lf 13356277897) (lf 13356277897)) (node (lf 131407277777095) (lf 828750302432985110) (lf 131407277777095) (lf 131407277777095)) (lf 3359091))) (node (node (node (lf 1597587) (lf 100064886702132) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1080987063388209180) (lf 26940786663461) (lf 26940786663461)) (node (lf 1958095) (lf 1103492969447112726) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 127556906319946) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1026926277217255488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 102262634922036) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 134703730999358) (lf 14430134471) (lf 14430134471)) (lf 3490073)) (node (node (lf 116558232961156) (lf 126450682724376) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 7305577262904345001996) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211601)) (node (node (lf 1302683) (lf 125351036878876) (lf 1302683) (lf 1302683)) (node (lf 15638143113) (lf 117655798104150) (lf 15638143113) (lf 15638143113)) (node (lf 9076870067985174806694) (lf 1044946174291296278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060024331))) (node (node (node (lf 11074084997) (lf 119856096297012) (lf 11074084997) (lf 11074084997)) (node (lf 15906201765) (lf 116553870114856) (lf 15906201765) (lf 15906201765)) (node (lf 132505178579089) (lf 134705744969760) (lf 132505178579089) (lf 132505178579089)) (lf 16577650871)) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 112157300195380) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 134705745313866) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 963857191810515078) (lf 963872580610506776) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11953940565911115702338) (lf 8486367067296275890234) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6913024035) (lf 909828289194442764) (lf 6913024035) (lf 6913024035)) (lf 3473755)) (node (node (lf 105563922088080) (lf 100063611633692) (lf 105563922088080) (lf 105563922088080)) (node (lf 99740291233317385788735498) (lf 1103473177297993736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 936849888300892192) (lf 1941733) (lf 1941733)) (lf 116557292929048))) (node (node (node (lf 1630343) (lf 837769595577647158) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 116556286296104) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 11879456905) (lf 126453166309478) (lf 11879456905) (lf 11879456905)) (node (lf 12550815914) (lf 1080981565829988404) (lf 12550815914) (lf 12550815914)) (node (lf 14832853203) (lf 1044916486537379848) (lf 14832853203) (lf 14832853203)) (lf 3473717)) (node (node (lf 1269787) (lf 116556286296088) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 828750302298767380) (lf 130307766132901) (lf 130307766132901)) (lf 3359083)) (node (node (lf 15235080355) (lf 1008911876090232860) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301387) (lf 1103472078054785036) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317645164718) (lf 7969930278730879074340) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102258473926667)))) (node (node (node (node (lf 1106053) (lf 112155286634507) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 117654858416156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1103490770289606676) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1044943977012838448) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 963872584167505978) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 1080963973643681844) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 134705745100848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 1220629) (lf 105557411561496) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 8053932084) (lf 1581121) (lf 1581121)) (node (lf 1843359) (lf 127555697967112) (lf 1843359) (lf 1843359)) (lf 3293511)) (node (node (lf 1946329101) (lf 126450682626076) (lf 1946329101) (lf 1946329101)) (node (lf 15638143175) (lf 8486529211176512684116) (lf 15638143175) (lf 15638143175)) (node (lf 128108608413863) (lf 828753600967917590) (lf 128108608413863) (lf 128108608413863)) (lf 3252619))) (node (node (node (lf 872488965) (lf 105557411659783) (lf 872488965) (lf 872488965)) (node (lf 1333091880732508196) (lf 1080989262411497500) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396716465226540220432) (lf 134702523695130) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 127556636950590) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 105562176946240) (lf 1433745) (lf 1433745)) (node (lf 837769598262853778) (lf 981890277923356724) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650839) (lf 1103490773510832196) (lf 16577650839) (lf 16577650839)) (lf 3277083)) (node (node (lf 30238247673875) (lf 864791188308672536) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161584323) (lf 8265105215404137693238) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 1044916486805815308) (lf 15101272273) (lf 15101272273)) (lf 3391829)) (node (node (lf 53328528793625) (lf 8053489692) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044953874094915720) (lf 1026940568922259546) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175145189) (lf 828753601236353050) (lf 16175145189) (lf 16175145189)) (lf 9059926040))) (node (node (node (lf 13221601413) (lf 125353386082356) (lf 13221601413) (lf 13221601413)) (node (lf 15906250893) (lf 7113965608) (lf 15906250893) (lf 15906250893)) (node (lf 132506252353681) (lf 1103478676735262756) (lf 132506252353681) (lf 132506252353681)) (lf 25233924184)) (node (node (lf 5435957261) (lf 1026940568519524363) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277846) (lf 981901273039798324) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12691900407449987481624) (lf 1103512764549021776) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3457321)) (node (node (lf 18143619768341) (lf 105561169854488) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295802051) (lf 8265096210403906191418) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 1044943974596919308) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 123158188531856) (lf 963872580610506780) (lf 123158188531856) (lf 123158188531856)) (node (lf 981897982156300426) (lf 134699301715976) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929871) (lf 1044953871543894048) (lf 62129856929871) (lf 62129856929871)) (lf 125351036649483))) (node (node (node (lf 22541666230281) (lf 963870381587218443) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468967) (lf 119853881704488) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1103492970520854566) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 14027202705) (lf 131949449314315) (lf 14027202705) (lf 14027202705)) (node (lf 102816283967642) (lf 1035947767908483124) (lf 102816283967642) (lf 102816283967642)) (node (lf 14698569883) (lf 1044917586049024008) (lf 14698569883) (lf 14698569883)) (lf 3244351)) (node (node (lf 85232590831888008332066826) (lf 117654858416152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504384708614) (lf 1026926276210622528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041039229092) (lf 6493992585651732906004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506539)) (node (node (lf 1351717) (lf 1080969471201902620) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 134699570151436) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723713584) (lf 1044931881713664038) (lf 202317723713584) (lf 202317723713584)) (lf 116557561364508))))) (node (node (node (node (node (lf 155653) (lf 7113768971) (lf 155653) (lf 155653)) (node (lf 10773132748219717271556) (lf 112158239719452) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130305886822541) (lf 1103500665357533196) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856721) (lf 936849888703545382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9740061028098951421958) (lf 100064887128118) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11745452199) (lf 131949449314344) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 1103478677137915946) (lf 46734814781461) (lf 46734814781461)) (lf 3326217)) (node (node (lf 1812127763) (lf 105557411463192) (lf 1812127763) (lf 1812127763)) (node (lf 532509) (lf 1035951066443415604) (lf 532509) (lf 532509)) (node (lf 14832853205) (lf 7969732104954111623176) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 837756402512576650) (lf 126451891093528) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14430101703) (lf 963882478497087564) (lf 14430101703) (lf 14430101703)) (node (lf 61029808136231) (lf 972878684514615316) (lf 61029808136231) (lf 61029808136231)) (lf 3342703))) (node (node (node (lf 1204359) (lf 126453166161960) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1035947767908483100) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712335) (lf 1103469879702585366) (lf 1712335) (lf 1712335)) (node (lf 2007251) (lf 118759604551742) (lf 2007251) (lf 2007251))) (node (node (lf 13758472325) (lf 1026922978950807610) (lf 13758472325) (lf 13758472325)) (node (lf 1080969475564880016) (lf 963872580610506804) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12618104419557713788950) (lf 134703731900490) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277077)) (node (node (lf 46731190509573) (lf 105557411659800) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953518256) (lf 8265006136212335362102) (lf 12953518256) (lf 12953518256)) (node (lf 1761439) (lf 6051198665889813790732) (lf 1761439) (lf 1761439)) (lf 3293515)) (node (node (lf 2080595991) (lf 102258474123292) (lf 2080595991) (lf 2080595991)) (node (lf 14027366537) (lf 1080980466855444564) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941351) (lf 882806692101259286) (lf 135805726941351) (lf 135805726941351)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 112159514787892) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 131948912394268) (lf 12550791339) (lf 12550791339)) (node (lf 15101206735) (lf 1103478676466827296) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 1044949476315889738) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 1008922873824018516) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 1080969471201902644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 1103512763743715396) (lf 48934106603545) (lf 48934106603545)) (lf 3277089)) (node (node (lf 84023517438318590189256710) (lf 1008906378532012056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 1008906380142968886) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 6051252709085342334988) (lf 123709622460577) (lf 123709622460577)) (lf 3178841)) (node (node (lf 53328528744465) (lf 963870381587218460) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829174317131) (lf 131949449314410) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545428901930) (lf 828753601639006240) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9328558104))) (node (node (node (lf 73735) (lf 9060565044) (lf 73735) (lf 73735)) (node (lf 129753781928076) (lf 954868679756480552) (lf 129753781928076) (lf 129753781928076)) (node (lf 5704933395) (lf 1103492970386636836) (lf 5704933395) (lf 5704933395)) (lf 2023663)) (node (node (lf 5436088337) (lf 123154362876000) (lf 5436088337) (lf 5436088337)) (node (lf 12886417590) (lf 1080980466318344244) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 7674476113383164837896) (lf 123159866687700) (lf 123159866687700)) (lf 3309867)) (node (node (lf 48929945346057) (lf 963886874261880856) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369674949) (lf 8265096213702441074752) (lf 15369674949) (lf 15369674949)) (node (lf 195719848542276) (lf 828744804740546580) (lf 195719848542276) (lf 195719848542276)) (lf 3391845)) (node (node (lf 3422904355) (lf 102261695397916) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 1103500665089097736) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 7969786163542802956324) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 9060679704)))) (node (node (node (node (lf 155659) (lf 3489988615) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 1026937269984591900) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 1103469879568367636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919587504) (lf 7969930279830390702118) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 221195) (lf 100064887242806) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 954863182198259764) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 134702523875376) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685)) (node (node (lf 14161191059) (lf 125351036682264) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 125351439925300) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 1044926382142177288) (lf 14832804045) (lf 14832804045)) (lf 3260741)) (node (node (lf 18143888236565) (lf 102258474024988) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027382981) (lf 8412679184486756958292) (lf 14027382981) (lf 14027382981)) (node (lf 128108608643271) (lf 1044949472692011028) (lf 128108608643271) (lf 128108608643271)) (lf 3457393))) (node (node (node (lf 1335435) (lf 9329115176) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1026943867054456860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 127556503666756) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 102263642062906) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 1035930175722176564) (lf 3557187619) (lf 3557187619)) (node (lf 14564384919) (lf 134706147819630) (lf 14564384919) (lf 14564384919)) (lf 3277079)) (node (node (lf 10000416900) (lf 119852807651352) (lf 10000416900) (lf 10000416900)) (node (lf 1597507) (lf 918834386655871030) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 828743704692031500) (lf 193520556769360) (lf 193520556769360)) (lf 3457357)) (node (node (lf 10805829783) (lf 117653515960348) (lf 10805829783) (lf 10805829783)) (node (lf 15638143185) (lf 1008923972329013334) (lf 15638143185) (lf 15638143185)) (node (lf 8781695141208057757862) (lf 891795194289569814) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 117656804573236) (lf 4630814725) (lf 4630814725)) (node (lf 11879669901) (lf 102258474123304) (lf 11879669901) (lf 11879669901)) (node (lf 16174948557) (lf 1103492970118201376) (lf 16174948557) (lf 16174948557)) (node (lf 2023607) (lf 1071984269159415896) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 981902375839809622) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 981896874993221684) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1103512763877933126) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 100615985488019) (lf 100063611633688) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042021443) (lf 7527136375461634375738) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 87046201075363972919787536) (lf 1035927976698888220) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 1103466580228128776) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177933) (lf 882806692772347936) (lf 16175177933) (lf 16175177933)) (lf 105557411430407))) (node (node (node (lf 1122439) (lf 131950724382772) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 112158239719464) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1103512761596231716) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 11879456909) (lf 126453166194790) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1026938369496236084) (lf 1531963) (lf 1531963)) (node (lf 190221619118106) (lf 6051198663690790535176) (lf 190221619118106) (lf 190221619118106)) (lf 3244337)) (node (node (lf 48930482233353) (lf 1035944469373550616) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311429) (lf 8265105220901695832128) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 6125012668180596998164) (lf 128108474425509) (lf 128108474425509)) (lf 3359079)) (node (node (lf 15235063971) (lf 954868679756480540) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 1103464381473275916) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194287) (lf 972878685588357156) (lf 16175194287) (lf 16175194287)) (lf 9328558108)))) (node (node (node (node (lf 548883) (lf 100059182333963) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 116556286296092) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1044953872214982698) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 954865384644313146) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 1026920777309929524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406084) (lf 1103492971191943216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535)) (node (node (lf 12013756563) (lf 8053293080) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935505438) (lf 1080990361923141684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101255887) (lf 1044931879700398088) (lf 15101255887) (lf 15101255887)) (lf 3211591)) (node (node (lf 18143888187405) (lf 117653515862044) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564335815) (lf 981901275053113428) (lf 14564335815) (lf 14564335815)) (node (lf 131407277777063) (lf 7969714098252183502870) (lf 131407277777063) (lf 131407277777063)) (lf 3391859))) (node (node (node (lf 1597603) (lf 102263641554996) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 123153356161052) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1103496267982045206) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 127557308973136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187979) (lf 1035933476472012864) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 918839882200645684) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 134704133701694) (lf 14430134423) (lf 14430134423)) (lf 3162395)) (node (node (lf 116558232961156) (lf 7113965592) (lf 116558232961156) (lf 116558232961156)) (node (lf 6644359235) (lf 8486457137089800208438) (lf 6644359235) (lf 6644359235)) (node (lf 15101305049) (lf 7453151215494289850380) (lf 15101305049) (lf 15101305049)) (lf 3244369)) (node (node (lf 1302679) (lf 126450682724380) (lf 1302679) (lf 1302679)) (node (lf 1044953874766020804) (lf 1080981566367072342) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 132506789404901) (lf 1044949472826228758) (lf 132506789404901) (lf 132506789404901)) (lf 102263909990407))) (node (node (node (lf 13221568645) (lf 123154362794036) (lf 13221568645) (lf 13221568645)) (node (lf 15906201741) (lf 117653515960360) (lf 15906201741) (lf 15906201741)) (node (lf 16175079633) (lf 1103512761327796256) (lf 16175079633) (lf 16175079633)) (lf 206716307161176)) (node (node (lf 1140957193) (lf 1080981565829988363) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 1080976068271767604) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565912) (lf 1103512764146368586) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 1035930175722176536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953868503918561476612) (lf 864793390150582330) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504023779) (lf 936849886958714892) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 123156108132496) (lf 864793387331960860) (lf 123156108132496) (lf 123156108132496)) (node (lf 113813212455107) (lf 1103475376321282056) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941709) (lf 972878685319921696) (lf 1941709) (lf 1941709)) (lf 116557561364504))) (node (node (node (lf 1122313) (lf 864791193073483830) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1008923970718318632) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 134701314981926) (lf 14698602707) (lf 14698602707)) (lf 3482023)) (node (node (lf 14026940553) (lf 131948912394251) (lf 14026940553) (lf 14026940553)) (node (lf 12550815898) (lf 117655797940276) (lf 12550815898) (lf 12550815898)) (node (lf 14832853195) (lf 5903633718300100444168) (lf 14832853195) (lf 14832853195)) (lf 3359031)) (node (node (lf 50031738724379) (lf 981902372551442456) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 1008911876761583680) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 7969714097152671875092) (lf 128108474179749) (lf 128108474179749)) (lf 3391851)) (node (node (lf 12013887651) (lf 1026926274868150300) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 1103473177566429196) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 828755801064947750) (lf 1974385) (lf 1974385)) (lf 102263909990428)))) (node (node (node (node (lf 1138821) (lf 117656804573224) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1080981565829988380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1103496267847827476) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1044949474571059248) (lf 679987) (lf 679987))) (node (node (lf 9887580933094851559428) (lf 981886982408585274) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 100063611633716) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 1103512762401538096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223)) (node (node (lf 46731190509587) (lf 123151745089560) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356162593) (lf 131949449314356) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794263) (lf 1044953869933281288) (lf 1794263) (lf 1794263)) (lf 3342663)) (node (node (lf 1302559) (lf 7113867292) (lf 1302559) (lf 1302559)) (node (lf 14564253833) (lf 1026937270387376212) (lf 14564253833) (lf 14564253833)) (node (lf 131407143526599) (lf 7305658333195195957270) (lf 131407143526599) (lf 131407143526599)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 105562176487476) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 125352379449372) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1103500666297057306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 127557845057598) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 1026932871938015243) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 1008911876090232884) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 1103492972534120516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293467)) (node (node (lf 30238650343447) (lf 918834384642424856) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235326147) (lf 8412679167994082541622) (lf 15235326147) (lf 15235326147)) (node (lf 15101272225) (lf 8781316788803793485836) (lf 15101272225) (lf 15101272225)) (lf 3473749)) (node (node (lf 35736342732825) (lf 837769590141796380) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044953874766020744) (lf 1026943868396666976) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131957033582820) (lf 828755800259641370) (lf 131957033582820) (lf 131957033582820)) (lf 9328361496))) (node (node (node (lf 11074183301) (lf 125351036878859) (lf 11074183301) (lf 11074183301)) (node (lf 15906152589) (lf 131948911951912) (lf 15906152589) (lf 15906152589)) (node (lf 8855446076609906966672) (lf 134702523777060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007277)) (node (node (lf 2214731785) (lf 1080983764853276683) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 1008922871206674484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 134705745428568) (lf 123709622509781) (lf 123709622509781)) (lf 3162411)) (node (node (lf 13745439023113) (lf 954875276826345496) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543875) (lf 8265105217603160948794) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 1044949472155140108) (lf 15504007331) (lf 15504007331)) (lf 3473761)) (node (node (lf 1335331) (lf 981886979388424220) (lf 1335331) (lf 1335331)) (node (lf 981896882577490058) (lf 1103489669972656136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929839) (lf 828753601907441700) (lf 62129856929839) (lf 62129856929839)) (lf 126452897726488))) (node (node (node (lf 79790579942186610048679940) (lf 981884780365135883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 119854821228584) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1103496269055787046) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 7674638256168252833928) (lf 2684583960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 532539) (lf 119853881704500) (lf 532539) (lf 532539)) (node (lf 14698504347) (lf 828750301493461000) (lf 14698504347) (lf 14698504347)) (lf 3277119)) (node (node (lf 85232590957989897477251082) (lf 117655797940248) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736550504854511622) (lf 1035933474525855808) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003056068993060733092) (lf 828753600833699860) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162479)) (node (node (lf 55528088969251) (lf 105561169854492) (lf 55528088969251) (lf 55528088969251)) (node (lf 130306155323589) (lf 1103489670241091596) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723467824) (lf 101166210334758) (lf 202317723467824) (lf 202317723467824)) (lf 125353386082332))))) (node (node (node (node (node (lf 286725) (lf 131948911755275) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 963886874261880860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898132676) (lf 134705744805900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856689) (lf 972878685722574886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 79174032212100) (lf 1080963975187660854) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 837769590141796404) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 134702523826218) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 10134659219) (lf 116553869918232) (lf 10134659219) (lf 10134659219)) (node (lf 434205) (lf 123152416636980) (lf 434205) (lf 434205)) (node (lf 14832853197) (lf 1044925282630533128) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 981871590588432522) (lf 8053932056) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15503843527) (lf 1008918474770874444) (lf 15503843527) (lf 15503843527)) (node (lf 13208400242012121219142) (lf 127555698065428) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473))) (node (node (node (lf 1335431) (lf 9329000488) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 119853881704476) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 1103472078725873686) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 15570763838) (lf 2007219) (lf 2007219))) (node (node (lf 918813498284261508) (lf 1035930178205564986) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 981886979388424244) (lf 1466419) (lf 1466419)) (node (lf 14564384979) (lf 134704134553680) (lf 14564384979) (lf 14564384979)) (lf 3162391)) (node (node (lf 46732801187861) (lf 112155286732824) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953518240) (lf 864791192066850870) (lf 12953518240) (lf 12953518240)) (node (lf 1008926177661403294) (lf 6124985642184786214924) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3342667)) (node (node (lf 4228112411) (lf 105557411659804) (lf 4228112411) (lf 4228112411)) (node (lf 15638143173) (lf 8486484176279750525014) (lf 15638143173) (lf 15638143173)) (node (lf 131407143297191) (lf 909828289865531414) (lf 131407143297191) (lf 131407143297191)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 116557292929076) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 8053932060) (lf 12550758563) (lf 12550758563)) (node (lf 16174948559) (lf 134702523744288) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 1044953874362466378) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 1080980466318344203) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 105561169854516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 1103496271203270726) (lf 66526963769431) (lf 66526963769431)) (lf 3326241)) (node (node (lf 84023517546404981246148614) (lf 1035927976698888216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235375299) (lf 1080963973644107830) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 828750301761896460) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227993)) (node (node (lf 53330676293657) (lf 981884780365135900) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829040083011) (lf 1103458883646619656) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630361895557480490) (lf 7674593220167616217120) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064618266648))) (node (node (node (lf 188423) (lf 7113965579) (lf 188423) (lf 188423)) (node (lf 129754184581260) (lf 963875879145439272) (lf 129754184581260) (lf 129754184581260)) (node (lf 6107619411) (lf 1103496268921569316) (lf 6107619411) (lf 6107619411)) (lf 2015470)) (node (node (lf 5436219409) (lf 1080987064931844192) (lf 5436219409) (lf 5436219409)) (node (lf 1515702) (lf 116556286296116) (lf 1515702) (lf 1515702)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 18143619751945) (lf 981901273039798296) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295801989) (lf 954868681233039424) (lf 14295801989) (lf 14295801989)) (node (lf 195719848542244) (lf 7969669061156398088212) (lf 195719848542244) (lf 195719848542244)) (lf 3424613)) (node (node (lf 11208532131) (lf 1080966172666970140) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 134705744773128) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 1044931881579446308) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060024348)))) (node (node (node (node (lf 286731) (lf 9060122664) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1035944469373550620) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1103472078591655956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 127555698245674) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 352267) (lf 864793392096739386) (lf 352267) (lf 352267)) (node (lf 11215908654132681310224) (lf 963870381587218484) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531272257522401300) (lf 134701986070576) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293453)) (node (node (lf 10403111059) (lf 126450682527768) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211743) (lf 1080989262411497524) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927827197329612) (lf 828755799051681800) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3293509)) (node (node (lf 18143888236557) (lf 105557411561500) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564253893) (lf 8486466160781729382484) (lf 14564253893) (lf 14564253893)) (node (lf 128108608643239) (lf 1044953870738587668) (lf 128108608643239) (lf 128108608643239)) (lf 3482023))) (node (node (node (lf 1597579) (lf 100064618266676) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 1035951066443415580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695943) (lf 1103489670912180246) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 127556637884486) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 963875882433953856) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 102261695397940) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 134703328297022) (lf 119311441649815) (lf 119311441649815)) (lf 3293463)) (node (node (lf 116558232961156) (lf 123151745187864) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 918834387595395126) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769312) (lf 666609714825691148) (lf 193520556769312) (lf 193520556769312)) (lf 3490125)) (node (node (lf 1319071) (lf 119852807651356) (lf 1319071) (lf 1319071)) (node (lf 14564335753) (lf 1026938370838528086) (lf 14564335753) (lf 14564335753)) (node (lf 9076843046387410583718) (lf 127553415659542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 117653515960331) (lf 9463472261) (lf 9463472261)) (node (lf 15906250923) (lf 105557411659816) (lf 15906250923) (lf 15906250923)) (node (lf 14027432081) (lf 1103496268653133856) (lf 14027432081) (lf 14027432081)) (lf 16577781975)) (node (node (lf 1695919) (lf 1008923973335646294) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 1026932871938015284) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1103496271471706186) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 118209782145171) (lf 864793387331960856) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 7674638245168773726220) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 123708011454623) (lf 100062672109596) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 1103469878763061256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974509) (lf 891813892027105312) (lf 1974509) (lf 1974509)) (lf 105562176487448))) (node (node (node (lf 1237127) (lf 9060679732) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1103475378334548006) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 14026940557) (lf 1080990363735162982) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 1035945568885194804) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 828743704423596040) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 10330573015638421454868) (lf 116555346771992) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125908377182341) (lf 963875880487796800) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 6051252713483388846100) (lf 130307497681061) (lf 130307497681061)) (lf 3408231)) (node (node (lf 11476983971) (lf 963875879145439260) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920055308) (lf 1103466580496564236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040911055) (lf 127555698196516) (lf 16040911055) (lf 16040911055)) (lf 100064618266652)))) (node (node (node (node (lf 548899) (lf 102263909990440) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 981902372551442460) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 134700107022356) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 972878686393663536) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 954865384912748602) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 1035927976698888244) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406036) (lf 1103496269726875696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303)) (node (node (lf 14161240211) (lf 3489988632) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893667069982) (lf 126451891093556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843415) (lf 891813890416492552) (lf 1843415) (lf 1843415)) (lf 3227975)) (node (node (lf 2214830101) (lf 119852807553052) (lf 2214830101) (lf 2214830101)) (node (lf 15638077639) (lf 8412724220483030745172) (lf 15638077639) (lf 15638077639)) (node (lf 135805324288199) (lf 1044923084546768918) (lf 135805324288199) (lf 135805324288199)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 102258474123275) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1035953265466703900) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 1103500666028621846) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 127557845844056) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 105562176831552) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 954868679756480564) (lf 12550824099) (lf 12550824099)) (node (lf 16577650887) (lf 134704670638142) (lf 16577650887) (lf 16577650887)) (lf 3195163)) (node (node (lf 14228299908) (lf 131948911951896) (lf 14228299908) (lf 14228299908)) (node (lf 13356277955) (lf 954863184614424630) (lf 13356277955) (lf 13356277955)) (node (lf 15101305041) (lf 7674512144379207122956) (lf 15101305041) (lf 15101305041)) (lf 3342673)) (node (node (lf 1318945) (lf 7113965596) (lf 1318945) (lf 1318945)) (node (lf 972891882010476680) (lf 8486511200076538052698) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15638257893) (lf 1044953870872805398) (lf 15638257893) (lf 15638257893)) (lf 116557292929035))) (node (node (node (lf 10000375941) (lf 123151745187851) (lf 10000375941) (lf 10000375941)) (node (lf 11879620749) (lf 123151745187880) (lf 11879620749) (lf 11879620749)) (node (lf 15101206673) (lf 1103473179177041956) (lf 15101206673) (lf 15101206673)) (lf 25233924214)) (node (node (lf 2214731789) (lf 117656804851798) (lf 2214731789) (lf 2214731789)) (node (lf 828762948696850582) (lf 112158239719476) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900403601495457816) (lf 1103500669920936016) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3326247)) (node (node (lf 963870386419851398) (lf 1026926274868150296) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11953940561512599404548) (lf 8855301948771138011194) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 127555697999884) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 123158188531870) (lf 918836583665713180) (lf 123158188531870) (lf 123158188531870)) (node (lf 8043708269824413548682) (lf 1103478674856214536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 127555698163744) (lf 1957999) (lf 1957999)) (lf 117656804573208))) (node (node (node (lf 22541129293829) (lf 918834388602028086) (lf 22541129293829) (lf 22541129293829)) (node (lf 7449468971) (lf 117655797940264) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1103489671985922086) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 11879587985) (lf 131950724382826) (lf 11879587985) (lf 11879587985)) (node (lf 12550750362) (lf 1008926169741606964) (lf 12550750362) (lf 12550750362)) (node (lf 14832853147) (lf 828744803935240200) (lf 14832853147) (lf 14832853147)) (lf 3522871)) (node (node (lf 50031738740763) (lf 1008923970718318616) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664488512300269574) (lf 1008911877701107776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307497435301) (lf 1044923084412551188) (lf 130307497435301) (lf 130307497435301)) (lf 3441003)) (node (node (lf 15235113123) (lf 1035933474257109020) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 1103478675124649996) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 828759099599880230) (lf 62129856716849) (lf 62129856716849)) (lf 105557411463179)))) (node (node (node (node (lf 1204357) (lf 119852807553035) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 117655797940252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1103500665894404116) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1044953872617635888) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 981886979388424203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 864793387331960884) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 16443179070) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 29139004497941) (lf 8053391384) (lf 29139004497941) (lf 29139004497941)) (node (lf 1441187619047604256) (lf 7822257256844736544822) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794255) (lf 5534689831825006821388) (lf 1794255) (lf 1794255)) (lf 3162443)) (node (node (lf 2214846491) (lf 131948911853596) (lf 2214846491) (lf 2214846491)) (node (lf 15637995657) (lf 8855464092651374805076) (lf 15637995657) (lf 15637995657)) (node (lf 131407143526567) (lf 1044928582104989718) (lf 131407143526567) (lf 131407143526567)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 105557411659787) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 126450951569436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716473473078755344) (lf 1103472079396962336) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121147479) (lf 1044949476047454278) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 1035940073810214988) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 1026926274868150324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1103496271069052996) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 47830836387863) (lf 954863182198259736) (lf 47830836387863) (lf 47830836387863)) (node (lf 13624729795) (lf 963870383869182006) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 828744804203675660) (lf 15101206689) (lf 15101206689)) (lf 3490133)) (node (node (lf 53328528777241) (lf 864791188308672540) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766004360) (lf 1035951067651424352) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61030076604459) (lf 127555698114586) (lf 61030076604459) (lf 61030076604459)) (lf 3489857543))) (node (node (node (lf 13221666949) (lf 126452897726516) (lf 13221666949) (lf 13221666949)) (node (lf 96768433094796) (lf 8053489704) (lf 96768433094796) (lf 96768433094796)) (node (lf 1728595) (lf 134701180764196) (lf 1728595) (lf 1728595)) (lf 2007261)) (node (node (lf 3288473609) (lf 1026943869403299936) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675685179542) (lf 1026937269984591924) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384981) (lf 1103512765085892696) (lf 14564384981) (lf 14564384981)) (lf 3195179)) (node (node (lf 48929945346069) (lf 963882476215304216) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289283) (lf 102262635315258) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 1044953870201716748) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490145)) (node (node (lf 2617548835) (lf 1008908577555300380) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 1103490769484300296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856897071) (lf 7969741127546529169444) (lf 62129856897071) (lf 62129856897071)) (lf 9060565016))) (node (node (node (lf 9739988966106397196292) (lf 1008906381149601846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 123153356161064) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 1103500667102363686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227913)) (node (node (lf 1204243) (lf 3489890328) (lf 1204243) (lf 1204243)) (node (lf 483381) (lf 1080983764853276724) (lf 483381) (lf 483381)) (node (lf 120410684874907) (lf 7969714090555602108424) (lf 120410684874907) (lf 120410684874907)) (lf 3309887)) (node (node (lf 85232590957989897410068490) (lf 119854821228568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13893165251) (lf 105561170198592) (lf 13893165251) (lf 13893165251)) (node (lf 9003074083391570215076) (lf 828755799856988180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244399)) (node (node (lf 55528894275619) (lf 1026932871938015260) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 1103490769752735756) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 882806693175001126) (lf 132507192074449) (lf 132507192074449)) (lf 125351036682251))))))
set_option maxRecDepth 524288 in
private def p30650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc3694fa3811a040c0c68178810b14ac0424fa18ba2198a7cfc0eb0126029c73081d49f3b01bc0d681509f3717541304ec184de038c18e828e8dd701bc0d68ec08dbf1bac36f4f998baa101a795c1a700d20b0c7954e7d8a7e39f27cbc05702593e560d7853d03a93e4e29e81d6871701cc1c54f91892204da37fc7570dfd369e70182c31b4d1c9e38087268d6b1eac35a4f8f8202056c0a14f8d80660dc27c5c09503663dea7c4c2011cc93e1e03881ad059a05427c2c1ad01a13e0e01a83709f03079c1064699871212f2059c69901653b5e027806d1dad3dfe0298e769d33014c74c4f7d81f6108c0684f7b81f63de621280d0810f009c01080868ce719cc0504f7788aa151a760cec102a13dd603781531d83007c76046a58f021a927b9c5f708753dc618e81c89edf023c7854f6d8e2619ea338c065012219c47ad4f239e4607321e9c33307a53b1e1398ec68e431eb43904f4b812e09fc06843db81320f6a349c06501661a4c3d5867b0102001c7a54ef58542034238bc0f703a91a5e0598ef5028901fe05986930d2e1eac3cd867b0e2e01fc00483769ed716e42d743df81320f7a7b4c07105020342042c0851ecf3c340e64f61834e02347b04f658a5210e27b1c2c30da93d8608282c31e15113e22780d09ebf02f41524f5d807602827adc41500ca0ccc1bc4f5980ca0de27abc0b30d261eac398843a9eab0194004807e8d3b1a740594f5380ca05840a243d38b7e0f4a7a8c67f0e693d3e34980b29e9b02cc34987ab0cf602027a5cec904351e563d787950c3d3d2630482a49e8f03747a2c06501093d0e0328235007e01f27a0c67f0dd93cfe0b080dd046e09b436a4f3d80ca01fa79dc065008201fa76ac31d05291b560328efd0eae1b5410c8013000e3b5277ec0650d061abc77e46fd8f021bf276cc0b31db2073276fc01901663b7c33646e58eae1b92770c0971dc13ce603781b5095a054a385c79b0e153cde0f482629e6b1804738471d8e021c72799c2e105cd19ce33980b28d2b1a540594f31807a019406e818d00fe1a840944f2f80ca035404e807f1e5b19fc3454f2b820a050a11fc2ef047d3ca623384ea8f1b01c43c64f2788c61222792c08f047d3c5e11d86db0f492d5678b8b549e471aac3614f2180da01447604f1f8e6e1c04348468f8dca1d5c34749e585fe279278ecf1d126a2b8c09089b69e3b3c7408f812314213c764b7812712213c6e14082288db71e3c36d4f1988c6134475d46778cee1cfa3c6c2810f193c5e17f8ac28e9f1ebc3a74f158a5e3a7c32c47a18f461e8234dc69b01651cee3d7873a8d431a843d6867c9e27109c0684f11848202cc76f86de8dbb1eac36e4f0f83c6161411046d18f361b42786c6c30cff1e6c33f4f0b80ce02cc77a814a8a8b03e42a281d88d131eb43444f098ace3b3630f8ecd0ec53bfe047806903c63bfc12086cf1ddf1eb436f46cd80d23bfa339c6930f561a1a338c71d016619cc34e466b8d9a1b5433586710cf61c6c7774f078d2e02ca777ceef01013c1605983790d2e3c0e3cd87169e031b543ab871a9dff078c10d4efd80fa00140a14ef19de202ca77dc09d051e1a24375c7ad0dd53be602880869def026421080d09de73bcc05946ab8f361aaa77ac6ab0f361a5a779c6990b2e050a778c69b05261bbe33886ee9ddf00241bc46a78f561a9a776c067007e03740b08eeb80fa3b0e0598ec30cf51aee3c086ba9dd308045d54ee78e261afa768ced10d993b960d281429dc71eac36646b78f5a1ada770c1e904911c4e3d587129dbf1eb434a4edd8d7e072a76dc0b31db33b0c35f4189812a062276bc0e9010d1b4e08381508d5b1ab43c086d29dab050c03e8ed38d4e3b463d5867a9d9f1b043d686a09d9b1ec43c94e8381323a0a765c6710da91dd63d787749d931b5405986710d353b1e0f182189d8b0a3c05986e91d871eac349478d83ce08a233ac6750f193b0607880869d7f10d4203418b812a062a75ec5e90ccd1bde31c83610a1a125233cc6790ded07ce0f881f30c693aee245873f0cb219de33b87a69d7306fc2974eb78f3e1bc63d786f09d6b0a342fd4eb383da00da37ac7b10de93ac6231848a8f2f1e5c30f46b38cee1aca3a6c7b10e993abe3a687b10f393ab60e880d09d57187c3a887a30f2d1d063d887409d530a8c14d80d09d4f00c4019855e9d4b191c264814109493a8e32a8ea18a5a3a7e3d087a30eb53a7623084889d3712e425981189d3301b407980869d2f142474ac32503ad3a4e085812c9cdb0cfc7364e91813210a419f83de9d1f041c0964e8d825a00c41064e8b885e06d425c85268df31eac37c4e89817a03340ea4e878e32165e3c086ac8b1b16342cb86349d0b030c064803683db07ac0f686349d0710ac1ef4e81821a11fa73fc50b081939f62128e7b835e149a73cc0f1035a075273bc0f11ceb01b4043412f820e04ba0edc50b0821075e0ed80b903ad39ce2ea86629ce303dc19082a49cdf10e438987ab0e6139b604c842907ad150e2a186628a6f14dc3314e6b835e075429c86629cd3026419c83f108420f5a733c3c90b89399632b85671cc71e7c3b2c7af0ec939862ea8e5f8a16198a72ec3c909dd1116222845701a1396e31f84cb0cb1396608b81869caf190432c4e5588e211cc01b4e5383de0a141184e5188ce13a2727c2170475) (ReplayFast.packedGroup 6 0x25c0168663216b402c13250b38b9e098a858c2650cf30074016820c858b190416286590cf21ea2857c03b1e7a3cb43c250ad805602fc0a850ab850a07bc11550a99da6050a853c281214142960fa81f70c69428e047826b0d3542860f3822aa13f01a40ef8668840b08d40ef8204a13b05940a4509b81ee42660d780d0a12f355c0218d86a12b1534732509388c613aa848ce630cad423e1f283e31a61423681585c2a11717ec844c6750f49400e8018376a10f34e40b28d1ea10b03e40758d36a107105c809837ca1030f9404f46e78e021b9a83fc05d02651a3e04e868f1e4941f6796809c9f5f012c7d746a1890e1a8479e507b8202041469046a18d4204aa34bc0670d2d41e603090778aea083283ac061006d41ce2ad90718ca218d2837c29d0baa028c13146df84d60a3c36f8f24a0db09ac0f08240a0d706c40878158a0d30ac41795067836e14ba832c54b0acd418e23084c1091541863b687629e13152c78441378a121252098c137003e04c282fc62f0af1417623786f6a0b711bc24a505981de117282bc56520ab1d9c3bb50538e761d942b286190911414631b8662a09f16ec2bc504d8ca60b6a825c46d093141261b2849ca08f11b424b504586ae410e3848732a0831e7c32c503f8ab2155c01b503d8122023c2e24ef585323bd281dc5ed01a140e62e78662a06f023404884ec90c30a7c194480190020c1c4305035853e183a819c091011640a2818c5d70ccd40be048808f204940b621985f2a0571e843bb5029886e0faa813c7510f421962812c54d0b8d408e23184eea043024420e8760a03f024c07580d0a03b016c053431985de0c6280dc3db07be0ce40ed501980ba083280bc6890e29353e07080d501be353a80ac37920273db40404f79835e03e47bc50118086019c06b900f0f361a9c343500f832a0272806c26f063a0c4a805c63704194026137831d0d361bfc189500781b20f9c02380a0a00b01041bc90039eda3cf2800c5030a16061c00f80a69fff013c0534ffd8506180c21385f29ff706c408781849ff313ec72c4ff78c96199a7e3c09d1f8e072a7fac1b102a13fce0d482c302853fc608481ab03093fbe06d804707d202827f6c67b0101168e01f80808b3b00cc085810d071616742d186349fd7157c31a4fe981ee015c12d80a7026e3f9e28683438c72198a1a0c343068218d27f2c71d06ed388e768821a9b4f369c7114f4383be3d0c7f1ced104313d2607d8f489fc310bc1c54fdf80760fa47eecf3d1fb73cb404f4fd9836a05427ebc3e908753b763538edc9f0b01bc7c24fd584b2198a7e9c2771e0d3f462e686629f9f0ac417c4fcd89be11b437b4fcb8a5610e27e4c32f06ed3f1e34486c09f8b005c1bc4fc38d461a2a7e0c67f1e793efe1f4809e9f7b14ac0e54fbb8b260e2a302c6050cc53ee60778fb78802029a7dac5770cc53ece3b0869d0cf61c74040800906ed3ec63b08edc9f5f121c0954fad866e0e2a7cfc49f0b060e2a7c7c25d0cc53df60408f739da23b1a7b0c67f01013d760298e749eb30cbc1bc4f538a9639927a7c4550c210cf6226861086770cf419d86349dcb01f47698ee49e7f014473a4efb81b2011477d4f319e02054a797c1611dc93c3e02b8f9e9e03194c16c42df8066054a16bc2d70c5a0b7a77fcf0106f1021603280849df7022c77d4673811619ca77cc0e71ee519c620d86708cd701ac3354eed83423bb211fc08f047d3b5607084389d1b09bc76a43d381220f4a3d8c2791ec11ebe0358f0e8f5b040c79847ab81163cba3d1c05d1d191e6e0d08f8e8f3301cc7be479783423d4a3c9c1a11e7d1e3e20b8f588f0b022c7ae478384e63bfa040c065010101f6032807c810701940414179811a05e210cc0690431028604580a08483023c120417b811a05ea0bfc08d02fd0dee035837a86f301ac1bc409d811602721e8c09107a10dde035837686fb01ac1be417d811a05f210ec069043908860348220843701a410d421f80d2087a0a5c067029505160338144828f019c0a3414980ce05220a1c06702850f3e04883ce813f022c04f4243811e090a3c0c06f1df11df63d187968e871e8c3a147678f461d9a395c7af0e5500663cd80188e8f1e6c3a346a38f361a8a3b0c7ab1e9d19a63d586688e3f1eac3be47058f561c7a381c7050e051d7e3b0875e8eab1d843aa473f8ec21cfa397c7610e5d1de63c787788ee31e3c3b8472d8f1e1cb23b4c78f0ed119be3d8866e8ee71ec43b9476d8f621db2380c7010f091d2e380874a8e6f1c0439b47118e021c423abc7570f051b2e3ab86ca8e931e043a446c58f021b12336c7ad0cd91c263d687088d931eb4364461f8f32187a337c7930c3d006633780188cdb19b400c46698cd200627d5c2ef034e09d41894ec780d23b1a772c10500ce3b927d1c19f1f453c6e0388f1a9f53017474943d781320f5a2bdc6370af508a6038822887b302641ec43dd81320f72118c071046108b6038822c845701c4115422f80e208ba124c0970491125e31c849682a301bc0a8415780de055a0acc06f02b1029e04980a682ab01bc0aa415380de054a2bcc6370af1160631b85808afb18dc2be457f8c6e15fa24ec6390939126631c8498892b18e424a449b8c72126a72cc0951cb1061e04a8186830b02540c24e5380e2394a7d3c6c303913e960b681ca8da7)) (q (ReplayFast.packedGroup 6 0x1fc0018011200545a6164822ca2cf079c1165165a05619628b1c0df219945867698f3ca2930c848a4515f865e0dea8aec42d050e17ca866d015219922960f188a4a2b70bfc17e8924a2b338cc71c85bf1c1d455e2848496a2ab19442aa85a8a2a703cc15251518a5610f28a7c1df04f208627ffc0e91ffd04be028812ea29b157401b514b86620f8c1e7514981ee074a5b4c09900de0b5416981f30c6a0d1c01b4b6596d22d942618b7696d313042638b68a28f18a4311862f03e64516140822aa0870fa402380db082e0cbc8218fc90e2a3c0c384873506aa133c21c504387d2011c06d84c509920d5482184389dbf023408281a51dbd2e6626284c909962e6209fc32f082e0fa40238fef0ce61a2c09f8f0306ed1f2e31e854b0f96195a462d145118a131c4615145899a130c467511ba236195a75bc5851d6d450e286849aa283174431b8e5ea27f1cec3ac8532a27b14ec2738526a27713f40c351398342038c34b51379e4a1b948515135860a0a3a898c195226144ce04781e30cd944c606b809e9fa3142c7e84fc38086035c7e1512f8a1a11b424d512d85861e4a895c7a50cb510162018404a25309ec339512783be0862892c63f0cb11b3613986cc9e8708d47a1512382c606840e65121818e02dc152511f8c9a4382456c2ff1159447632a911b8cde1e7288cc7191e06165c783800d0289445e2aa857a9a2b18bc31484bc9a1b34546865021a04219ea88ac7210d9d383613c8f629be737cc11a82391c1a18246fc4df39bbe37cc11b86091bc916c632790fa8b5b16c431485ac9d433a8432d4fc3832a3f0a202c4050cc543ae32490eaa2270ccc1e751118c9643ea887c5050cc533a60c78ce8a21b031405b81d921e13f0e04f8fc302551f3e87287cea02b005c0039014a2170f841b85109853e0caa878c06f00da43c2883c67b0e260dda882c20d2207174c33151018c0e198a87ec2a921f940161979004916720f410088b2908f0c0c4234d13846608d468950ff9e820a4287ec54b20ca191476650fb80e601bc23684bca1f31c241aa50f790fe238c10b8820a1eb34640b18cf6a1e343bc8788cef00de01b4879c15b19ed43c603790ef00da33f2877d0ef02c2059c6b250ef9ae605746c950ed84421ab40a54d1584663452875c07300e217a42d850e98f821f2617f87c890531fe4414489585fe2252873c8a305fe2152872c3030f81438e17f888ea1c301c403782b105c1437e038806d1a1237dc11c8ddc9bc708dc11a8de2a1bb174c2c050db80e601c486cc5550b5d435e00d802704194356038806f05ad434e0919062a1a339d401082289eab1a0438c8f5506ed40360d1900ca19b19ac10d50ad8c5e18cc0fc505785620bd2257c1b1095e054a7c6c1df1d6f09ec10d4e4f86f202c410d4deb9ec21cd26d3c41507c60f3c1aa870b0e4535262cd90a095bf033405e81d8941b0fe44b5c33907ad23de32686668e4b07cc114468f87a217843ab872482f30bbc47b8179000a004c34748f78d7a1aec372868d047e001c04e468f84d61a3a479c1a5020a052a477c0210259229e27e8e6c914b09cc11048a18352052a446c30315612226216834707b122163bc875290e703440e8829d0651218e0a982e0906720cc431890d02462832431c11f024e25aa419c9311366048456f48298f761f4c09387c08ff320a43f481230ff120a6090811f108d1fee038822b005a03423e5c79f0eca15923dac63d0ca91bce23686530c69186e30d82be8db715342b246178c2e1da42b386130c36195c75b82be8c2f1bcc3d282bf0c2e195a36cc55521990f2e2a690570b810f1e2ec854f0b810aee1ae8369006d08ee00f8f8c84230c9414585fa827703040168229027642cc17380c30132024c04b82110b7a174c2f9826304ca0a2c0fd823b111220a447788f7042e37d470185bf1c1508ee060802d045208ec479888d105a23e410b85d91c1508ee3fd86570f4a1b6c17f883310c6393c4094211818200b411490b305ce08444448829027a23ba108d0b305ce084441280c30182209c2f985d91c71084685982e70186030404c80970422383c71985f311da16fc71c4211818242cc17380c30be603040168229027a084471c42158ece1e2a108c5d9110904f610b8e08827704ec0fd87cb10e60b9c85680c1016a0264049802b003a025c0168229102e402c73a8da7057620e410682a90ba622ac131828b0422085410b88a70aaa04f42db8daa827b20e43e587b5012600ac00e8141027a226c327863508da11d444b81331142048c69683c9079633bc06a803b0ce508466cd823b1a12057436c86f1057d04ee3e587b510e60b9c85680c1016a02640498089003a025c01682650baa174c11488171cea224c45588a50276080441c413b9bd637746a48d991a060f1c1e28215042204f409d80d500763b7a711ce230101433e09090baa19b16dc2bc4ebd8c923af2865c2730ec143260168228a18f1cfc24450c58126007404b802d041a0992861c093012e098c12f85d30cf143062718494a17f190473250b38126025c14f90b2a17b198413146998c9e1a62440c5e50eae1a6a425cd6f031e34923fdc6410c7a22023f6c54d0acd1f561e484e88f7b1ef43f687c5024e1f523f6c121023e212a3dec7bd0fda048c3fd50bb88c2131424550b98b1618d285bc093003a) (ReplayFast.packedGroup 6 0x48be26984c7125548b617a82f7012e488a915c095012e0bda914c4331cf5489e23691b2a44b02f42935223856e0ae401b522192f60f244af521f850e199a90ec3c908ce396c757ceaf09d1486e29392198866199a90bc12b1d9e072a90ac33907b145e6236917890c70ac443152138b9641428ddc5d123751d0e3a18750a4230a04306520f8ca2157431a4a43860e290a906c5cd1fcd482e7318654a413172c2aa85b50af1481e31c85cf221d40d62e79034a123424436d52058db6431e863876a975311845d442f9847a0be2901c34f20a5480631086230b513ee60798fb8a3ff08f483451fd8eda1e728fdc54b0c7a3992337c2a90c8a19ba8fcc4cd160947de06581d2a3eb0c0c4d951f38c7a195a5d5c4c3099a2eaa8f8c5bb0af547be02c80a6a3db0c0c4d851eb860e2af28f4c0ef014d479e57391e5860e28528f1c30316c547862aa85b50af5477e4d48305156947762818662a3b70aec2bc51d9860e280a8ebc42107b14756100898ea3a70d3c74e48678c9e16a241bc33f08520f623f9c3b500aa0ef23f5c7eb060e0bfc3f947eb8fd60c0441b45c58b8a219a8e8c3fb0cc5473605c91cca39f14341f88421092a11c423783dea367192c31a4981838606f44c05195a36646528c3d18713e947360c380bd00660f7a8e5c7770ece1b6a5abc2ff16ad472613f8248969f0c0c17f8b4e95772a9c17e8aba96e30c0c5b851c78eee1e8432b4f1982463c628e2c2eb18b9446e2a7863d2235470e24691c18e7e1daa8dec42d050e46f28dfc6490b650d1e1a383390af107de0fb81e90af546f6124803507bd459631e9165078d46ee1b186d8a37306c48dbc10f030d46d61a586d8a3670c1c18189fca32b26ec1828ac693f727ec8ca51b1860e284a524c3071491291e1838a46a35f1e7c32b51ad8f42196a8d5c79f0cb546a63ba87890bf1469e2a6872ca34b03ec1525181860a2aea866d0cd230127c618389f093f70c1c18189fa93e30c0c4f851a388f218d28d0c0610419467e18389f4937f0c1c4df519d81ce3d5a8cdc0230419123e266848ea333009c06382489d3f3a7c32d4aaf93ca2aba8cbc3630afd46564dc830515890db61b69193841615fa8c8ca49024e2e928c7c1ab03a546360d580d0a3174624183830313e546264d883051579420e1838a1e93ab27548415187837e255a8c2cabf060a26ca8c1d183060e0c0c4f6518393560c1455b5181936e2b0e1828ac2a2ff071c47f517d83de0a14124517b85ce0c9a8b9c3970b6616f28b8cab1060226e28b4c1090269452e2638964a28f0bfc4814aa99552277e18382ff13bd2aa65548301136144ce17f830713b144c64d583011545279618389e493ab0c0c18382ff13a94336181830713f142ee55583011365420e85d9082a18313342608af4a1770c1417e89a4a16b0b8c6544aaf955e0c044db5083934e0c0454f5037899a133c49c468f883a1a3a0bcc26f02f13f1e06b8fc6810b0384042503381c24542811c65d21693d560708f549b4f0cc46d34fa581ba3e92807c0e121050c6613a83188b3b10c42ce4ff988323be2338c0e10ce13fd631882f49fbf01140504fbf80d244ca7dcc28121a11bce31c86f2840b00fc1024fb781b63efa79ac043201d0cf62e6833c9d1b036c7ef423f84ea08fa733c0e31d190f4e20d83d28f5f09dc3d747ad82ce1eb23d5c03b0f5523ee28490c091eb07c48b448eb882a452a46ec1b32275236e021913091ab0a0c79a48c7835a054a257c10f095d23060878ff490af03ac7db479b80ce1e6a3c2c0d50f09208e2c79146903f06cc7fc481b80ae3ee23aac0cf07b113be2c290cc87d713bc3aa83ea8fc710cc14380d08eab207c40d8661011a024404585d30b9e23ac81787770ef61e84397875507da13b41a5834f11ba231c23784950fc6137c46a8e5b11f5207e2e788f489df13bc1f54805886e14b2277c4ef0b89186614583288b8b0c1c40244ef8ba6206c048808f09de171c3bb877b0ece1cbc3aa9033011a024427688570e5a208c289881e89df0234048808f0c32153c2a688010c92199c2eb85c50ef61cbc3aa903309de215e42b88e0917b079c114481b8ba6206c2ea88bc90af144c46d481b8baa2304817854d0eee1d9c396881a909f0ac416c4843824642ea396c2010acd0fae1f585d510850fae39685d310ba024404583eb0e521dcc8b9472d909e21ac2ea8843086e215c289884f10d645c4048808b011e21448118843206e1d4c39683eb0bee1de47335037a06e2142811d17d10ae2144811884909c6023404885d10dee2174433845f205e1dec3aa84f0a047023404890230ea61de48bd808d0122408c3a987790e5a213c43591710116023c1f585f71ccf399c433517d90a20234048917d0ea613b28bec84f10d61cb43bc903322f7210c2e8885d22e740bc4335027a04e3942427c661011a024404585cd0b96219c421885d205e1dec397875507da0d2c1a7884922e621442778e5108be213c8bcc4df092945ce33088670b962174817877b0e5e024404585cd10860fb41a7884906961ddc3d0846f092a12fc26f8871224a213a8b8d1710b9e21aa8b8c87122e245cc2eb88670bb245de40091758c92199a8b9c091011e171443351718eee1e848b886570c8220c28b8c7750f1217ec8b7c5d711ed45b6140822ea2d700c400f820c80ff))) (q (q (ReplayFast.packedGroup 6 0x22ec181886e90bf0bf441a47cf820211ac25244a38c9a128c05b80c503b21f3c1728025003604b4878481d883e077c95b47b980de20f4938882e8f6f031406485268ae717542e78877100a221a251c5730422128c32587b90f6d1fc617f83070fe11ede31d864d0f6d1ee63248211098e207446947b78cb21e9c3af92730a5d0fae3dc87b707d6443a40ec63b0c5218ac06480b700e601b425f88c50dee217c1db845d209e207446882011ea5217e1a583650f96234230ec2ff1131128e326882f0c962134039807100de217c2518d9d02821f02251c2110c9615cc42f864d105e2134263863b0cb21e7437a88f10c3a128c16348f18c96213431d85730422131c326882f0cb21e743a08ea50f81217e326882f0c92217c10b880e905703740e48f0d1e7915ce325807100de235c68085731b36193444581410fc915ce680882b0fca192c46b821100de01b400d802709923fb467b8da90c9a08d44458dab1b32085c1d3820d0ae61b644784fed91ae050486a888a9d6b0b041734d018c9a0b9a474c7e50422031405b806f004a006c404812d03aa06fc08f8d6091cf133478a48e585ce43c2471c4df21f5237e8448656916305740ad8d00904300fc84f8fec8423208410888e891471d943ba906510ff22c49314211842221fc2dd88a311bd22c60fd823d04c121fe43f88e30c7a46bc43f88e3042202dc00d87751162173c14f88cf067a175c472854f0b8608f40538262916321fc458807125860b8c80d48cf8b9e0a7c30648a390fe238c2a5863d257d21fe10888558b7243aa108c21110aa23a447388cf0b6e237c472854d1f12190443f82ff223e228a473c6490421233e4748855042201cc03885af21b6152446f88e50402233c895421191d2239c47190f70bae18f432b87a50cea084475a88b08423439c87b88e30c7a239c32b87a50bae19d410850e785ce447c87350f791d2239c8df88e30c7a195c3d28771258223dc87b88e30b12153c47251bf80e201cc2d685b711be46fc47b854910fe190495f48cf8c5e032405b807300de01b425f8d15118a233c37b863f08ba42441a583b6a587447c17e88a2a583176447252bf9f12215295ec5cb25770d9436c52b98b4e4a327aac4171ea93c3e32e8f0e8633069c18c500382b6400a1b6c5d506d93f7e06c8fde9e6b035c79a524f8ba6493a82dc50520b5446608388c6827f019c09f4fc182be3f02779c0671de540260d190088817019c88c44098816198420452b78b0a3bfc75b500383424a523cbc1611eaa165c3cb8015000a400a95ac0531d654ace14e829701a140ee81d89cea5631d942b452af9e060de2956c6490be2199a789c0f91e254aae12282f6a553199c1438b8d05ee04540c3503b860e2a622f5c5eb20754a9e141909aa54b07441944d199b0a34640ae8da8a547099c132829704914a8604a80990a014a7e0a78d14a53b053c16e51a3a51e468a08cc62b0c5a04620bcc0d902f14a6e35b867ca533169431a52978ca216ba927c559041215ea0fbc1f7049111de2ac91f0869311dc1a450f38ca6493a168c2d10c6943be8778cfd21e633ba8f8c5cb23e1359e04c8d668d1f0ccc2df85850d1d3ede0d881529aeb011c7db4d67867200da67cccf91aea33c40b08d66a52b04040a24d95853e099a67cccff19f2059c6ca4cff82b6057467f5293a0ae0b9a884c2e7221145361a283d692330bbc48c4f319e620b5a5d4d24b0a012e568a68ba91729378e328928f0c69344601e8f3c9a0734446818de31bb94a460898634a347194c8d1528f85664a3a945c2cb0c6934469458d10a51f0ad401b528d851208aa945c23904663422944cd1b1c324a1e11b8e08a50b194c23c82b50c694a0e31982d89a2337dc6f18d1080ff01ac03f528180be04ca93fc10b021a18d293ec2b505b148ce17582d8a037208443f813d11c539fe08884bc977f29fc10b8bbe97230bac9194b8985060a924bdc217150d259e4b384c309a225d2014c01b005201b40398371077525be4b784c309a225ea4b3c96709962e221eace7f20360f54741496f9722132c4b7527b9fb212f293cc54d0b8149de0a08da8a4eb19442d5521f8bda199a8a6c46308ce2e4a5c6d21f05e522162638b8c89db170444284ec96db156c8a64b6596ca2db2939c1b722f544ae8958566a4e3071c0a08d92967318fc3208b38a4df137c823526d87120ed2895c769225542fe2a690bea397472c9315269a4d2196a89bc26b226d49ae32a92699cc61fb2933c4d1098625da3a1c4670e8613aa932c17309d5498e2a685c2a4c3153c32285d924bf085c2c447438e86129292ec42b0a4d113e220844ea4b722142e0448d891a470436d525986820e2a902c34f2409495e02b8132a38f18f48e383c68ea71d443a987a10ef2195c30985c2a4ab033c14392539fee149a75fc3c11d7d494621583daa49f11dc31a524d88420f6a3c8c75f0f211e1e3b68786a49710ac1ec52498f4a1dc42c452478c822a5a91dc5552475413e2e5904ea48b17ac223860a90cf219c921c289045149061c483bca47f078400c86e11e4948f6334870706ad48ee1c48866a3c3172c8f052398b96160272ec4631cb941c631b855520e142368468656856f0adc1795237a4460bca91ac09505e948ce0a982d6a463153c2ec85c2951f190431f8a8ea45f48bc49784cb15d5) (ReplayFast.packedGroup 6 0x269c396898ea417482c36d5193a326091c91b5193806e060c916436f8ba60dbc8c9530384ca03b405351038c6e440a97ec2f10c694b9e6488391192546de8db8ae6a5cb18e4480c921127e049c4804e639cc641928dbc34f15ad40de0168097003a024c81149d98c72276456c4ee989fa39ea5d0c0e101be325a551c101028d08760ef82350439287e5d0820114e5285618289ac93b3430457549659dd229d228ac4bf0cbe25940b4816b142a13442698515188e314c5e782eb06523a6461f8bcd0762151a28ac4bf12ca285426892e509a64b9c32e89d91dae3dfc0788aa3179a287c0d7851503a6033c9598266979b18dc31c8b9714e2080456e4aa381e240dc97e49d992ca05ac5ec815f1796285426884d3143e06b431c89d913562b742888adb236e4a4c5e681751545276631c81ad023e282c28891b705fe4a4c4ec52fd9cea3dfc02a8c60a06f3b5c7bf8bf318d60ec41cf8c672086318a50ad2fd142925964b289390c7225cc09389149bf71094219903492cb18e44b28929206e24ac28b892e92cb18e44b28307120d25964b284cd0a2e37ea980cf6d07d54bfe15e91faa5cb18e497288c29d9b3b342b245158a2a034297ec4d1024604844dd4a1f8c72259450f84d1140e047c56c52fb84f609b464e52f983be4bde136821aa5eb028c13352f38e261c1a737c4171cde0faa978c3f906e14b761dd83bd25ba4bbe1ff901ca5db0e341cb8cc2a5d706a494a52e381c23cea620c02f25c5287e57a86391726049c50f468f989631546218c410d1e313250ac63915ce25cc08f8a14a5d3285409189baa5cf18e43de52e58c421894037807309794b8e32f86370c72197400e8099081a0dc2970cde10c154b7e22c8610a5bb03bc07483bc92cb18e44958909024e25920b8c04b02e14b6e32f862501864a869508526a4bf194417044ed879213b2322c64524bd0d1e1a383d8a5b338246d582c31c4d42362a785d92119221e2ec8887078d4b5e08488dca2df0a2c43c44f9a0d208f48b785c2868b0d1427c83dea0a7414c82052d58ba6099a953c5d30af5468e07881d49bf7242c183892e9bcf468c01b4de188664a9a686c1b305e9341e6f08d0d1a0d37866f08237046a379a6f0cde1047237ea969c03b0d653bee18e826f1df54b462548724a033079c80c52cfa1c608e47a0510f8c72443a90bc1010342485a966c503030d4b2e02f8e8ea593017c24a52c78c82195a5d8c5d10b012e8e04b82871e2526165d88985098a2e8a941c62b250513be20f84eea58b128480152c381aa0202960c1a301ca1a7295fc28704914a6e6f78e1904663822939c50d093935c66938d6d9ada063c6b852719a62349c6999259883e077c19792b6a37f06d41ed83d90a2200cc0ac51af865e078c20f92b691bf237c2fe50c9a1920342871c03f21c546a601f8f3ca1eb43d40b681611b51458e0828144868714241a150ff885613f44b550fb885625aa87bc1a102c220aa875c1ef0b2a08aa874c4e7030d3d067a0828ea1cf163c31a50e3847201f286dc4a109a94356199841b06f1434e01d8f3ca13f108490a50898366061282cc1b502ad356620c841f1ab13c8e0d08f230285406e047826b1d893fb60ef821a9c4338041618e209fbb1c443484fbd80a608347dbc5d30af13d860728fbc9ea745ac0ac4f4d83de0a141144f0d917a014c752c0bb1ce9396e0798da585020a926cec10f1f6d36660288132885310a419f838a91eb0ce492542c780ce01a416348f18b9e0982474c10702a92396144822e91af037c87f80808cef3a7433b9124915f105421d488ba12249e4443c3e30bf121fe2d383ba90f315343b4877910fe159a42fd1a90b8120860308d668fbb0fd482c47b98b0a38ba3dbc26d22c51ace0328f4c8d4307cc116461d812e024c12f4573807a040c0c680dd02f64a6c79e449b91ea0e2c92c8035059e08b2235c41709423f22234c097050a03421f5c41b06660dda18ac3e71fb90b9608788dc837700f43504171865e121c1aa416f82de213446b817104221f5c269865b0f4e1d7c18188af20ce0c9a0b8c2e7223e18720b7c2110ae606ec0b8816f00e23ad40e2ce07058638920ddc4c7110d05c60b78573058201bc1738da882df12fc0b787e5224a1e7c3b284e509461edc28281bb00e601c41d3836502e21f642a4854b0b5e1f720ddc46f004a006c096849a82e30d2c1b285650fb105be27284bf0ae60b0406480c5028206ec0b882e50a4e11bc0b783a7038905be43781411cb61e9c35982c10936046c939816e85cb032406285050a4d0b1606f808082e315cc0b8814111d1071603782e71b5505c62b982a909ca050425f86470582084406480c51cb61e7c3ce87a70de21bd43a086b30ebe0b1c2938ea509ce1414237846b08d205c4249852f036e23920b8c6390902126c08d816f02e20afc1f581c5046a20820ddc141097e0b0410880c5016e01c4037806d03b20b9487887b91b2633dc6cd811b09260aa40e381bb038a369445d80411cb60b1417f879f04f21bc418a82bf0df608d47b047c78606217a2b9c0c50192149c10888f1105e1f1c44584c91cb61e7c3d3873b0ebe434c43c86390a0a15cc33148f18422447c87484c911e221bc72d87a70ebe3ae43f448f1a23e1fc2469d11f21c523461b288c58ba61b6244cc6811e79221e26487e490ef)) (q (ReplayFast.packedGroup 6 0xa44b286210c4e18e414f82dd26422fe461690111b323052224c0290c42189c14f844905ba2b7e76b932088930a7c1754029853e0bac0144299811e35aa014cbef012600a44b2863905420a6414f8bf324ae4c9456f8c2d03ae17d422484550a52057401f8ca7263a426c20b807319451126294815d007e17d42098449263a329a56fc0931f0a06b456f851702a52fce31c896517de495c14f8c47264a00a45fe852905424c8c653816701ba17d48d486850e6e10fc1f08bf297fb2fbc01489650c720a7c6239257264a2f346548bfd0d4e18e42728f39093e400c6164bfd81ba00fc33d8bfd195205b48d44bfd8cf6037431c84e51e7a05842568c2c97e717d480e80a71942008c6558609194e492c4578ca497df0a7c61f8bf305420a7c3d5863905d604c45f7932497e72fcc07085cf005200fc150829f05d630fc5fe809d0d1619fc0408235195631cc600c5b926312ff61758639262604c4992819502ba311c0d68c2c97e70a7c1759327194d2fbe0ca8193188e463c61d402997e60a7c0148c3e8a8b01841b840298a8a2fcc600824b204618dc33c802912ca0a8414c829f0bea31345f783e917f92fbe0708639215e1e1434882eb20fe2fba626c0e10c6e18e4030837107c242bc3c2869105d64a045f7d3250e6e057421d8c2d08263e122a2cbf31802092c811802912ca18dc31c829f0a8a2fbc030837107c211346018c4381aa42ba5f7cbf317de4c8c6014bef853e25940148c010a8a03545f790ae8a8b18e4175907f264a329c0b5815d195215146164bef97e60a7c5f78c3f85d62fe25f7c3e117e630041259023053e2fbc5f883e717fb0bac6504bf185d632925f7d1d705d6329a347c05b0c6e18e4621442387c622bc2df83f58e661c841e840298052037406a8c3f04ae2fc2014c68f0052259431b8639053e0fd46338cbf189e095c12580610846300c811910b215d0fd6347802912ca18e414f8bf3238a0fd46248bfd08461eac0ca907f18310fd612590230cbe18dc31c829f0b9e01841b8840d07ea18dc030820d004e18e4125902306e20f844b2829f0bea108c83f90af17d600f479e86850e6e10ec62680af17de3a0c2738572989b17d421d8413036642c2621c33925e1300614f91c48d1f1a3c5f9c29f04ae4712347c29f00520fd4020834b12ca197c31c85cf0bea10443478c0317e6092c21190231e7a1a1439b8c43086622bc60083d709ce13f45f7819f0ae641fc5f548af87c622ba621cc090832492c21d83e318011a3e4b2829f238a010431c84231e7a1eac33e81950d1241fc7f78c1c884718e40b3907f26490fd61758c468053019431186210bea18243018f8307ea30fc6248c5504ae092c0208bf12046310c13b802918a211341ca91d70b52313485383e70d1d00a63018c5504ee2fc462484bf0c06315430486370c72113422391d7005242c4626819d083a0f9c33943f59f06182430189650c46188414f85cf1e2216ac2d48071084642c42268383072a0fd46308cc104ae079c805816d17fa01743d5819518310fd60ce8065008244a4126825718b231b4634827707ea05b463290211e7944a689481e7201601748eb82eb264a32945fc81670082065418a5129817e01c403a863904ca07bc01b813100c53c460328299225201c4853822b215600d40ee8c590c0631b413b808f089a111c8eb90b118ca06742df841d1e2144a63048c6b2252009c00d900aa253180c3048f8318d6092c12b902300ca113422383d9216206746618ce1180e334c640804107ce10748944f838c1218dc2268f83234231aa7c1c6370c7200847c150b18c6e0a842e78ef51e96024c858496592ca287e31c813092cb00c4310862705320a7c1759325143e259461682db193e08a497282c318e5259650f829f05d618dc8b58c5d264a043c99481ad12c94ca661d86370c72311c0c6883311fe080447e4965853e0bac4b28ca9054214f40ec4a1f943e0a7c175932512ca32a401582a1053205740b38c2d188e3e1429e8adea6470a7c99153278c1232aa2a2c1ad0a89259614f8965093e1454992c2eb18292596150829f12ca4c8e304931f85d632aa4b2c4bf0cbe25942a381af03a54c76070843d1ea23cf24b2c1d712c9303e62e8c15179b276428a49658c6e45ac4b289d92389287e00f82a1053e4c7a4ecc63913b2287c26084c715cd287e4ec931d1799276631b89d9179a130c5de820114fd276631b86390982131c50f49658c6e14544ec8c0f183a30342958964a6430b8c5ec531f9cea4c5a98ec4c316154c6e78f843aa63342ac8538264a62f0bac5ec43f587ea20da98ac2e31955408e01a802320454c4e31c813103a60bac6238167182943ee34b840b002a0dda534cdef1c1208d468d490f921e283c09189b4923b247453481c7037e263a534ca69037a266248ec91d1236070c47e44f5822a06121fbc3f709ea43ea45fcdb9117d210617e82ff1081182e2aa85e90c92182c2d450c58b9e4312988c0c1016a024c04b82a504c54c3e21b8532a61b1184261848aa617118c090848a9b7311346dc505f86ca417c47d525b86ca45e2824c50909c64122904c3c924b613a26dcc09901260d8c204460ba412172c1c6860a9ad709d4779484b909635aa6a2cd451b72064c6b74ce999d233aa984c097012a3f3a983c18f03954c1638e92c08e5b) (ReplayFast.packedGroup 6 0x552773c281214e08bc9958d2488ff01c416986350676044c72a847e9cb70e7c69d44498dd6348c072837307660eac69c8d3124e214ac8a884490bea17dc6958e5b06363ee468f846b1dce448a7dcc7011f71454619780e5082e01ac39a87371e060de42c190ab1a52023c13b8f570d39442e19983789eeb00340a146eb9a760e7c699910b1a7a1bac69588d51a591bae37584170e511bae1d58d3122a2349c8858d3d21d63dd47e4918f0e36347c76586eb05824d340ef8219046634b469588d51a754d3e1ce8d38a69b3dfc692534b8b060a146948067265e3c0c69d859b21db0df46994881850a34a404782811a560a2469e806704d2039c20c85f7110123ce0d48067058623cc7838f0b0da2004c11048f3801a003c87646ad84d20a046938d2f03c60b0c11086ad11e546762fb919c9fdb08d47f65349863a1a6c37f82c1059a40347d58d1f05da34840b08ef301fe06129a2c2751a5d4a4608892909da33b44040534181e6338c07b8d2301f634dc06980bb2682349c9a2934304554d1e76982dca68b03dc69180f319c605840d0806501a646a433f932f1a5d4d0e5f58415082e34d469984b308514d060b081a1046a3834697533f82c24cf60a88d1ea67734dc99cc3971a754cde1cf908f1a654cd603680f301a14cce0d1826f0ec14cc669082ed03094cbe04782751e0d3d4e20b8415083234cc69a8d3d1ea610a2996ced1043d4cae11a93299a5a0b346935075867641d2993c07117d6438c03e8d250072079c0208037067634c2991c1a9262734b41668d1ea11f039403584150122423c69590eb26263d5c783508f8756423c69880f301ca10541d98e751a72007c7e587351e060fac235849f1a3e4c760da8152a6273c0c1f5849f262606840cf8d1f1b3a3482989d0eb00d6024420a80e50ec21cc41d980e5082a34e49898fcaa1d709a4135826d04e234a469390eb1a794c4e1d5908ea5e310cc69e4d619a5608e46b052e5807e42ba95cc1f103de0bca8ebc1591a3d463e8a88d2704da0ecc1d58d391a623dfc69283b103be08cc69b846b0e363b2c8ad8218a2a3442c69e82890b2a08ac0108e76a217175c8858d1f231e4544695518f875634c420f8f751f921c6c76580f11d3239d46928021231e0a0411585b9238b39c4696518f9a4e09ec2c281df0442456e1618d2ea2a303c473a83ab1a623dd420f802307623f2469b8f030bee039c39a843b07c2492c4b25129864234b2885c8f70dd542e61978d309eeb127c85c8d1f035a3dd285cc4a121630ecc69c50af81c20202851c26f1a5d0ed61da80551ced427e1d98d3a8eff178c69381e701ce1dfc7818757083e01ac3738583215634a48518d2f0352347c1168701859a34b2373cf5b0e0234d22f0c27704821b9c2f0504d88560d12811c3b11a75408611982371a76349467185e30e530ec469b45e38b0a107c07385f71a763e0c67183b31efe34e469184490e6a3c0c1bc83330bc61ca469a4fd78b0a107c78186d106f2005c75b4f8381ce09ec11b84ee9eef0fc484f43db89fa0f6a7b1c4fd1d213d5e0d18d2e9c47000c0078e229ea7164c69d4f118226378a77fc3e1106d37ae0d48d1f097236726cccd1f210e3d8a394c1a1033e347c1728d208e3f2fac3314701882e1c043bf871f1e061cc41bc8ef9065a0f84925470184e217dc20b85e48bc7004413885f701ce105c035869d1eae1c0439485e29b1742ac6944d6b84723492394c333065e0cd400b801101ce105c03583ed0e521dcc2e38ef105fa44da6b0c2710bee039c1484077883e16140f1808f04f601a495b83790e2a1c6c7818ecb0f5e0b0403b8d591e0d01de06e80771a463efc07f8f9c9ab32304643cd21034e34ba62ccd3b075634c41cf83b11a6635642c2832f1dfe0eac698808f04f601a42c287af083e0cbc16086eb1a4634bc1d88379260a34da2c8c591217112de483890b099a2452259c4b3096e07ca607cdd519fa05946c94bf382ca05ac0b68d6097df2f5c18e8bda95bf4a3c826494fa2b6253c181892292cb25946c583e71a6d25961f483e31a691a360708deb115d0b760b08148809314946274029853e00a498b829f12ca012485a83b32629012614f896505c6012462386eb185a0b7460a806d0a2a128465181af0d19259614f82eb12ca32a41d98caa92cb0b7460a8049188e259428a849f118e3c42346c42f21610b764b28bf2809300a44b28639053e012416093211b320a7c02482c105ba182498a42dd853e012416082e3182a0b745fc8f350d1a1b140ca8029264206dc4b2865f0c6e17d46538adf185a3ce485a854702d214546078f61093e06747a94adf9e6a1a4439b868d0d8a065406b82e30342056c7b090b5073a0ea46518ca1082e3f5a16ec29f00920b040148ade809300a414f931712ca18e46cc82dd1ad60a7c5f782eb18b23ddc7a68f1b185a317460a8c8703ba019c080879b0092023c354839d075219b4651832f19413dde14f82eb18b23c46310862705b535ae0298c5498b32fbc4b28f38989b2f743478be097df06dc4b2829f17de18e46cc8c4c989f10c46274c558c6e3e02627d2b90b4e00d41c542dd80520a7c98b82dd036e2594150829f0f023ce4626c65f05d63a649928ca91eee2f3462e4bfd834212840a44bf38c7236625f7c029053e4c5a224c41722a10b76224829f05d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc2cb8d3b0d024daa0d8cf3b1a61004e3d88d33269e021c6938eed1a6e004c69781b51a3e0b0c0d78d23036641ec3d88d33082a34d40a6852b02c63fcc79186b11f721cdc2fa8eff087d004e6978eed1a6e053477281b119c642e4691801326853ee605c80cb06360c741528d2a8027021c69380691dda34dc0a68fb9033a09e478386d10f6234cc161822100260e74779916182c634e27dcc08d1f7106c685c8d231dda34dc0a680871a4e4d940468003001a34840d88d1f1a5e05848b08ff2a6cb34ec0438d271dd61ec469983911a623bb469b814d010e349c034819d1e0e19fc79d839b26c94dae79d83911a6142e67768d37029a3b940438d27033a1bac0d681ab19c6347c690907b1a5e023413c82c30d263bcc11b8d2d217234ac69d88d51a79053607080e502993b963d88d331dca396c6714ee59dca021c9b1ceeb1a4d3b963d88d3326c63b949b4cd3126cf0e4469d4ee5a6ca021c6938069033a010479d8ee50cf6085c3538761011a003469081430362347a9b1c7b11a664d7e1cd8d3a8f631ec49a1535b808234c23d8ceed1a6e105c0438d27033a1ec469c81af1a4603940d98d2f1a4241ec13c82c3011a3bcc0b0909fa13e338a9acd09f1a711ec67768d37082e021c69384a126b2348c37581ab19c6348469780e10f614d667768d37033a0394295816326b21aac3618f61060a0732776ceed1a754d660b180871a4e456c5fe53538586453a776ceed0762338a776cd2f1dda4d0e0da8d1ea5a30e5c6994f2b875a34e2776cd3b1dda0eb49b24eed810e349c7768f2b1f7306cc6904eed810e349c16182791a76067406586af0dfe3b2c77682371a563d2418d83169ddb021c69382c3033a38348a78ec701be4d4c6924eeb84f234ba772d365010e349c034819d1dd6023469081b11b3234ba24dd15b1a3d07c607180df029b348c3758ce2810f07c40a68ce30e02021a0a6c1f101962fac0a690b926ca34f469682cd045e3ee42d292d0829b05340f881ad1a4603740d88d211a5e126c065807d0cf61b749b9870103e105360f880cb018a02fc5f5803f0082349469881e7045608a432882d3029a41d20f8c49b1a3e07c469e93431dca3bb49b353439a3e1bac6918d3b26e2021c16093431a3d43462cd822a9dcb07c469e8d1f0936067467190b926ce03748688d391dca42742cb86811e8907c69b580b9004239d49b38ce31a3e05840f850d199c6126c06e816121a234f49b581e71a4a00fc03e86830dde4d7c69750d199c605849b190d1007e4d6469250d182c2126c77680dd033a434403e800d2151434685c80650936067406e934d1dd53b96671849f0936032c69c9365094234cc0d981af189e34846918d3b1a7a03746a48eed1dca00fc6924087819608a405c8086893702e40659369093643449ad9312a6d34d6c68f80b901964da46718e7500421c041145369a6b6347c06590b91a7a34b49b482cd11794d6e9b7935b19c6126c0b09366a6eb1ac438e837ca6df02e406582290042079c9b78e7519c642e49b48d3ca6df032c1148021017239d424d535ba6de1bac6918d3b0b2a166c69e8d3326b64dc60b190b0a6b70b043758d230e5203949ad8d2ea6df02e4065808704554db620f8d3ca6871bac69183b307560e7c1d88d391a6234cc69b8bfd1d0e11aa24dc19d0196338c69d936d214208ac855822f1a4a4da469482c104724cac69e808f04ee34ac68f936f1e92126c69b8d23268603840d5907b1de54db669d8ce300ca067406585830b2a166c2cc8d3d1a66107c9b68d1f036206b46978d211a4609f404680dd200a1a546988eef26e24dce1148f4d03ba08fc6945371818a02fc5f5822526560b4c0a690751a494db60d7936ca6df338c69682391a560c849b6c49b1a454dae065822b0b2a34ea48cd15f1a6107c66978ce303ce4da40f78d2903e24dac69181ab1a420bec48c536b99c6079c9b48d25007e037403e86830dde4d7e760935ea6d3349411c935f9a764d7c69550b9a6ca42e49b3c1af1a4542e669d80cb17d6058468f8d2d2172349c166822f1f7208a42cc84a903e542e69b38d3b02c2347c1cd8d3301ba06740328d2f04fa06c4690808d1e0e3c0c9b483a721720de29b4c585073634ca9b3d36326cb06d48435363883e10646999361872a34da18cc3191a513bb61608f4d1a5209dc04780cb0452079c6928021045e02e473a8ce31dda34ec20f859b1a65126e69d8ce301ba34bc0ce80cb00ca126c16088bd1e9a08bc6928d290b3616546998d3d083e4cbc33f91a8893734ec67180dd1a5e03340658beb26b2349411c8d2b1a5a4d7c69e935b1a66166c11584b309354d7e06680cb0c024d762ca85f2a6b7067413e841f0366348483d808d1de54d6669d8ce301ba032c0f38d49214234cc2c185951a7a107c80290791a614b3e6718d2f063a09bc06e88bd259e34929abd0e31a494d567a6808f1a514d4e6959351849634a29a6c27d1a5d49c61608228a31f39d4671515188620e2a411c26f04fa34ac69e80fb084e3da215bc823082e0a0407082b722a200e401f80411a4a34c40f39076856f01ac5f5867b0cfe1c4c1bc8583215608ac1178d29006207c416a86351a5e4cbc0ce81a71a4213ec15b818aa2a3038420b806b215e3674690808d1dce160c2ca83791a7a3c0c697827d034e3c1a7dcc2290062) (ReplayFast.packedGroup 6 0x1a4e0598d1f00ce488c07f803311320a0413f8d271a5e34a40d4808f0d263c1c0a6933a913302cc68f922301fe0094015801301a24cd406980f719c6348c0b081a102863bcc2cb800311311e0e3cc8d3d0b4e08aa35ec281006249c2349c6ab0da2052c7cf88a48b333c2c227c2c104590bee35e86e526d502ce01982fb1a7a113c05991511a6507660ec8d22816702cc17d8d3d0512349c1438d2903c6043c6908d2f05de321c07f859902fe1af4372823e8b33007c05980bb05f634f41448d27050634ac9118e7519c601a40f88c87021e348404684e70b3219f434a841b082e34d469b87b11cd24d6a2ccc0b305f634f408782871a4234bc69482891a4e078c777823e8b1b08dc8c7444f85f634f4089811117d64dc217dcc870166043c690808d022604449118beb0b3234ac13f82811a52349c34982fb18b2338c69d844f0b1a34ca227cd2700d2107c34a814d01ba34dc3c18d2285f71a4c36780b30b3234ac1408d2700d2043c6908d2f04fe34a417781e302220bec643808d2446113c34a8e911a66161475b8c5919c601ec4aa4e918166043c08880cf00663a6c1c54693821e348405985991a5634bc13f8d2905de0a0469381e3190e033c91180ff00663bbc35b824302fe16fc9b245998d26349c018811102262fac69d8d2d059a08b42cc90e68d271a4c11b902119c6396c69946938d26106420f8e90a6734ce46994fd78dde0a42349c06903e2321c0878d21011a488c34d86ef1a5e1a4c67186eb1a46399c2fb87291a751a4e6438069021e348404692231e0e02cc06780330d263f5c699469389720e2c2c18692990f043c64340b3816634ba9a2c42b1a6902ce05984330166044c0888beb268a4dc62c88d3aa6df05fc20d936589ce0f7c69a5345806602cc371810f1a42023491181a7268a349c03481110056009400980d126ca1a6c372803126ae34a49b5c1e3047d4d968a88d33082e34dc9b2841b1a694d962f984532495454625c91509d234cec69946e3804a00ac00980d3029a03442138d3681670094015801301661aee069814d01a2109469b444f8222043c20f841d1a6634d474d8428816734f40878d21034e4d146938069011a044491180ff006600c49ab8d2903c60bbc37182430b7e34d422780b30d7605fc2738e82889f00cc012802b0026104c20c83d9089e34da371c08d244603fc3718eef0d761a540bf841f083a139c6998e911a694d5e17a8248a68b1c049a2534f85da09229a6c03104554d160188228a447488c9a68d3ca44709a4018922304924d146945223805609a401293630066007c0188beb24464d3c11592998b3e4a629a7c0330056009400f9223022e0bd29a1c01302a542e60a98d1e92cb4d045f584b287eb106421a8d3512ca42e42df833107e94d0601a8fe08f33106420f841d1a6e34cc69a80990f314abe69181a10582034c05a8d2b0512004c03a816101fa34bc411831d062e34ec37d85950cfe42849ab4d8b81fe061483d42dd8352019c0a68161255e4cac33d867f0e261a9c16e8143093e003400a91c51a7a313c69984170f1e4cbc2c18d8aa657053479e52af8352019c0a680030012001401f81431a4a1ac435590a70e3a160c3c78d330b4e34f48e2c41904fa3c1a8a4cd2f0346348c07b9148a35f01a4694808f0cf61d8469691499a5e06a468f81a71a42043c0d18d230026356419082cb02a60764179851103153efe33e8397074634bc6998d3104f20cbc1258d2903c63efc07f824b1a5234bc33d86dd00263c9411f933096d3061469047b1846e0b122c5c5830f610d166988d33065e105c0358099029a004c215858b1a7a4524691834500da03cc7b48f4b1a4e34a4697858503464abc9974345813210ac2c58d3d2292348c6998d31086a004c5f58ce307720edc15b85830b0a349c85382811ed2349403190ab22da08ac694803126820d145b48d1e856f0cbc20b806b029a40141bc81610e3a347c25682b71b3a349c690827b1a5e02349605149886a004c37580f7076e14f489481d88b1710ac6998d31086a004c141933507720edc300858b1dcf4714691458b8c02004c2158283266a338c20b814d17d63b9c2c1900502c2347c03784ad1e72416400f80330226162c6f14ee780820cbc20b806b029a45746948d2f011e068c13a86b31e0e1a5433f8f3b02c2347c7738f391a4e03fc7df42d1856a044c16850b9829a10d469a8965082a10e27dcc32f083e160c1bc871d0d0a01047ba8d231f72349c3c190211a553ee6020832f083e160c1bc871d0d0a3c0c03584bf1f7234ac06f8f3d210e0b346978f4d1ab24cbc6944fb980823dd4691801322913dd606e816d1e791e0e3758ce301f6004c5f58d270f0608d46968d250642150e12c854303b11e0e2eb83730b5a182469385831a5a39c413f8d290f0646bc2df8d311eee34d2791c41708563bfc69a8f5b0e361d5c7918d2904ee179e2df85e69e4710ac69a8f5b0e3a1a140a6824b1e9a349401f80811a5e4cac13e8d1f035219c277fc5831dfe349c98c85d30b793bfe2c185851a7a10cc776c2830be53b9613c806f1a3e06a41618d2d11aa4484691831b02c20c5c37d86fd0d563dd405947b18b0a10fe8558d268817102c1bb40879d962292009ceed1a6e05343d88d33010e349c0da81b3035e347c6978d211a460b0c0098ce302c2)) (q (ReplayFast.packedGroup 6 0x4b42059c0710165021e6918ce31a560464209801301a2021c69392af19c604640b092ce82330a24059cd27010f44b46974079806606c469981191a4201e4209841b089d01e608c8d210166347c91180ff004a00ac0098079010e052c69e817f086603440c18d37210a3e2c07a8d231a56338c0b091388307084c0c18d22842706c4699814b1a7a084c3758ce30166347c911806700f2021c118817f12aa3eca109c14b1a7a0c4c69380250056060c69186eb1bc2338c11b8d2a8307021c0a58d3d02fe08c403c81b11a6602cc68f922301fe06843cb86970306338a0a5c08700f202cc68f83131a4e08c491181b1042634ca043c0790626349c0d88d330166347c9118087043e084c69e4087819e01e41898d27036234cc0598d1f01fe02a40a681f11a6e34ac72d828304fe052c69e8d290d5e1614043421f80f20c4c69380b31a3e488c07f82871a5e34a40d482c31edd084e2c288f31a5d01e61898d27036234cc0598d1f0026127c2508d3900f205340f882311a6e34ac067853b1cb60a0c13f85271a7a34a42c288a5222a179a03cc0b31a3e255469781b11a6602cc68f84a11a720c4c6938067244603fc161821f062e34f40bf8f070d2a3bcc33f86d104420dd469d807918b20c6203cc3131a4e02cc68f806701fe084c3368079213d08860598d1f2446019c78386d11e060c4c69381b1044234ca18cc3b319c50c5e1898d27036234cc0598d1f00ce488c2c283190232348401980911a6a10ac18b421f8232348401980cf043e0244227cd35062f13f41ef421f862e34ac05d83131a4e02cc68f80672446007c78386d1043e34f41438d290b1a3b1a10fc1b11a66488c2c29021043d0c5e1898d27036234cc0598d1f00ce488c141827f1a7a34a42c2808f1d922292189c1b11a6602cc68f80672446004c18980cf050a0a041448d291a5e34ac69e808f035207c434e87270bce0c5c691844f093e1284293853d1a71113e22785830166347c0338313050234ac0f89223050a34a40478d2f03523c1c78181b121d90c5e189844f050a34a41448d3d011e488c1408d2b03e202cc68f80671a5e06a434e87270bce1d8435f869b0dfe033c009831d062e4d2a227c313050a34a41448d3d011e488c1408d2b03e202cc68f80671a5e06a434e87270bce1d8435f869b0dfe033c07f80310026113c691831d0b320c5e0d4849f0a4e14a40e68141062d179e08c8d21036234cc27384fd07a634d2227c313050a34a40479223050234ac0f880b31a3e019c69781a90d3a1c9c1448d3d019e046469081b11a66113c24f84a11a7214f417d8e7b1a6a139c1e9444f86260a0469581f10166347c69781a9050a34a4047922301fe00c42cc43138232348408b8033003e0094015803117d608a41158de30b1e34ea17dc42b1dd105fe08c8d21006600c404780911a5205fc69a418382c64d620bfc42d0492060c1ef411985f605fc69e81191a4e02cc68f81a5011a06c4699922301fe0094015801305061b8c18980d1266a03dc07d8ce31a4634dc0b0841722b63bca189c17f25e10bee0598d1f0232349c8ad8d2b1a5e0bec0f881191a4e00c4227875706264d3c694444f836234cc0598d1f004a00ac0098413082e034469b80f5210a338c8968d2285f707c40bf8d3d0232349c0598d1f034a06c469980ff0066033c1438d2f1a520b0c17782fb26de1d5a0bfc1191a4e02cc68f817f1a5607c42f3417f8d26033c0d88d330232349c2c280b31a3e069407f801304fe34a469786ad05de0b0c24f84a10f5e113c69c86cf029a1adc69b913d02fd1a4e11880b31a3e046469385e7a2b6113e0d88d33083e02cc68f81a524460234033869d0e3a1a6c76581191a4e161411043198d361a74765871d04433f141104231804a00ac00986ba823300c408c823103e245146954231823208c40188319050a0a046948d2f1a56113c3ab431982324d32118c1b11a6602cc68f8025005600c40098413083e105c69e8d3705123c4c7bd823101a203d49578ce2823302cc0b98119006234ec18c814d03e234dc6958f1b05020ec47a482b505b6338c19080dd1a450c662c18d2f1a7616542f381b11a6634f420f80b31a3e06940468067244603fc012802b00261a6c34e8f0b0dfe1c742508d3906321a4c6958f7b076634dc6718f5b1a6a0e9c1a246938b0634bc69d85951a7a179c0d88d33083e1d5c6948693062706c469980b31a3e02340d280ff24463c2c2508d3900ce1a6c37f90090d7a0c4a3abc1b11a6602cc68f808d034a03fc9118f0b094234e4033869b0dfe0bbc7d590090d7b0c6c7c98d2286330a1418c45e7836234cc69e841f0166347c0d2808d00ce488c07f803300620b0435e8d2b03e208a47a686950d36033c69486b70eae0bbc0bf84e707be179c69a469385da45f20d8c693036202cc68f8d3b0b36226272dc0b31a3e00ac00980fb1a5e3da41618d2692ab06a4697469383620b040598d1f0d2622668ad8d268d2700c411641b1885e02cc44c85970d02396c67181b11a4e1a4c69589550f0707c479d93688d2700c4009869305021e0a0d8ce5b19c622642cb86810d5e3b2c9118c87036234ac0558692836302cc69d839b0722421c0d84c5998b20202643c2370f6231660038218913334bc0598d1f01fe06a40a1889919c625569af908691331bac1ce91611a45) (ReplayFast.packedGroup 6 0x1b444524119882e0d14671814d005e019403c801304f608fc11a8d251a5a0c846918d2f0346092c69491af265e3c0c36883790f5e0024160933f1e7901de064801301323da46938d33053e34ec3008d3d1a6e181c5f58663068a338c13d823f046a34941258d29082e05340178d3b00260fdc698832f200a01dc8438535056e0762064cd33005e34ec06781190cc203241bf8f49054a34f469b85f5043e3004693421f88260d14671827b047e08d4692824b1a52078c2c540c9805e087c69380c91a6e4bc41a28ce304f608fc11a8d251a5a092c8a48671268908fe1a28ce3029a13ba10fc29f0cc200bc20980cf1a764c642ca8d3d047e34dc1f9821f1dcd0fce7a6878d04c9087e1a28ce301ba0fcc802821e847f34ec1a28f2319c505fe18c8d22823305fc20980cf1a760d14671806500f2004c38f8607049e09646948d25011e078411a8d271a5a39c46918d2f01ba068c08c82750d363c6c37292b9047e2da22c5c5e10b7e4d120bfc02f1a660d146718beb019234dc0bf842d1a6a3d6c38e8685215e00fc7ea8d2482ff104c699802f068a338c0648d37029a40543358d3d1d6e349c69d8beb22023c8a064c0cf0192030c0098f7a805f162c6938d3b005e0dfc69e858502fe34ca1fad33f1a4505fe2c58d271a7600bc1bf8d3d04f60e5c1cd83911a6210bc0bf437f8c022e220bfc01300e63d2c694834519c6010469b814d1a72162c6938583083205fc21484b9210e46bc79e417f9a6e004c1fa85290a560762017c58b1a4e34ec1a28ce3002600bc3008d3d04f616146998073072234c4020842f1e9634ec1a28ce3072e0e6c69b8d39029a10648d780639eea05fa017c58b1a4e160c69d834519c6019400982970b1a34dc0a685991a6601cc1c88d310082018c694827303c610bc0688095005e0264690838b1a6a12e420a83311dbe347a031cd3b072201cc1a280790026092c7a5806306fe0e149a08e848b333bfc69d4207846a077c01f90af040e1b2c341458d9a76060c69e858525a1162e2c18d3b0b1634cc77f86072631162e1408298843b087401f8ed08a6f108c020871d0d0a42ba259c0551ce90d161a28d3a893734ac1258d24889f09c47834449889e06121a2c49b068a34ac87583b11a6e05343758d230892347c858843f882e06840b184a1087e004487d443f82c610fa1a2c3ab076234dc3758d23073e34cc84783451a69112639486eb1a463d5c25884491a560eac25984b9068912ce3758d23266e34d2258c07926851126224849b873e34ca224c449075634c2224c32f082e43ac0a6806b0dd6348c03c801302a6054424f82c11a5e0ddc38c8f030dfa3c1c806808d266110fe0d084a10815108e20b8f5885bb34cc69382dd1a4a10cc69e8f8319c6112469d42dd8bc64bc214ccd3b12ca43420a4c013085e052414083750ff505269af842f17d634ac14c838b093e12e42598d1f210e1e0c33d86a702910b560a68285051234bc6948d3d0352023c8e24149845a0b044aa81488533053401a832d066e0cfc6988d35082a42ac9468d291a7a17dc21141199a5a0b54695828107e63d5c06e82c100e20b3416e8d1f1a6e046414c8f8b20f5046607d8013082604647b442d584ea08f404783f31eae0374160806500260a2c16a82391a5a34ec692934903ce10fc79e807100f200e40208d311ace0e4469a841b1a6510fe18e867b087e1be4227c2ed201910fe03c80130cf61be47d58b6885ab0fcc7ab82c11a5607c403c80131a5e10fc16a8d2d059a0b3c1648d1f264e362c854443f9a5e34a404a8d211f9e0bbc40b42d587e63d5c16081f100f20bb4158900d0df61bfc33f8efd264e0b5468f43f382c24c4a1bad16d01ee348c07d8d37063334b416ec2c1059a347c16e8d2e862f00fc0698f750102348c11c80f71a550c4e11b826d03e201942c18e230ec2106469d85931a79090e6978d1f03523662110c41f04e207c41108d29011e090c693902109dd090e69c91671a5e0b3468f9087094206a487d422184e207c411090ab2042349a118cd2903464cba110c4ef087d06c60a98151095212c49454183844203d467181831a5634ec69681b10486349c11b8d2303e20eb41188d38848702ec2ca822f059a4abc68f42219a763cac69d81831a5608841d88ce30362348c0f8823182da3d1434186ef1d8234ba055c1a30155088621380130426349c11b902319c506c621380130dd603e467181b1046e349c109c2890b2a1fea0d8c1f10bfe109c0d882211a5219ec1098d2705124d72110c6eb19c60204020821f874634c2109c0791dc63b1c1608f9d093506c63758ce301f217fc2138013012e0a1c5d18f8500e6347c69983ad1a72421c2508f451eda0fac69a915d0b063ddc48c41839a763ff42ca8d270762338c2c183ad074634e469880411a5a23546918d2f1eea09e433d8fbf1dc63fb4692417fa252348a059c333083a1c4c1bc85851a4e160c1f5849f00d61c1436e809100f2004c0598d2907a616fc273817f1a560a0411581dd04860bb4177818b1a4105fe03c801303e21d840d490b881670ccc20e87130b160de2055c31d0399021e6918ce302c2021c0598d2b0c0634bc0398d33083634d405580b100e2349c05b841317d60b0c7a18d2504b2198c29b83f308b9021e08c8013010e052e1418f7a8233026469a8d3b0836))) (q (q (ReplayFast.packedGroup 6 0x105c059415180ee349c03f8ee302a20b047638d29002e092c692914f1a5d054603c8fd880ff00bc00b84b1068a338c5f5807f1a4e0dd432781511a7212a40f98f1b00fe4ca20a8c4b1005e0d14671801700fe349c1ba864f0cf603dc69180d3016e02d403c8beb02da0c5c79d8d251a621e340f382d320e901fe33d802f002e03dc69180fb1a6e12c424f80d3068a338c0a882351a76349469681591a7205b479d8d31049634a41c882731a66105c8a4807e82b312b42584151805e005c07b8d230962034c1a28ce302a212b469c415182da3d1200bc4b1002e02ce25c8d32802f34ac03b8d2704da0d1467182370962127c059867b0e263b8c0a881590436005c1bd41518962127c059867b0e2634ac03b8d2704da0d14671802f046e3b8c03c8d3701fa105c1bb801704320b047ce40b380f2004c0a8834519c634ac03b8d27046e12c401780d3016e02d403c8beb0ca612d42568d39062e02046928041030607b483a8d3080ef01e4009870102a100be0ec81b11a6e05dc01780771a4e09b41a28ce3046e07c403c8013016634c402081e10d6619ec0078ee304320b0411840b381664d9c69941e1808242ba0ecc0b31a6634bc0d38deb1a4106c60599338830701e40098151059634b20bbc02f00ee349c136834519c608dc0f88177048602cc699838f095634c49b0834519c6010405780b31a6600bc03b8d27046e10548578d350cf60c4c2144177816634cc03c80130972054a0acc58502ed02ce0598d3702b205de0c18d3c82b30d14671802f00ee349c136823703e213ba059c373005e01dc693826d068a338c11b81f100263e0c16e84171a7a02cc6948097050e03440378d1f12aa1ecc0a6c0650ec23c1c3598fb30cf61b440038f4502820862059c0b31a5d046627b8186816701dc69381e3011e105c1a28ce3005e09b411b81f100ca01e400980b31e0e3ecc368849f047e0862059c417068a338c01780771a4e09b411b8079002606a468f80b304321b5c771867b0f6200240a9849f1fc902ce0d4817680ef01dc1448d3d005e02cc69b82851a52023c6978269018207c41a28ce300f2004c0318d25029a046469981490b060e2411381591a3e06a44404119883207c41a28ce30362160c8b3811903ce01c41a28ce300f200e402080371a620d7410641b18bee0764109414d805e02cc69b8d3b03c234cc0a681b083c30d14671859b029106c6698834519c600bc6968d3b03e201dc13482891a7a0a146948d2f00c634940598d3706e60cbc1db81b122ce0b3c33341b1868a338c032807900262fac2c1858f0f1e06c478182d51a3d02ce03b8d2f050a34a41448d3d04d200bc0f8834519c6018c69280b31a7634b41cb83ad074634cc69c8d311f720882059c2851a52023c69782891a7a09a40f8834519c634ec1cb83a31a6634c420f832f00820204359867b034e068c38980b31a42348c1bb8d350a7e127c17d4063811e019401f823903c2020433d86830dba1bbc8368f2500c60a3c18585db0ec105361a28ce3047234940f3907882334c8c359407780e200bc0f8834519c6019400980771a6e3bdc69a8091029a34cc08c841b066608e40c18d251a5a34f485088bd059a09c42c18d2f1a3e06a4782414d80ee4cea08cc0771a6e01c4009842508d203446948183023101de69d802f068a338c03b8d33082e05342c185951a7a09c42fb81d9042608e4692877f0bc9084e0f8834519c642bc004878f1fae1c6a0ecc34519c619ec38986e6829b00bc145834519c6004c8508d25007e08e485786830dde358497887fa80c709ac148402f9a5634ec031802f1a4e0a0403bc59b053100be03b8d371a56018c0398013042600bc20c84151a7a34d4141809901a100be10f81d91a5209cc047834519c634b403b8d37029a34ac01780651e0e1b4415bceb5114908c669782c32679087e0ec8d2d229234aa109cd2b085e018a0ecc34519c6076411a849a83b334ac0318073002607642178f4a83b334b403b8d371a56018c039802f1a76004c69486cd0da2084c0ec842f01a107666948099104a076469a42139a52023c0a6834519c601941418d3d1a5e45248e241d98b26046669e85bf104d0326020868c80ef34ac69d839700c700bc69d8d3300ee060c69e80c9074634c4197834519c60e8c6988041075a34e420f83790e3a1a1403140c99a7601dc30480c91b4a349a064cd331a7601dc30483a31a620cbc0c18d3d083e00bc1a28ce300ca0de40648f0302320a946978d2304fe0374118411980ee0d14671801317d608d42a18d248193107c95b881d03c64d446924077819234cc01780131a6e01dc69a81191a52025c7a58f691a4e01bc68f834519c625547758670823334cc017834519c634dc03b8d351eb61c6c76581191a4e09cc45281d90ce205de1608d591a3d046611e8d33005e0d146718d3700ee34d47ad87150e42032469d801300e20a0486482131ed241a469e809504ee16fc1e98d210ce205dc45540779a6634dc20b834519c60534064802f1a76019403c801301323da469380770232087c694837f1a5a34f46979149265e3c0c368837d0f5e127c11fc2c10586475a10fc01322423d2a08cc0c9002602647b48d271a66105c0a68d3b068a338c03281191a7a0a0c0688ee51a5d076620b834519c60534032823d1a5a34bc8a482c3265e) (ReplayFast.packedGroup 6 0x13ac0b990cd155e4acc17b8329048a3ab2346d08b0cad19ae2a586448c37132c93b4603869e474c8e085648c034b8430845e78a1a12522f2c4bd020e49ea2f1cdc51b36058468445e19bea0bbc6fe4599851a38622c7c5d71fed14c62fb85308877105c21d458d808e0d547ee809e8b17131c9354573841a173c79b454388c218fc75d4535882e1e5a27fc1a1039512c60b48f60895305a47d7449b82ce15ca246c11f024627b2234c2190abe3a9c477444f8a4a17aa224c3631761104e1938325082337843334231885608c21fbc0bb23ed0fd648783f50242049c49943f592da047c57043d78822141c1ef840887a739b41db838b88420f5a1bac1691ec23b3c7d741bb820606ea1b5d0af082e441a1a2d01307d50c661a7848c862f015c8f4431382120c2e0d5818685f703ac16ec057014d0b663108e7285ab10dc2fc42d38eca1bc430d8566859f415c834810f21560b82165c5cf053e184214cc34f0ac90a461b59142843f087c31d8666847f185424542218712436210fc21f044208fa121c5d504cd08fe510830715ed08c619c83de8443145c2f885ef046218fc11042318c7e145c46588cd16d6146c4394221860a285a10fc63f0c7a2edc28b8ba6843300cc011812c8427084c09081231371084e509811f15c907ce0908123135d06c65cc81b109a2134c5c541f1813210ac84c41b1973206c45d641d98896076a0d8cb99099e2e4a0c1c1d501ee0c920bbc1ab234505360a6898312e613044be4159836649720a8cd1902a235940b58cf682a305940af8cee829b05349338968829b13348a54149853e0c92059d0f5181d021e1b0927280ff174c2bf407d8986474a03cc6310c520b6203bc13121dd00be0848186802f038c2274013832a3bea007c05b1acd00360069363001e348c00680b1005e02d41a28ce3002634bc13788231a5634dc18c8076801f003401780f7214634aa006c017005e034c1a28ce3001a01e4699800f010e42147a9807d1a4e12ac121400f80fe34ac1a28ce3046e003c6934087801a0d1403f802f01fa01e499c400f80fe34ac006834519c6003c6b5407f80fe003403c8d33002e347c01780bd01760d14671801301f603dc3cc8d371a4634f420a807d02c234d4693833f1a5e0b0c69d859307160e6c69c85170a56251203fc00d00f234cc05780171a3e00bc06980bd068a338c160807f1a4e021c20c84151a7a34d419f80b301ee348c0b08d3b0b260e441c58d31093e4d1c79d40b3801a0b0403f8d27010e01e469980af002e347c01780d3068a338c69582371ea61b542559086810f005c68f802f068a338c69b908501f6348c3c98d2a80ff01e4699933b00fb01e4699834519c6106469e85a7029101e600b8d1f005e0d1420b841f1a6e42140438d3c801f079c01780bb045634ec6a4859526da34ca006c0171a3e00bc069834519c6019469781a9001e34ac07b8d2302c2003469382c31e8601fc692400d801e34ac0068d2f00ef0d14671878d1a4a00fc01780171a3e03dc691816101f634dc0d480d300ca3d34694932f0cfe4caa007c02f01a60d146718065002e347c69781a9001e3c1c36887610cf601dc69382c3190d01de006834519c601dc01f8d2503ce00bc05d822880ef003400b8d1f1a5e06a41a28ce300ca00bc069800f0ec219ec05d88bd02ee3492007c00d1a5e005c68f802f017602dc03c808f0122000c0078d291a6a01dc69281e9104234c4059807d0cf63b8c0a688bd1a4d05361618218816700bc05d834519c608dc1148d2680fb00bc069834519c601e400981e100fa42141fa4077801a005c68f8d2f068a338c11c80771a4e0b0c40a4077a6aa003600b8d1f1a5e06a401780d3016e0d146718079058201dc693814d011e02440068d291a6a07bc0a88d31104234940598d37210a03ec6918d2b02c20562059c079011e34a40f780911a6a00bc05b88211a4a0234690800d00060b0400b8d1f0352034c1a28ce3086a02cc69580fd02b2421c0bb867b0d4e228424f817f8a7a0bea0bbc34519c608e401780d3010105660a18ed321c505460a6800d00060b0400b8d1f035200bc069834519c6054469580f71a4605848548f3c82a305340468d21012234d40478d29001a0b0400b8d1f035200bc1a28ce300f2004c0a890851a4605840a186af0dfe11220a8c1510e2634ec0f7802f017642ac868815882a300bc05e8beb0e6234ec8558d2d0b2a163c32882c91a7a18d477c84ff07c245320a6c2c1002e347c0d4802f01a602ec1a28ce300ca1d84783867b1e061aac0a880b3029a34ac69881e1047234ec6928d492142056669985830845054600b8d1f005e034c1a28ce300ca01e40098d37210a03ec6918d2b1e5e4cc4804414d802e347c0d4834519c600bc06980b7016a01e45f580b31a5634b416482cf029a349401f82390d6505360f39074816700bc1a28ce301ee05fa03bc2c1002e347c69781a9005e034c1a28ce300ca01dc7068f43046e3494695807f82b21d84779867b000a3cf203bc2c1002e347c69781a9005e034c1a28ce3210e0584691908501ee34ac11b80771a620e3c699814d0006003c7f187b080ef01040f086b30cf6003c7718218802f01dc69380b300fe00bc00b80f71a46034c1a28ce300ca054411a8d251a5e068c13c876102b3023c9a840b3805e005c07d8d370962)) (q (ReplayFast.packedGroup 6 0x14c73a80bb2142051c0f385a11f7907662ea81d8828f0eac0a342298986133453a4147874a051c1148db5074a2bdc71a422980a6079c106843f051222f40f3928d0b3e160c2d28e9904520e4c58681470c16105c0298c5500da0d742bb855b012e220415d9285158616a423f8d691b6636846c8910b01ce1c54344869704a2350234bc043032642022adc55b00a602d473a455b86ba10fc14488bd03ce4a342cf8e9904520e4c0a3860b00a6315403682bb1e224a342cf8583082e01ac6d98da11b3e16a4048910b01ce09ac6c88f031e0e069c6d7443f80a6079c786855b087d08a60f380530d2e1e6c11480cf041a0ce43aa479b8672079c029855b0456033c106875586c60f6234bc33900a601b40f38d670132315414488bd251e25ac1b18b068c1736c457b8e2e82bf10642fb843c828f3c3458683a907260e940298c5503ce01b416081471b1a392471f815f09422a8c10686b106ba15dc1b1871d07d6391404c8d67110225ac8aa87550455051e0f38053028e10fe752822a828f10fc1d4806d0b06089c3058417028e1ac438e8afd06fa12846ed80f103e1051e160843f161a0ea47bf8d771bb604040af84a1028d182e21f83931efe37622d4c35d012a0aec08b8de2887f2c341d48393074a014c62a806d03421a5c21f82c10b5242ac2c1855b0b3e182c3cd86b10d561c743618b131c8212c40ca82511ab52c4e2c1809715fa0ce48268de28c17363c6c484170c1612849ba45a99d32014c58385770b5239d257ec417163516a607482628ab7194458683a90726014c8aa8afd0b5219842ea862f0ab6125c1b8443f81ca068403381e71e9a1e34114826905122c4c21f8e411c2a38f47268417011e0c742fb8ef0887f03940d080670a5610fc7088e3b1c86023c18e84191db6448a34bc1a1161a0ea41c983a503ce36347248e3f02b604042508b191e9a1e341148e131c3a09a4144808f01c61a5c20f8e4a96330e945868d8d05823b5c8088d5c961b3c34586810d056a079c0298e7501762c648504b0d80a62c3473a4b1b86fa442c2508e4696272c4c70d4b0d80a6079c03680b516192c66838820c9627387421f8e1e961b0aec1064afd95fa2c1e0298f8095fb45541c986d895ef0b347864af1835e151a11fc73b047d2b8e31e908c95bf01641064873a3be0c0c43949bb86020bfc4dd4ad381021e4c01e800c958701c401b822b045211f4838496b885a4a344b5847d25312a962db9154953310b41ec4a5b8f5e405c7f747e3812e1f8a510c3e30b8125363da902b2461250671c87b91c11244e1098913024e24da49fc93f144225342618940944313142688b3e927f24fc59884cb166d284e20c919c93db023c1358f06926b174c2dd8935249e0aea4f5c4370bf9279e2db9116936f37b470b82331c0d25f62aa807e8ce7036c33949698a9e19124b2c22705c125560b18ce6926b24d42bc49458066008c09a4935a07e082c2c04919a49e476a477c8ef0d85243e736914d097923ce0608ade91e32a1c4de8127163d05e60c9817891df1aac37e48d5883a3c2a339c3e50ce5233623681368ce7105433948cb81d6074a450c8a125d2048408f8ae6914325cc48a8127127122666bb88b11b2d220631882b523b521ce18389ea90d31144308427584f209d46fa436b9b9a373c67e8dc31ba60cbc026836a90cb0c1c5224827a2e20bfc18389e6904718c43168633214a45f495f85aa903b42242804815902a205e55283011359205618382ff13b51f7618182f68e03067c38042cf856a0b3a24dc19f093510fe072843e8c17058c5fe45b58b6a182a3e7c0cb24a905e60d381788f67106c88942d98a160b623d7c4171f91087e294821e8f3303548694797853e23c205fc0bf25b51e4e01d92c28f0710843ee477f8b9e36523aec09318811d6e07792ee8eaf01b495a408582da02123a0c15f19fd1ca6159920e8e4f03ac80e415989fa056238fc05d1d651c0606b93068dff04b4098805f20b51bf60d291628df7142c2a341198366042408c46f9869e133482946eb89a63a7c75c42f7936e0bdc56146e78cea0b5217bc2f716351b9631984fb05e91b8e2a5855324791a4e21b8ea2862f15842de42f7862e2bc417b8b07098e24d489287a70ebe3ae44db431785ee2c1c18b869316350c5e18b89b68dab10dc75046cf8bae0b5218bc2f7160e0c5c58c886510d23fdc292851d0a46175c9598afd065206dc29789350eb21d7439d867526162b8c36582d515a51b2e31c850d1ce50a8e15186bd8b9616ec96f44c98bd223da18bc2f710c206dc18b8af109922c1c297875b0f42449458d431785ee2c1c58d8693062d1aee2e7829f0ae6365218bc6bd161a2c6c17b85cf053e2c1c43289b7155e1aec2dc8b1314b61ed42a5879f0f4a1e9c3b287710ebe41940fd88f104ce42ac1228317206a175c3228a9920ae21840d58e89203d0c5e21a83b1075a113418b85331be6065c67846bb90ca21a435d46bd90ca21a42dd86bb919e0b2c22c844e8d5f0a2445e44a588c218fc266865911ce1e7c3ce87a70e761d043af930d1d3a12943e7852d009606840ad812901ca1a8c7d346ad877e3eb41de44c985ee2c1c26489348d37207c25e469389a624d20fcc22503f10bde17b8b1a89d746e417a42f790ca21a428b85130a3614645788afd0c7e119c32b879f0e9e) (ReplayFast.packedGroup 6 0x1252471c30705ed23361738e369187056c90b48698b9a21a245dc34b09bb137446648b988a21bea45bc2b11a191806322860085730ae493d48ad8eca1fb23b9c7630ee6498a44ed2bf04c522560d68156819b02f406681d29103148c068486fa55a0342431c86310de0f941f18d5090df38a41f48d5290c7355471883e71c55216e1418328909b48a4333483d84c2099441ac0ed054920be0f691a09053146c3f192a50bd50b3e289864d20ae0b3c28d8186904317ac33347e38a32184a00dc01b0fc5182e00d860a8b43006c2d0447b803611ea407c01b12d506c600d81b08e3f006c38f441180361042404c01b1269200e00d88f28ffb006c48c47f980362202300c01b0c0107c600d81f08fe3006c5b6444f8036113a3f7c01b1ded003e00d800e8fd3006c83a47e7803620820a5c01b02951f9600d91928fc3006c6f147df803640fa3ecc01b17451f5e00d92368fa7006c95945eb803617aa3e8c01b1bc11f2600d928e8f83006c91642bb80360aea3ddc01b1e951e4600d909a8df3006c77a46bb8036407a322c01b1ef1185e00d8f7a8c27006c75440d180360342222c01b088900de00d80368b63006c72a45858ede19122b2c7750edd128e6ce82da842b085416a4413869e1be43098615218e1592205d20320810f2e10090fc86ff4afc333435f8cea45bc2fd423f87920f2a108c01b082505be3c882d482a7006c0499257006e3954063c35f0bcd031617d812d0262043437b40b7844a49d2039c10702a501c69488152804f40b43334025865e0d5200dc01b101e006c18387e68037009400d802709461f0417390e10f91009600d802709460b9c8708025106a0c043f4406f87920bda012c027094605bc00d82e70a3a43844718211112a133c09188ad05fe227478c823f2355006e01384a3018a02dc012801b00de05bc471813303aa43c2037c7c1060e1eea036c23317a5009e1bf807100de01b414f85cf00e6009c33185850c4e1884799407388aa0dfc16585bb016e006c28580a70d7501b603980c700da031401292cd20ae102a036c07300e201bc4148073018e01b4127906908171fc43f4406d80e6009c06385d300e201b468385bd0ca2175406280b7004a006c3dd8809014e1ff440187e904be15341008617233244ac3fc8863097e16c2013c01b004e402c882407380e61fbc063c0730fae1f443ec837f0fbe102c00d8025025a01bc03687e1018e1f4c6b18ced064205846b747e18ff2047c2718509208e162c437885b109a0d2c31f8185a1220bda063c01b004a04b405b807100da1f9406380a70baa198c5e482351821031e00d8025025a1f94062807100de01b441780c7030a41a4158824f24be2152063c01b06fe0094096800d018e01c4036802720ae09243f0825e905f01c403788298cc6189c31082e08fcb0dfc06280b700e201b4012801b0cc24b3428580a704ce00343f0c3210fc1102e00d8025025a0dfc06280b700e201b431b85d32092198c41492cd0a16029c133800d0642102a3f0cd71046a33a23efc01b004a0314013900b041a174c33192cd20ae0c0418388348fb301c403782d700e61f5e183882e8fa701c40368d7919da08dc6bd440b99d235b411a840a80e73ad403947d1860e1f02039c0730a7a0c9c1bf40738fca20f428b87d700e201b445c87d30c72142445b87d900e6435c68140738fc21904037828b0cc6237c2ea825b00e61f7c3e88d3f07d2424245cc06f00e636a245bc025003604b482447e58fca20f600d806f00da0544012812c8fa720f43eb84c30fa522d627b82f4911f3b8c33d87b090ef105c1bb487589ce05ea1bfc2eb06fd21562de8d06908f18f42ec868c8f8f0eb43074677898619da1bfc37f0f8e439240cc4e51ba91f1e037806d004a006c3e3848102660544877853d22191f1e1bf884710ee0dfc037887522221f1c40c861b10991f1e3e3911f10a921d626f84e302dd07160e28da890ab0c0c417483d89a2132c46145a989264a02039c5a900e601c471082c30942381a2d4c06f0b52368c2508e2490330c0c1bf45a980e601c40378e211b590dfe45d883d0b5222d440c91f30f4a1dc417f888f06fe447c43a437f86fe22e493088b68b5316a442a48b38c821a3242ac37f14c2031c05b807100da206415292888b530dfc06380b70036009c2db8819054a0834530858580e201b4681437f86fe215445a437f94c201cc038837f0b5222cc6f48ddd0b0a37c2459c9410b7622cc40c45a98036009c2d4894194c20dfc03980711281234e2a5924886ff0dfc43a88d3107929d6230911c86ff298405b8071103204f410b85bb06fe435c86f4a61907a234c17146e38bb217e22a8c5510dc5288611c8d0a92d748ac20948bd8c7a19045304787a4c21e1c2fd484b944217e23cdc1212619113e2278ff68eab0f943c2440b8816212a34bcfff0a163e62305c0952319102e6a28195031a350a008d0fb0022102a0c5c2f3031516a62dd820c8b4b107c1be45a18ca612f468a86330361028620a83e508723c7c050458b89c6142424e455b865e11fa0d8d0f31bcd05360d8814c88ff01ac20f8f0486b3121c025835888fb18fc2c5447b88fa11ec01b443f96962e041848b60828f014c73a80bb2142051c0f3843f0b2a167c7de443f88fe0e7c21f447f9e1a014c73a80bb2142079c552820c887f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ba09ec13d13f507662db886680ef01dc48c407b860a47d203bc64100ee0af418f407788e601ec32086550f3e1d9436d834b05d2460c205887303b2142c7398ed70146145c65490591f2a01da239c473057a190418fc6550f3e1d9418f447380f6190432a879f0eca1b6c29b830306961374174830508e626b229bc6410caa1e7c3b286db06961374174847313010c7e46b891a861f09948e4826680f70ba409e85370c8219543cf876500f6235c15ec303107501ee174813d0a6e075c32086550f3e1d9415e81310cda01ec48688331ae501ee09886410caa1ea438187a50cea1e7c3ba87650db640bc1818b831bae37546b985bd07660e6c109858319fa373c146807b0bf60c7c2ee830f0ab519b609881d7157220642a6872d234e06fc55b81211ae50af615e82e903ae0c0c5c18b130cd914de0eb891d1bae37542de83b3075a0e9c1cd858319fa374c6e685371b9d0af60eb86410caa1e7c3b282e91572263c2a6872d103206fc6ea84df057a260246bc957234e249240ccb73234e2af23dec30711f90dae1818305131105064828307124904f60a085cb05d216ec09e905f0262361c3de85bb08aa38d42e58f4f0a5218dc1b5825710123f4490990971aae00cc28180db01420f74719413d828216ec17481d71bae247471b836b103204f41818b82903316ec95e886709c904f61749167027a27ba270d16d11ca183a1b5d1e108ee08b42b085bb1c6e48e46f78e0907520e8468d82071c6907f611b88d6828307f40a08155860646120a0c1fd05d205040aa86410caa1e7c3b287ed0db60d2c24f830306d60c148c1840b1352138485a8fd086d704c40fd82e903ae2e0c6eb8dd51ae60eb42dc83b307360fd467e836b042e08e46e2916d1b95055632086550f3e1d9436d834b09ba0c0c0eb8b83162505060fe89a70c8219543cf87650fda0c0c0fd830502aa26b40a088fe82ab0ba440c8305230605542058fd1135120660eb8b831031269e31c83030cda142481c466d85d2075c336883b860a23fa336cb83142a0af60a090591b2505562e78c2d0052055413041fd8c8219543cf87750e761d941748ab9205e1fb436d82bd009a127c533813114ca293c4d3892510762adc0fe8121069a122c6c38d8508ca0eb41cd866d1b06360438a887694cf190432a879f0eca2ae43f685cf0686075c53289a7124a2af40df8b12857b190432a879f13021cec3b287ed14ce0af43cdc9a7124a1e6c55b4a678b9e0d0c32086550f3e1d943f68a6519ce3c5455e4a65860e475215ec201057a29949868a6692e30c1418189a292270c1451f42139226084c4b84abf8bb20b52440c52511012ae68cf8abe82ab05540ab906b022200c4065935687ef0fdc35d49f78c922a5a4f7cac1060e27da4c0cab9060e27ba486c90d1302461c5b9431581aa0c520c0c02b0301104e266841282bf039c0af48238c4e208a674c0e519d114d606e853499ef16dc91d4bab8b762eaa110c5b7044102de2ae80b6892312440984cf180d63eca031c26b00c5284e1388a1299df032c9544315808e0c5209fc0db027d33b601e8fc0868b01041a241bb82d606ea643c26d190d26160719332843b08d410e496d92da2612277c42b237d09ee13d84ee99d3105c7e549f5846e1eda3f2d22b0fc91f5e91587d6921b27d448681c71459339e5c189a7124a06fc55e4b83860a45fc4d84b59a12a0bda4a9ca11261a286a4a8c951098613444a9495192a2132c5ac4b57829a38da5a8c05f06e12cce0ae8db6915b22b43c44ac5897e151c0a6461b8712193c23685e5209511ce27184730c350be617c85c6911b22345ab8ac4911b0bf44464aab95562d4417f8abe92bb0884921923a91d325742658b8288e70554474847322ad21be0e8886e9663295c2668a528f832cc43e08b32966313342638b3099c72a4c2668a8c98b30c1c4c94c41899a130c5754c0f95e6132c49b4c018a364ab42224bfd860e27425f5c64506512ede54a830713952cf631f864116791e36284878c97633db486a48678712493c2aa88670441246648c91f513e92eb626f904a97570d9491c48d784da235a59dc36700ba12723e0c4c316750606019801f0fae1f04122818101a122165d58884968747e45704b359686133459a478d8c9e0e2426f846d0bca49ba2d6c78d0b592e9e2688a0a8443193c1104ba38c922e66173880e972f0c1c4c5498f949e0c1c4c74b9385ce05225c7c10726392e2e07682dc963f42ac58f4b19963243625c4c7d325492e060da82e096db1934013866705120b825b5c5ed11ed2da656a82f707922bfa535c43714d523ce2be85810c5e23ca3fec5d30ff92c7e58f822a96c30c1c4cf4a6f8176033c22e4229845229ba5adc22b251a484258fc28104c12c6e5ac84c716b5266e1c9814721b125e6183899a92db25e45c784cb12d925e626884c312f12aae17e830315552c660a383ba9627137c6ea4b0da15642841304a71888e11640684885910a2e5a537ca6f098e29c2583c65d0c21128e15884a295fb098456f826290d3173443480ed07a92bde0a7812c892f4b2424b4ac3958624a42658ad89587130c268892a954b0d6c01b4a63933e0c045314a61886623da2d0c14f0b4125ae27582e08947128c17a49418562415c6ce82e0926b089494b45f18be217bc0684919860a0c1c55f48f38cc2) (ReplayFast.packedGroup 6 0x190432b88f305f206e448987a70ebe0c7c1a5897d160a217c568431f85ee244c33b831f03822b440ec8aca863f0bdc4bc81d915d507063d3875f0f3e1cec266831f091d06e617b87a70ebe1e9433a880d102226244cc8a51099a0b544f5930f0bb617740e081b91d890be647982f70c8224f4491891305f225f44da42f985ee195c3cf87750e9e18dc180897d15a22ab42e9807f23ba15243188afb1cba0f240b982f89247190432b87a50cea1e7c3ba8a511246221c4a18a58927b23cc17b834b1246244c1a58677127a250e2e989e6927b145c57749238cee145c52a48f3870a0bdc52989130ba6279c57048bd97fa2a6a432c3071385217e26688048bfb248c18088fe8bcb0c1c17f89bc893326241808a4c870b0d944be8bab149e17f425f905b070a126453384d300fe15244a18947129624f442f894889332a4c54d8a8b152e0bdc4ac8a90870b21941b285fd097e23cc4be8a4f00ee18dc45e85d300fe18bc31886290ab2126435082e7060e05542f2839f070a340c14e82dd04ca4a8c68687ba917b0d944be8bab05ee25e42698933122624da432c5fd06ca25f45d58a4f117a195c3d289990cea134c3de8a648bfb0d944be8bab149e01dc31b85d300fe160431786290d420b9c2fe89b70516196c3d2867510ca27f45338a33060e274442389cc94672d1c4f58b2c93fb2a6c54b884705ed219632d87a50cea29f4519886514d6244c4f58a7690cb27f44f5886494670c1c5198a2f122628c253ec65b0f4a19d417b897914d6244c4f58ad094d7203c41349799612244c58245fd97560d944be8a4f0cb626643d2867514ca174c4bc828b0cb61e9433a8a6516c229f42fe884714d525e6130823d16c229f4571897894fb0c1c4ce4a6594a2297417b8abf14b12436173890d14ca4a6a4dbca6505ce26da532c3b314c926664cc8a5694ef0c1c5004a67860e2722532c2e71a052666183899890cf073c4334a4f86ca23ec317807e94430ca47448a19835e1aea50bc5d30c6e198c39381cf03a201fc8008ff4942b0bdc57183f515c23ac457d49e585fe0c1c4f28ae313c5283e28e8a8e93fb476417b49f98a36034223cc4790c9639fc8d9483d83660342111d0ab044620f2124c1bf05ba02ec12449f3a1560bca4f7d0ab10dd26fe2dd9238899f29fc48f84cf14e5129e33384a72531269e32684b505c121fe2ca887e932719340658026931f172c2dd8f4e93073b5c74c826292ff02e491249718c9a3ce4170495d92fe0f244b147c78f8e16f23b9c7730fd9046608c82f492b707b47f549598a9e217a4abc75f100924ee4c98a0f24c2270a25bc4b709a62e9a42fc5d9079210dc42f45658792159248dc91b140e119c504491da0620b5209ec4e3027915961e3856524c1244e96391fd24c1228e23084c1240916162a688a30b0905560aa84d31225246e2318461142d244e2658a18921b45b4484822e92172ef451e81c316f508a61148a7f14ee1304539490990320ca20b7c16f261d11d623a91b2920f0efc1c2845c920b13945ab48fd8dc63afc8b248e38a961622237c46f080d235e58d84c3099a2d720e3c63d0c822cd20dec1bd11ae071c51a48d792b606f44fe4299869e470c14c48b191ae245244cc899116233ca2b3d0610acd06fe9818260837b06fc0de8b7691af260c0e1895a9197134447448bb9b1e2ccc68e48999132059c0b08d6882f3387c6e08e151c7a363c0bc8d5e916322c467d48b99c0e05946cd486f90de344c68282371bc921be6fc8a211bbd219e0e885ea9077035c76c48198176032c0ea400d807a00ec00647f181ba07323eeca6d079229f23e5c5191802151c578886e88a3142c45c84510f962bc446547cb88a20f523d4d0730fe21f82222c2450889102e261840a8f1b17343c6879b812e024c132478d8b9a192c2918525243e1be497a80d08e5b11b42f347038b6e257237bc5d3221d19b6282925a84ef40bc93c902504ee48fa2d6c62d06fd16666208ad9098e2b72237c429076d0c7e0cb930e828311bc5d4413d8a12021c82e86f706c2112c7f3847115e2151c7878e83081101de09e831f027a01dc268814116ce0c145084141828201dc269813d0b3216b426e834b0a121e3492d89130f960c1451c45ad91c628c22ccc13d16ea1e3428484dd16fa496c1a587cb16f1050603b84cb027a1f745b7413d8b3204f40a0459980ee134c265813d0b3216b428b8305139116b6265830513891666591851716490dae48384c31211055648584c7121104f609e807709a2460c2cc807709961904284836b0cae1e943b8815524b6174c468866d06062954577926115e5055632086570f3e1d942d684dd06961b6c0aa45ad860628521b5c59900ee132c2d6836a8cdb16ec82f45ad8a12496c4c0436b8b3201dc265864113020dac55c459980ee134c8c54537860a47b2246d1eb13e511ce49484cd125d0dae45d9090863f1f744ac4077863e01dc47189f8863f01dc3ee414192760c0c4904077828201dc4b8414180ee26fc544407780ee04f615e814080ef0c7c09e80770ba6190432a87a50cea1dc4174836b051a498418285fb0bae11cc2db86d913ce38dc2cc838f0b5911ce18189b4863f04f403b86410caa1e943b8831f0c8219543d287710f3e1cec4c7926113de04c417485b703b2361c4c0848d0f350c7e4c7926111a2)) (q (ReplayFast.packedGroup 6 0x16442eb88131552162c32d84d30bf9162e3d286e70b151f1e24c806f11ee175c530831f0a36145c29885f904020bfc8fd830713c61fd43b2d2ad101917e62fc863f102d17e632b879f0f4a209c3ba858b0cea222c17b449980de0c7c0ba84990bba21542c8ca6111ee4c2483482b120ae22dc3e982450036207c5108329205a03c4133865d0b224a6468345dd8932298447b851b10aa14c698490691712006a24ccacf136624c43758b030a2e144c57682f7243a2be2037c31f00de12642988b970c82195c3d289990cea0c1c4cf89910daa0b5426385d71fee2652298ca5d14ae292c52884370c8214c224cc5dd0bf2179418f806f0932177410085f90c8223a22eec5f910de190418f806f093217e432b858b05ee1e9433a8827155227ac14582d50bae1774898909106961d9433386610c56192448684948ecb05d432b87a50cea162c554882705aa27ac2eb828b0cce098413386491ffe20422eec5dd0b1517e618f806f0932212c10091fb060e235c3e389c9139e27344e091a70c921d942fc47c7860e19049638f890f4a153433a8a31147e1f1c50148d7948a42fc4e8484b863e01bc24c82f70a9a204c4258a931516235c30a863b141e199c54885d72411235e21b85318cae237c3d287a7051619d43af832905aa06dc298484b8c82244c848884b17462b4242fc19d0a4d212e96387a70ebe1e9433a879f0eea244c2a689231096175c333864912f2235c5774813961226e43758936893305d424c8307145a28e44ff89cb14764b1c48987a5127628da3e3c649123917e63c4891c89332c3c5818a95159e10dc32092c711be1e943d3828b0cea1d7c16a85d71fee0ca457684c720cd01be03785f90932250a2fcc8130f8d01be03784990bf2080442f88e98cae1e7c3b287ed155d217e32085e48bf30c7c037885f0bae126417b8517151e195c848879f0f4a209c3ba867524f217e41f1858a90df2a1c18089a290bf12648ba813b0f8d20365c480d080df05d4037849910a91f1e28c851b0fa613b224cc4ed2456146c28c87d280df2a5456792c70f3e1d3c28b851315da2be4233806f09d10c7e3bf831f14c22dac50c8860863f1e5c3bf893d063e250c24c431f8f2e1dfc49e8fff047a23a4406885f04020c7c2eb8773155d0c7e0ba8ebd21661dfc81a80ef089e251c3cb8f4d127a0a7c2e787c710de218473e9207063d217e40687970efe24f442f480d82ea1e5c3bf829f1292173c40685d70bd20bdc43c87a50cae47cc923480d8b9e0a7c3bf90b31ffe1e5c4a3893d206a03bc2278aa9102e131c4064949927a42ea4a3d0b3128e219c884494788aa40d24a1c30705fe263249ec24510c206bc6fd86ba9277192433a891c9247192c5cc48f3898629d2474c29f0f2e1dfc7a68fff1a0d235e263880485a71d9416948cb97ca326411c8c68917b28444ce834f04024ac245ac307228d217e0ba885585fe0c1c4f04811a1562152406c60f0c1a16e41d689ee8cef0c044da45dd88262aa22c5c9a906022a82169c2d30ad2046c2c545dba60a0dda2c5c34b0b1513b6173832482eb250c0ba448f92fe006a16dc14f05b5088e1118b1e8143036c0504155a45e0c1c0aa42498562070632689f312d506e602b824882eb05d40dc81c113aa11de32682cfa0d2091401341c182ea18dc0dc847716d608ac4ea864d0562415c81c84f712d505d64a18175037223dc53081c11dda24242f94175949e250c2ed81b911ee145c28982cf0bae25bc4b3896d091e25442a7920909da05d448d45db949e174c4f385dd052e0a7c2ed81b88bbb177429e83288bbb263c31b85d30bba098413391dd13ce08f48be8fff10de196c3cf873b14c6279450a45dd8ba6099c50b83288bb7193401341f9856607e22a4d27d263a0b5a247c8e91196130c4af438592ae1e9a18fc2ff11ad0be629085ea837306e403b81c1854626fc80e877e837306e445e8385037207048d88ae4838306e417c81c10c8218dc2e991dd16d22bfc231831f1d5e195218fc4d1126d0be60dc81c1060e29144dc82a90c6e174c8ee8a2908c6446c4f38a40838306e41c2863703820c1c17b8a5d161213344138e570ba61e943b889e7162a25a42eb86630cce143c31688b4838319040dc8a451372267c32b82a90f4a1dc44a18a4112d2446c2eb84611fee28720dcc1b903820be41838a8b05ee0c1c31b85d323ba2a441e48943238e2a5a17cc9cf138218dc2e991dd138e0f244a191c7139907060dc83850382219454641c185f206e41838a9305ee2a2c266865b0f4a19d43cf87750ba6070444389e7152d0be60dc89cf1382272426684370cb61e942e986750dc6279c4e641b983720c1c1c282f90c82123a17cc1b90c82195c18387a50ee20c7c0dc86410cae1e7c18382f90e9e0e1431b8549133a174c8ee8517132e246c3ea45498372190418382f90c6e15242e991dd144e3c6448845498372190432b879f060e0be43d287710e9e0e1493089430a2e144c48d87d514490be632081b905f20c1c1c2848f8cae1e943b88a11128624ea17cc1b90c82195c18387a50ee20be418fc991140649844a18a0085f3190432b87a70ebe0be442f899885f306e43208657060e1e9c3af87a50ee20c7c930894305f10c7e42f8a3085f3217c51741b98c8223cc17c81b9135226c421b84cd1d4506e617b80770636) (ReplayFast.packedGroup 6 0x449a3c6c3e9062f1a4439b868b0e163c0c197842308760d5c2c185f5062d16462c886d88edb018402d830e8ed7024c04c840c8ed3131c8134763860e274a3a6c5d1232d1d0654e8303164d021e27180868deb28d41838b0a8dc310541f18ed48d9f023c86542a580823cf497180dd1b8d032e06582a48cd733e45f9866b0e8205a467a466b97e62554675434186823f82152c0b90549033e0678f5e84bf3d348b6825e81ef03dc15246198ba2397a305c06500d6345a2a4c64d0a91181e74b832a8c0b022c96945e5812e456447c436f8b620dbc47d41f9848e07e22e1c36906ba170c15d45c78ba60c3a0c1c183064d0b6e2ab86530f920b6c01b45c3829e110c401822a8b63174c2ac82090afd0dbe317836f0b61110e3298442844b088411285b7071218dc93687f30b420aea2b4c54f241114de32a87a50cea23f2246c5790af601840d8421583ce0852239c6070b79119628b82ae88870ad494e441394c2149a205c9bb15660c1c4f444018d76098a1a8cb0b21822b9a1a7c64d109d0d368568494858f42940df42af8c9a128a13bd2f3004909662ea825900f5085694690a70c1d080e1d083a31c6d071e23984d109a62b720c8c035233504660fd821481630f8c2e340a39cc61ed200cc07700fa1b2c0e38191055e028c00c854d10ca19047c48c5880330bb42a6807d07c2046432082a90cae3994848879f0f3a080c0ff834d0eea1e5437a902f08c61194163801904ee1b8439183cf0162107479285c28233153418389c9099a102c89540a380fa17540c882af038e0d3c32081190cae028c3d28ae506be17642eb917515c104663208ebd02e607ec3f687630ed21db43d281190ca905ce3cb893d0efd028e2ea854d0cae39943cf87a503f61cec3a780a306a2100420985d70cce3fdc316862105ea198c47381730a0e065c849906315d1104e32b879f0eea1e94915854d06be170c43c823d053a0a5c1798881054e23cc579440196120d7c2eb85d90cce192458243518cae1e9433a89b113720d7c1a885d913690d3e2ea854d19c6196c3d2912b03f6028c54d835f0bae17644fb8666855f064403e851324560b64677851b0a322032124d22b1fa2188441486668323071c0c88249060e19042a682ff1f1226320c8c401049219041578aa922620c0432b879f0e761d3c4738191032e424c8318aa70a3a205a157c1c7049219042a689a513560d3c15786570f3e1e54231851d135d100620083070802071c2a685e505fe44cc32082a911e6145c4ed440b8402262a200c401049244c432086570f3e1cec28b85fd219e205a200c1c70a9a145c1a7ca8f134a268c4d589ad055e23ca0e3c07d0baa3f9c17b8aaf069e071c1838a311422273c52284cd0c82196c3cf87a50f3a1cec33a8351147e152c33792ff08c6254c28e8a2686a3192433388e70bae06dc30c85fa838f0d3c03e8ebd038e1e7c39d8307147e47ec97f81fb0f1a254a1a7c07d0baa142c331903b0c4e190432b83070f3e1d3c289851705ea289c48d9264838f196c32b8ebd038d0b4e2ea82d30f49028e2ea829f0f2e1dfc43c82450146175c81a88cf08861004302862710c2182c17a43058baa0b4e14f88790bae113481a42498bca21ba08ccb3116861134124407d823201f4169864100f607ec73283070a9a280a169c3071381046603e81191515092681a85d70cd501f603e830700f607ec17b854d0fda39943b186150c822a3c3a6851d0faa2a4210ad26905ed01f6124807d00f607ec16982150c8247ec32b8e650f4a153433a8a3f1462192475e86670d9e291210ac07b03f627248fd89cd0c923af433389cf13a2175c10a87ec85a701ec0fd83050c82195c169879e860b07ec28b89c50c7e42544e7407d80f607ec1a7807d06090d3e32086571cca1e7c2a688bc860b270c20989c880fb270c1a785690ed6145c39f807d138909264d181198c8201ec0fd8b5880f704640ba807b00de05d455c811980de046443941b983720c3a08cc7f900de27541248303060a43342a68119135a18fc205884b0a6e131c905865506a21e7c3d3874f0eea1d7c82b906902e608f479485c71b4e2e0c299411980de092418183050ff2275415881750a2e14dc3e3846d0de6137c82b9069023214748dc824706b61a642af42498ff201bc4ea8249130218fc20590cd0a9a212c24684c7241619541a8879f0f4e1d3c3ba875f20ae41a40b9823d1e52171c6d3852c9097102c8c1863913aa0ac428490390c9a144c82b8b8d12d623dc013881f2531102e31f840a849301bc4ea87f90a2e1234209918308da415c26f851d049246e434c4811897e412a08cc2b122f2046482547f980de01da3fac8b50bf91f1e4d5841313511ede42a90ba8b5b07d42d641418a0a05022c5c2370b1507e62ae81f888e318e491340c788e2031a373c0b51711114e22988688bf316dc58c415380ae054a2c8c3ab1335031602b80c48b17105c3db449985661fe2031c0df00c50c7e173821080df0c7c03784990b1616444a185dd94c223dc326930920d20ac482b88b7048a207c3e98a21205a099c32e9299128214744b5459194ae262437589168b170c7c0ba849900de23dc2eb8a610a36145c2ee8531128617e224cc06f11ee0c7c24c87c70b22162c10085d705fe0c1c554882713ae0b544568aae8b170c7c03788f70f8e))) (q (q (ReplayFast.packedGroup 6 0x724700841703da12b470390431bfa000c6a541ed9a120724055862d0c6612f44ce85e2839312ac25c88b8802302747028011082e257c70040859a121e647a38d4b01da4a22008c49f015618c43168633013a381405e80bb016a31cc6fe80031a9602146e280f10f2234246fb826f0022381c0e481a7035236ec6cd84b91c020c8c3cc867b0e2621dc1f5832d1c06212c0f683e10e450c8e0b588c11afa0ac47f841c99a1200ec6fb808b0156034c35992871a0607ac83c40119bfa02d405e80bb010a37143c88df704de000c6a580f11a1200ec032808b093e02ac06984ab095a38046cd81a900221a74359815d0e3a340c6be83eb03d6042c3f38e02810b37f40db80851a1203cc02a832303920c361d48e068393021468480f31bee0c7413781a30006352c045849f0156027470280b9016a14ac0e4816902c635f46cd84b90da638043e4806b065a176a0e4c08b0f9a20ea042c1a30006352c045849f0156027470280d300ca00ec23a8e070a5605b40e48f750cf61a0435387610d8a09d41868701213a36ec6cd82f11ff5000e04e8e0501a603a407680eb1a1237dc6e2831d034611d470380850392000c25d44758956265470041c98a5605b47b38f748157027470284751c02105c0e48d4b1322381c0048d0901d637140b680ed1bee02ac7ba8f47000637f425dc16d00ca068c4c287308157027470281c91a96264470380091a1203ac6e2816d0a5603b46fb80d30d021b140558dfc88eb22244c88e07001234240e48d4b01d637140b6809d1c0a14ac0768df7121a0a9434086850d8a1cdc3708e0308ea02bc4a887f0896b3f842c983be8393002468489911c0e027470280b9039237fc25a88b902d6410c6be8e01097201ca25ac5a90012310c68441c98b52002468481c918850cee20a8e02839316a405a80bd017607246e28791001234244c88e07013a381405c8c73117205ac6be8073020e12ec25a833b0e3e1c8a2d4c09d1c0a0f842d448db98e6198a0e4c0091a1200ec4c88e07013a38142958f7502da19f434086850d121b1439b87011b7625246ff88db07c20f940e448db813a381406980b911b6027c21c8d7d082a24f24a4c0091a122644703803b1eea1a1439b867d0d120274702852b01720fa46ba86e111b625224a3c9551af9002600489571c0123d61c98e00801303a46a589911c0e027470289a11bfe0024399c3e107ca23d47014009813a381420b80f11b8a03a46a589911c0e02e467487350e663c0c390868911b635f44cd800906ee127c2508946933703a46a580f11b8a236c6be80d30172027c4cd802f831e139c0178dba934303c46e280e91a96027470283e9008e33a439a8f030e1611ac01281711b3612040978d7c932326444cfc3b31c1126464c889891c0205f46e2899d816a02f405d87910a7a3a524ccc49f0f5d1c8e6fb8ddd12f23cb47ef45a987ca380c1f488f51bfd05f66a58d0900760274702841701a606dc2d4899512761a2c35c86c30e461cd44cc8dff02fa10e438083e107ca36ec0e4d0ff1c0505f604e8e0501a614a44bf84e713360f9470184fd1b76063c0cf81c905fa05f24cdc0d30172236c04f87b3129126660cc8e8c932b127c25685351b3526464c480e901d624ec4868dff131b0e9c704490d81da37dc0748d09013a3814700841701a602f405d8041200a3cf42c1867b0d0a1cdc48685f50bee17cc705490d813a381438987af093e03ac6e280ed1bee105c03580d3115e10f4701852902b236ec046890c9277371449d8d08931738044c4c39b1c1126061d58e088b5300ec03a81b7013a381405c8f030cfe1e647ba85e302ce381c6be810700e6127c3d785a91bfd25e66848d0325ca37724b7c3931a1125b6943879292d3027470280d308720f8c444c95f1bfd11d604e8e0501a610e41f08e6d013a3814639815f1c1638242c9888908ea10a24b3c38f1c0d257e1c88e0892b305ac6be4957873e38224a4cd7d127b255470140ef832a3b74801409d81a603bc07a8d4b1a1200ec49e8f3d01f237144a586810d8a24f407c8dc501de352c07d8df701a602746be81951291254618e8dfc813b19f434480f51a1203bc6a5803b01f2371406980b912a202744aac18f1b76042489d495391ba36ea4a8c67d0d1203bc6a580fb1bee380c4a88e01071a401c6ff49518cf603d4684806501de352c04580f91b8a03ec6fb841b1219252e0d18dfc92933dc46fe494780e6366a49ec0f51a1203e46e280b902da178c0b38e071afa12b4039493b8bc6059c2568b8f1af9248e703891d875a3822486c9851bf923f62568d9a8e631cc435f80df0a560734146903291f3308433148f385ce060a474ca5f11cf0c1c4d048df88be14045ca443f8612176421f48d7842622841fa8ae31e39234e3e48f00861301dc5bf8b4906122d7a45ec6371ce522d60c080d1030e4aaa456c23d0ee51dfe2dd8a7105950dfe8be8b6b0b5a29841bf82e1036a07a443086bb0efd222e5218b1690e703747d8486f906600644504347a3760d1a434c59505124282093c9d3024e2cda432c307145521561838a3c909f478c56b484b89fa0f7240bc63d11a647ca406c1c71f9a48ba401c08f1fa51fe627283b68fe70ac44f98940801b003479e41ed8c6a07b408a87e68fab0f8c457833120891f1e035809108363c1a3cec26d0466) (ReplayFast.packedGroup 6 0x2b425f905b249902b61d18e08808b01140b18e0102ae37fc2f3905b073234242368e7d015a37120b4c33106a9058e0228e0707c2120400783611bfe179c82d832f08da1104293819d036606d416b8dbb1b36041425081450d521ac4384874b06a6006426b415b8dfa36ea0abc3fd1fcd04569808798808b0f84240800f075e124c6848dff008201141ca8e01004a1c4434287991e7a352c06f8fe91bed01166ff83af1a1201146e240ad9c0e0f8424080411eea19f438483550662473c701404581ba010400783951e7a380433e87090049003e05680451c0a003c085c53f1b8902b60078dc5015a342408588b9022306b400081d48217011448e8e0481d304c4096810d092902b602280a99c0a02761d88e08808b011404e8ed71a11027604e8045001e371400080a903aa15042858e0705ba2562054c045001e37140d6810b1b36075c0ae83251fd235f204ec001001e3714074810b03a6027405480ad063631cc02280ef0cc63e3c12d8df71a063d044bc410b808a3b5c0078dc5035a366c68488b902ba35f404fc4e302610276639804501de3424070831b013a380420b806b013d03be7398ffe81d3011476b800f1b8a00040ea81ad1b3601146398d0902ba35f473982fa815715240ab40a1834e37f204fc66304ba096c12a8df71a06406c6fa409d808a3b5c0228435001e37146398d09013a027c6be82fb0baa028402b8e8e814322e48e8805705f63e447cc409f9a1205ac4c48e06813b01140078dc518e602746be816b12cd027620282fa810b26046844045800201146ff84b31a1238241d38e07117205ac9658d7c80e3036c98d809e808b352c1f4834b086a01c4042809d001e37140228d0900ca0fa406d808b18e637f47f786910d121cdc76a85290e2e06740d686951b3622e413a815d049e35f42488662813b37f404a8097013248ac6dd8df508120bbc449408580e234246a5809d0e1601c46848d4b010a02761f4868b0f0902166fb8d0907d2011c0458f030cfe1e4c4b68d03047202146be805d025a35f403280ff020e04246cd88b91b760694509839b1c020cbc20b83790f5e0d5c32185510ace238a042c00f1b8a05ac0ae8e071b3602141cd8e00810b0cbc3d78357093e15848b588c680e3352c70483b3073e381c8218e00808b10643e88e0a801f00040078d09008a366c0ad8f3f1af9016e1f4858c808b003c68480011c120ecc70381690f0235f2008ced71a95003e0db807502da24ec7034009849a37da001c7931e5a3fba000c09d1c0a00446e2894b000237fc0048d0903920a94020867d0d12003c6ba8002801f003c6a580111b8a01146dd818d1afa015c74980aa808b00046ff809d002200240e48d09054a19ec38280ab1c0a02e408a818711ba03ba007c0011bfe0274008800903923424152867b0e0a37140558e050172063c0fa8dbb1c0604540c384e711d5001e1ce8e00800720ac6a580ed12a237da000c00f1a120c340078d0901d2352c0798df7015600446e2894b013a381406980b90a56000c0c781f51b76380c27a841501420bb41788001000e44dc6fa40038006003c68480e91a9600446e2894b013a38147b086c70e6e016c02283370672380470183e519d1016e04e8e05000600446e2894b0a56003c68480e91f8e352a022c0e91a9602ac3168633016a31cc02280431bba35f40858756800700446e28003015618c431680b918e6058c0388d9a801f00446e280ab013a381405c8075039204446cd81a100b6381c295817d1c020e4404286810d0a1b1439b8fa503da380c0fa8d4b01da003c1fc928903d601ec48f41f5832a251a0f6c09d1c0a10544b4417d894214d2007c0ab017a003c506810b022a139c6be849b1b75016e0088dc50222366c0d0807503920194055809d1c0a034c1c78e01082e05f4076805b1bee0c4c33f89ed1bea07d40f68091011a380c6dd8115001d07b60f68dfc862701d4055809d1c0a25e404281eb20ed07b603a80111b8a0e3c700817d01da37dc04e8e05082e072403289850cf60e9c0424111800602ac088931c8393004400180ab0c6218b405c8c7300e2178a008c003015618c431680b918e603c468480111bfe07240388d9b1172057429e8d7d092613920e4c0111bfe02f405d80b90d76352c0788d09013a38143998c42802302f405d80b90d76352c0788d09013a38141f48c43002236ec05c80bb017a1aec6a580f11a1202d43c88df7000602ac318862d18e601c46cd81a51bfa09bc04e8e0507d2022c0328a131c1602ac31680b90c6231cc0388d9b00761e1409f86730d163804701867f0852164c4b64011817202ec05e86bb1a96027470283e901e2342400180ab0f0a310c34380110e0a14f44bf815901df139c0f640119c0e0c8c45c400381560274702849f002237fc00180ef1a124b8c33d86850e261a9c38287370f5e380425584b91c0e366c37e8dfd1b764bac08a8d7d0392371418984e709fa07b64758e02839314ac37088dd1c0503be00180111bfe127c04e8e0501a603a407881c91a96371470084ab0972381c6cd852b034203bc6be805103da1a2c35587470dfa13546dd848122d107b604e8fef1c09000e00180f11b8a072470084ab0972381c0b18d9a839300446ff80e91a96011c04e8e0507d2127c3d787150e421a244cd4003802237fc04e8e051a12)) (q (ReplayFast.packedGroup 6 0x3c703810d1f5e096c6844017800210840128d7d0d723e8c00b8df70f76178200bc0251afa040c0cf86b902f6139c00087ef00be382c00780e3039604547038017072a380200bc19f011a01ac20f8016822b14a47348dff004a35f40818421001e031c7d7869f0e26149c745849f1c02107c7e4405f801e0a0c6fb805f1bf904360128d7d033e12c470280dd037637fc73484e70935031e0cf80251afa040c6cd80c71a12037467681bb0d7237fc0bd810b89ce39a2063c0251b3635f4081800f074a37fc7d7869f0d4e4b1404fc3991c01017e0718f7080a300946be800f036a06bc0d98d9b1b8a36ec0c684fe805f4b8c7a886e0804b009404f805f1bfe01446cd8107005e38140be810b025e342416b80c68217142426e91190a8d00be0178e01015b0e5c7044051805e380402f8dff004a14a4007800100a204246dd819d1a1201040568e05072e05a434086c5089614fc16e8dc50e02352a056c19d1a1201440848dbb005e380402f8dff001e31cc13b92e3083219ec70586a70b3a127c37e4051815a36ec085810d1a120144096410d9b8a017c6ff809f1c0e0094294800f010a1a0436287011f2e352a085c05f1bfe027c012800118e606bc29f85391c0a05f47908d0905ae09dc6a5841905ba382c7c7801b24ae0d340a940c7a4ae352a056c05f013e009440f8137026102160208f74805f017c04f8e07004a14a4007802f0902142424a810d010a366c25090db0e8a1c4c35383eb0dfa254c7014085804a00bc284805f013e125408684dd263900be0178001004a027c02f837308963cfc1db402f80be37fc007800105ba352c0428e0307ce02b46cd812f1a120c543cc81150cf6127c38291190f6637140da802e815b0214701800105ba352c04f8e07001e128408a818e810b000416e8d4b010a381404f8e07004a14a400780ad1b36128429f8dc5018e4b5c6dd40c791de1c02056c0851c0a017c6ff8025025e342429f81b505ca37140fa810a810b027c703805f1bfe00942948001082e05f406d82770872342439a87811e0611ac6cd405f813e381c00780ad1c020214702875b1a96017c70180c71a12058c08a40c7810a095202fc09f010a38141d28d090eb6352c0568e0100be381c00787990cf61a0435386c50e92031c2408135020e04246cd8dbb09421bf2063c09f1c0e0094294800f21b613546cd849f020e446446e81c8810b02b4700800f0002021439a867f018e380c0ad8d4b0f32063a0adc3f905b902160568e01010a251404f8e07082e10d402f80250a52003c0ce8d0901c20a940ad84391a96380c1f0879906e21a041de86c50e9215d403d84d9093e12846cd884b223207266dd87011b89056e012852901c20a940e48438818f027c7038f0302c60faa042c09f0002056c19c80c71c0640746a583e505ae02120adc4811c02003c0008257130234240ad87350cfe1e646a5836105b9056e070809f1c0e105c0128529054a10e46a583e102b5095e2408e01013e381c20b80250a52003c24f84d50e8a1d1c389873507d6380c288842b07ba28341f08d4b01b610e2056c96f015a0e3470240ad84ae352c16b83e101590b5e0078c4284af003c3ad8e050726342407082a50e6a19fc8d48f451bba095c1c89288854b1d6c702800105ba009429480e10341027e04f802484ef0094294800f02fa4b8c7a88ed484bb0e9468441a187c20fe419d8438828b068427f84a1028a1afa12dc3a51bfd09561d28e04821736ec0128529001e3a343cc8e050d021b14380810a849f1e6406a8fda83db16641a84163893e058a0b4cd09001e020c3cc816883d710cc06841c987ca352a0a2c7130d4e0ddc00a814482fb00041f0817c82d3352c944825714d100960128130808b1f1c86a82690bbe40b47054025804a381c0228e051c1205a40e48dff20b607b4700816303d507b6007839f1a124b8c342873703da1b8470184291cda164c1f08e0b08323b520f5c0250392416c6ff81691c12381c0228e050902003c0f58e01073e342497186810e9213540f6c52b1b8a10bc73d41eb839237fc0128e07008a3814240800f06e61ebc1db87190e9213542958dc503a706bc8d141c982d238240128e07008a3814240800f06c20d6c1d583911a1238040ad8d4b05f63714295816312ed056e00787990d021a14362873702b612846cd91191b8a14ac3808ce91b760f944258e0282b7003c3cc86810e9219ec353811509aa380c2958dc52232212c0ad8d9a82d301140128e0902d238047e6849f1c0e3814240800f00020b746a581c91bfe0eac6848f550e9213542958dc5035e07520e4c7af008e0fa413b41699f9a3814240800f00020e7c1c88d091bfe416c02092e31cda0b7433e8e0310c61c240b4416389422e3c6cd40ad87ca058a012c0451c0a120400084931bfe02b41f08025031f3cfc6844025801e0104971867d0e1200944c540ad892637fc0228e050902003c4c48e01065e063c0ce8d09008202b4971419d80023cfa0c7c4931bfe00040bec3e905ba352a0b1c8371c05055e97183e3066202b687c867c808b02b40ab8e0302c6247482d8e071bfe0114007817d031e352c1f38961098e258a0c7c04500020b720bed22112e9058e6ff83310902003c24f91791036352c02383e706aa1c1c38887130d0a0fac3cc8e01073234220abc923008a) (ReplayFast.packedGroup 6 0x1a5a006c0171c0a00247018e01083600346844017800e371429f80071b8a0444000400d800e37140048e03004a35f4007803d01c200bc79e8dff0d0a1cdc21c83e107ca1c9c6a5400b893e001c6e28001035a02aa000ce01000e37140008d9b001612847ca8e068017366c0048e031c020fac0128d7d001e1c642cb8114800f00247018007083610547008e0500160e346ff400b801a00247018007082a381420e8e0b1c0e00946be800b1a1200f47ba867d0e1219ec36e8001090e0cc41aa83e107ce0f141e18d4b0936024c6dd81b30036052c6fa8df720da47bc6ee400b8012380c003841b1c02105402840079bfa068c0068e070012380c04880251afa001c684803d01ba3dd402a867d04de09d43448df7002e09346a54007813a00946be80071c1600046fe80450016008c13a801b036636ec0c68103036a366c0d1800d1c0e003c702852b06ea051447a8dfe8017003470380091c0600946be8067001601ac6cd8e01008638141c98dff090e0f8c025404380d6027a011c0071c1610cc6fe81a3001a381c0048e03012200946be800f00023c1c34a87610e161a2435f80171a96024c0278023031a029c6dd83e1036603441418df7063a07342958e0507320e9470081711bfd008e0d180091c0602443b086bf001e3d840544017804a3cd46be40079bfa068c0068e070012380c04880251afa09f400b8dff0046352c02180d7000e097402ac06500a9008e6fe827d0346003470380091c0602440128d7d00463424032803d01ba01567618f748047005c6ff8dfd04fa003470383931c0201ac12a80091c06024400080e50a564b0439b81a12039005e6fe827d0346003470380091c0602440128d7d090e005c684802300ce002c0358d9b1c02012c1f1805187323812025c0091c060cc40128d7d0096003c1aa87070e1a1c1435283cf0256139c0c691b91b75008e0048e03012200347038dfd034609f400b8d090046011607280a8804700247018091034609f400b8d09066200946be848700963c1c385835507c20f9c7ff8d4a802f019406e8ec30109004673389850dd1001e0128d7d032a001a006c9891c02002470180251afa2634008800d093e12b41f580231b3500464c68dff0012380c00785290a763814017899f1a11003648e8dff0012380c4c48e010666106c0078e0501ca0f8c70483b31a124b8c802867b0d0a19fc2c187130e0a1cdc47583d10876139c2fa85d91c1610cc42f8044801300446a580091b8a00946be8195001a001a008c0550856003470280091b8a016c6ff8017004a35f4008849f095612b47008d9b082e3f24011ce87200500460048dc5002e00946be80111c0239b445384e7073a36ec24d8d08802300447ff8d0880230034702841700b637fc197806b0012371407280251afa012c1e0800f25c6401433d87130d6a1ebc32180110a5205646dd808d0206067c0c687ad02f63e8c3348e5108ce0aac2a98eaa8023003c0068e0500b637fc97186810d8a105c03580091b8a039404c80251afa000402880d104d200441ed8dba802302340cf818d10e5003648e80168013005c48e80171c0a262c007805b1bfe004468492e30cfe0384032805f001a352c0578d9b004606b46dd808d0142105c04c80011e0e09a4068842d1c16200c13880091be902be20b801700be003c02d8dff00223424971867f01c20194000853d02b207c46dd8269011a0694783405f80b637fc007805f0cf64b8c0088d0880bf127c02d8dff002e1c4c3d784ab1c010046008800d80b637fc00b80251afa017c24f800d015e38041d78e05000e036c1f487af082e064c7818dbb0e6a3d940bb40af801a0e7400b400d80be026c00b8d0901aa12ac684849f00b637fc00b80251afa003c700800d0cf61c4c3538fc9015e4a5447e405f804a005c02d8d7d00be36ec0c98007075e038a02fc17f002d016e4c680168047043c46340178046005c02a8d4a8047016c011924a80b7005c6a58001014d01561fd85d511b5005e70380251afa003c02180551b8a035c0ca80070842005c6dd84fd1cd237fc24382e51b3604044618fc30a520f840ac864b121d005e02a8dc5004a35f40ca80071c0e040c0cf80c7036a005c35184a900be37fc3608e690d6e21d200bc6c3002d015670380251afa003c02d8d0901aa1e6402a8dbb032606ec0868007021637fa02ac05b1a12003c70381291c021e6434087490cfa1c2433d8713004a35f427e80551cd239f46ff849f090e0cbc7e4915f09ae0d6420f88168253016c68481291ec636ea094c33f004a35f40c9812e80b7027402ac0251afa066c0034015a6023cf2003ce05004a35f40218007002a01540078e7707523714703852b12963f1a00acd09001e1eaa003ce051bfe35d434586a31e06003c7468d09004a35f402181371c0e0054242805b0252001c6ba868b0e163c0c34383e9011601ac19787af08460d5c334864303fe0ab4784405b804a35f408081031b3636ec2578d9d1332380200acd750d161a8c06d804300b6005409541379aea1a2c35180db090e3ebc00a805a825f00946be8043001e1e6412783e11cda212c0974071882e0fa4038412f9b76139c0864115a5d637f2086c0251afa064c081867b0d6a02840bd40e3804a35f46dd81931a1203540078dff1d1a06ec4918e0480bf00946be818d0206)))) (q (q (q (ReplayFast.packedGroup 6 0x45b4192404f81aa41f4569404b85d60aba022c045009e0f8406b4045808a24c40258938808b011449b85bb008a24dc75e89330b96036c175924f16b6017c02840db8f8a011449b8ebd12660394165829f16d62faa022c0451271014648b80511241011606d80dd1252011428b892b15861184892879f0e7612241a588c4808b036c49380dd1266145c494892b1586011206dc0db038e249c36a892e81b7038c06d40d79272012c06b893080970064077804b0bf903be077893301e61f1428d8a610ec9012e17b80ef12663af402588f720d2175c11e877303f61772079c9390032253c175846481df24e48f987a50cea1e7c3ba82f70a9a18f473281fb030a03bc4238ae3110e0a2c11e8f9b124d03be027807a81cb24842c18939003224c40ba916700a2245a071c9270ba624bc47f82f70b1e038c16a81990f1605bc3d081c723e64aec49940e3925e163c16a87890f161cac3d090290cb60f240e3866d1259037606d81750c6e14247da84dc81b71f141b2836f125618fc493892f245e1a4a06bc9270ba246ec1b189330c7a035c06d853705ed036e49391bb126618f406b86550f3e1dd439d85610f861efc283850d125a24a447f84631d623c9c092811d0aa21e542fa82f711ae0f1c1e681e52479035e06b84bf06c646ec2e8922f0a16112c0ed8ed708dd035e7e68517038d031e48a8307127102f64ae898681630c1c51340ab8b7602aa057c2b112d502ae05585cb0a36146437c860d0c22116c2f540ab8156218491589d4815b049c54e40ab8b9614e482840a98ca648ca050c0772329027e0fd8772813b07440e792ad0a320342042c121023e2a3203ec813013a021431b861916d201f4572809d15fe118c28b84e915e61d4426191ac813b021404e8b090a06440a04ec09d05ee01f45728ad5010a13342e9865b0f3e1e9c39d87750ebe027c558851d15e611849868e9d06961b6458a854f22360a9c4dc819705e614cc11e80b0813f0bb4413409d8a0e22f4042c08515e601f457284c3224a1e7c39d8937219e26e2042c0850a2e2c22042c9fb0a522c3c00c80850bba209a042c07d15ca133408c8b0e80fb21b431c86cb010a2c2403d81fb013a2c3c03e91fb162a209c32882b120d206448b582f703d200dc2a6847d0fd20174895881115e50276365808511a22c548f9879f0eea18f458482f70a9e1bdc57f8b690ed217042c78af2810b021428b8c0e810b02142898afe810b1b2c28b8af308ce02148d68750810b139c5b484e880cf142488140578a9a13e2027c04f126d015602b81090259013e02a88f70bd224cc2eb89390c7a015417b854f1272013c32b87a50ee2162410782eb00bf0d3c4a7404f809e015426489330c7a0bdc32b87a50b760c14498404f809e0cf202ac04f09da015202dc2170001015603b893880a3085c1738000809f0a7c025c2bd124901163da879f0f4a1cec3ba86751d3a221c17b404395ba0c1c5054031853e173c530864d16d621840d7837f080100be2ec828d0f0d008e272814d19b9005e11786490e49003e00b800f0046008401a88d28047003c00b84430012082c16d87fc801f005c00082c1000e127c04a80970112024c04c8d571a36383c7198dbf01aa09cc0119289001e00bc6d58e39034a041446a40239ee61e4a007c007002e08840118001251200bc25c800e805f026471980931aae030c0608017044217cc7fe8db9261238d41f2884505fe224a011c0991c66024c6ab80c3012e2094476928922b23bb47fe88bf07ca38d200bc007002e160c1c4860b0046025404b80930132355c68d8e0f1c6638bc6df80d521aa106c7818e27004b069c99740238c6e005c2aa800903ce1c0c94287fc802f00248b390a10182079c2e18fb70012459c85080c103ce082c16d4009802e00248f885590b964784003852316b629a468385250f36184c17540178012172c2248175105a005c22c844e802f1844150844e80171f843924009889205d4003924f21ba4a9c2e9834b06d215544458b1f001206fc04d823d049a341c5418a8514da48c43bd872f07da0fbc3ee84370a2229fa004c5d3254e155431492d504ca09fc01340078016001c04b80930ba60992003c007002e0ea41d28009096602ec05e82e7044a17cc47b401780164372003c00b000e005c2be897d0c5215649468666802f3b5c00584b301e64b52003ced70012002c22481750442001c25990dc800f222c05d80bd01ea03cc2f9929b000e29b41c9883710c50026005844902ea18dc4df91f123c22eac1c98369075218bc3148d1500121f7c94f81070d420b9c73a80f311424a6c4c784cf1b09002600585cb00560022005c00b00a639d405a87df0ff9002e31b800b072615c41d48478802b00ac01885a0800f001c007c7b91c71002e0a3800b088600cc11080531dae39d405e80f50ba60f5c1ec80531cea3a647bf814701ea0cac006ced700ee222c003886314da085c597400b806600ac0a3805305ce194c0a787c905c100262c0857b06d212cc05a87de8003000444480251afa002c7038487001e001c68480091c06000401e8157015a3812005c9890001001e4ab80018016000470080071b8a002470180251afa003c00b8e05001a39e4684803d01c20052006c0171c0a002c70080091c0631cc294800d0046352c06d83e51cdd008e7ff80ef0806) (ReplayFast.packedGroup 6 0x2ce20a843c814b465400e807680bf465400c8918801b02e45d6805f00ba137c82d8fcd003a08640968107014a0f7417484dd03ae137c82d8fcd017a04248b382e91f9a0032052c05f175a137c02e812d020e086405c801d05d213740eb905b1f9a0e2c05280b301ea3d7205cc0b922f20074173860681732eb402f8fa9003a042426e84df1f9a3a6407d829f053a02e42de856d08e103ee5d684df20b6017c74c805d003a13747e681d705d2086409683d3020e02f605980a585d2075c03b80bd00f2374202fc01d021245e43308fcd175a02945c582651ca6137402f84df20b608641ee8b8b00f600dc08180fb1e7d017e0528fcd003a04245d684dd09be0a7c14e82dd00be16f479f80b9920e0eea02fc5b100be171a052d1790cc23f345d6801d0212137c13082671ca63ffc16e82fb01721b4c173812e806f0b8c445886314da016c597401d803a18e40528197006e194c236882e806f2eb402e86f308d2137c2368af70d3100767e68197014a194c2368639003a1bcc01b926f021e19840c94037803a065c05284690de5007626f846d0d32053c7e680a50ca618e48398729006e00743d486ff2372125c82b8661022900760cb801d0182030c8628186806f49bc5d6866106ce1e6c01b41998ca6053c1704115822a06e20cbc46d06ca23ec00341938abe256c08ac021058d02960528115056a0acc15884df175a064c09640a5822a0ad415982b1014a04b48974115822a0acc15a8aa506ca0acc15a8115031f04b40c7926e832b0ac43db9269155d045615982b1014a018408a40a588da1754052829100ba0c3a0c9c46d092e19843b6904b1f5206e20c7c661041a1e6a0c3c4df08da23dc2f98e8f0d31045603d840a821f0d6c5d6410380f6075c1758079000237346e18cfd1ba2351c11a83e714d903a64508d7280f306f4458401593be4622004c2f705fe22aa003c009000e21049848839060603a2004c0070186030447b8009216617ca004c6370b6e088400a800f05920452003c0790012001c4df897d0c9a009c28e87cf1326043a03cc009000e26fc4be82eb00fe174c1118078800f040c31885590aaa15bc2b680070c9a113c5ad82a32465001e081856d0aae1554318800911ee2db48a884ad000e0eea081c20b001218dc08190f307020d2415885250ba603744ea904f11ee4574087ca610c6e1f4c2e98263065203ac73541038c6e4a1432687c9020600da004c18706c600240ba919480130024151844e80130da41ae87c9030e193431b80090b6e15ac31a88f714c2043c14485f2830f0da41ae87c90ca618dc2bb85750ae21234081c63503ce043a00ac6530c6e0e2408185b7237600541ae8369023a001c74282bb248202d475e845c82d312fc0a683890c9e061c0b482f4831b053429284bf0a3a0ac40c686991cb20bd20c6c2b1029a147427541878c660ae20c2cc150cc506060d781ea82ff1e347f7417d83ce2b7a0bdc1910a8905de18389dc82df25ec556416991821a6a042c901010a270c09189a282c745ac83f415b864a092c1794155860e0bfc4f140e9a6122242043c30700f9019e0ad8087097e0554033813d00f60d0c2848b3b0f6e03a4129835b0fad056e0ad82f7060e24442658a1a82b7021c0aa86cb0c721424331801902b618fc03d825320d220520adc6cb0a9a39940acc1fb00f5055e326905720d206cc2478666810f021c561830706d5021e26884cb15860c1c50340358a82440a019c0330c4200d47e885bc806b00cc3268087006903b611883b6806700cc28580ec8223030401340ed8c4e39ca019c0331cc100d6173886f1b0d00ce28c850b0896146c32e876b022200d407680870a26114c1ea83a70066101a076c5bd195604141754035904203442de8cab05d60b9c47b853d10b500ce28c850b0cba1dac28980bb017203b430783df105200d4019932505d608ac798886e8223142c22585170a261bec578851902ae19743b581590d5a16f441081d10221056676b80f10966076a0abc44b0a321bec28b83411fa216f41da86ac82a7009c19480bb03a903366a780e701b2339200fc0cd003d051614689ea826f0114183890281d303a424e412f8166340c095c7bd008904a65b08a5c803f06ac1fb4015803e0052093c59113cd01a603486ce824b459c12f412186ca0dba08ec55d1269046603e8b1c822b192425341118b9a1142087c633134d0436261854282170b244f9410989be186a082c0b90dcd040e2fc897c80e3011c03840f3807e223c3ce40efa2d6061a071cbbf1689036e00f8427053e21840c088571139010e8c4804316122e4c5858043161246240718b050c7a03bc58180db241a0bdc0e382d30ca903be8c4804316120a7c2e788590d7a20242dd801f119e0b2c223910310c2060442b90bd050e07da071c04309922c22021c2f71616038c581804301b6175447b880d0bae196c1af87a481c7010c31b80e30aaa1944554906901ae415a071cb0b160a010c57191ff1551010e52b8b0b01c62c0c5498913160a16dc5498b0b01c62c0c4898b050ba64aec0718b0316162a4c4898b050aaa174c2bc834b258e1e7c39d81d900862bac2cc8e9c81cb08f417940e380322c2a06ec35d0db1036e58588f70bae01ec0fd8aa920d222b417b40d7903e4bf202fc3650ba6443c2d8857f163e18a40578b9880a3)) (q (ReplayFast.packedGroup 6 0x109c8dd80e3242a38cc86a87190b2e0da41ae8555252e051c68d811d0c6e194415d80ff0fc100962aa85b7016e4a5c0a38e2f023a002c1de8025077102de00585a707121522005c06b0b6e155432885ab22aa02dc113800b071a3eda005c383237620dc462838f0726002a071c5551f6d002e2aa85b70b5618dc1df83690bca002c15d811324fe0544063406b80d633dc074406b81c6155407d85b7023a4a5c71780f51c6e3edc012c5b7028e346c1d085771c6a0094719842d068d009607084170b6e01ac2c190d50e2a1c6478186890b2e043c1588499104602547078e27004a36fa087c5b70aaa18dc328907101fe0aec04987551aad03fe16080ff0226045c93f8dab1b7e361c0d2815d028503d62db800f00cd038e2db800f01d2175c8dd83870706169c07180011c6a019c2b082c11c6e0e3c1ce8e2d1a360f6402080e11c661f5419883e30cb60d5c3d2870f0e2219d47658685190e17ea074c5550b6e45540338e37071e3eda071c39500ce38da057c0ab242604240ab406f80de02bc4328b00816306bc19440af81c602c405780db8b9616ec15191032166233c165924f01b62022057c0e9003219345b584c9053e00c405785cf161900ce019813d026103a60878af881c72bfc1838a28816302c45a78aba816301dc05890690562193475e90ab246502c65b88afe814701dc326851b0562415c47b80af1cb24a6423b406f81c6028c4f8806e8147028c03782ff02ed028e037922b0146023c28b80b10032043c10f80670caa1e7c39d85d302420c1c4cb89c7123628244898489236a2892051c06f0bea03d431682f3024a028c74483288147193400c86490516092c07480a317722d044898bba824b18b417987cf0c9217cc686925281eb17d4677802701ea199c2198cef065206bc42686bb021a049400381d8824b04940779056824b0064087c30714450436121807a81eb48ac67786670866175c145829d0fa6220445b8b390d19038e432806e814729ec4238a7880df01bc8c089ae80df2c0403780450146087c32b85170f3e2ba439d89af219e04f456d40a380861bac4d7406f96022b34022806f0086134c36a406f9602038c022806f03f6214c28b850909c62ba43e584cb15f6028c0908af881c701145668b0115b6134432d87a70ebe038c57488050a2e010a071c1f3021902f60d687d8814f16f42ba83b680ff193402dc64b00fd005e324888b0c9a18a4310862d0c560b8c02d8f4d024a459c00b88e5045a0bcc05d8021014e02f4713843f1c7102f63a685bc815b141c7d040858c9a01fe17380518c92193405e8327064a021408780f5010a1924326805100020c9c19291030a260a2c0db864d0c9218ec31685070a0a01fc056806f0f82056c32c879f0f4a1cec33a882701c623c417f804313d62a2a071caa913d62cac8318b28815b038c59f8b2f169602b459b843720c6130489f407f8516141c324862d00fe085c445806f02b60554324864d0cee05ba03fc5050a0e144c3168129045201fc0ad840b0cb61e9433a8943008627ac528407f8a0e18a403f806f06d20d7452f87e5128503d6042851301ea443c0a486490b7a241207ac0f50c9219340288325064e11cc44a92d8821f0a6c28f879081eb1934087864d02590216324864d00a20c9419380bd01ea073c44a87e3010a16f496c810f025b00645db410f8ec62a72042c0f50c9219341938051021e222c042805b11d1043e07a86490c9a0c9c44a8051006a021403381c4810b00d48818509127e04c40428d8481eb03d419340fb8e9a05d207ace891cf503a631491030ba615fc1b2874d0a1d02f6915813a8123109441e408f8a3623dc5308530811b48ac45a408b8a7240e2044cc1f17920594605407985d604c40eb807901d1015640c8644803f171402a801f017a05640874055803e02f42e2902f0eee1e843b3865b0db612fc033834b0e5a063c05e8089060621242668042803f007c400812d0f3e1dd405e8089063601dc47b85d7219a0244047812e803f04b43cf808901ea02f4044831b00ee007c82b80bd01120c6c03b82b120e2117c3a7808d012213ec27880fa803f02f4044831b00ee1fd402a907105d602f4044831b00ee4a0c8be801e80ab16b4044831b05d6007e044831b011a022c0478dbd1a9a007c02a8dc91afe3b5c0b38d0e825b02f4044831b00ee196c033818f017a001c096418f817a196c28b8066825b1f6c26988e0822b08040944089817a022432b80bd022a0234048808f0c2a1904096883110a223dc2eb818f05ed04b605e863f0c82185408a808d0122023c096887d10f63fdc27885d70ea6220a096c2ff017a18f440080890cb604b40c98517003a06320c9c0bd0c2a04540468091011e227c45488f70bae063e3a984f0825b019c05e4115817a022428e810380ce196a044c1030f3e04b40448775022a217418387fe830f092c8b5830b065102263f580891726061a044c089030f21ac18388068113022482b9069048a21840d5877e825f153c2e4412d8f3e17143ba903d0bae023c9189176822b40bc2e2410f8fda4154817410989ee415a081c7f7060e20fa07dc30310a103d6181885c817b202c1838870814b1654946402d983a304c2fb8c22805728145b181c3170d0036052800d06ce0d94016802b031d0296052801d0c960c7a05ccf3704cd) (ReplayFast.packedGroup 6 0x2ebc18c82d91709021600b80c710860bfc39e87390ef219bc81d8b4b16420394918405f80be001c310829f01160ca203fc05f0c9a005c324888b00aa001c54e8b1105ee01fc08c84550b9e40d414f85d70b0a297a03fc64d002e0bdc02a8b110c92222c00385131602176416c91b7047e2b5a02fc64d002e017c02ac055000e02ac524811880ab01548a0800680ab015403bca4705ed015600385130c962e54324888b0c9a18ec02a8a9d16022b5c2b28a5e80ab153c28980550ec5014632691e7002f006403b40078c9a005c00380768067009c193402f8a96153c5e040178066193400b8ae7005e046402880a1162101462e78a5f0c9a192444580a30c962bd454e854b0c062b5c22684e100020b8c14f903505ee175c2c2402f802e0bdc52f86491116193454e802f00fe2b1a00bc0510c9a005a02ac2a90efa1e543bb876f078e49843ee40178ec6005c473405180a2021402a8ba4810b192444580330c9a192c31d808516962ed41548461178a153c30f873f2322122a042c05100ab193405040178bea01fc00b405190aa014447386491116192c1e591e508c2420a028c64d0ec500ce325814c804f48ac013851303a200cc3338cef030100ce013808f0065009e028800d035e1c5c0138ebd00aa199c056921a80ab34040c14027835e060c40c8e8900a2003402a86e5010a18e4333802705ce016e158929912810156092884c80a300640d781b700a2192c28e880f1142143c881806f00b603ec02a818d02d1016e043817280ab1bd429787590e763ac48f3405189ca06bc028864d11ee128c83490571282104c3ec84f7021616542d382cb0bba074c881817b077501460d788f28033016c02a80510032036c32688f70016216c013405b80a245ea02ac517000d014600c80070a72440a003c00709da015414b80510cce486400c800701b607642f9405580a2001c052884d22f5014602d80078032036c052800700160142003c007003101464c98412806713b4325832100a1006600c80f500aa023453088f71dda193401380331211023600c808c80670064019808d81ea0064018403380aa0064052851b031202343268a6111ee145c0138eed00ce16f40198287017601ec8f787a302f23e5442d405580aa149403381af0c92199c2eb8ebd00320ca432d828b0f4a19d42fd8826811b006407a40558c92199c2f792ad0032029405385f10fa6041404683290826015407880eb001a0e2408681fb1dc245ac0c8906f0a8a0ee41db8869097e06544b840a7a18619e412c879a811b192405a831e80330064291922b0a4a1f4c19480a50c9633bc44080eb021a203c043c0ef25250066052808d1d7a1924053921b0cce055c05885d700322cf4145868d010d023605280ff00f6023408180fb0c5a0bcc0c382f4820748ac14f903510c202c44338102811b1094084829f08b202c40464109884a48ac07d862d024a0bcc28d844481ff029407f844b089a110409280fa81ff019c05280ff0b7a0a7c12480b1020701fc90d40ff8d96029403782cb01f618b431d864d05e6006432a823d0f3e1cec3ba80ff10de3ac207fcb9f173648c45ce40fb99de009a043c0871475015602a8328814f1464956922b020a27e2052c5210a3e1474053851301f6007447b87a50bae029428385d50d9639cc85b814d09ca1f4c0988c1f1e3a21e441940a581f623dc290851f0a3a0294053851300f645ac0c8867921121f4c19481d300aa05042a284e5096a0eda07dc0a7003202943db40f580321eda056c0b10a26481c3328152814b48ac372851d0a260214056866705ce41a415887f31282019c12380a5253218e42728cdc815b021410840a78dee144c053851d09c9029e37b813101ea07ec2898637015a440c07d80a701b63614173801d0c9a04246c7879f0f4e13cc2b686f10ebe18d455487f5054e14b437582bf104e10dc4d440a78dee029c06d8212814f1bdc07d865b0f4a19d43b88f1d01ea440c33080a707ea1bdc07d851d001616dc46640a78bea160c31e854f108e25342ec86e3051608f42c3843504c6260c1b980a725b903ee289851d029902b631b80ac81eb18dc05681748087036c02189d481bb491495088208087010c050c0db014102be3268b8081472a7410b8a5e813b0a8497a4043815e02ac0034035806a155415893090c6e002c07a81b0806f01dc01b4035841207e2005c043003a1e7c2aa82ff0b6e1cec4688fb70696019c005930911363a7444b400b80ce16dc32885d3024e155406e80fb041203d4468804305fe002c31b87e10ffa11ec74082d1022e415c09b88bb113200d4272404391a246ec2da804280fb2a845268145153d010e03e81750c6e19442e9804305624c24834905720e207a408b87e90db1010e04e804301462b2c5648aa106020bf425240a3808616641c2801c813b02ac03e801d0f4a19d48ba85d70bf60a2c31b801f0652430c04e401f8a26028c4ea401d8206007400f40f584160db40ba401f8a2e196c0e38307096d004600f801081d3007c2ad40e3803e11fa05bc01f1309024e00f8cf080d7007c5094025803e1aca007c01f2271002e2db8555254e16dc2aa80b7252e003c717800b00d646ec2c181471a36009421380e306ca080c90a8e3321aa1c7434280e9012623644648d57098a1e62074c5b7016e38bc2c1800b004a))) (q (q (ReplayFast.packedGroup 6 0x25c14286451d82312a009c03f004a00a42c180090c46188401583a3193632e42d792010472037c0098289010203e433d871303e24354669402b807e0194012802900f6160c00483bb005632bc648823901be020433d87131dc64be463b8595198a107c2d280b713b214fc624402b807e160c004832f0116323c0158235191a31c42ca8c9d083e0de438e86851eea31140418057018a304c29f8bcc810709f420f800901d240140d4816b1856304c0838f86805700fc2c18009010619ec3898ee306f200ac20f8c710b2a3272041c00901023dd40418057188a05ac0628c1281170cbc01f85830c4208e406f80810cf61c4c77190d506f612844ec84570056022c046c5950ccd022e31186210b6631ec6148099010f06d42f8407b8b06002466e8be5193233241d1803f0472037c6608081065e19ec3898ee306f2107c66f859518fe00ae0ef8e4e80530094011839717ce31ac66e838d25da0e240148c6b007e002464d80df0472020434186ef0d021d24362865f0cba14a4225802b11f2121c0b5807b09b500ae08d853f0012326c11c8cb9065200ac629408597ba2f7c5e8925917a5015e00480df01aa2fda012c621022210940118009004a013402b8cc317ce326c6358cb901be08e4137808501f214fc22e83e1010219ec33e867f0e261c1434487091fbe301c3c18cd306620d5404384bf072a332c3e3834521aa1ecc0d481a70c861d0a043c65f0cba337424380c511f10216004805719362f9c0118c6b0472037c65c8025009a314c04086830dde3b0203ac00919363b0465c40578c6e16f2015c16d01be18dc31c81a3063a07348c18529099a015c485802b0906158c14c40579d8232ba026c05717ba01345e84025871a0e8c011800917ce326c6358cb91996037c11c803f0026191429f8a6f01020f841ff867d180e1a247ef401397ce00fc0048c9b047209bc32f86370c72197462981a3004a106c669868f06720fc46038b51002623e2012cbe70012326c06f802480470214004865f0c6e18e432e8023072e0e549768be71936337402080df00ea23e480c8c81046e09b43d886830dde41fc0838c39051e059415e407580460e5c1ca8cdd0a2a127c5f3816b00ce031a011c0750cbe1974043808b0776330c0208a1f11f2008c61c808d0143002431b865d03ce0b347a68afc811b002464d80df199618dc31c8c81046e09ec670808d19163df4160886e811b18e405e802f18a6059c06340238012326c06f815d1a2219ec353853b011a0b04551849f0045023604680a122ce3202050c15d0012326c06f8d110cf61a9c0808ff319710236311862124021abc2d7408b80ea002431b86790b7a022c09c82e705d60ca4310862712ca1912045c6370c72058c31b80750b7a160c0458c1918160104173800918260b0416680731821022e31b80750b7a19e41d680090c46188417382eb01160b3419485b301f206b42f8408b8c72189434c8c37185e121c0b5806712e5021e31b8bdf17ce0eb48b58be5010e2f2c0458bc90a2a127c98e408b8c6e18e40b140878c6e18e4250851502c62f2203ac0751942021603080090c6e18e432e819120160dc41ff80b880eb002431b86230c4218e40c88c8d17b2010465585bd072e0eb42c18ca3195201d400085b3046e1ec44fa867b08361c4c652915f093e08a42258a9880eb002464680df0cbe19744348055195a061420f816b200901ce11b826d265a1ec202bc041007e3182004d0370011015602e8c54808b2f6c8028cae805318dc31c81ed045227641008885175d00263108411010e00a431c8131001200bc45040098012197c31c8bc907660ec45628c1e80770b9c01d40298c7204c414586370052083c02a8045025601cc43788330402015a039c045041e0a2c32f865d181a061499282e7059a0c6c02b8c0b007e0c1c87b40558c7204c432f865d00aa30340c2816105ce0b3460540558c6e18e4437815d02ce015462340298052017c063402980ea18e4098800900e600a4272814d18a2059c60f40738c42189c79990ee8053021c32f8639026202142a3839b001206d403982eb005210cc3e940298c6e188c31085b3005216f2042c0870c6e188c3108609075a19ac0da814b22e501ce623865f0cba2f64042816700e60612011c6390045021e31c802f0cbe18e432e8131114223e2042c0851859015e063812b1e2e007201dc65f0c6e18e432e813100ad00260049037052e0a744404009810e18e4004802f0e8100260438029019e1974988808b05c600243108c9f0a3a10449568617188e4cd441a8ca703464c841f98bf900ca000401d827905860e243398c2d194a12b4076408b8052032a043c6210c4e021c1409232810f00a407b8009234a20d48a98583093e18e41c482eb262e30fc6238ca71946105c52d853506fa32846168715029e1a249408f352649002631b80290b7a149498f80290012188490c87d2810b2f640b08c4680ff045408c405f8c7200ba004c627012e026406080c3246a322c66985f319c216fc004405790de061202ac2cd184900be01780358ac20142017c02f0032001c0218017006a0b3c4ea403580a2006400b803513a9014600c8017003a1e7c3ba90cd1232015c4ea402f80322462003c051000e144c02f807f0c9a005c324888b00aa00bc3258b950c5a031c04281231766) (ReplayFast.packedGroup 6 0x45ac2c1805f0cf63b8c97b82eb0001017e31c8081007a04cc992404f80061974004863715fa0774131803f025201142c1802300262f8c5e985f725ee2f9c5f486d70b261c74031403f8006011401180130012197402a8263007e013c5f18bd317b22f545f3826d01ce160c98b82e706360b0445286d70da21c7437682930bee2fa42c98062809f1974004863715fa0774010826322d618e45d0823718fa31bc0278163182205ac0ae8c7f1e7230a2027c26b1902160c31b8639009e31dc971867b0d0a1b7438987370482108c63c859307120e6c6418c7f0bee3fe40af8067174a2f0c4518bb4809f18e41c8868f18f231ec7ad81350e3a017c608403f8006197400486370046015457e81dd0042098c8b580450b06004c31c8c9717ae32146388c8d1742326c0278c9125ce0e9c3478c99192a00fc7ad81350e3a304c02fc6851a21013e2c180090082013c64984230e363b2c15b404f84e6160c00485930736327464c8419007e3cf433d86dd1dc601a479288a50622323a01fc0090c6e18e40b581631825000e0098009007e07a4128900b0072018402e8003192e2f5c5fb8c9118262e847f783e919360c5c6218c9302d60e6c64c4003800600fc0f4900b00ba018401c8251008a008c0098009019a013c11b8c7d17ea31dc6088c811fde0fa4348831718861cdc63c816b1ff2164c1cd8cde809f0024009803f04a203340f4900b00c200e40228be3178e2f747f783e917ce1a4418b873717be3fe42c98be8800700fc128801303d2402c030805d0072011401180090252000c066804f17c62f1c5ee85f71fde0fa45f38be9062e164c5ef404f80be31f4601826d0102013c34186ef2269017e2c185f700be330c63b8cc50b16164c65d405f8b06078433d867d0e261a242118fef180e30242c98bfe8007002464b8bd717ee000c648403f8012015c64d800900ae316c0118c7103be2f5c01f80131742325c02a8129008a160c31c85a3043a081c33d867d0e263b8c364821b1f1a081497d88b30552164c5398c93201e108c3c7864708c20cd476640578046015409480450b06004c004865d00ae017c5f18bd30bee4be45f38be90dae164c38e826700c72f7c86a84231899017e022802300aa04a402b85830026002432e8ba100be31f42fb8c811906164c1338c790b4619ec3898f5b084631ec3478c7680bf011401180550252015c01f8583111e4be202bc5830046004c5e88c5718ce162c2fb8c6318d6164c636405580aa015c5e8823718ad015e11c806c80ab00245eb8c5b046a31c2022c0230026002431b85bd17ce326c66c8c81174209b411b81290bee3384022915d19a6015463580f30b460b0434193150dde0c6c147405584a2301c3c98f2d0ea9011631b85bd0012326c11b8ba10cbe18e432e8c8b03c600ac02f804505823df401e816311f1011652f800919364c5418d82ff0dbd00ae004865d04c1008e004865d004642ac014c261001218dc32e81e715f9008e011802b002618dc2cd85a717ce336467080650bee04a411c8cab18d600a40be80a11986301c65c80451871008e01585830026002431b865d0c4a008c5f38be30b2a2fa42fb811917b2015401483a717a209845f2807f1e9a2f0c166869900cd01565f185f704e22f7c0738bdd08461c6c37783030525008e01580130c6e01940118cc71996165466685f7025208e46518c63005205f40508cbb17fe32c4618804587d206a403540238056160c00980090cba01142ca8cd9077200a41338c6b0d1e00fc011806319a501160158583002618dc02b8073008a331402084230e2a1c7434486851fde008c604817d18d9011620b800900262e8401585830cbe18dc32e85f7023204a411c804518ba32840be8055200a2fe40388184808b0b9c2fb84170c6e0b340228c27185e05f402a900517da302c038c11f00e1011613884170c6e01d462f8045195e05f409f8bfa80eb09c403281a900d6038c074867107c20cb49258cbc80e700245d08cdb197e09c40748ca705ce0b3465a81a91869015e004865d0052099c130868f00ae319c667803f1762008a02bc05718da335401f802300c73db47ad40579e9a09c42fb81290472319462e8671059a317c0d48c268057160c00980090cba326c64b8bd70b3616540708c93193a015c0318bf704c23d3464682cd191e30ac13e81a901d219c40158c9080c7002464d8c9701c2015c32e809b04cd015e0048637005231540be8c91007205fc5fb402b8d1e3252014c06118a900960f7809126ad008e11c82c48027004c01183ad17cd008e00980250b060024311862100460e541d685af1996480464d82890472037c2d1867b0d061c4c37790d519a60264322807518a5008e0098023075a31aa009c0250b06008c00486390052004c62d8bd118d6318c63483a3009a3184197802b0cf61c4c86a915f06f2319424f84a1083e309c636859518ae08dc03982290582112c277402b8012316c06f87b11e7a315c0b28c5d05ce0b346134013804a0024310801317ae2f9c0158233011a2f4a015c01317ce0e8c5ee802500522f7c0048bd700f6160c3118621005616cc5e992f90dae1c7486a915f17c212844ec80991796115c043402b8c420232009c029004a160c004803f0026324c6658cb10472037c040867b0d063b8c37792f918f2165466680631912)) (q (ReplayFast.packedGroup 6 0x2c03c40178016102a00ac00b232900461738032801b01dc005c02f0016005c00c800d0096006a005c0430022005c017800d0016007400c80210029004600c8010803b005c00e87a50cea00bc00c800d00a2002c01186cb003e008417e830300fa2232011c04300a1007e017800d0032005c028800b0d96008400f888c80430ac437b81c0803f005c00e87a50cea00645aa801f05fe2ad455f8ac0803f2d4c55f8b4c8037006401a8aaa8027215458840018002016a008c001003d003e00080d680130004331400780023982001c007101d0006000865d0006014c80581e91305000e32e800904ce3b5c000c0010022004c31380030152003a001c0090002323c0098c7504da2f6c06f802d000617d431b863906360a54376867f0f62168c01e8c5f02c6305a000c62700360bd4001800900020c94002c03105cd0006008851d0006008c7fb85ff0042127c00d8013000a002431380a926420b8c5d08ca7191a30ec0008ca3194a105413781a7007d008e00180090cba184422c80110c6e113c33c861c8023006c00180050c4618840098f6b0012197c31386390cba1894008845908aa113405f82f5005e199c011888b11be175c2ff85ed0bd6140430080af00de0ca401283090ad2213a012c0030022188433385ff1971008e001801108aa02fc22684590c42199c17c92508023008c012800900060ca400985f517e24c5c1758065194e323464f8001188e105411b80108047197c312801b004a140400180090cba183c2198013000a18dc31c81af1cf614f42f683b70d761d7420688670045009600180090cba183c219801b0026001431c8099004217b4290851301a2034c01286bb029a139466b8be518fe32646648cb7180a30f411b826d082e069c30240258012000c32e860f013210cc01085210bda034428980050c7203f434787f8804700ec11d8b908043000c004865d0c1e10cc00d86370c4e0f7c17a8191237a098200dc01b09fa06cc04a80030c424734410401b80260024012802900360154026802117420204342873700450086001802100721884015401b8006008401c80290366188400d802b8bfe199a00dc2510006002432e860f003603f431b916b000a0edc79c800300121974307865f04a2103c0f486230c42004c7b58627257e0b8401380368053008401c83a30cbe18dc31c865d005600a201cc0950006002432e86110c1a116414380908053004c02a834b004208f400180090c7219741d1860f0bae00bc01440258042004c11e80030012197c31b86390cba2f9c012834b0746183c2eb802f00520154015c19104a210342a240298c6e2a0c8e58a80804b000c002801317ce2f8432f86390cba2f740128055010a2fa42ff840717c600bc1f18a6c804b000c0028bdf00122f5c31b8251178e15cc06c8047200e0f9c02e868b062e2f243858be302e20eb45f24021836600ac31382f30cbe18dc312916b103a062a009c6210cce000c02784590c4e0a2400980970049004e004865d0051001600180090cba004c2dc83970c1e00e4002801307362f941cb8be30012197c313863900422f3c2a3852b06522fbc99080a916c900860d780030012197400983970c1e16e4310862700420b8425c82df22a10086002800909da4c82009cbe7000b00149768009000a0e5c64d8005072e004c00180090cba0e5c3068289071a0e5443f8459085e01243fd40139902010400185f503f9003e1718c9e800b000c2fa8009160e0e6c1c88021070200146608cd70082011400980c9001e3342022c0091932000c58385b90bea197410a81fd18fd001600280210702003e28e8e82800b008424f800300122c1c1c8839b008a013c28a8009174218dc31c800f0e6a19fc0028f3d010202240b18054800b000c002804c809f00240018b070b721974307803990d242ac130400f8012000c5d085f500ae0014007805f000617d40048c97115e3252007c0030bea002402740058cba197c2038515001218dc01c8005008215cc6488cbf18ee32f46178c1905f610541368165001e3122011c0030bea002402780091742000c2fa802300bf07f463d88af18f9015e0048ba1009a015c02f8055010219ec7718c3318ca31ec9a98cb280af002402680030bea013e64881fd18ed00860048003160e0e441cd85b91742197430780450c6e18e40108c4f08520644026805501021a1439b804f045200245d0804d00aa02043428737009e000c2fa852900ae017c0598cbe80bf00245d0805501021a1439b80030bea008c45781fd18f9015e61981650255013e00185f51982335c4578cd0808b000c004865d036a12e40228b070c1e0b7c0104045897206d4001865f0c421974312845908aa0e5c06e403f846e024a016c00918ea08dc6474023800617d40048c9717ae032464a402188623eea009c0091195000e0118013001201142c18003007e00845eb8c8518e22e843668ee30cf6002431b86390b46020462d8039007a45ac0998c12804300fc00180450b06008c00980090c6e197402b916b15fa00840ee804f174200b463e826d25ee1b4477186ed0cf60a3c18d805e805b00245d0865d0c6e2bf40ee802122d604a42c1865f0c72018418d8063010200f40998c1111f200b42c585931835018e33d86831dc61bbc97b828f04d631ba030c65d001218dc57e81dd0042) (q (ReplayFast.packedGroup 2 0x34007881f000243a42cf8198800b001423b400d89ee01ba005c08f0bba0054002c00d01b6002c14f85cf000a113430785d7003641bc009809c80370a7c2e78005089a183c859886100360a1c0c0401b81b60a7c2e7879704c601640c887d7002d004e11e809e800b21840a480270009002e00580128033) (ReplayFast.packedGroup 1 0x10d960012000c005000e005c00c800300020b9a002c017002a0044000c2b120ae41a400286510016094c00486671a1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30650 : (runProg 6 (evenMask 217) (s30650,get4 s30650 0) p30650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h86 h90 h95 h100 h111 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4103 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z879,(R Z5007 u78 78),Z879,Z879⟩,⟨Z1965,Z6078,Z1965,Z1965⟩,⟨Z2911,(R Z7590 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R Z164 u36 36),Z4352,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1161 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6442 u52 52),Z2136,Z2136⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R (R Z4736 u76 76) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5395 u90 90) u124 124),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2346 u125 125),(R Z6791 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3613⟩,⟨⟨Z637,(R Z4883 u76 76),Z637,Z637⟩,⟨(R u100 Z1793 100),(R Z5650 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2612,(R Z7130 u28 28),Z2612,Z2612⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4162 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5029 u78 78),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z6162 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R (R Z7734 u28 28) u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4392,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1224 86),(R Z5329 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2198,(R Z6538 u28 28),Z2198,Z2198⟩,Z3413⟩,⟨⟨Z453,(R (R Z4784 u76 76) u90 90),Z453,Z453⟩,⟨Z1649,(R Z5429 u124 124),Z1649,Z1649⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6885,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3663⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4919 u78 78) u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1855 100),(R Z5777 u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2655,(R Z7246 u52 52),Z2655,Z2655⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4264 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R Z5048 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2057 100),Z6298,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3022 57),(R Z7828 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4539 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5347 u90 90),Z1341,Z1341⟩,⟨Z2243,Z6614,Z2243,Z2243⟩,Z3470⟩,⟨⟨Z503,(R Z4804 u76 76),Z503,Z503⟩,⟨(R u65 Z1700 65),Z5482,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R Z6915 u52 52),Z2493,Z2493⟩,Z3716⟩,⟨⟨Z773,(R Z4955 u78 78),Z773,Z773⟩,⟨Z1871,(R (R Z5858 u117 117) u124 124),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7393 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4295 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5097 u84 84),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),Z4651,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1393 u95 95),(R Z5377 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u100 Z2273 100),(R Z6710 u52 52),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3521⟩,⟨⟨Z551,(R Z4852 u76 76),Z551,Z551⟩,⟨(R u100 Z1749 100),(R Z5584 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R Z4973 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨Z2848,(R Z7499 u52 52),Z2848,Z2848⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4114 u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z897 86),(R Z5013 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1972,Z6098,Z1972,Z1972⟩,⟨Z2923,(R (R Z7595 u28 28) u52 52),Z2923,Z2923⟩⟩,⟨⟨Z194,Z4360,Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5314 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6466,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R (R Z4742 u76 76) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z5400 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R Z6808 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3633⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u100 Z1799 100),Z5753,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2635 u52 52),(R Z7156 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4180 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5033 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7742 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4407 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5333 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R Z6554 u28 28),Z2219,Z2219⟩,Z3424⟩,⟨⟨Z461,(R (R Z4789 u76 76) u90 90),Z461,Z461⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5454,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,Z3671⟩,⟨⟨(R u7 Z722 7),(R (R Z4941 u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),(R Z5794 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2660,(R Z7253 u28 28),Z2660,Z2660⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4275 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),(R (R Z5054 u78 78) u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2064,Z6318,Z2064,Z2064⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7844 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4584 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨Z2249,Z6638,Z2249,Z2249⟩,Z3489⟩,⟨⟨Z518,(R (R Z4809 u76 76) u117 117),Z518,Z518⟩,⟨Z1706,(R (R Z5504 u117 117) u124 124),Z1706,Z1706⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,Z3729⟩,⟨⟨Z779,(R Z4959 u78 78),Z779,Z779⟩,⟨Z1879,Z5958,Z1879,Z1879⟩,⟨(R Z2745 u61 61),(R Z7424 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5120 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z6386,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩,⟨⟨(R u71 Z361 71),(R Z4666 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5382 u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6732,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3545⟩,⟨⟨Z559,(R Z4861 u76 76),Z559,Z559⟩,⟨(R u100 Z1754 100),(R Z5615 u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7051 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R (R Z4977 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6026,Z1937,Z1937⟩,⟨(R u127 Z2856 127),(R Z7524 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4127 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R (R Z5017 u78 78) u117 117),Z919,Z919⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨(R Z2930 u128 128),(R Z7671 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4372,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u22 22),(R Z5319 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2175,Z6502,Z2175,Z2175⟩,Z3380⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4747 u76 76) u78 78) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1565,(R (R Z5406 u90 90) u124 124),Z1565,Z1565⟩,⟨(R u111 Z2428 111),(R Z6829 u28 28),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3641⟩,⟨⟨(R u30 Z655 30),(R (R Z4910 u78 78) u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1847 100),(R Z5757 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2644,(R Z7186 u52 52),Z2644,Z2644⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4255 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z5038 u78 78) u117 117),Z969,Z969⟩,⟨(R u71 Z2022 71),Z6206,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z7754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4442,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R Z5337 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,(R Z6574 u95 95),Z2225,Z2225⟩,Z3430⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4793 u76 76) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z5464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6893,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3689⟩,⟨⟨(R u71 Z742 71),(R (R Z4945 u78 78) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1863 100),(R Z5809 u124 124),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2664,(R Z7276 u52 52),Z2664,Z2664⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4283 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1108 86),(R (R Z5077 u84 84) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2070,Z6334,Z2070,Z2070⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z333 71),Z4598,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R Z5368 u90 90),Z1377,Z1377⟩,⟨Z2258,Z6658,Z2258,Z2258⟩,Z3501⟩,⟨⟨(R Z540 u76 76),(R Z4816 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1731,Z5515,Z1731,Z1731⟩,⟨(R u57 Z2521 57),(R Z6993 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3737⟩,⟨⟨Z804,(R Z4963 u78 78),Z804,Z804⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R u126 Z2815 126),(R Z7447 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4307 u90 90) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5150 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6406,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨(R u71 Z365 71),(R Z4702 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1490,(R (R Z5386 u90 90) u117 117),Z1490,Z1490⟩,⟨(R (R Z2321 u47 47) u61 61),Z6744,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3564⟩,⟨⟨(R Z570 u28 28),(R Z4865 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1763,Z5629,Z1763,Z1763⟩,⟨Z2596,Z7069,Z2596,Z2596⟩,Z3789⟩,⟨⟨(R u65 Z851 65),(R Z4983 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨(R u127 Z2869 127),(R Z7530 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4138 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5022 u78 78),Z938,Z938⟩,⟨(R u7 Z1987 7),Z6138,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4386,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1212 86),(R (R Z5323 u90 90) u117 117),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2186,Z6518,Z2186,Z2186⟩,Z3386⟩,⟨⟨Z436,(R (R Z4754 u76 76) u84 84),Z436,Z436⟩,⟨(R Z1579 u63 63),(R (R Z5412 u90 90) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6844 u28 28),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3647⟩,⟨⟨(R u30 Z666 30),(R (R Z4914 u78 78) u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1851 100),(R Z5772 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2648,(R Z7205 u28 28),Z2648,Z2648⟩,Z3840⟩⟩,⟨⟨⟨Z35,(R Z4260 u90 90),Z35,Z35⟩,⟨Z982,(R (R Z5043 u78 78) u117 117),Z982,Z982⟩,⟨(R Z2052 u36 36),(R Z6226 u52 52),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7768 u28 28) u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4458,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5343 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2233 111),(R (R Z6594 u52 52) u95 95),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3445⟩,⟨⟨Z493,(R (R (R Z4797 u76 76) u90 90) u124 124),Z493,Z493⟩,⟨(R u65 Z1692 65),Z5473,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2484 111),Z6897,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3707⟩,⟨⟨Z762,(R (R Z4949 u78 78) u90 90),Z762,Z762⟩,⟨(R u100 Z1867 100),Z5823,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2698 100),Z7293,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1115 86),(R (R Z5083 u84 84) u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u100 Z2075 100),Z6354,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4616 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1389 u95 95),(R Z5373 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2267 u36 36),(R Z6682 u52 52),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3509⟩,⟨⟨Z545,(R (R Z4834 u76 76) u117 117),Z545,Z545⟩,⟨(R Z1736 u36 36),Z5542,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2542 121),Z7017,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩,⟨⟨(R Z809 u76 76),(R Z4969 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1920 u117 117),(R Z5990 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2826,(R Z7472 u52 52),Z2826,Z2826⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z155,Z4330,Z155,Z155⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3339⟩,⟨⟨(R u71 Z369 71),(R (R Z4716 u117 117) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5391 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u111 Z2332 111),Z6760,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3606⟩,⟨⟨Z620,(R Z4871 u76 76),Z620,Z620⟩,⟨(R Z1788 u36 36),(R Z5639 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2607,Z7082,Z2607,Z2607⟩,Z3806⟩,⟨⟨Z859,(R (R Z4987 u78 78) u117 117),Z859,Z859⟩,⟨Z1957,(R Z6062 u28 28),Z1957,Z1957⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7584,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4106 u78 78) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R (R Z5008 u78 78) u117 117),Z884,Z884⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,⟨Z2914,(R Z7591 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R Z165 u36 36),(R Z4355 u117 117),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u71 Z1165 71),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,Z6446,Z2138,Z2138⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u76 76) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2377 126),(R Z6796 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3619⟩,⟨⟨Z644,(R (R Z4887 u76 76) u124 124),Z644,Z644⟩,⟨(R u100 Z1794 100),Z5708,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,(R Z7132 u28 28),Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4163 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z5030 u78 78),Z954,Z954⟩,⟨(R u71 Z2010 71),Z6166,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R (R Z7735 u28 28) u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u86 Z289 86),Z4394,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1228,(R Z5330 u90 90),Z1228,Z1228⟩,⟨Z2204,(R Z6542 u28 28),Z2204,Z2204⟩,Z3415⟩,⟨⟨Z456,(R (R Z4785 u76 76) u90 90),Z456,Z456⟩,⟨(R (R Z1653 u94 94) u95 95),Z5434,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6886,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3665⟩,⟨⟨(R u7 Z713 7),(R (R Z4937 u78 78) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1856 100),(R Z5781 u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2656,(R (R Z7248 u28 28) u95 95),Z2656,Z2656⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4271 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5049 u78 78) u124 124),Z1049,Z1049⟩,⟨Z2059,Z6302,Z2059,Z2059⟩,⟨(R u57 Z3032 57),(R Z7832 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4554,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R (R Z5348 u90 90) u117 117),Z1358,Z1358⟩,⟨Z2245,(R Z6622 u52 52),Z2245,Z2245⟩,Z3471⟩,⟨⟨Z514,(R Z4805 u76 76),Z514,Z514⟩,⟨(R u65 Z1701 65),Z5489,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z6918,Z2495,Z2495⟩,Z3719⟩,⟨⟨Z774,(R Z4956 u78 78),Z774,Z774⟩,⟨Z1873,(R Z5860 u124 124),Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7401 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z3987 u76 76) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4296 u90 90),Z87,Z87⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5112 u84 84),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4654,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5378 u90 90) u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u100 Z2279 100),Z6713,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3522⟩,⟨⟨Z553,(R (R Z4857 u76 76) u124 124),Z553,Z553⟩,⟨(R u100 Z1750 100),(R Z5606 u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2570,Z7039,Z2570,Z2570⟩,Z3775⟩,⟨⟨(R u1 Z823 1),(R Z4974 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨(R Z2849 u63 63),(R Z7512 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4115 u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z909 86),(R Z5014 u78 78),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨(R Z2925 u128 128),(R Z7596 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5316 u90 90),Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6486 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R (R Z4744 u76 76) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,(R (R Z5401 u90 90) u124 124),Z1556,Z1556⟩,⟨(R u126 Z2388 126),Z6814,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3635⟩,⟨⟨Z651,(R (R Z4906 u78 78) u84 84),Z651,Z651⟩,⟨Z1817,Z5754,Z1817,Z1817⟩,⟨Z2640,Z7158,Z2640,Z2640⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5034 u78 78) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6190,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2956 121),(R Z7743 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4408 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5334 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2220 111),(R (R Z6562 u28 28) u52 52),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3425⟩,⟨⟨Z462,(R (R Z4790 u76 76) u90 90),Z462,Z462⟩,⟨(R (R Z1658 u94 94) u128 128),Z5455,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,Z6890,Z2472,Z2472⟩,Z3672⟩,⟨⟨(R u71 Z733 71),(R (R Z4942 u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1860 100),Z5796,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2661,(R (R Z7255 u28 28) u52 52),Z2661,Z2661⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1103 86),(R (R Z5073 u84 84) u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u100 Z2067 100),Z6322,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7848 u52 52),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4590,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R Z5364 u90 90),Z1370,Z1370⟩,⟨Z2252,(R Z6646 u52 52),Z2252,Z2252⟩,Z3495⟩,⟨⟨Z519,(R Z4810 u76 76),Z519,Z519⟩,⟨Z1712,(R Z5506 u124 124),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩,⟨⟨Z780,(R Z4960 u78 78),Z780,Z780⟩,⟨Z1885,Z5962,Z1885,Z1885⟩,⟨(R u126 Z2809 126),(R Z7434 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4303 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5143 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z6394 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3318⟩,⟨⟨(R u71 Z362 71),Z4683,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5383 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6733,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3546⟩,⟨⟨Z561,(R Z4862 u76 76),Z561,Z561⟩,⟨Z1756,Z5617,Z1756,Z1756⟩,⟨Z2589,Z7054,Z2589,Z2589⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R Z4980 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6030,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2859 127),(R Z7525 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4128 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R Z5018 u78 78),Z921,Z921⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7680 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4380,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u22 22),(R Z5320 u90 90),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2177,Z6506,Z2177,Z2177⟩,Z3382⟩,⟨⟨(R u65 Z428 65),(R (R Z4748 u76 76) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,(R (R Z5408 u90 90) u117 117),Z1574,Z1574⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6835,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3642⟩,⟨⟨Z657,(R (R Z4911 u78 78) u84 84),Z657,Z657⟩,⟨(R u100 Z1848 100),(R Z5759 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2645,(R Z7192 u28 28),Z2645,Z2645⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4256 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R Z5039 u78 78),Z971,Z971⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6210,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2963 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4446,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5338 u90 90) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2226 111),(R Z6578 u95 95),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3437⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4794 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6894,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4946 u78 78) u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1864 100),(R (R Z5812 u117 117) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2665,(R Z7281 u52 52),Z2665,Z2665⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1109 86),(R (R Z5078 u84 84) u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2072,(R Z6342 u52 52),Z2072,Z2072⟩,(R u121 Z3060 121)⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨Z1381,(R (R Z5369 u90 90) u117 117),Z1381,Z1381⟩,⟨Z2261,(R Z6666 u52 52),Z2261,Z2261⟩,Z3503⟩,⟨⟨(R Z541 u76 76),(R Z4817 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1733 u36 36),Z5516,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2522 57),(R Z6995 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3738⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4964 u78 78) u124 124),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z7448 u28 28),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4316,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5155 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3328⟩,⟨⟨(R u71 Z366 71),(R Z4704 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5387 u90 90),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2322 111),(R Z6746 u52 52),(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3568⟩,⟨⟨Z599,(R (R Z4866 u76 76) u124 124),Z599,Z599⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨Z2599,(R Z7072 u28 28),Z2599,Z2599⟩,Z3801⟩,⟨⟨(R u65 Z853 65),(R Z4984 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1952,Z6046,Z1952,Z1952⟩,⟨(R Z2874 u117 117),Z7557,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4147 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5025 u78 78) u117 117),Z940,Z940⟩,⟨(R u7 Z1990 7),Z6142,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7716 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4388,Z247,Z247⟩,⟨Z1217,(R Z5324 u90 90),Z1217,Z1217⟩,⟨Z2187,(R Z6526 u52 52),Z2187,Z2187⟩,Z3388⟩,⟨⟨Z440,(R (R Z4755 u76 76) u84 84),Z440,Z440⟩,⟨Z1606,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1606,Z1606⟩,⟨(R u127 (R u111 Z2437 111) 127),(R (R Z6846 u28 28) u52 52),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3649⟩,⟨⟨(R u30 Z669 30),(R (R Z4916 u78 78) u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1852 100),Z5774,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2649,(R Z7217 u28 28),Z2649,Z2649⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4261 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5044 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2053 u36 36),(R Z6254 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,(R (R Z7780 u52 52) u95 95),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4462 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1282 u90 90),(R Z5344 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 Z2234 111),Z6602,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3446⟩,⟨⟨Z496,(R Z4800 u76 76),Z496,Z496⟩,⟨(R u65 Z1694 65),Z5474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2485 111),(R Z6899 u52 52),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3708⟩,⟨⟨Z765,(R (R (R Z4950 u78 78) u90 90) u124 124),Z765,Z765⟩,⟨(R u100 Z1868 100),(R Z5824 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2704 100),(R Z7322 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4290 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1118 86),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2076,Z6358,Z2076,Z2076⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1390 u95 95),(R Z5374 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2268 u36 36),Z6686,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3512⟩,⟨⟨Z547,(R (R Z4836 u76 76) u124 124),Z547,Z547⟩,⟨(R u100 Z1740 100),Z5544,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),(R Z7020 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4970 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1921 u117 117),(R Z5994 u95 95),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2828,(R Z7484 u52 52),Z2828,Z2828⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨Z158,Z4335,Z158,Z158⟩,⟨(R u7 Z1148 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6426,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u71 Z370 71),(R Z4723 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5392 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u111 Z2334 111),(R Z6762 u52 52),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3609⟩,⟨⟨Z621,(R (R Z4872 u76 76) u117 117),Z621,Z621⟩,⟨(R Z1789 u36 36),(R Z5641 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2608,Z7084,Z2608,Z2608⟩,Z3808⟩,⟨⟨Z864,(R Z4988 u78 78),Z864,Z864⟩,⟨Z1959,(R Z6066 u95 95),Z1959,Z1959⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7586 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4084 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4107 u78 78) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u22 22),(R (R Z5010 u78 78) u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨Z2916,(R Z7592 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R Z166 u36 36),(R Z4356 u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u71 Z1167 71),(R (R Z5190 u84 84) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R (R Z4738 u76 76) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5398 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2380 126),Z6802,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨(R Z646 u78 78),(R (R Z4896 u76 76) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u100 Z1796 100),(R Z5723 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2632,(R Z7133 u28 28),Z2632,Z2632⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4172 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5031 u78 78),Z958,Z958⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6174,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2952 121),(R (R Z7737 u28 28) u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u86 Z292 86),Z4400,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1233 u84 84),(R Z5331 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2212 u47 47),(R Z6546 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3417⟩,⟨⟨Z458,(R (R Z4786 u76 76) u90 90),Z458,Z458⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5436,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6887,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3668⟩,⟨⟨(R u7 Z716 7),(R (R Z4938 u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1857 100),(R Z5786 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2657,(R Z7249 u28 28),Z2657,Z2657⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4272 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),(R (R Z5051 u78 78) u117 117),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u100 Z2061 100),Z6306,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3033 57),(R Z7835 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4562,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R Z5349 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,Z6626,Z2246,Z2246⟩,Z3472⟩,⟨⟨Z515,(R Z4806 u76 76),Z515,Z515⟩,⟨(R u65 Z1703 65),(R Z5492 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,Z6932,Z2498,Z2498⟩,Z3725⟩,⟨⟨Z776,(R Z4957 u78 78),Z776,Z776⟩,⟨Z1874,(R (R Z5869 u117 117) u124 124),Z1874,Z1874⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5117 u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u57 Z2093 57),Z6378,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u7 Z343 7),(R Z4658 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5379 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6726,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3524⟩,⟨⟨Z555,(R Z4859 u76 76),Z555,Z555⟩,⟨(R u100 Z1752 100),Z5610,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7043 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u1 Z828 1),(R (R Z4975 u78 78) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z6014,Z1928,Z1928⟩,⟨(R Z2850 u63 63),Z7518,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4125 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5015 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R Z2926 u128 128),Z7623,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4364 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5317 u90 90),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6494 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u65 Z422 65),(R (R Z4745 u76 76) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,(R (R Z5404 u90 90) u117 117),Z1558,Z1558⟩,⟨(R u126 Z2391 126),(R Z6816 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3637⟩,⟨⟨Z653,(R (R Z4907 u78 78) u84 84),Z653,Z653⟩,⟨(R u100 Z1845 100),Z5755,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2642,(R Z7165 u52 52),Z2642,Z2642⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4184 u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5036 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R Z7746 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4414 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R Z5335 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2222 111),(R Z6566 u28 28),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3427⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4791 u76 76) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1659,(R Z5460 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6891 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3675⟩,⟨⟨(R u71 Z736 71),(R (R Z4943 u78 78) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1861 100),(R Z5800 u124 124),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2662,(R Z7258 u95 95),Z2662,Z2662⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4278 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1105 86),(R (R Z5074 u84 84) u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u100 Z2068 100),Z6326,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7851 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4592,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z5365 u90 90),Z1375,Z1375⟩,⟨Z2254,Z6650,Z2254,Z2254⟩,Z3498⟩,⟨⟨Z531,(R (R Z4811 u76 76) u124 124),Z531,Z531⟩,⟨Z1720,Z5510,Z1720,Z1720⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨Z783,(R Z4961 u78 78),Z783,Z783⟩,⟨Z1888,Z5966,Z1888,Z1888⟩,⟨(R u126 Z2812 126),(R Z7445 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4304 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6398,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨(R u71 Z363 71),(R Z4696 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z5384 u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6734,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3547⟩,⟨⟨Z564,(R Z4863 u76 76),Z564,Z564⟩,⟨Z1757,Z5618,Z1757,Z1757⟩,⟨Z2590,Z7055,Z2590,Z2590⟩,Z3784⟩,⟨⟨(R u65 Z847 65),(R Z4981 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6034,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2860 127),(R Z7527 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4131 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R (R Z5019 u78 78) u124 124),Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7683 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4382,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,(R Z5321 u90 90),Z1207,Z1207⟩,⟨Z2183,Z6510,Z2183,Z2183⟩,Z3384⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4749 u76 76) u78 78) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1577 u63 63),(R Z5409 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u111 Z2432 111),(R Z6837 u52 52),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3644⟩,⟨⟨Z663,(R (R Z4912 u78 78) u84 84),Z663,Z663⟩,⟨(R u100 Z1849 100),(R Z5766 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2646,Z7198,Z2646,Z2646⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4258 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R (R Z5040 u78 78) u124 124),Z973,Z973⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7761 u28 28) u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4450,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5341 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2228 111),(R Z6582 u95 95),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3441⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1675 1),Z5468,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u111 Z2481 111),Z6895,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3691⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4947 u78 78) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1865 100),(R Z5814 u124 124),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2693,(R Z7285 u52 52),Z2693,Z2693⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4286 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1112 86),(R (R Z5079 u84 84) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u100 Z2073 100),Z6346,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4611,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,(R Z5370 u90 90),Z1387,Z1387⟩,⟨(R Z2264 u36 36),Z6670,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3505⟩,⟨⟨(R Z543 u76 76),(R Z4821 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1734 u36 36),(R Z5517 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2535 121),(R Z6996 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4966 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1898,Z5982,Z1898,Z1898⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z7449 u28 28),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5158 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z6414 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3335⟩,⟨⟨(R u71 Z367 71),(R Z4711 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5388 u90 90) u124 124),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2323 111),Z6749,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3572⟩,⟨⟨Z609,(R Z4868 u76 76),Z609,Z609⟩,⟨Z1779,(R Z5634 u117 117),Z1779,Z1779⟩,⟨Z2602,Z7078,Z2602,Z2602⟩,Z3803⟩,⟨⟨(R u65 Z854 65),(R Z4985 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z6050,Z1954,Z1954⟩,⟨Z2878,(R Z7568 u28 28),Z2878,Z2878⟩,(R Z4068 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5026 u78 78),Z941,Z941⟩,⟨(R u7 Z1993 7),Z6150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7725 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u22 22),Z4390,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1222 86),(R (R Z5325 u90 90) u124 124),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2188,Z6530,Z2188,Z2188⟩,Z3390⟩,⟨⟨Z447,(R (R Z4761 u76 76) u84 84),Z447,Z447⟩,⟨Z1614,(R (R Z5415 u90 90) u124 124),Z1614,Z1614⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z6879 u52 52),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3651⟩,⟨⟨Z705,(R (R (R Z4917 u78 78) u84 84) u117 117),Z705,Z705⟩,⟨(R u100 Z1853 100),(R Z5775 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2651,Z7220,Z2651,Z2651⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4262 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5045 u78 78) u124 124),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z6278,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3020 57),(R (R Z7792 u52 52) u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4531,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R Z5345 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,Z3447⟩,⟨⟨Z499,(R Z4802 u76 76),Z499,Z499⟩,⟨(R u65 Z1695 65),Z5475,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2487 111),Z6900,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3712⟩,⟨⟨Z770,(R Z4952 u78 78),Z770,Z770⟩,⟨(R u100 Z1869 100),(R Z5841 u124 124),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z7333 u28 28),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4291 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1121 86),(R (R Z5085 u84 84) u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2080,(R Z6362 u28 28),Z2080,Z2080⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z339 7),Z4639,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R Z5375 u90 90),Z1391,Z1391⟩,⟨Z2269,(R Z6694 u52 52),Z2269,Z2269⟩,Z3517⟩,⟨⟨Z548,(R Z4849 u76 76),Z548,Z548⟩,⟨(R u100 Z1741 100),Z5552,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),(R Z7029 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3761⟩,⟨⟨Z811,(R Z4971 u78 78),Z811,Z811⟩,⟨(R Z1922 u117 117),Z5998,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2829,(R Z7491 u28 28),Z2829,Z2829⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z162,Z4339,Z162,Z162⟩,⟨(R u7 Z1149 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6430,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨Z386,(R (R (R Z4733 u76 76) u78 78) u84 84),Z386,Z386⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5393 u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u111 Z2336 111),(R Z6783 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3610⟩,⟨⟨Z623,(R (R Z4874 u76 76) u124 124),Z623,Z623⟩,⟨(R Z1790 u36 36),(R Z5643 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2610,(R Z7097 u28 28),Z2610,Z2610⟩,Z3818⟩,⟨⟨Z868,(R (R Z4989 u78 78) u124 124),Z868,Z868⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7588 u28 28) u95 95),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4098 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4111 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),(R Z5012 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1971,(R Z6094 u52 52),Z1971,Z1971⟩,⟨Z2917,(R Z7593 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4358,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5313 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R Z6454 u28 28),Z2151,Z2151⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R (R Z4741 u76 76) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5399 u90 90) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2382 126),(R Z6804 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3632⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1797 100),(R Z5736 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2634 u52 52),(R (R Z7135 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4176 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R (R Z5032 u78 78) u117 117),Z961,Z961⟩,⟨(R u71 Z2013 71),Z6178,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4404,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1235,(R Z5332 u90 90),Z1235,Z1235⟩,⟨(R u111 Z2216 111),(R Z6550 u28 28),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3422⟩,⟨⟨Z459,(R (R Z4788 u76 76) u90 90),Z459,Z459⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5441 u124 124),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u111 Z2449 111),Z6888,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3670⟩,⟨⟨(R u7 Z719 7),(R (R Z4939 u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1858 100),Z5791,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2658,(R Z7251 u28 28),Z2658,Z2658⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4274 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1054 86),(R (R (R Z5052 u78 78) u117 117) u124 124),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u100 Z2062 100),(R Z6310 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3034 57),(R Z7838 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4579,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R (R Z5350 u90 90) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,Z6634,Z2248,Z2248⟩,Z3475⟩,⟨⟨Z517,(R Z4808 u76 76),Z517,Z517⟩,⟨(R u65 Z1704 65),(R Z5503 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),(R Z6936 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3727⟩,⟨⟨Z777,(R Z4958 u78 78),Z777,Z777⟩,⟨Z1877,Z5954,Z1877,Z1877⟩,⟨(R (R Z2744 u54 54) u61 61),Z7418,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5118 u84 84),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u57 Z2095 57),Z6382,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4662,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5380 u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,Z3525⟩,⟨⟨Z557,(R Z4860 u76 76),Z557,Z557⟩,⟨(R u100 Z1753 100),(R Z5613 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7049,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z4976 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z6022 u52 52),Z1931,Z1931⟩,⟨(R Z2851 u63 63),(R Z7520 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4050 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4126 u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5016 u78 78),Z917,Z917⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R Z2928 u128 128),(R (R Z7650 u28 28) u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4370,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u22 22),(R Z5318 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6498 u95 95),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u76 76) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1559,(R Z5405 u90 90),Z1559,Z1559⟩,⟨(R Z2396 u78 78),(R Z6819 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3639⟩,⟨⟨Z654,(R (R Z4908 u78 78) u84 84),Z654,Z654⟩,⟨(R u100 Z1846 100),Z5756,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2643,(R Z7168 u52 52),Z2643,Z2643⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4254 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z5037 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6202,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2961 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4434,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z5336 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z6570 u95 95),Z2224,Z2224⟩,Z3428⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4792 u76 76) u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u1 Z1663 1),(R Z5462 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6892 u95 95),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3677⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4944 u78 78) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1862 100),(R Z5805 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2663,(R (R Z7263 u52 52) u95 95),Z2663,Z2663⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4279 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1106 86),(R (R Z5075 u84 84) u90 90),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u100 Z2069 100),Z6330,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z332 71),Z4594,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z5367 u90 90),Z1376,Z1376⟩,⟨Z2255,Z6654,Z2255,Z2255⟩,Z3500⟩,⟨⟨Z535,(R Z4813 u76 76),Z535,Z535⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6987,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨Z794,(R (R Z4962 u78 78) u117 117),Z794,Z794⟩,⟨Z1893,Z5970,Z1893,Z1893⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z7446 u28 28),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4306 u90 90) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6402,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R u71 Z364 71),Z4700,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R Z5385 u90 90),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R Z569 u28 28),(R (R Z4864 u76 76) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1758,(R Z5621 u117 117),Z1758,Z1758⟩,⟨Z2593,Z7068,Z2593,Z2593⟩,Z3786⟩,⟨⟨(R u65 Z849 65),(R Z4982 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6038,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R (R Z7529 u28 28) u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4136 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z5021 u78 78),Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z6134 u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z7693 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4384,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1210 86),(R Z5322 u90 90),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2185,Z6514,Z2185,Z2185⟩,Z3385⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u63 63),(R (R Z5410 u90 90) u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6841 u28 28),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3645⟩,⟨⟨(R u30 Z664 30),(R (R Z4913 u78 78) u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1850 100),Z5768,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2647,(R Z7200 u52 52),Z2647,Z2647⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4259 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5042 u78 78),Z976,Z976⟩,⟨Z2044,Z6218,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7764 u28 28) u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4454 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z5342 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2232 111),(R Z6586 u95 95),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3443⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4796 u76 76) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5471 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2482 111),Z6896,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3696⟩,⟨⟨Z758,(R (R (R Z4948 u78 78) u90 90) u117 117),Z758,Z758⟩,⟨(R u100 Z1866 100),Z5818,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2695 100),(R Z7288 u52 52),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4287 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1114 86),(R (R Z5081 u84 84) u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u100 Z2074 100),Z6350,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4614 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1388 u95 95),(R (R Z5371 u90 90) u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2266 u36 36),Z6674,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3506⟩,⟨⟨(R Z544 u76 76),(R Z4832 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1735 u36 36),Z5518,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4968 u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1919,Z5986,Z1919,Z1919⟩,⟨Z2825,(R (R Z7451 u28 28) u52 52),Z2825,Z2825⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨Z153,Z4326,Z153,Z153⟩,⟨(R u7 Z1145 7),(R (R Z5163 u84 84) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨(R u71 Z368 71),(R Z4712 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5390 u90 90),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2325 111),(R Z6754 u28 28),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3579⟩,⟨⟨Z615,(R Z4869 u76 76),Z615,Z615⟩,⟨(R Z1787 u36 36),(R Z5636 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2605,(R Z7080 u52 52),Z2605,Z2605⟩,Z3805⟩,⟨⟨(R u65 Z856 65),(R Z4986 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,Z6058,Z1955,Z1955⟩,⟨Z2888,(R Z7578 u28 28),Z2888,Z2888⟩,(R Z4071 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4159 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R Z5027 u78 78) u124 124),Z942,Z942⟩,⟨(R u7 Z1996 7),Z6154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7728 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,Z4391,Z269,Z269⟩,⟨(R u86 Z1223 86),(R Z5327 u90 90),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2189,(R (R Z6534 u28 28) u95 95),Z2189,Z2189⟩,Z3412⟩,⟨⟨Z452,(R (R (R Z4766 u76 76) u84 84) u124 124),Z452,Z452⟩,⟨(R (R Z1631 u28 28) u64 64),Z5421,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6884,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3661⟩,⟨⟨(R u7 Z707 7),(R (R Z4918 u78 78) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1854 100),Z5776,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2652,(R Z7236 u52 52),Z2652,Z2652⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4263 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u22 22),(R (R Z5047 u78 78) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2056 u36 36),Z6294,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3021 57),(R Z7825 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4536,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5346 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,Z3469⟩,⟨⟨Z500,(R Z4803 u76 76),Z500,Z500⟩,⟨(R u65 Z1698 65),(R Z5479 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2489 111),(R Z6907 u28 28),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3713⟩,⟨⟨Z771,(R Z4953 u78 78),Z771,Z771⟩,⟨(R u100 Z1870 100),(R Z5845 u124 124),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2735,(R (R Z7360 u28 28) u52 52),Z2735,Z2735⟩,(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4294 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2083,(R Z6366 u95 95),Z2083,Z2083⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z340 7),Z4650,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u95 95),(R Z5376 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u100 Z2270 100),Z6698,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3519⟩,⟨⟨Z550,(R Z4850 u76 76),Z550,Z550⟩,⟨Z1743,(R (R Z5582 u117 117) u124 124),Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R Z7032 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3762⟩,⟨⟨(R u1 Z814 1),(R Z4972 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u117 117),Z6002,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2832,Z7497,Z2832,Z2832⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4342,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1158 71),(R (R Z5176 u84 84) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6434,Z2131,Z2131⟩,Z3353⟩,⟨⟨Z387,(R (R (R Z4735 u76 76) u78 78) u90 90),Z387,Z387⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2339,Z6789,Z2339,Z2339⟩,Z3611⟩,⟨⟨Z625,(R (R Z4881 u76 76) u124 124),Z625,Z625⟩,⟨(R u100 Z1792 100),(R (R Z5648 u117 117) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2611,(R Z7108 u28 28),Z2611,Z2611⟩,Z3821⟩,⟨⟨Z873,(R Z5006 u78 78),Z873,Z873⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨Z2910,(R Z7589 u28 28),Z2910,Z2910⟩,(R Z4099 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30650 ok30650)
