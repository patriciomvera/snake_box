import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s27632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008906382558887990) (lf 90117) (lf 90117)) (node (lf 450611) (lf 9150566945342316298294) (lf 450611) (lf 450611)) (node (lf 140202699612375) (lf 134701583253536) (lf 140202699612375) (lf 140202699612375)) (lf 3309863)) (node (node (lf 253969) (lf 100067101294632) (lf 253969) (lf 253969)) (node (lf 13356277955) (lf 1144042961098489962) (lf 13356277955) (lf 13356277955)) (node (lf 16712081639) (lf 7969741112153366380552) (lf 16712081639) (lf 16712081639)) (lf 3408225)) (node (node (lf 14564139145) (lf 1144046255204073512) (lf 14564139145) (lf 14564139145)) (node (lf 1513271052884082704) (lf 1053962166686400588) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16175177905) (lf 6493947549655459119124) (lf 16175177905) (lf 16175177905)) (lf 11543052299)) (node (node (lf 1368103) (lf 1008926174841929818) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571222) (lf 9150639026026098540640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310388927) (lf 7969786163542802956324) (lf 140204310388927) (lf 140204310388927)) (lf 125351037075467))) (node (node (node (lf 1597603) (lf 131954281513072) (lf 1597603) (lf 1597603)) (node (lf 105015777091751) (lf 14631305306) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958095064) (lf 134702523793446) (lf 123709958095064) (lf 123709958095064)) (lf 3359031)) (node (node (lf 5436219409) (lf 1008906378532012072) (lf 5436219409) (lf 5436219409)) (node (lf 125908377182341) (lf 126458065109076) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164155175485482) (lf 6124985642184786214924) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391851)) (node (node (lf 121506572230797) (lf 12886310988) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295916691) (lf 8855419056655101018196) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 7969903248337021779988) (lf 2023603) (lf 2023603)) (lf 123156845821963)) (node (node (lf 26940786647049) (lf 1144039661221429348) (lf 26940786647049) (lf 26940786647049)) (node (lf 16711885015) (lf 1103492968507588616) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023)) (lf 1026940568519524363))) (node (node (node (lf 13221568645) (lf 123155772080204) (lf 13221568645) (lf 13221568645)) (node (lf 16711622839) (lf 139650862661708) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 134704671424600) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 14161240211) (lf 16107044904) (lf 14161240211) (lf 14161240211)) (node (lf 126458200121538) (lf 128657491050586) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826572574827) (lf 6272586616372495335436) (lf 69826572574827) (lf 69826572574827)) (lf 3391859)) (node (node (lf 6375858207) (lf 15302230116) (lf 6375858207) (lf 6375858207)) (node (lf 121510599237781) (lf 8412697199984778100822) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679)) (lf 1116992771199516683)) (node (node (lf 130303739125901) (lf 1116998272918945846) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510733373595) (lf 1103464382010146836) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 7969930285327948841008) (lf 3162383) (lf 3162383)) (lf 1117024657037197323))) (node (node (node (lf 1188972292932182022) (lf 1053959971018719318) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11732696719070564040734) (lf 1053962172457893978) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9003074083391570215076) (lf 1103503968992739416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 1144030862041055272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1495239061920055308) (lf 131956831289446) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485287) (lf 972878683977744396) (lf 140203773485287) (lf 140203773485287)) (lf 3359103)) (node (node (lf 12013887651) (lf 963886880033259604) (lf 12013887651) (lf 12013887651)) (node (lf 103367511432038939215151126) (lf 8486511200076538052698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924214) (lf 8191264180520473935898) (lf 25233924214) (lf 25233924214)) (lf 139650862661643)) (node (node (lf 4228243495) (lf 1144014369366573110) (lf 4228243495) (lf 4228243495)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 1071978769453793374) (lf 3244315) (lf 3244315)) (lf 1409180)))) (node (node (node (node (lf 155659) (lf 1080963976596946998) (lf 155659) (lf 155659)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 134703328296992) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 385031) (lf 116559775957032) (lf 385031) (lf 385031)) (node (lf 13624729795) (lf 14630469708) (lf 13624729795) (lf 13624729795)) (node (lf 16644882660) (lf 999900281473581064) (lf 16644882660) (lf 16644882660)) (lf 3375461)) (node (node (lf 972878684649324680) (lf 100067101474870) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16175079633) (lf 1144037459110920268) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 7010501419716539875348) (lf 974931) (lf 974931)) (lf 123151745089547)) (node (node (lf 88858040197222780681601030) (lf 1080983768879988826) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777753) (lf 9372026982006338224234) (lf 1777753) (lf 1777753)) (node (lf 140204243140798) (lf 999900283352629284) (lf 140204243140798) (lf 140204243140798)) (lf 139646433067019))) (node (node (node (lf 1409359877) (lf 14228357204) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 15705047146) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859683) (lf 1103500667102363686) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 3422724115) (lf 119859653066792) (lf 3422724115) (lf 3422724115)) (node (lf 1026937276495052932) (lf 139652204838996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071986469458690218) (lf 7010429357724455305228) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3162479)) (node (node (lf 120956816408716) (lf 123158188621920) (lf 120956816408716) (lf 120956816408716)) (node (lf 14698569923) (lf 8486511196778003169364) (lf 14698569923) (lf 14698569923)) (node (lf 1108019663920054450) (lf 738672804677025814) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 131952938975243)) (node (node (lf 1342097980609806346) (lf 1080992564973011050) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16711950553) (lf 1103512759717183496) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761)) (lf 1144034160575987723))) (node (node (node (lf 11074183301) (lf 136349911810124) (lf 11074183301) (lf 11074183301)) (node (lf 12819259547) (lf 1026937276158738516) (lf 12819259547) (lf 12819259547)) (node (lf 15772442819) (lf 1103500668712976446) (lf 15772442819) (lf 15772442819)) (lf 3342667)) (node (node (lf 5704425477) (lf 119852807847976) (lf 5704425477) (lf 5704425477)) (node (lf 12175328511995280900106) (lf 125359358771296) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826438324327) (lf 8191048000041778364428) (lf 69826438324327) (lf 69826438324327)) (lf 3539315)) (node (node (lf 1335331) (lf 16644407416) (lf 1335331) (lf 1335331)) (node (lf 9003002018649834406036) (lf 8412724221582542372950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 765696601867157530) (lf 16712130791) (lf 16712130791)) (lf 1572875)) (node (node (lf 130303739076749) (lf 117659958689846) (lf 130303739076749) (lf 130303739076749)) (node (lf 999920078253867210) (lf 134702523645972) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 972881985465417790) (lf 3293455) (lf 3293455)) (lf 12886179880))) (node (node (node (lf 352267) (lf 1117012564825276506) (lf 352267) (lf 352267)) (node (lf 17114325175) (lf 1026943873228505184) (lf 17114325175) (lf 17114325175)) (node (lf 13208400242012121219142) (lf 7010429355525432049672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424599)) (node (node (lf 14429642899) (lf 1035947767908483112) (lf 14429642899) (lf 14429642899)) (node (lf 1958097) (lf 136355146301546) (lf 1958097) (lf 1958097)) (node (lf 1144046262788374758) (lf 7453367388276404027404) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473791)) (node (node (lf 6778298403) (lf 1035944474071318612) (lf 6778298403) (lf 6778298403)) (node (lf 135804653084887) (lf 9371972930014716657754) (lf 135804653084887) (lf 135804653084887)) (node (lf 16711884985) (lf 936839987327189024) (lf 16711884985) (lf 16711884985)) (lf 14630469643)) (node (node (lf 62125695688745) (lf 8486457137089800208438) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690001951) (lf 1103496267982045206) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 8191327254005001420868) (lf 3178785) (lf 3178785)) (lf 119858311430234)))) (node (node (node (node (lf 548883) (lf 12886179916) (lf 548883) (lf 548883)) (node (lf 3422855189) (lf 9371981917422762115126) (lf 3422855189) (lf 3422855189)) (node (lf 53332287299617) (lf 1103478676735262756) (lf 53332287299617) (lf 53332287299617)) (lf 3178801)) (node (node (lf 2214731789) (lf 125355869110312) (lf 2214731789) (lf 2214731789)) (node (lf 8338874188302428700867) (lf 15704342604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 7969930263337716285448) (lf 61030076801099) (lf 61030076801099)) (lf 3506533)) (node (node (lf 1270031589404983306) (lf 1008906383632629814) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6107603027) (lf 1144050653250650188) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 7969741118750436147220) (lf 679987) (lf 679987)) (lf 12886310923)) (node (node (lf 12215181474) (lf 1035951071141085280) (lf 12215181474) (lf 12215181474)) (node (lf 66526963769429) (lf 1103466580228128776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139)) (lf 1080980466318344203))) (node (node (node (lf 2483134469) (lf 15302099044) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 116561118134348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806307) (lf 1103489672254357546) (lf 6778806307) (lf 6778806307)) (lf 3195205)) (node (node (lf 10134659219) (lf 622632) (lf 10134659219) (lf 10134659219)) (node (lf 56630687883331) (lf 126458199326806) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177963) (lf 7674512144379207122956) (lf 16175177963) (lf 16175177963)) (lf 3342703)) (node (node (lf 2214846487) (lf 131954281644144) (lf 2214846487) (lf 2214846487)) (node (lf 48933972369429) (lf 9150611997831264501844) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543)) (lf 105565330522123)) (node (node (lf 11611234467) (lf 1144046258291196016) (lf 11611234467) (lf 11611234467)) (node (lf 52232909840411) (lf 1103472078054785036) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 8191237165519779430438) (lf 3293449) (lf 3293449)) (lf 1117015860944044043))) (node (node (node (lf 73735) (lf 1008922875233304660) (lf 73735) (lf 73735)) (node (lf 12752142490) (lf 1144030866470584404) (lf 12752142490) (lf 12752142490)) (node (lf 195719848542276) (lf 1103503967650562116) (lf 195719848542276) (lf 195719848542276)) (lf 3490125)) (node (node (lf 117108525670547) (lf 139646433067048) (lf 117108525670547) (lf 117108525670547)) (node (lf 128657491845314) (lf 136354475212896) (lf 128657491845314) (lf 128657491845314)) (node (lf 13503521126143666995246) (lf 828752500785184780) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424633)) (node (node (lf 2886000675) (lf 119858310889548) (lf 2886000675) (lf 2886000675)) (node (lf 1761367) (lf 9371954913417183887446) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 828753601236353050) (lf 17114783959) (lf 17114783959)) (lf 117660629778443)) (node (node (lf 1062946280693858444) (lf 126456051843126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999919527894007962) (lf 1103496267847827476) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 936856486981271620) (lf 3162391) (lf 3162391)) (lf 117658213859368))) (node (node (node (lf 9887797105876965343236) (lf 1117015863360159840) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953567416) (lf 1144037463540351072) (lf 12953567416) (lf 12953567416)) (node (lf 15504007335) (lf 8191029983444245594120) (lf 15504007335) (lf 15504007335)) (lf 3359067)) (node (node (lf 12416376981) (lf 1053965465221333032) (lf 12416376981) (lf 12416376981)) (node (lf 1827015) (lf 139654620758136) (lf 1827015) (lf 1827015)) (node (lf 202317723713584) (lf 8781559983183671934988) (lf 202317723713584) (lf 202317723713584)) (lf 12886179851)) (node (node (lf 10773348921001831055364) (lf 1144030865128407124) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804250415255) (lf 9150639022727563657306) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 972881979022753824) (lf 1941725) (lf 1941725)) (lf 15435874315)) (node (node (lf 1369155862660497424) (lf 9371900852629469298742) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12913153249393756520478) (lf 1103472078994309146) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3326241) (lf 131952939335792)))) (node (node (node (node (lf 1335429) (lf 123158188490848) (lf 1335429) (lf 1335429)) (node (lf 34638307581975) (lf 9372062982216054931510) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212121) (lf 1103496268921569316) (lf 123710025212121) (lf 123710025212121)) (lf 3391797)) (node (node (lf 3288473609) (lf 139649520484392) (lf 3288473609) (lf 3288473609)) (node (lf 11953868503918561476612) (lf 117661971955796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545429098570) (lf 5534689831825006821388) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424615)) (node (node (lf 14698111123) (lf 1080963977670688822) (lf 14698111123) (lf 14698111123)) (node (lf 6107586579) (lf 8855401042256591503444) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 999900282278887444) (lf 2007251) (lf 2007251)) (lf 11543347211)) (node (node (lf 126456052375714) (lf 1144037462198173792) (lf 126456052375714) (lf 126456052375714)) (node (lf 136903762043093) (lf 1103475376321282056) (lf 136903762043093) (lf 136903762043093)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391)) (lf 1053959967663112203))) (node (node (node (lf 4630814725) (lf 16644276344) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 125357211287628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181459491) (lf 1103489672657010736) (lf 7181459491) (lf 7181459491)) (lf 3211591)) (node (node (lf 10403111059) (lf 15033172008) (lf 10403111059) (lf 10403111059)) (node (lf 12027736550504384708614) (lf 139652339056726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177901) (lf 5682272791614206427148) (lf 16175177901) (lf 16175177901)) (lf 3457393)) (node (node (lf 4228112411) (lf 14228488276) (lf 4228112411) (lf 4228112411)) (node (lf 1531272257522515988) (lf 9150639019429028773972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 7010510428015306260502) (lf 8121147447) (lf 8121147447)) (lf 981884780365135883)) (node (node (lf 97318390292645) (lf 981890284097585206) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558297154224209946) (lf 1103492968776024076) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 8781650069469870669862) (lf 3244301) (lf 3244301)) (lf 1117018059967332363))) (node (node (node (lf 1122313) (lf 1117009266290393172) (lf 1122313) (lf 1122313)) (node (lf 69823216672815) (lf 1117010368217940054) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789637) (lf 1103496271471706186) (lf 15369789637) (lf 15369789637)) (lf 3260753)) (node (node (lf 117108525670533) (lf 1035944469373550632) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535388872717) (lf 131956697071716) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7453250294686092181516) (lf 140203907735787) (lf 140203907735787)) (lf 3539321)) (node (node (lf 15235063971) (lf 128654404042828) (lf 15235063971) (lf 15235063971)) (node (lf 47834326425623) (lf 9371999949413457674326) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 7674611231267590848538) (lf 16577650871) (lf 16577650871)) (lf 125357211287563)) (node (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (node (lf 15101305045) (lf 1103472078725873686) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 972891881070067792) (lf 3293463) (lf 3293463)) (lf 128653330300968))) (node (node (node (lf 11543879812) (lf 1144040759659315302) (lf 11543879812) (lf 11543879812)) (node (lf 4765294659) (lf 1144039662563606628) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 828752500516749320) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 14564139159) (lf 1117019159478976552) (lf 14564139159) (lf 14564139159)) (node (lf 1712209) (lf 1144030862041055308) (lf 1712209) (lf 1712209)) (node (lf 16175194349) (lf 675621310113693716) (lf 16175194349) (lf 16175194349)) (lf 125354795368459)) (node (node (lf 125355869642914) (lf 1035945573582946390) (lf 125355869642914) (lf 125355869642914)) (node (lf 122609976533143) (lf 9372063002007264231514) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640414) (lf 828753601907441700) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 17046683655)) (node (node (lf 16107577516) (lf 9150548930943806783542) (lf 16107577516) (lf 16107577516)) (node (lf 15101321431) (lf 1103492969715548186) (lf 15101321431) (lf 15101321431)) (lf 3162407) (lf 12215091254))))) (node (node (node (node (node (lf 155653) (lf 1026920781068402742) (lf 155653) (lf 155653)) (node (lf 417827) (lf 9371927874227233570870) (lf 417827) (lf 417827)) (node (lf 17114587355) (lf 134701985955872) (lf 17114587355) (lf 17114587355)) (lf 3408169)) (node (node (lf 385041) (lf 12886310952) (lf 385041) (lf 385041)) (node (lf 13624713411) (lf 1144050657679884408) (lf 13624713411) (lf 13624713411)) (node (lf 16712081637) (lf 828759097586614280) (lf 16712081637) (lf 16712081637)) (lf 3440993)) (node (node (lf 101165137297544) (lf 1144050653250650152) (lf 101165137297544) (lf 101165137297544)) (node (lf 12396716473473078755344) (lf 1080983764853276748) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16174948529) (lf 7453178241490100633620) (lf 16174948529) (lf 16174948529)) (lf 12885229579)) (node (node (lf 30239321546787) (lf 1026940573351444570) (lf 30239321546787) (lf 30239321546787)) (node (lf 9076770979996205891734) (lf 9371999954911015813216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310257855) (lf 909828290805055524) (lf 140204310257855) (lf 140204310257855)) (lf 128649974611979))) (node (node (node (lf 106663500726404) (lf 136352328024184) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015777091735) (lf 15033958496) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095056) (lf 1103489671985922086) (lf 123709958095056) (lf 123709958095056)) (lf 3424567)) (node (node (lf 1204243) (lf 1572904) (lf 1204243) (lf 1204243)) (node (lf 125358554259650) (lf 128657088397396) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407411962027) (lf 6272559594774731063308) (lf 131407411962027) (lf 131407411962027)) (lf 3441003)) (node (node (lf 121506572181645) (lf 116561118855252) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698602707) (lf 9150566961834990714964) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7969930269934786052116) (lf 1859795) (lf 1859795)) (lf 125355869110283)) (node (node (lf 1333091880732508196) (lf 1053968768185483366) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 136904298930389) (lf 1103496267042521096) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795)) (lf 1053962166686400523))) (node (node (node (lf 10000375941) (lf 126454307012684) (lf 10000375941) (lf 10000375941)) (node (lf 16711688377) (lf 963886881375436884) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 134705074077790) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 131956025983066) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 7231817308207136849932) (lf 62129856929839) (lf 62129856929839)) (lf 3424627)) (node (node (lf 158331889238032) (lf 15436447846) (lf 158331889238032) (lf 158331889238032)) (node (lf 119311307415701) (lf 8855419057754612645974) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 8781587010278994346006) (lf 7986798647) (lf 7986798647)) (lf 1144014369366392839)) (node (node (lf 97318390243469) (lf 1144019870683217974) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245066907) (lf 134700106776596) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 8191327243009885143088) (lf 3211535) (lf 3211535)) (lf 1144046255204073483))) (node (node (node (lf 1122436) (lf 1117010365802020950) (lf 1122436) (lf 1122436)) (node (lf 12953575607) (lf 1080983770222166106) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 10256777044239291965446) (lf 1008923970718318632) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1712331) (lf 136354877866086) (lf 1712331) (lf 1712331)) (node (lf 16040943847) (lf 999900281742016524) (lf 16040943847) (lf 16040943847)) (lf 3383707)) (node (node (lf 15235113123) (lf 981901278542774356) (lf 15235113123) (lf 15235113123)) (node (lf 119311441748167) (lf 8634085152666482901082) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161176) (lf 8191327230915257237530) (lf 206716307161176) (lf 206716307161176)) (lf 14227767307)) (node (node (lf 7449468967) (lf 7896161326730020814902) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034775) (lf 1103486372377247766) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7969930293024530235454) (lf 3277083) (lf 3277083)) (lf 11544002636)))) (node (node (node (node (lf 286731) (lf 1116992773615976502) (lf 286731) (lf 286731)) (node (lf 1466531) (lf 9371954895824997842998) (lf 1466531) (lf 1466531)) (node (lf 53332690018385) (lf 134704133701664) (lf 53332690018385) (lf 53332690018385)) (lf 3244331)) (node (node (lf 385055) (lf 117659287601192) (lf 385055) (lf 385055)) (node (lf 14161600707) (lf 15033172044) (lf 14161600707) (lf 14161600707)) (node (lf 16644964582) (lf 1071957875511640072) (lf 16644964582) (lf 16644964582)) (lf 3391845)) (node (node (lf 118759605059720) (lf 954863188104085558) (lf 118759605059720) (lf 118759605059720)) (node (lf 16107962577) (lf 1144040757645852748) (lf 16107962577) (lf 16107962577)) (node (lf 974899) (lf 7969732111551181389844) (lf 974899) (lf 974899)) (lf 136347495235595)) (node (node (lf 88859811084653856798556166) (lf 1117012565899018330) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53332287348821) (lf 1103458883646619656) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203706269886) (lf 1071957877390688292) (lf 140203706269886) (lf 140203706269886)) (lf 1008922871206674443))) (node (node (node (lf 2483101701) (lf 14362574934) (lf 2483101701) (lf 2483101701)) (node (lf 105015642841239) (lf 16107700336) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 1103503965637296166) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 5570207763) (lf 123158187999272) (lf 5570207763) (lf 5570207763)) (node (lf 1026937276495052932) (lf 119861129461846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071986469458493610) (lf 7231790286609372577804) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3244399)) (node (node (lf 990878240020267148) (lf 125357211877476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14698569875) (lf 8855446078252865290324) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 855766396733489174) (lf 2040053) (lf 2040053)) (lf 136350985551883)) (node (node (lf 10994736874783047434250) (lf 1117021361992040554) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1117015867454570708) (lf 1103463281961631756) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529)) (lf 1026943867054456843))) (node (node (node (lf 13221666949) (lf 139648446742604) (lf 13221666949) (lf 13221666949)) (node (lf 12819194011) (lf 1035944475413495892) (lf 12819194011) (lf 12819194011)) (node (lf 15772442787) (lf 1103512763341062206) (lf 15772442787) (lf 15772442787)) (lf 3375437)) (node (node (lf 1243039678052057092) (lf 128649974612008) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12175328519691862294538) (lf 126458870415456) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 61030076833839) (lf 8781343810401557757964) (lf 61030076833839) (lf 61030076833839)) (lf 3252619)) (node (node (lf 2617548835) (lf 17047060606) (lf 2617548835) (lf 2617548835)) (node (lf 9002984002601856041108) (lf 8486511197877514797142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 999883785980084250) (lf 16712130775) (lf 16712130775)) (lf 12885524491)) (node (node (lf 1062946280693907620) (lf 119858981978166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999920078253867162) (lf 1103486372243030036) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 999903583229689918) (lf 3326223) (lf 3326223)) (lf 1277992))) (node (node (node (lf 614411) (lf 1026943870812586080) (lf 614411) (lf 614411)) (node (lf 139650863194294) (lf 1035951072483262560) (lf 139650863194294) (lf 139650863194294)) (node (lf 13208400242012121219110) (lf 7969660047360073564168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490135)) (node (node (lf 14429905047) (lf 1080983764853276712) (lf 14429905047) (lf 14429905047)) (node (lf 1663175) (lf 139653681234026) (lf 1663175) (lf 1663175)) (node (lf 1974385) (lf 7674755338759085572108) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 2751766533) (lf 1053958872580833364) (lf 2751766533) (lf 2751766533)) (node (lf 122610110881943) (lf 8855473103149164445786) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 118759604551712) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 15033171975)) (node (node (lf 62125695639569) (lf 8634031089679745056822) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825498701855) (lf 1103500666028621846) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 8191327255104513048646) (lf 3211553) (lf 3211553)) (lf 125355869569124)))) (node (node (node (node (lf 548899) (lf 116561118724180) (lf 548899) (lf 548899)) (node (lf 303125) (lf 8855491097756464660534) (lf 303125) (lf 303125)) (node (lf 1585320401457315920) (lf 134702523777060) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244337)) (node (node (lf 3288473613) (lf 128654404042792) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 16107044940) (lf 1613893) (lf 1613893)) (node (lf 61030076801067) (lf 8191327221019652587528) (lf 61030076801067) (lf 61030076801067)) (lf 3539301)) (node (node (lf 10404368998033136959498) (lf 1026920782142144566) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6107619411) (lf 8043744303011894837332) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 8781397857995132813332) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1409031)) (node (node (lf 15436406946) (lf 1053965469650600032) (lf 15436406946) (lf 15436406946)) (node (lf 1549291054346977364) (lf 134699301470216) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3227907) (lf 8191327236412815376420) (lf 3227907) (lf 3227907)) (lf 1117009263874179083))) (node (node (node (lf 4630618117) (lf 15436316774) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 117660629778508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 1103496269324222506) (lf 7181492323) (lf 7181492323)) (lf 3227973)) (node (node (lf 10403094675) (lf 14227767336) (lf 10403094675) (lf 10403094675)) (node (lf 1468220762288046086) (lf 128657222615126) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15906726117) (lf 7969660049559096819724) (lf 15906726117) (lf 15906726117)) (lf 3375473)) (node (node (lf 4228128799) (lf 136352328155256) (lf 4228128799) (lf 4228128799)) (node (lf 46734814781461) (lf 9150621005030519259220) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 7010501420816051503126) (lf 8523817079) (lf 8523817079)) (lf 100060658843655)) (node (node (lf 15772000427) (lf 1144050656337707128) (lf 15772000427) (lf 15772000427)) (node (lf 50033349713947) (lf 1103473177566429196) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7969930279830390702118) (lf 3326217) (lf 3326217)) (lf 1144037459110920203))) (node (node (node (lf 188423) (lf 1026937273742819412) (lf 188423) (lf 188423)) (node (lf 12752076954) (lf 981902379396579414) (lf 12752076954) (lf 12752076954)) (node (lf 195719848542244) (lf 1103512763743715396) (lf 195719848542244) (lf 195719848542244)) (lf 3178833)) (node (node (lf 10537312389) (lf 963886874261880872) (lf 10537312389) (lf 10537312389)) (node (lf 44535388921925) (lf 139653010145376) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584177088541540398) (lf 7453223273088327909388) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3449251)) (node (node (lf 11208532131) (lf 123156845822028) (lf 11208532131) (lf 11208532131)) (node (lf 52232775721031) (lf 9150611998930776129622) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 7453232287984164061210) (lf 17114783927) (lf 17114783927)) (lf 119859653066763)) (node (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (node (lf 15101305051) (lf 1103500665894404116) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 972885284000301124) (lf 3211543) (lf 3211543)) (lf 119857237147688))) (node (node (node (lf 1207006482449645572) (lf 1117018062383415396) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12953567408) (lf 1035953271506518116) (lf 12953567408) (lf 12953567408)) (node (lf 16040911047) (lf 8781325793804024987656) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 14563860629) (lf 1080987063388209192) (lf 14563860629) (lf 14563860629)) (node (lf 1958087) (lf 981901273039798348) (lf 1958087) (lf 1958087)) (node (lf 1657386792661942320) (lf 8191327223218675843084) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1277963)) (node (node (lf 125905692565667) (lf 981902378054402134) (lf 125905692565667) (lf 125905692565667)) (node (lf 122609976631495) (lf 9371999951612480929882) (lf 122609976631495) (lf 122609976631495)) (node (lf 16376496348) (lf 999917870841004064) (lf 16376496348) (lf 16376496348)) (lf 15704342539)) (node (node (lf 11216124826914795094032) (lf 8043744286519220420662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123710025195735) (lf 1103473178505953306) (lf 123710025195735) (lf 123710025195735)) (lf 3195173) (lf 136350985846904)))) (node (node (node (node (lf 1597573) (lf 125357211746404) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578662) (lf 1572940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 1103500666968145956) (lf 123710025212113) (lf 123710025212113)) (lf 3424565)) (node (node (lf 5435957257) (lf 12214255656) (lf 5435957257) (lf 5435957257)) (node (lf 11953940561512599404548) (lf 119860995244116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630363545429098538) (lf 5682263784414951669772) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457383)) (node (node (lf 119857237680274) (lf 1116992774689718326) (lf 119857237680274) (lf 119857237680274)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 1071957876316946452) (lf 2007219) (lf 2007219)) (lf 116559775956999)) (node (node (lf 26940786663461) (lf 1035953270164340836) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564384981) (lf 134702523547656) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 7453277330577507614758) (lf 3318163) (lf 3318163)) (lf 1117010363385823243))) (node (node (node (lf 9463472261) (lf 17046929534) (lf 9463472261) (lf 9463472261)) (node (lf 9076653868811560468630) (lf 126456722931788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 12013723795) (lf 15301640232) (lf 12013723795) (lf 12013723795)) (node (lf 14430036163) (lf 123159932829786) (lf 14430036163) (lf 14430036163)) (node (lf 15906676909) (lf 7010438364923710062604) (lf 15906676909) (lf 15906676909)) (lf 3482023)) (node (node (lf 6375596059) (lf 14362706006) (lf 6375596059) (lf 6375596059)) (node (lf 1531270608053633044) (lf 9371999948313946046548) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 8781397859094644441110) (lf 8523800679) (lf 8523800679)) (lf 1026920777309929483)) (node (node (lf 97318390292621) (lf 1008911881861857334) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558295504352788506) (lf 1103496267310956556) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 999900283755282474) (lf 3260685) (lf 3260685)) (lf 1144039658134208523))) (node (node (node (lf 9740061023700435124228) (lf 1144030864054665300) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 69823216672799) (lf 1008926176184107098) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789605) (lf 1103500669920936016) (lf 15369789605) (lf 15369789605)) (lf 3293521)) (node (node (lf 954848892909928580) (lf 1053958868151468072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1495239061920104516) (lf 136354743648356) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194347) (lf 882806691430170636) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 11476983971) (lf 131952938975308) (lf 11476983971) (lf 11476983971)) (node (lf 52232641372183) (lf 9372026971011221946454) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957162926262) (lf 8191120065332397817882) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 128655746220043)) (node (node (lf 3154468903) (lf 1053942375476985910) (lf 3154468903) (lf 3154468903)) (node (lf 15101304989) (lf 1103473178237517846) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 1071971072872398928) (lf 3326231) (lf 3326231)) (lf 139648446742568))) (node (node (node (lf 11544002701) (lf 1080992563899269226) (lf 11544002701) (lf 11544002701)) (node (lf 5033730115) (lf 1053968769527660646) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7969732104954111623176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 12416360585) (lf 1144040757645852712) (lf 12416360585) (lf 12416360585)) (node (lf 62128917192781) (lf 981902372551442508) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 6124994653782087483412) (lf 16175194321) (lf 16175194321)) (lf 131951865233419)) (node (node (lf 1026915284114751620) (lf 1053959972092461142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 135804653068439) (lf 9150612004428334268512) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884563640382) (lf 7453232293481722200100) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 17046683659)) (node (node (lf 131954281685164) (lf 9371909859828724056118) (lf 131954281685164) (lf 131954281685164)) (node (lf 140202833862871) (lf 1103500666297057306) (lf 140202833862871) (lf 140202833862871)) (lf 3211559) (lf 100066027733046))))) (node (node (node (node (node (lf 286725) (lf 1035927980323160118) (lf 286725) (lf 286725)) (node (lf 1499315) (lf 8634085132875273601078) (lf 1499315) (lf 1499315)) (node (lf 17114587351) (lf 16443179040) (lf 17114587351) (lf 17114587351)) (lf 3522857)) (node (node (lf 253963) (lf 1409064) (lf 253963) (lf 253963)) (node (lf 14161584323) (lf 14227767372) (lf 14161584323) (lf 14161584323)) (node (lf 136355549855972) (lf 7969786148149640167432) (lf 136355549855972) (lf 136355549855972)) (lf 3490145)) (node (node (lf 118757323341960) (lf 105565331488822) (lf 118757323341960) (lf 118757323341960)) (node (lf 1513271053890756624) (lf 1144034160575987788) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1085498367919390896) (lf 855765297221861396) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 5100601355)) (node (node (lf 30239724216359) (lf 1035947772606201946) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798002144061472918) (lf 9372063005305799114848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204243271902) (lf 936849888569327652) (lf 140204243271902) (lf 140204243271902)) (lf 131948912148491))) (node (node (node (lf 1089541) (lf 139650862907518) (lf 1089541) (lf 1089541)) (node (lf 135802505339063) (lf 15302393956) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709958062288) (lf 1103492970520854566) (lf 123709958062288) (lf 123709958062288)) (lf 3522871)) (node (node (lf 1543675923) (lf 116561118134312) (lf 1543675923) (lf 1543675923)) (node (lf 116561454579844) (lf 131955623329876) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411765419) (lf 6493920523659648335884) (lf 131407411765419) (lf 131407411765419)) (lf 3457387)) (node (node (lf 86321998758028) (lf 117660630483030) (lf 86321998758028) (lf 86321998758028)) (node (lf 14430134467) (lf 9371927890719907987540) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 8191327227616722354196) (lf 1859763) (lf 1859763)) (lf 128654404042759)) (node (node (lf 1333091880732491784) (lf 1080990365949755494) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101272277) (lf 1103500665089097736) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)) (lf 1080983764853276683))) (node (node (node (lf 11074117765) (lf 128653330301004) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261814) (lf 981901279884951636) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 134706147819630) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 58829979623499) (lf 136354072559706) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 7305604284502109274124) (lf 69826572574823) (lf 69826572574823)) (lf 3473779)) (node (node (lf 1297089471455674384) (lf 15704883306) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 8781650060673777647638) (lf 7986667575) (lf 7986667575)) (lf 1144014369366392843)) (node (node (lf 130304007577765) (lf 12214435894) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610245001371) (lf 1103473178103300116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8781650074967428808752) (lf 3244303) (lf 3244303)) (lf 1144050653250650123))) (node (node (node (lf 106507) (lf 1144031963566293078) (lf 106507) (lf 106507)) (node (lf 17114341567) (lf 1117012567241195610) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 5534689829625983565832) (lf 61029808365639) (lf 61029808365639)) (lf 3473749)) (node (node (lf 84023517546408279781031942) (lf 1117010363385823272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1712327) (lf 139653412798566) (lf 1712327) (lf 1712327)) (node (lf 17114718443) (lf 7453340366678639755276) (lf 17114718443) (lf 17114718443)) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 1008922876307046484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311441748119) (lf 9150593986731289870426) (lf 119311441748119) (lf 119311441748119)) (node (lf 25233924184) (lf 972867685371379744) (lf 25233924184) (lf 25233924184)) (lf 14362001415)) (node (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701915) (lf 1103489670912180246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 8191327250706466537534) (lf 3293467) (lf 3293467)) (lf 116559776546900)))) (node (node (node (node (lf 548875) (lf 1144014371380248630) (lf 548875) (lf 548875)) (node (lf 1466515) (lf 8634103147273783115830) (lf 1466515) (lf 1466515)) (node (lf 53332690018337) (lf 134704670638112) (lf 53332690018337) (lf 53332690018337)) (lf 3309867)) (node (node (lf 9961448981879765155846) (lf 119858310889512) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 14161633475) (lf 15301640268) (lf 14161633475) (lf 14161633475)) (node (lf 16644964580) (lf 7969849198544423469064) (lf 16644964580) (lf 16644964580)) (lf 3424613)) (node (node (lf 118759605043336) (lf 963870387358842934) (lf 118759605043336) (lf 118759605043336)) (node (lf 1728595) (lf 1117021358502264908) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 828753600833699860) (lf 811091) (lf 811091)) (lf 139646432772103)) (node (node (lf 88859811120685952352403462) (lf 1144034163663290458) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526426882133) (lf 1103463281693196296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 7969849213937586257956) (lf 3162371) (lf 3162371)) (lf 1026937269984591883))) (node (node (node (lf 4630585349) (lf 14631010394) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 16644571256) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 1103512761730449446) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 1812127763) (lf 136352327729192) (lf 1812127763) (lf 1812127763)) (node (lf 125358554259588) (lf 123159664394326) (lf 125358554259588) (lf 125358554259588)) (node (lf 1062978719843958954) (lf 7305577262904345001996) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3285391)) (node (node (lf 120956816359564) (lf 126456723505254) (lf 120956816359564) (lf 120956816359564)) (node (lf 8043744303020015894674) (lf 9150593983432754987092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 1071939182068498454) (lf 2007269) (lf 2007269)) (lf 139649520484363)) (node (node (lf 1342130966160039946) (lf 1144042959756312682) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1794139) (lf 1103464381473275916) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913)) (lf 1053965465221333003))) (node (node (node (lf 13221798021) (lf 963886878959517780) (lf 13221798021) (lf 13221798021)) (node (lf 12013887643) (lf 1053958873923010644) (lf 12013887643) (lf 12013887643)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 10537312403) (lf 131948912148520) (lf 10537312403) (lf 10537312403)) (node (lf 15772377291) (lf 128657893703776) (lf 15772377291) (lf 15772377291)) (node (lf 69826438324271) (lf 909804095509102604) (lf 69826438324271) (lf 69826438324271)) (lf 3375481)) (node (node (lf 2885984291) (lf 116559775957068) (lf 2885984291) (lf 2885984291)) (node (lf 9003002017000365523092) (lf 8634085150467459645526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7453223280784909303834) (lf 16712130743) (lf 16712130743)) (lf 116561118134283)) (node (node (lf 1062946280693907596) (lf 123157516910646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 999920078253801626) (lf 1103489670777962516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 1071961177267748926) (lf 3195157) (lf 3195157)) (lf 10469605416))) (node (node (node (lf 1155085) (lf 1035951070067343456) (lf 1155085) (lf 1155085)) (node (lf 106115691389105) (lf 1053965470992777312) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 6051207670890045292552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178841)) (node (node (lf 117659959222418) (lf 1117012562409111592) (lf 117659959222418) (lf 117659959222418)) (node (lf 1827019) (lf 136355548954736) (lf 1827019) (lf 1827019)) (node (lf 62129856716849) (lf 7969903243938975268876) (lf 62129856716849) (lf 62129856716849)) (lf 3539327)) (node (node (lf 6778331173) (lf 1080980470345105492) (lf 6778331173) (lf 6778331173)) (node (lf 135804250415303) (lf 9150621008329054142554) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007277) (lf 122058139484192) (lf 2007277) (lf 2007277)) (lf 15033171979)) (node (node (lf 1369121227842846736) (lf 8855392018564662329398) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 69825364451415) (lf 1103512760656707606) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 8191327257303536304202) (lf 3244321) (lf 3244321)) (lf 126455381196902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660630351958) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 169328146415636) (lf 9371999931821271629878) (lf 169328146415636) (lf 169328146415636)) (node (lf 1585320401457315872) (lf 1103489671851704356) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309873)) (node (node (lf 5435957261) (lf 131952938975272) (lf 5435957261) (lf 5435957261)) (node (lf 55531042086981) (lf 16643981388) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 8781623031379431981064) (lf 61030076604459) (lf 61030076604459)) (lf 3359079)) (node (node (lf 10537361555) (lf 1035927981396901942) (lf 10537361555) (lf 10537361555)) (node (lf 5839151123) (lf 8265105231896812109908) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 7969786154746709934100) (lf 2023669) (lf 2023669)) (lf 1409035)) (node (node (lf 126456052375714) (lf 1080987067414872160) (lf 126456052375714) (lf 126456052375714)) (node (lf 1549304248956297302) (lf 1103472077786349576) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3252619) (lf 8781623046772594769956) (lf 3252619) (lf 3252619)) (lf 1144030862041055243))) (node (node (node (lf 2483200005) (lf 15704752234) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925142) (lf 119859653066828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024067) (lf 1103500667370799146) (lf 6913024067) (lf 6913024067)) (lf 3342661)) (node (node (lf 12013707411) (lf 14362001448) (lf 12013707411) (lf 12013707411)) (node (lf 1468229558381068294) (lf 131955757547606) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906726061) (lf 8191020978444014092300) (lf 15906726061) (lf 15906726061)) (lf 3408241)) (node (node (lf 6375612447) (lf 139650863038590) (lf 6375612447) (lf 6375612447)) (node (lf 48933972254741) (lf 9371981933915436531796) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 8781388851895389683734) (lf 8121147495) (lf 8121147495)) (lf 963870381587218443)) (node (node (lf 15771984035) (lf 12886392886) (lf 15771984035) (lf 15771984035)) (node (lf 1558297154224275530) (lf 134702523580428) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 8191327237512327004198) (lf 3178765) (lf 3178765)) (lf 1053967664244621323))) (node (node (node (lf 319495) (lf 1035944472997576788) (lf 319495) (lf 319495)) (node (lf 11946770586) (lf 1008923977160851542) (lf 11946770586) (lf 11946770586)) (node (lf 1603336999258325028) (lf 1103496271203270726) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601)) (node (node (lf 14295474325) (lf 981901273039798312) (lf 14295474325) (lf 14295474325)) (node (lf 44535388921869) (lf 126459138850916) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538450182190) (lf 828753600296828940) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3473785)) (node (node (lf 11476967587) (lf 125355869110348) (lf 11476967587) (lf 11476967587)) (node (lf 52232775720983) (lf 9371972927815693402198) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 8191102050933888303130) (lf 16577781975) (lf 16577781975)) (lf 123158187999243)) (node (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (node (lf 14832853205) (lf 1103512760522489876) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 936859785516154954) (lf 3227927) (lf 3227927)) (lf 123155772080168))) (node (node (node (lf 95118293049477) (lf 1144039660147687524) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953518256) (lf 1053967670016032868) (lf 12953518256) (lf 12953518256)) (node (lf 16040911015) (lf 6051225685288554807304) (lf 16040911015) (lf 16040911015)) (lf 3440987)) (node (node (lf 12416376969) (lf 1117015860944044072) (lf 12416376969) (lf 12416376969)) (node (lf 1958111) (lf 1008922871206674508) (lf 1958111) (lf 1958111)) (node (lf 1657386792661942320) (lf 8781623033578455236620) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 10469605387)) (node (node (lf 125905692565637) (lf 1008923975818674262) (lf 125905692565637) (lf 125905692565637)) (node (lf 122609976631447) (lf 9150666044325327929434) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 1071975465952673824) (lf 2089087) (lf 2089087)) (lf 16107044875)) (node (node (lf 132504104607917) (lf 8265105215404137693238) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101321435) (lf 1103475377529241626) (lf 15101321435) (lf 15101321435)) (lf 3227941) (lf 139649520730238)))) (node (node (node (node (lf 1335443) (lf 126456723374182) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578646) (lf 14228652116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025179345) (lf 1103503965503078436) (lf 123710025179345) (lf 123710025179345)) (lf 3473717)) (node (node (lf 3288604689) (lf 954863182198259752) (lf 3288604689) (lf 3288604689)) (node (lf 11953940565910645915652) (lf 123159530176596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1630363545428901930) (lf 666609712812425228) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539303)) (node (node (lf 86322065875085) (lf 1144014372453990454) (lf 86322065875085) (lf 86322065875085)) (node (lf 14698586323) (lf 9371909876321398472788) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 7969876226739257507860) (lf 2023651) (lf 2023651)) (lf 116559775957003)) (node (node (lf 22542605918217) (lf 1053967668673855588) (lf 22542605918217) (lf 22542605918217)) (node (lf 136904298930391) (lf 1103486371437723656) (lf 136904298930391) (lf 136904298930391)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935)) (lf 1144031961552699403))) (node (node (node (lf 10000343173) (lf 116558702215244) (lf 10000343173) (lf 10000343173)) (node (lf 12953526455) (lf 128655746220108) (lf 12953526455) (lf 12953526455)) (node (lf 15772459235) (lf 134703731900490) (lf 15772459235) (lf 15772459235)) (lf 3260743)) (node (node (lf 14161207443) (lf 15435874344) (lf 14161207443) (lf 14161207443)) (node (lf 127008023044291) (lf 125358956118106) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 8781325796003048243212) (lf 1957999) (lf 1957999)) (lf 3506545)) (node (node (lf 4228112407) (lf 14631141466) (lf 4228112407) (lf 4228112407)) (node (lf 1531272257522401300) (lf 9372026969911710318676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 999900282413105174) (lf 8523800663) (lf 8523800663)) (lf 1053942375476805639)) (node (node (lf 130304007577771) (lf 1035933479626129462) (lf 130304007577771) (lf 130304007577771)) (node (lf 12765570287405265141786) (lf 1103500665357533196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 972878686393663536) (lf 3293453) (lf 3293453)) (lf 1080992560946429963))) (node (node (node (lf 1188959098322862084) (lf 981902376980660310) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1432179319744348190) (lf 1026940574693621850) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15906676933) (lf 1103503968455868496) (lf 15906676933) (lf 15906676933)) (lf 3342673)) (node (node (lf 1237015) (lf 1080980466318344232) (lf 1237015) (lf 1237015)) (node (lf 1495239061920104460) (lf 139653278580836) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203907735783) (lf 909828289194442764) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)) (node (node (lf 12013854883) (lf 136350985551948) (lf 12013854883) (lf 12013854883)) (node (lf 65426780905495) (lf 9372062999808240975958) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 7453277323980437848090) (lf 2039929) (lf 2039929)) (lf 131954281152523)) (node (node (lf 4228243499) (lf 1080963973643862070) (lf 4228243499) (lf 4228243499)) (node (lf 14832803997) (lf 1103475377260806166) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 999917876880851032) (lf 3162395) (lf 3162395)) (lf 100067102130230))) (node (node (node (lf 94568470126724) (lf 1117021360918298730) (lf 94568470126724) (lf 94568470126724)) (node (lf 5033746499) (lf 1117019164310962278) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 828753600028393480) (lf 16175128805) (lf 16175128805)) (lf 3342687)) (node (node (lf 14563844233) (lf 1080992560946429992) (lf 14563844233) (lf 14563844233)) (node (lf 62128917192721) (lf 1144031961552699468) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 6493929535256949604372) (lf 16175194289) (lf 16175194289)) (lf 136349911810059)) (node (node (lf 125355399856260) (lf 1117010366875762774) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076798002144061571270) (lf 9371972933313251541088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563509310) (lf 7969741127546529169444) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 119852807847947)) (node (node (lf 16107700401) (lf 8265123229802647207990) (lf 16107700401) (lf 16107700401)) (node (lf 17114603743) (lf 134701180551200) (lf 17114603743) (lf 17114603743)) (lf 3227943) (lf 954863187030343734))))) (node (node (node (node (node (lf 548869) (lf 1053942378832674870) (lf 548869) (lf 548869)) (node (lf 12282388643) (lf 8855446061760190873654) (lf 12282388643) (lf 12282388643)) (node (lf 1144037465621479638) (lf 134702925594656) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162411)) (node (node (lf 385035) (lf 11543347240) (lf 385035) (lf 385035)) (node (lf 15235326147) (lf 14362001484) (lf 15235326147) (lf 15235326147)) (node (lf 16108011748) (lf 972878683709308936) (lf 16108011748) (lf 16108011748)) (lf 3514795)) (node (node (lf 118759605059732) (lf 12215222326) (lf 118759605059732) (lf 118759605059732)) (node (lf 12396716473473078755344) (lf 1117015860944044108) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974947) (lf 972858889278324756) (lf 974947) (lf 974947)) (lf 119852807553035)) (node (node (lf 56628540153895) (lf 1053962171115716698) (lf 56628540153895) (lf 56628540153895)) (node (lf 9076798001593970114710) (lf 9372063008604333998182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204243271870) (lf 972878685588357156) (lf 140204243271870) (lf 140204243271870)) (lf 136347495530507))) (node (node (node (lf 872488965) (lf 1278028) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 15436611686) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709823844560) (lf 1103496269055787046) (lf 123709823844560) (lf 123709823844560)) (lf 3277119)) (node (node (lf 1812111379) (lf 117660629778472) (lf 1812111379) (lf 1812111379)) (node (lf 125357547602052) (lf 136353669906516) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071986469458690250) (lf 828743704692031500) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506539)) (node (node (lf 120956816408724) (lf 119859653738586) (lf 120956816408724) (lf 120956816408724)) (node (lf 14430134419) (lf 8412724220483030745172) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6051225692985136201750) (lf 1728691) (lf 1728691)) (lf 128654404042763)) (node (node (lf 1400875) (lf 1117019162968784998) (lf 1400875) (lf 1400875)) (node (lf 16711885013) (lf 1103503963624030216) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707)) (lf 1117012562409111563))) (node (node (node (lf 13221601413) (lf 131951865233484) (lf 13221601413) (lf 13221601413)) (node (lf 12819259563) (lf 1008922877649223764) (lf 12819259563) (lf 12819259563)) (node (lf 15504007331) (lf 1103496270666399806) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 5704425491) (lf 116553870311464) (lf 5704425491) (lf 5704425491)) (node (lf 12175256454401242972170) (lf 139652607492186) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 62129856897071) (lf 7453178237092054122508) (lf 62129856897071) (lf 62129856897071)) (lf 3506547)) (node (node (lf 1297089471455674384) (lf 16107536496) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 9003002018649834406084) (lf 9371927891819419615318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 738675003700281370) (lf 17114800375) (lf 17114800375)) (lf 1572871)) (node (node (lf 130304007577741) (lf 116560447045686) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410684874907) (lf 1103475377126588436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 891817192172601406) (lf 3260687) (lf 3260687)) (lf 11544002600))) (node (node (node (lf 221195) (lf 1035947771532460122) (lf 221195) (lf 221195)) (node (lf 140200686117047) (lf 1144034165005467738) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 12282159251) (lf 1144031961552699432) (lf 12282159251) (lf 12282159251)) (node (lf 1827025) (lf 131957099724906) (lf 1827025) (lf 1827025)) (node (lf 17114718439) (lf 7969849200743446724620) (lf 17114718439) (lf 17114718439)) (lf 3441023)) (node (node (lf 1351717) (lf 1026937274816561236) (lf 1351717) (lf 1351717)) (node (lf 122610110881991) (lf 8855464095949909688410) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130777) (lf 101166210138144) (lf 16712130777) (lf 16712130777)) (lf 14362001419)) (node (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 1103490770423824406) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 7969930296323065118788) (lf 3326235) (lf 3326235)) (lf 117659288174678)))) (node (node (node (node (lf 286739) (lf 1573020) (lf 286739) (lf 286739)) (node (lf 417813) (lf 9150620988537844842550) (lf 417813) (lf 417813)) (node (lf 53332689952801) (lf 134705073340448) (lf 53332689952801) (lf 53332689952801)) (lf 3326251)) (node (node (lf 1140957193) (lf 123156845821992) (lf 1140957193) (lf 1140957193)) (node (lf 15235375299) (lf 15435874380) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 8191237149027105013768) (lf 1925227) (lf 1925227)) (lf 3457381)) (node (node (lf 1269787) (lf 981884785868357686) (lf 1269787) (lf 1269787)) (node (lf 5839167571) (lf 1144042956669141068) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7010510426915794632724) (lf 811059) (lf 811059)) (lf 139646432772107)) (node (node (lf 127005875298467) (lf 1026943871886327904) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526963769431) (lf 1103464381204840456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 8191237164420267802660) (lf 3187075) (lf 3187075)) (lf 1053958868151468043))) (node (node (node (lf 1409392645) (lf 15033663584) (lf 1409392645) (lf 1409392645)) (node (lf 135802505322647) (lf 17047224446) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 134702523826218) (lf 6778806339) (lf 6778806339)) (lf 3178821)) (node (node (lf 5570224147) (lf 139650862661672) (lf 5570224147) (lf 5570224147)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3309935)) (node (node (lf 2214846491) (lf 128655746760810) (lf 2214846491) (lf 2214846491)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 6125057705276382412822) (lf 2007253) (lf 2007253)) (lf 105565330522119)) (node (node (lf 10994736874783047434250) (lf 1117024660526923888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232909905995) (lf 134699569905676) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 7969849215037097885734) (lf 3260681) (lf 3260681)) (lf 1080987063388209163))) (node (node (node (lf 7231862348606289805445) (lf 981901277469032532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12752142506) (lf 1117009268706312276) (lf 12752142506) (lf 12752142506)) (node (lf 55531981545509) (lf 1103496271069052996) (lf 55531981545509) (lf 55531981545509)) (lf 3457357)) (node (node (lf 14295408787) (lf 136347495530536) (lf 14295408787) (lf 14295408787)) (node (lf 129207314768067) (lf 131956428636256) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332567834670) (lf 6272631652368769122316) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3408249)) (node (node (lf 6644080675) (lf 117659287601228) (lf 6644080675) (lf 6644080675)) (node (lf 9003002018649834291348) (lf 9150593984532266614870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 7969732114849716273178) (lf 17114783975) (lf 17114783975)) (lf 117660629778439)) (node (node (lf 1062944631225090188) (lf 125356540198966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990912328639266970) (lf 1103492969312894996) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 909834889216999492) (lf 3227925) (lf 3227925)) (lf 116558702215208))) (node (node (node (lf 1206973497100812292) (lf 1053965468576858208) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 106115624272048) (lf 1117015865776078944) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007367) (lf 7010438362724686807048) (lf 15504007367) (lf 15504007367)) (lf 3277145)) (node (node (lf 10134659209) (lf 1144034160575987752) (lf 10134659209) (lf 10134659209)) (node (lf 1958091) (lf 139654083887216) (lf 1958091) (lf 1958091)) (node (lf 202317723713616) (lf 8191264172823892541452) (lf 202317723713616) (lf 202317723713616)) (lf 11544002571)) (node (node (lf 6778298373) (lf 1117009267364134996) (lf 6778298373) (lf 6778298373)) (node (lf 119311441649815) (lf 8855491117547673960538) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007261) (lf 130854232637472) (lf 2007261) (lf 2007261)) (lf 15301640203)) (node (node (lf 11216124826914795094032) (lf 9150539923744552026166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825364451359) (lf 134700509429786) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 8191327260602071187536) (lf 3277089) (lf 3277089)) (lf 128654404452458)))) (node (node (node (node (lf 1204357) (lf 119859653607514) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 1585320401054597152) (lf 1103492970386636836) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375413)) (node (node (lf 2214731785) (lf 136350985551912) (lf 2214731785) (lf 2214731785)) (node (lf 55531042021381) (lf 17046683724) (lf 55531042021381) (lf 55531042021381)) (node (lf 58830516477995) (lf 8781650052977196253192) (lf 58830516477995) (lf 58830516477995)) (lf 3408231)) (node (node (lf 14698127515) (lf 1053942379906416694) (lf 14698127515) (lf 14698127515)) (node (lf 6107586627) (lf 8412679184486756958292) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 855785094202769428) (lf 2007267) (lf 2007267)) (lf 11543347207)) (node (node (lf 15436529831) (lf 1117015864433901664) (lf 15436529831) (lf 15436529831)) (node (lf 123709622509781) (lf 1103473177297993736) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675)) (lf 1008923970718318603))) (node (node (node (lf 4630683653) (lf 16107405424) (lf 4630683653) (lf 4630683653)) (node (lf 9076626847213796245654) (lf 123158187999308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024035) (lf 1103512761998884906) (lf 6913024035) (lf 6913024035)) (lf 3162439)) (node (node (lf 14161191059) (lf 14630469672) (lf 14161191059) (lf 14161191059)) (node (lf 1468229559387742214) (lf 136353804124246) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175177957) (lf 8781316788803793485836) (lf 16175177957) (lf 16175177957)) (lf 3441009)) (node (node (lf 2080595991) (lf 1409100) (lf 2080595991) (lf 2080595991)) (node (lf 1531272257522516036) (lf 8855491114249139077204) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479)) (lf 981884780365135879)) (node (node (lf 128654404575394) (lf 954868686333313078) (lf 128654404575394) (lf 128654404575394)) (node (lf 1558297154224275482) (lf 1103489670241091596) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 8781623047872106397734) (lf 3195149) (lf 3195149)) (lf 1080989262411497483))) (node (node (node (lf 581639) (lf 1053958871507091540) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 1026938375670366294) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 1103512763877933126) (lf 195719848296484) (lf 195719848296484)) (lf 3244369)) (node (node (lf 14295408773) (lf 1008922871206674472) (lf 14295408773) (lf 14295408773)) (node (lf 42336231399437) (lf 128658162139236) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 828755799320117260) (lf 132507192090855) (lf 132507192090855)) (lf 3506553)) (node (node (lf 12013838499) (lf 126455380754508) (lf 12013838499) (lf 12013838499)) (node (lf 48934106488855) (lf 9150621006130030886998) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943)) (lf 125357211287559)) (node (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (node (lf 14832853149) (lf 134700240994326) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 972888582535184458) (lf 3277079) (lf 3277079)) (lf 125354795368488))) (node (node (node (lf 10470137988) (lf 1053968767111741542) (lf 10470137988) (lf 10470137988)) (node (lf 1597507) (lf 1117018064799334500) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 8191047997842755108872) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 14563860617) (lf 1144037459110920232) (lf 14563860617) (lf 14563860617)) (node (lf 1071978771065159878) (lf 1080980466318344268) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 202317723467824) (lf 5682272796012252938260) (lf 202317723467824) (lf 202317723467824)) (lf 123155772080139)) (node (node (lf 94569074278532) (lf 1026938374328189014) (lf 94569074278532) (lf 94569074278532)) (node (lf 135804653068487) (lf 9372026973210245202010) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826438225983) (lf 1071978764487606304) (lf 69826438225983) (lf 69826438225983)) (lf 16643981319)) (node (node (lf 12886352044) (lf 8412679167994082541622) (lf 12886352044) (lf 12886352044)) (node (lf 140202833862875) (lf 1103486372645683226) (lf 140202833862875) (lf 140202833862875)) (lf 3309861) (lf 105565331357750)))) (node (node (node (node (lf 1597587) (lf 128655746629738) (lf 1597587) (lf 1597587)) (node (lf 11437512780695877238806) (lf 14362869846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1013431976714764496) (lf 1103475378334548006) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522869)) (node (node (lf 5436088337) (lf 981884780365135912) (lf 5436088337) (lf 5436088337)) (node (lf 125908377182403) (lf 125358553464916) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 6051198665889813790732) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083)) (node (node (lf 121506572230805) (lf 1573036) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295916739) (lf 8265123246295321624660) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7674755343157132083220) (lf 2023635) (lf 2023635)) (lf 119858310889483)) (node (node (lf 26940786663433) (lf 1117018063457157220) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101272279) (lf 1103489669972656136) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251)) (lf 1008926169741606923))) (node (node (node (lf 11074084997) (lf 117658213859404) (lf 11074084997) (lf 11074084997)) (node (lf 136902151184567) (lf 136352327729228) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 134704134553680) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 12013756563) (lf 15704342568) (lf 12013756563) (lf 12013756563)) (node (lf 15503909063) (lf 126458467762266) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929895) (lf 6125012663782550487052) (lf 62129856929895) (lf 62129856929895)) (lf 3359091)) (node (node (lf 6375596055) (lf 15033794656) (lf 6375596055) (lf 6375596055)) (node (lf 121510599237829) (lf 9372062998708729348180) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631)) (lf 1053942375476805643)) (node (node (lf 95119232770189) (lf 1053947878135644214) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610379350219) (lf 1103503963892465676) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 8191237171017337569328) (lf 3326221) (lf 3326221)) (lf 1117021358502264843))) (node (node (node (lf 9740061023700435124228) (lf 1026938373254447190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1432213954964602910) (lf 1035947773948379226) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15369543845) (lf 1103512764549021776) (lf 15369543845) (lf 15369543845)) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 1117009263874179112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1495237412451287052) (lf 128658296356966) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114734831) (lf 936849886958714892) (lf 17114734831) (lf 17114734831)) (lf 3416479)) (node (node (lf 15235080355) (lf 139649520484428) (lf 15235080355) (lf 15235080355)) (node (lf 103367511432038939215151174) (lf 8412724223781565628506) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 8191147086930162090010) (lf 206716307161176) (lf 206716307161176)) (lf 136352327729163)) (node (node (lf 7449468971) (lf 1116992771199696950) (lf 7449468971) (lf 7449468971)) (node (lf 1008927827197329564) (lf 1103478675795738646) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195163) (lf 1071975470918910040) (lf 3195163) (lf 3195163)) (lf 12886311068))) (node (node (node (lf 139275) (lf 1144042958682570858) (lf 139275) (lf 139275)) (node (lf 6644359235) (lf 1117021363334217834) (lf 6644359235) (lf 6644359235)) (node (lf 16711999717) (lf 7453232278088559411208) (lf 16711999717) (lf 16711999717)) (lf 3375457)) (node (node (lf 14564139157) (lf 1144042956669141032) (lf 14564139157) (lf 14564139157)) (node (lf 1513262256791060496) (lf 1035947767908483148) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16175177937) (lf 6125012668180596998164) (lf 16175177937) (lf 16175177937)) (lf 139648446742539)) (node (node (lf 125355869642884) (lf 1144031964640034902) (lf 125355869642884) (lf 125355869642884)) (node (lf 8191327264458147414166) (lf 9150621011627589025888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884026638398) (lf 828759099465662500) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 123151745384459)) (node (node (lf 1466419) (lf 8855419040162426601526) (lf 1466419) (lf 1466419)) (node (lf 14967070935) (lf 134701314785312) (lf 14967070935) (lf 14967070935)) (lf 3260711) (lf 963870386285101110))))))
set_option maxRecDepth 524288 in
private def p27632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1e03582c680e3019403842db85f60b6a0d7c069035d0b2e03582ca835b01a40d646998da61b0a346c6d30d3119a636986688c471b4c31146878da61a32326c6df0c99164e36585928beb1b2c2fa45cf8d96173a2e0c6db0b81163636d858c8c871b6c354462d8db6190a30fc62d0c3d181631686048d0b1a1c34246798d0e19e2335c6870cd5199e34386668ca31a1c32846a58d761a9234dc6bb0d35193e35d864e8d1f1aec34745978dc6165a34fc6e30d3d1a5637186948c5718ac358467d8c5619f232ec62b0cb918d631586348cf719ec35745f78cf617da337c6ad0cdd17be35685ee8b231b742c846318dba18c22f9c6dd0be5144e36485128d8b1b1c28946bf8d8a144a2cbc6bf0a2500562cb80148b27164c00a45918b2200522c6c58d00293ac604b80511d61398e02a8e629cff02b40298e7e9dff0f7471c4efb825e3bea727c54b1c9d0d26297834888c314b4230434f8a5e0d3a1a5c52f06950d1e2978346869b14bc1a6456b8a5615aa748c12f1d213bf621f82909d633ac402d4efb80ce029c08844498892008a748c0991d623a4277cc45f054d3bde26c858a8c5319ec3144ef587ce25ca324c62b0c91177636d85dc9de7029406f4ef1803e0aaa777c4fd03f13bb60b68e069dd7054c7704ee982a605f2773c0e70185171e178847a811b171c0464ee58032018a771c2c5116d3b8623a81929dbf12fc4804edd8c6e16a22cdc05100d6166c7684edb8bbe18e276cc6c10d2d3a9e75381469cc7076c7314ed78c72191636e86449dab014476a4e87811a3a1c0704ed580ba001c1594ed39d36051a765c0511d953b46028827d05693b3e02882b49d9b194c1804ecb800e01722e5c5cb01193b2602880e09d67103c7594ec78b5a195a2cac0510b2917062e0808c9d8b11f40bc417f82fe062a360c6df0d82144a761c50303f93b06028819d0056016a746c5ad0c25180604b819f03aa1802738c40f060918060288e8d0cf618040c4800f000a39c2746c0510b6217647464ebf8aee0982313c6ad0c4d3af628181f89ce7023473981469d7717542f04e79802a023473c85908c1b19ec30646338d9618ca320c62b0c813ae627e81fc9d6f01140df8eb582aa05da2e1c5c3011939ee0468e7b02210e16046838505fd3ace0468305070b0e142e04eb19d36050a740c1531d013abe028808f00de0174756c5ad0b713aae18983e3076d3aa61888336835301a40d44ea78baa17b22dec60d0cf616f2752c1c303ed163e2c7865c9cbb023472e805c8b47168c3334ea38dca19ce36f86728da31b4c36845c98b920232750c66b0d0e1baa330c6df0cc13a7e29e83e70af91b8637186e11c8d181e36d86069d3b0544233818c8bfb1b2c2fe4e9b8bda16b636585ac9d2301540cf8e909d33014c0468e8701c93a46014805a8b6f1b742db4e5f9cbe07ba742cdfd0d1139a6229863b8a2639a434441ab80d201540a88e91035617ec304c6dd0c1117e602a8e908b3b023403885c10db616d22cdc6410b1f02342ce85ca80bf17e4300858f0b3616a431f805e8b8b17140464595811a17042e2858f0b2a16a431d805f9d0a017a74bc08d056a171474ac6cb0c753a4e300867b0c7d3a460a8818a9d1f09f41ad82b89d1b016c00180de9d1700fc03141f183e20232744ce87011916662cc808c8bab1b2c2ea4e878baa1b2c2e245998b32171a0f8c5c903e218562cd86149d0b001c15a45d18db61742741c05b011a397672e85a89d0308840c845e38d5a178a2ebc16d169116662cc85d701bd39b673685f89cff04dc06f4e7d8db617e22efc6dd0bbd18de36d86369cf7177c73cc6dd0b8539de04e8e7582860234739ce5d0bd117fe2eb86ad0bfd39c606f805b1cdf1744736c6db0b5139ae2f585cd8dba1732734c6e30d7d399e2cd86009ccb1b94350c6df0d4105fe300808d0b3617220bcc179003205fa731c151031139860f68e5f811a184472ec6db0b81396e0a981908d731ba427885a18b421ae272cc5331c8615ea72bc3e50825395602080629bff14cc6ff4e538a6615822d3c6e10b4e1b342b04e5189ba161a312c559047a03ac10382348b4b16943124e4f8a5e0e642b54e4d82ba057c29445a38b461b5a721ce430dc1392e07582369c9314d42af4e478a6615f2722c6cf0c331b7c30c4e438b4e1b342b14e418a9a14ac11f856a9c7f14cc2b14e3d9c26008a71dc53f0af9188637186209c7303540934e378a5e0c6c1cd83dd01aa0d2271ac311067138ce100818704351b0e36185128cc71b4c3314e318a8e161a717c65f0ce31b8c3384e2d8ce21b8c366459f8b3e188c10e4e2b876e38a628986750da61b0a713c25104a6082c0db461b8da6186a27cc4f90ae538960b181b686330c4418c8299002a18bc36d858c9c4715e427786b38dc21b8c35946838abe104c36886d30d05388618783369c3f005c00f82a482af055c0aa82549c3b095470dc155036d386613282509c2f18f470ac6ad0bad384e0ab81590a5138462a3854b080d383e28e85230701383629585470ad50e1636d865286ff0e1428f837e9c17106c2b94e09858a1272703c56108a63816367868b8dbe1a2a701c2c507753806299847b097a37fe2b0857b0d9a37f637186e09bf7030408d4df98a72158a6fbc31f0642008a6fac15b033137ce1f18313076937c650f838f1445) (q (ReplayFast.packedGroup 6 0x52c851c1e303151b2636486568c8f18cc32350a182b606f40db84b103f1427e2a985868bcb39340c845bd8bca0444001800f0b7917962f285e30c1a16ec0d4800500dd42761d881128b7b074c2de509b80a604fc2e45099872e410284bc6a50ced425611e8270a1271b3c345845089bb1374848c54f0b09423e18d85590a51423618f82a6a117143c10a5089885a1142843c3db084542162a982670b11187630e868f08a6141c28785611c8b391410a461d8c3a1b5410a850b0ac142061f290810a1a1424841c4991cca15e2840c3e51fea41da22ac50d0666115283fc571025241f6093804300f141ee3288690a0f315641be4fc9885a3f2424c507787ca0ed283ac42d0d121a7c24c5073897e10cc24c4ef1802e3bc2838c3a51f7d41be023807ca0db079c278506b82ce114a834c6870d6d419e1d3856a9ca3153c728506585aa374276cc543030e3b62831c29520c31b1482fc667066d41761628df2a0b712f42bd5059897a161a82bc5710399415629c8560a0a70f641cb8fb2a0a310b4229504f858a1262826c2c50769412e162849ea09315c409450479eba073a821d0430ac1167e2cf86e6a08b0874821c5a50db141061fd8420a07f0f941db503d87b604a281dc54b0ad540e634c86e6a06f152c1d0856aa06b056c0c95033808e01e20b0c16102c614a2818c06903a61722817c15303253b5e13e82b91dae0b2a816c27d08ce0ae2815c467056d40a603585c0a04f07840a085c4a04b06ec03c50238a7615ea810c1b703f212c425346e18dc21b3280fc42d1c0d407618883b6a037115c80cce050ac13e661918f98a02f10b422a501585aa0b4c65550139eee126a808c4f1201f168436a500d84fa402e7a982b29d473a8c1db50098c56183a2dec06f0b7a06a2803ce150b5e0172802c495035d3c0e01b8f029e4f3c9c02e500380520172743c0531d0d3aee09b81111d760382800c4451fff155c2944ffd83a605340d74ee59dca064a0f9c4ed03e53fee05c80ec9d1304c474480e29ff3126c7fbc257034e093a7fac6790dd619dc35284c109323fce28385789fe3098c7f7c205049d3fb617d8e229fd70f647e64fe9898a388a7f3c42b08a53f96187838b06713f8e23586950d113f7e1878fde9cd310ac7344fe18d0a1baa7efc38b1d3e0ce4331c6630dcd3f761d48fdb87b610827ecc3d90ae53f5e1ec83469fab13042bd4fd387b63c227e8c31d068d3f3e25885729f9b109c17384209f9712ec2b94fc988a23f1e34386a2855b12d42b942a38546006c1564fc5808e0a0c1524fc38c9e0b7a7e0c3e508293efe1ea831d06913ef6330868b08a2143419b4fbb861e198419b4fb98a5a15ca7dbc0eb0ab20e1a7dac55904693e967d28faa9f670c6c1a44fb18ab203ac11a4faf836609527d6c389083d3eae260849c9f5310f42534fa78a3615ca7d2c69f0c953e8e34084129f430f941dc4f9f8dae158a7cec6cf0ac53e6e1eb8f99822e0f2a7cbc441087e008a7cac06b00d212727c9c5150ae53e4606a83489f1f0e342b14f8d83ea09ca7c5c1b309513e2607f81269f0f06cc1274f858c9e19da7c1c1f50a093e0603580651ee93dfe03580691ed53df613285891ef70bd42c34f79893e157c7bbc6d10d453dd617d82dc8b07160c1284f739d563dc633a8f6f8da2158a7b6c2650b0d3dae216849e9ed30c441dd4ed99db211aa78bc1431e2e01ba7b3c04700ed3d96024817c9ec70ad476e805a81cb014c1ad8e8f1c2e03927b0c02f00a6024403786af0ba216d27afc1d704b93d76296817c9eb7110c2534f598b9218a412e4f5787b604b27aac02d056a3d4e76e805c9ea300ec03b4f4f87fe0c8c1e44f4d878637ea7a5c5510b0d3d260378f1702893d1e0998eb09e8b04f410c80de9e870c8c1e983f307913d06076836b02191b7e0ed81510dbd3c4604a80331e213c562598f14889716a402d44498896112279fc52f0ae53cf61ee85729cf701a40ee8e7a9e7709b47614f398dba0a9279bc1c700f13cd634c8f338cea0ed2798c4df0b0939b60a58ec11cda0622797c55107f61622796c0271e570b64794c05d1d5b3ab40384f278b6619741824f25896213642554f23838a15ca790c1df0b893c7e135820504a93c7620882fe9e3709e41594f19816203b278bc5b70bd53c5621e84ac9e2713ac2434f1185b201c2787c411028917fe07085ff031913fe27f85729e1b048c03b4f0b85020a92784c52b0ae53c1e01d80629e0b0d6c0724ecd8b823b32781c33501953c060ab8176839307242b94ef384f20ad2764c5510b093abe09185729d3b19ac3624e938ce20ed22eec0ad025e16d42ee81109cdf01bc36485b88dc70a0415446df80de16f40d746dd850e0a1429446db80b61b4e7378e7e8d9715441fd85848d9316b402d42398d0a104a118c2310a4208e22cece9305690c66032859c82ff01540bf4317862e0c6202fc05700bd1b1e04d82fe8d87015c74e46bb80ca3aba358cdf114591abe0988ef28d5b04c47644601826218020d5c1db03551aa6024817680b7014402d405d80a20172030c05100c104460338110831301540c4407380ca01ca089c06702250ad602b82b480df019403742c980d60b22159c05705650ae602b82b8856f015c15b418d80aa06320c5c0550315039602980e481c3014c07040e380a6038a06fc05301bd) (ReplayFast.packedGroup 6 0x130435291318dd215ea68dc17508c1345e68b8d1b0aee3462897c6d11ca544b634c86a2a257131481151299f261622744c0531d11449e1c88838a24b0e4456d51238a66381a890c38b143d4476177858aa233151c2c451178166036a630c39107162ada607cc61081610446074d239a0e348c2078d2498c330342078c60a1cb0eac871c245188116f60eb85bc9df3013477c4f4981223d2273dc1391cf5427604d90f89d4f025c75350478ada411a76ac09b1da9423e05081f2a04f01548135081812e0512072c13f01c9166e04d859aa0cf12d48724fa98982420209dc13b21393e66297908e9d7702b475d406f805e01ba796c0951e593c360ee81a89ce3027c73846c383be1b0a747c0571d1d1aee01386ba9c4b0f5c88e4cd387aa44620bdc04d02f5333e01790da8f23090c833477587ae3e62357c0530d5d1dce2598fa88e5311c48714705848640da380c0431e19128e2518e248df712e425891168ddf446c03c449d893a1bbc25884b50e511bbe24e87750ee61bbc032806b097212dc37d817919a51bee25b84b90e011bbe24e87910e5212dc24e86fb0f221dcc2b8806500d21bbc667806700ca43bc17782eb036e00840b182d1022e0f2c65f8ccb198a147c38246ef893a1bba667c1790e02333a88dc019036d062e233818a8ee7127437d911b0ee5447e033806b00d219c434f8f7f093e1e8428683ba8ee71dcc3c8872900f2010c03d90330ae2019c03584b70e4644747bf871f0d4e19e41dd8f69061a0d3438e511d822e0f3288dc49d0df61e4488bc07b00f2006400d82d1036e41662b887a5822e0f2c29382548e031c040b687228f2312e43ba46fb893a0f8437d470588ce11ec3b846fb8ee61c14377c6fb09721bba382c7050ae2019c03580650f221ca425b87231efe1a9c328867905be0ee414982950e3e1ef438e47918e0a15c4033806b00ca12ec25c87b71efe1a9c328867905be0ee414982950f4a1e443dec31d0f1703541a647738f7a12e4393476f85f6104a3b1c06b0f3237cc3d147158a42093a384c1e704e51bde37b872309661c9a24ec49d0ee612d438a46f7897612d43da449d8e0a15c4033806b00ca127438a84bb0e121a8c35386d10ca219e47c082df05ba0a4c17c86f722360a543b787b30f161d8c1a3830d063a0eec3cf476387121d8c71f87b08def127438a84bb0dee1c2603580691efe3eac3dd46f787c21c1424e87150976019c03580650d461a9c35286870ca219e43748f8105be0b741dc82f90dee13043bd46f78dee1eac21691130e111bde1f085710ef615e485f853d0dee1d8c21346f78f360fcc3d3449d8e0a01ac03486f709761c441329117223e1b5c353911d20b2127288fc3e100ce01ac32886791f020ee439083f70e3d447629885470ac21caa88bc06b00d2162c2c484bd0a62151c24e872b0f2f1a8c383c6d10ac11bde382806700d601940349117093e1a8c35386870ca219e47c082df05ba0be4383911b0ede1bdc3aa83bb04ca0c4c2c485510f2d446e37c90870f551bde2b882950ede1bdc3cf878b2233045c87a476f8ae2108a383c06700d60f841dc876f22261c241fb8706a22f019c03580690a1a10cc21687710eb2153c13285870b1212f424e86a70ca219e47c083bb0edf445c3d547638eda0e8c3b782950ec51c1638284bb0e311c163828780a22f0fdc3d047058e3212d43c18f7f085a1a8c34391130e0944561028232a22705b422951119ee237ca7b6c54f1ed9443e133909e8c071a2c301510d803a005c0be510b82a60652884c0291e8d441e13c82b8a20b3c64086418b9ec6062a881c04901b5405e14a9016a2030f641a44b878a8214dc29e8b86a1ff15642ab82c0a1fb2b7c57284bf15d52b7e26284c115bd387612a81b91c3943ee14a88b09cdf009c73750f988220c1287bc7e30fd60a543f2417b8372117c0aa817aa1eb0c741e54319812a0c62879c4470045438629990e0a1e309ec16982c6a1df056c0db4e6f811e39ba753c1371d4e39fa876c475032d43ae3e3816d0fd543a60fb84b903f9439e1ed90cca1cb06cc0e5450f898a15ec37386230d1a086c287846a9fc710ac7f384c51fc5438e28e85170a4639340c945f38be617ea849c5350856424c2b050c9a1921582851c467214543867218578a153052c85443c5878a046a7afc17708c117662ec86291ebd40c60d4860d20613c5e0488f168b47159418885a2a1bf04fc1ad80e0a1bb15cc28081f88cd714dc1af866b1f3d436e0488070a1b3156411d50d78daa159286ac30d0a51434e03590d28b47168c19b50d38132067c0ea85c11d0e16a4001805aa1a305440bf45f983b617e2736c19d1cd9433e3708e52a19b12e42b950a9833642a2769c4e10b0d3b067698ec0a197157c864c5970d99431e31e8e951c2a171400480e0a18b148c28e8382a1871234245843b08c136466c8819d034236cc2818d9c9b2335f46c8819f0a063602860c45d0ae542fe2998578a17b0f542b94f63802600147b150bb83ea09d285cc5010ae542de10090b69eab09e47aa4c85833606746424e8d9d1a07ba85bc42b1fce150c31d50b58c620a62859c57d047308e437550b187ae045c09350af837207da856c26504e542ae1eb85729aff067c0ce8d7e9dab16bc31e8ed49ebf04cc7af50a983aa05fa0c5c05f0315429e1028250a14b))) (q (q (ReplayFast.packedGroup 6 0x12e42b68571236a1f7c1e387dd0a7e080414a842d05d60cc48e186890d22165c333830d061e0cf43f383892329470e0b184b9096e470a198c295085a084c8e69017066218ea8f3c163097241643f151e582c612e482c84b70fd5478625b84b9058647948f387ed23c21fd2119c2051fe2098c2a6823f21de08ca8f4c16d1131479e25c87e2a3cb12dc25c87eaa3c700640c851e1a3a61a8c34391c2878f155c8be8ff1078e446c0b091ad0045477e1f38578a0b315c48e59058a3bb1a5436651db885614d470351d98402150c2cb51298d42474a249c5470b09058e249816322521f7c1eb9154a3af1a3c84451c1897a1262849c5350ac1058e0b187a509261f940b187a509261fbc24981630f4a424c23e84830fe614b42b983c104a6095c8a9c7f522a61fb2849c49302c61e9417590930fc61fac3f987f51e121f7c1e08ff123ae094c3ee86e504ae14fc2bd84c909021fb2849c7a50fc61fac3fa90f70a66424c3f691d70d9e158c1c4838d23821f9a8ebc68b23851e961eb87a4a3ab0e341c88b489ebf008400d8f5ea3a710cc2648498a3971bbc897c1170251058e2498163226a1f920b1c493225e058c0d382c3226a1fbc89a87eb1ed61a8c34387e3238743ac80b516983ee44f2897c01d036d058e88d816300423d7e14782831ebd058e011816302aa41e615284609ef3011403b44939ef2124c78483c104a60954102915b238e09aa249c493226a472a6ddc16d1159124e89a8493225236ec40f4ec983ce072a6ddd135092636ec89491b709ba0b0c4118819103a1fdc1c884330a6a08042b186cf0d421b0424c830f097a3b2440a4dbb87a64552249c493226a471c40f4493892644d47bc91c723aa0bac4128823102220648df85150a5a206c216829523860e241c6837d10291c5683c837d04d61c52249d135238e207c7bc9135238e10248e991d505d6209441187c90a660e442b186cd1bfa188489787f7048a0804249881504d6093c290838708fa03748b4881c892737f4299830f07ce165c85f84931b75475629383c704a944be4118533040a095412783c704ae3a7c2bd8815099244bc40e5189a3121b9a8e9d135103244d440f9135104644d41c8881b104a204421691cf852a470e2288e051c7d44be2ab80eb070d3de689a912f0a5a46fc8e191b92252204c40f882309ba069c1618f78a38744bc89a84832386472e8e38812a387470c574912f238614b48df91350ae611f41e0887f10de21dc2998391103e07d48be8807040238fc3ec82730d9a061c12b86210435470e897852d237e44d48e191c783ea44f28e1c823034e0b0c23e8f79903a10cc29a8f79103146fe1e98572a27b0b8c89e51b5865604641e5512f834e44d416191c7237e44bc2408aa31ed61a8c42a87cf0d0e45b2897d135237e471c8da88572252069c89a82c31ed61a8c42d912f10b146fe8e391b5225207d40d391350586472c78483c122fa120441a8f6b0d461a9c35286870ca21ba48df884b0ff6210c29f84c92385472e8e391b5225207d40d382eb226a0b0c8e58845052a21f443f8533212621dc8e791d18ac61b3c330833d042647328e7c389071a470443051cd8ac61b3c345866108aa0cda8e5cf6b0d461a9c3438651237e1b444248e531095472611e826ea38f44d4418512984ca44a42c483c1238b148470c51c3a37a15ea8e0c323232946fe14a901705be059c03681d0a37b095c1394a7ba12629ea8ddc295212546e62a382ef0b0946de13485530b1146d689a8813034e44d4161881f103620447b586a30d0e405c0b687c896a72dec1c58b52a367152c8d8c3a106f946be14a8e20a35b081480051ab8a4e09428b0d161103544d61eb811722693c7e08d8f1ea3531c542c451a79c52457a8d2c3112191468e08d8254997f019c0328771206a119c65f51a18aaa11ea8cfcdf7068e0d2414180d100452d061f38b40a30b299453e8a6f14b2270418891849f4719cc7d1519d87222b4a7bcc3911ef1466e1008214a3330c94011412b8622158c36786610ce60ce47b480c5021e04aa8cbd15f07ca19e43758578a32b15541be50c9886614d486451938a960df2896c4330a7644b28c8c6670d21463e2a7847aa31b44bc373518b87222b328bac391159d44c629d84c9094245d43528257226145d618884330a76128435186a70d3219e40ff91751ed146263688e3ea30f02e408d51859be608042198e28a307144419c518185261182717cdf31c5e3f928bfc265223945f613190a6a2f71b3c2b051798da215928bbc25722eb043c12851738d6a13ba8b8c53b098a15e28b7c42d222545b60b68fe6a2d713042648ae0a2d3061c10f5167848609c28b2c2131a2d458e1f283e716252a661c78a98a2c310b424f86a3225e208a716c55f062238b28afc31120ed450618890770a6645028aec3270a51456e2a38f30a2b303a41c3515786223da47178336a2ab3e4c7985153899237fa8a8c25104ae433a8a7c4c921c145367de86cea2972e041f28b709c5b38b483b514987ca433a8a3c6710cfd45161228102a287006c0be51419c5a158289fc6711ed144f61778504a277153c242513987220cf2882d105021544b689684a08dc31b842b144a188661324250513782aa118256fcadf15cd3e7e33385371f3d44d61e585190ae539662608e589c87390c74f51339f56) (ReplayFast.packedGroup 6 0x294452383e5058611f421c8a4a8fd304ac3f48a51149e14cc2168eed114929060b68c128f2f14cc3cb91d2947b406484447e98256292237dc38f2221199625b8665148110e68e98e6514bd04ae0b1843922fe04ac29684b7148215cc1688f31227a007c14782830a4211840dc8a7d0fd104ae21c915b025610e426e917f14fe29d451e829514f504ae21c917f02c61bec8ad812b0a5a12dc2b982d107b63cc489e801f051e0a0c290811b1c3a118253cd05f0d2104ae0b186fb05c610e41688021003e006c53c8079036e04aa53ec3db234529ce1878b4482573cc42988521058629f42b8841f04aa0e24087811b14e604aa53ec7df07b6455253cc43902c60bbc1688f310a62145429086fb0d96007c16184b90ae60f6c08d8255034e206c7b586a3104620543688f8e948312dc8b446fb8df61fa6241843922fe12dc21c91b702c60b44798801f051e0a0c2a88461048a3a2c1d58a408e2b0a348d846fb887246dc26e816305860b441778f3122b6008400f858b0a4214c42a882650e2a15c425c86fb036e0954087811b0fd246145398391071a25d2539ca730d9e157c4ae898b052a455a539c6731ed2249a3f4c12b23aa2d4a095c99f0256260a38ac16308720bbc2c5826505a2008400d82c3227a1fa438a4a5b8242073a3f4d1b71e62154429885150a42456c26e81f70ae60f7c0be87e9039e069c7b586a30e0e461238acf310aa2099428a85210e2a07da520d1b71e62154451fc0ed02151c562b983df02fa1c543f4c1210376095238ac1cf049604940628a6914ae38bc52e4439887215c438a82e308451c5621c84b9128a058c21c82d10e2a120425c8021036e12dc1618a3f148210b452d8233127a0c443f489151322080429f91a694b7249c3f4892c94832af43f4899a947f12e44a5471582c610e425c82c3147e0b0c0b1843909721bec25b82ef05a200840db85710e2a15b45208a5b1fe2475c2998a73062236ec216895312220a5410085970662197c19d4a7393020e442998951121e0a54100856306621b3c330913894b700840db828f051a0bac52d8a6fa35a09ac127852114cf064423d4a419c5a267a38ac2c305a200840db89351fe226344cc89b30fea0e4448e8539025510e652082e30872299c52082e30e2a14ac21c857307b646ea520c7150906058c21c871505d60b44010801b051a0a0c0be8aeb15822b5c5208a6f07da0f948d98b4c94df363c0b688be94830a54548471588721c5452082e314cf421c3f74a4188721c5417182ef1f06421c40f47158872058c38a8a4094cb110489b4a41858628fe4d68987132645044d5471582c610e417182ef1f060b0c5308a6d1502450453f44398872058c38a848305860b440108481036e28fc216894b14820a5422886890d3e474c4a14a4192a21fa44ab4a3f95ba2af456a87e9862210cc264853b23a62a0c35186e50d3229e42bd4715887214ac0b1857305c60bbc2418f830e2a1d5e1ed880e8e2b0b0c17182ef1f0612045178715085a286c14a84510d121a7c8e98a268e2b2af4534915f0cee1a948e98a728873058c38a843914de199629682e30ae60f6c16882ef227a007c14782831f060f1c0dc84608873058c38a82e30cca0bac16182d105de008400f8277051e06dc3ab8439210e1fca21cc7e908723fc40c8908702360954129852104ae11ec8a9443988720e2420f83db078d1fa684387e88eaf421c3fa46658e2a058c52082c305a20b8c177801f04ee3e0c3ab8a65062229dc51f88230cca0f6c7d6475794ce10e41c4841f07b60f1c0d3916088730c442998e3f1ede1b3c36686750cc2447c1da8f6906720fbc06480c7041e044436085e3087210b43ab801494cf299c1c4841f07b6205a538c04d0551290617182ef1f0628ba38ac16314821c54537cf5f05a1296e1618a5b14ca29c45374a5b858629f452d853313222a0c3678e52950710cc18886730d421b047b48f1f094129f68a089268e2b471c5208a2f0e2a29bc0b182c308fa2b14538d15f07ca19e43758a7d14bf132429d85788e2b297c0b182eb05860b44146847d14b629c41c4838d15962ab489881a70e2929c671f86cf225229aa52fc16305860e448a0847d1c7e1b3c35091d314bd29060b182c3148229c454191cf133e475e4c5831120b210b433b86790d4a3dac0d38ff11236080429f86c4a39f0b0c2998e2d127a36ec8e750cb8402432a8e7c42d239b3bb444751c3852a3ef2716c9832282263a6ddc311085a14cc8af83e50cea19dc33c86990d4a1bac0ff8f6b1fee391a541c98d13660c444d0899912be0e44332c29523ae199419b4a719482058c1618935124e24a48a089329483471c0b18a71148129e612b81ff049d29c61618a7114de29dc532915f0cea1a1c51f8dbb202d29c65118533072238b4533ca5d085a473c51a4a4182c60b0c5418a7114f20e445338a4106220a5419b86650d1e193c352901705be3dac0b3806d034e073a8ddc2ef1f06207a78fc1a71e3d41664c5915f132d3c7e08781ff04a90f1e08d8f1f04a5058e0b184b920b20f1c25c87e4a23b32b41ad8cb4878f058c1e3911d04ca456c25c893309ba12e48e18921237624b28e1c4b7097224aa1e3c163097241641e387eea36b0ea42105195834e3fc21e3c163097241648f091e523ce1fd40b184b9078e12043f943c782c6)) (q (ReplayFast.packedGroup 6 0x178c00a41b7836e24cc8f5c23d23c9436607590d8836f247c8eb816122fa47840878ff1036e24fa8f2c26304e106de0db84b70722159436786d50ce616848f289ad12be26348f3c3111c05479681f8987131225443f4c2fb226106de3f481b70032008415251e19fe243bc2a9905ea3af058449c51d381d62a627ffc52d08763ffa8e7c2c5228140fe188903ea38f10043ba5013a02615828e2c20b049d143e29f850ea377080429c821aa3672d941888b2c98c33a7c71d89f8953346cc6308a99154d455e8ab8b64a373323412751b3953a2b441c68aac942314cc29c8535142146c62a3826522ee0bd47184fa39d560f8c7d151a785da46e28c2c3b51bcb043c6f25147886612fc24d50c18826451c1dc416182c20f7429690c0a26f32341284de587c246c26d7c98b1d5625f26b8cd711bc6103c6f24c8d841629ee10680228f7b35c46f28daf191a1e2e09a8ec082c30f743de8e371b761e2c89b816107ba269453d881784ca07e4139478b8f1644dc0b0918504ca24cc6f888168f170f748d3878a94f729ec1a351b1a38a45da8d6c26504e1469e1ee91370a3e45dc18d816101aa36ec1a78a7b871224cc40bc9b50a7224bc40b8927058a24820b0c52d040a09a42a9824f036e29ec0b051a384ca389a8cfc5370a7227d28c9c20504d2154c37d823aa30b147c7bd4a7b8a4e147c1ee8269049e43bc11d911501f229ea251c24f094614a28bdc0cb1cd605128bbc2650b1144de89b9169863a45861ee8117079e0bb4669423989820bec11c515b898242fa8aac2c51f5144de89b894a9b770f746dd515385f62b0a89cc2fb15cd44de49f8f5f128a24f449b82c51f52251a7fcc43309923fe481144cd9c6e13327f6c4c11fd944c626084ee847308e485f51299fe2155c877905ea23f0354096511187ce294a82fc263047a445280cc10f1c051c1e38386b69f5b40447294f8f86360e641a34f83898a13ba7afc3dd134b12dc7dc443987ca3ea421c89a49e3f069c5a94ef59fea0ed2716ce1302ed36ee1d38a7a969f03140934b41840a09a41284a83834e2a061028269049d28561eb91cb0f49270e14182d0915f19a433a47f38a6614e450a441f8fe6270c17782e30a260b44141828d083e04ac457881e8fe7107c4e1812b0fe61fba53dc0d5069d270e095841f0a5e0f542b984b919a61fba3f5c17502e6008a266c38f1565107e09584cd0fd60f641d182e3083d1fae266812b13860bac168828d09021fac54083dd05c60bbc8ad8a8305c60bbc4178a7b0a26203a53dc2c314f61fb2541c94b0a262092540c9c302561334168828d0a5e15cc25c82eb09021fac8ad82c3129624fc4a18a7b887229d61f28ef494df0f945a049c38256133424183a71501266e0b6888e8fd70e648c944cd8fd60b44141828d025622bc17782e3099a144c4cd44cd8fd604ac26687f385a20a3414188ae899b13343f9499b899a208a48ac3ed07ca2d3a457c3dd0f1520660dc85048df743bc12744cd8fd604ac37d82e3103245fc266481987b2108a266c2d100420b8c1778513036e3fc4141828f051a09dc00d866505d614bc161881907ba467c1a685730712031424e8513115e10b4289899b0a661e5c2b18eed0d9e1b3436886190d4218847b58499099a245410086c1042a05a40b781a90c1617f42fc821f00a602bc2c94915922a243c4888a670a42293a4cdc513150522be4d085330ac61b3c3688983131e1a8452791d30a42299c4cd481985c60bbc28982d1004206dc147801f05d6046c713917d04aa095c2908a6705c60bbc28991528df71fac09582d10042006c4578a7b1e62154429882c30df60f748cf9155071212e440bc5630d9e19cc49489271be6249237dc2c31032205c37d8814915f04ac53d87eb05a20a3c146801b00420bbc175812b0a5e0b0c6dd842d14ea0f748cf8389115e14cc3cb8f9d004214bc3508f6b034e29bc51348af915e14c429c8529040a270a457ceed115d36ee3f582d1025614bc6dd83dd219a058c4954dbb8586206440d8825102e11f41f28439103929d62168a751049363e1028f9896a7095c1294a7b87b229ea5a4c3ed16912996292824e8fd71fac09583d50a5e15cc25c8cd30fe51fae532812b0a5e0f542b984b70972334c5a985330fd610b477687c696a70f54297857322fe12e466987f4969b38142af4ad59dda2202541c91d0a723bb444c4a8187aa0c741a38fbf0506012c1534a7f8a6614d45854a7d8aaa14a2532ca650256334c3ef4a7b85c60e9420f4a758a663bb43e44a658256294629784b92179293e1f286750dce3e8426ed1771c8d058e25b8f5e825704ac0b1896b0256058c17782e309723e0c526416382c604ac52782ef09020b8c289848322b60b0c4b8896923a61a8c34384dc949f04ac50e49b78a5608142a685288fd329940db4665896e0b4417182ef1f063d7a26ec96722de22220b1c4dd22fe04ac0b182eb05a20b8c1778021051e144c0db86650a2625ba332c2e305de3fc4289890b0a720b8c17785131fe20b0c3328a670a42155412a810f22f619cc4b183bb0d8b0c4c4b046658a2625c43cb89688a2712e47c144dd82561994527812b236e26dc10084dd149610cc0b18539148a0b0c1778f310b16154412b8a4306261b1428985970cf2169436683b5043a0d542af46658256058c3f48665148a) (ReplayFast.packedGroup 6 0xc5c4ae89ad072247a47024b4f931a0c444cbd0cb1239257618b8970912f225c0b7899702de484418b920d136626ac2168b4f0a4e081448d8e2713160c44732867520b20b144ae4e2782de26cc08b83d71f360f3c1f082c31c4e095c71d86e50c9a2574094829500da0b7a5a7c16f135626cc5a7898b06220f94715810f207e19d433b86790d4a1bac7fc89a71cca44a448d4e65840214fc34c4e2ba2fa094448d8257040214fc81c8e3a969f05bc08b83d704a2095c1ff8b4f1fbd29f6293920493630c942228a7c9227399424d4911849608ea18bc161062e263c488831702c226c48d1810f022e38ac8e583911306244c29c8f732326475c4bb51cba3c226c28c9c3911ee2260a715c161062e259a4d8c31723f1244618b889782de05844cf4317a39615448e38317112e26c490c91a322ee043c1f0919313262604488842d062214e41008e2aa4330c5c49449b1862e259244bd21f062f472c8e38551062e225c4d89218a2f345e433a52198722464c4978927120a10b418890ca912f472c18b816f112e24ca80ec2c505b5225e4d5842d238e262c2a891a322ee043c1f0901d0cea1a1c8898896a1af1a3c86b4f719ee240728f7c4050b090c5e8e591c72422248c8d18265021e464c485896b0e3a1c6c4b18539085a158451e8e070d9e00e40b491ef243a0b1418b4e059c0a1592818c1d32061472e90c89752396478490c921b243e0e341878911219610b44c9521f82de265a90dc9652433472c8f091a3022e486490d8391243e25ec216897306222434865c5392195487e1c891a3022e043c29b8f73130e0c3c29b842d2196243a90ec6730d421b041db81ff07c2093c2c581a7097a126a90dd219239647848d18117021e05bc4be830f242f485c21689aaa42f36bc90b891aa433472c8f091a3022e043c90c46fb847a1bea90cc96112d610b44b1890b06263aac90bc9f70ce948460b7896ea39724a49088923241a0e44492892f0a6e472c109920aa423248c906811716820e44492892f120a14dc187842d219548360b78932a417157c702ce0520a1472e1c885630d9e19847f283390622294a799c29515253a4e0d3849e915f0c4c45783b684673a4c344416f82c205bc4c7816f0466264a714c257241508ce11987051c511bee10286fb222908ce8e5816f1c5246c44cc898112ea08cc21683ed0626254c48882c513ee3cca905c53d06260fb4751857ca3f7165c344905087ff0ffc3ba4e2982de24a269ec3dd242127de10085450d312556087812682df247c382891f046647ec0b0816f134227dc8e58a6f1306090c13882570afa1b94339899d12ee37cc162895482df247c8fd81612396101c90582331c520f94121920d02de084c6b68d1901a63c6469e81311e2e01e4671520d84860f949064e29935a10b44bf895f123a0c4c16282010a8a38a46f95215898215e4909ce8520a148463c8851f241148360bc8d88a41747ec8e5891f0466263453a8987085a482c4c4920d07ba25cc487853d040212044c28a5f0dca1b041869208a41b263453a824304e2095c90686e50d1625444b1888d02da405a907c38b235d483674f8e3b13e5482e905825722cd482e4c684c114ea15fc37485a1048641b413a51cb822e481429391cb04a93fce7f9849a93ef14f429f89f6a41303541d38348a2230f948885207885a126a8e5c3d7239548161eb81171f36180e17683ce834b180c0d252038866150c25f9201830e11aa718ce3105ea44628ffc0f1024d22be4578360a12f425c24c51fd80420cb28fdd1b1123d47e60b0892aa3ef188410e51f5852a3aa48c884569e033c04011828108c13f0e7e18676a01f0c3c8304fdf93663f7c4be4fed8a6e3dca7f4c4bd07c2124a76cc6750cee1b4435285610a0e126a711d00f09ed285614990c293470c94294495989823eb24abc5cd0c7110e617d8946836f0f9c8b84161836e247c119893f090611fc0b08117234628541f089370872251c17d894b0982388c29d8942887344e44d689a9122e25644d14161890611fc119816112ae46c421c49b1880a45da35ec6850d7910e676c8439127a0b147d4894a887326c44c482c508713b6689c89ad130e26a448b89a307ca256629f8fe892af25344ac890912b6254444389570622080421984bf1db126be17d8a2a932b0bec55242dd9d562bf48f38b1c847309ac12841b782c206dc8fa811707ae247c8be91a3142a0f8411c899712de26ac4ae89b3135e246c17d85a70dca1bac326868508260e2c4be8129064601b41e782c305b9169e260853f0af108e60b081b7022e247c8d18a1507c245f48fa85a7132a0e447f68947047214e42b186cd0dae37f4342915b08260bec4af4239921208e448e4fed8fe626a44ac82fb0d0526561f0896b12e225344b685331fd9169e0db8117123e468c50a83e123ea26644c989950a66169c8ad51f587ae26928f9c4bd0b09464e0759192a3e31634317829aa3df099433986a11be637948f78960a38347047a551ef9e9614348e051ed814e04428ebc3e11edf15448bb4de5876a37941dd41b7836e47b48eb893f129224f41c88311126e241c29c8f6f0cea251448f9185858a461470151ed82c224e449f8949127a47b44a59141058a25128f6c311072224244af8959040214e48a083e51ede158c37386cf0af2124436041118222)))) (q (q (ReplayFast.packedGroup 6 0x2d0e17784ac9627454c5444ad5a31a42fa53ec10f04920ee41f091a894eb06cc21e84b514a712b417784a8935b14b4855499d8aba122a4cbc4b513270f6c2b94991896a14b479e498b92720e3449d497d822e0f3a4bbc34f12eb40cc09649678a762d5a1fac3f519a525761ed8fcc925f0a04160491386220c3c5a148e99d5223a2487c53914792436188830f14a5225e26090111c7d222e14a8a9491030f6c3f9c39f20811c961328f2e8df70fcc3ba46ef8d1645ca362c3e10849125e184842687ff14f444085788663191432a43178a7a0fb41898ea30af10a5e1fe858a82df0c3c831416186221b12094c31106262c6a088c111025205844c7412982c204444ce82971c6e05841ff81ff02de044418b89a102521bec4c1896707ca0c44392412982c205bc08886fb02c204440b7831713420a5c3ba83e10a66158c1eb81170d9a37f4094857c852f058414b83ff0a4207fc293816f022248143778f7d07ba0cc44c189a112ee14cc537856306261b3c36686730d421b046fe84971be51bbe088816107fe149c14b920502de14847be89a114de1bbc4c181ff12ce25dc18787258a66158c8a086cf0d9a1a843608dfd092f125c2488ff287ff0ffc71b816107fe0a5c8b4816f02221c941c789768e4b260c4bb853716260f8c1898fdf13410ffe39283ff062e05bc088816113421bec4c183e50a6629d44b3472582220584392816f062e1bbc4d08a6f130614cc2b1896712ee0c3c26e472582c204440b786ef062e045c1288257134214cc72189768df70e444b346efa3aa0e3c58b4297822247e20b7c161022205bc4cf4111927e1bec293811107ba0a5c198c3891f210a5e37d833102220a5c377820511161fcc4c389ad0e4e1c9448b83e50ac61b3436b8dfd0d0a391c20a841304b2096c04f8e7491171bec19885211efa24ba377c52722c10a5e198816f13550446198889702220e444b541118df6081444b8331062e1fcc3778987135a1c9c392896b122e0c441f290cb0ac610bc21886cf0d9a19843398dfd1d520ce481f8e47052e031c08846ef8df60cc444b83170a4e3e6c1f0811707ae08143f989ad0ac61b346fe8e470253095c12986ef0251044609c81108663222c71b890f085a0c5c198839112e214cc776888886630c5c486890f085a1bec10281ff12ba244c21685331dda432c444831112c60cc44a8490d911638dc37d888b0eea0f848e3890f121a25ce1c88938921b08144868913885a24742998ad4921b045c1eb8527079e0b0c0ff85390ac624344b8833112bd243636786cd0d4237f47b58f1f1c8d22360ef808c9117243c37d82050a4207fc2938913240a3df44b9888d085a25d42998eed1116243418989090d320b1433a8df29117432c189888a92eb25fc189899692e725cc4c6495d969e25c2489c913121e10b437d8205124e223471c491394fa1bea487c90f1c6e225a487c89707ba10b437d820503fe149c0b79205123625f44c5854506261a6433a890f1b5d1bee37d89931ee610b47b8852f12ba1bec489831b1fda266c891899892273dcc21686fb1ee225748b490d71fe247840d390ef20be14c42ab8975130226644c883ed0992244c2bc50d7885a467c8e64f738df6487a222c44521e53dc637d8993085a225c37d8f710a6647327b8c3170df62662750c38d16a1269e08b825092f70fb426e495d8df624a2440cea106c11bee4d386fb071e0e44440897b1c6e25aa440c9a70df60e4421688810a663bb44468e37111122361c7893a9103269c37d838f12ba38dc49d46fb911a269c37d888107ca14cc2b184dd0a1a3bb444948818df622344d3895d0a5e220418d892f1fda26b2440c92f135a2c4c4bd46fb911a269c2168f710a663bb486b8f731c6e222418890cb1102098c2ac86faa1af10b42998eed1ee6222c18990cb23d622027efc4dd0ac53dce21685331dda220a7b8c95d1c6e25741ee888d134e03547b88127025a043c7b98e2b12fd3dce1328273049e446c8124f71885a38e449a8b41021e38ac4924e39924a0c4c86589049c4f0c4426ec6cf0d9a19cc6fe84dd076d2c4e29b8e19021e3dca53ac6e104ae09440878f708dc314cc37049b3821e38aa487c10f1c7122364878e371119258686b8452911b243c1ff8987134e243c4ae853307fe2232198c5630d9e198414a83310679243e4d3890f22d225844b9c9870a6622324b0c9a7121e45a44b08b73168e10b429b8eed11dd25864d389b3121e45a48f08e271fbd243e4d989a712ba25844878ff121de417c2ab8987162629d48a78984921f261c589842d12c6243c4b98c61861e432a4b0c9a712ba045c1288961240a095c1868c6112f641668c48e9e98c3045c8be8533085a432c56a49b393660ffc49349b3934e26cc2998c6122d23f7e4c3888d885a2232630c9b318c2249a589c38f07222c4a630c9a7022e094412b8c6112c30e3c1c8896098c314cc7218924911b3bb444649b392ba45a449349a7912e38dc7ef83ad02de483463091e11fe245f4877810f20be155c4d983e5134e19e46d749a78dd626ac52f89a698c33f7c0b7905922520f94128825718c21b9c4d5891b12fa10b41898e64a0b348347ef816f20b244a6087897d075a0c4c90b50599c3226ca7f6c2650aa2128c7a54fdf912e05bc8b4898a9c570e3c7f64e278a6e14e44f9495d912e) (q (ReplayFast.packedGroup 6 0x19cc4fe867d07e20ee44c043f184b615dc5b2821907e2344a5b2ccbd1a8634d46398d2d1a762c1e04a8ec08cfb14cc2b186cf0cc2433c33e813f07e234146548c691a12343c3c5c0911d8119f665d8d2b1a7234cc69f8c6f012a1e2a1f8c13f014a1bb42e985db0b9a19f40658ea907e129ee4a485330ac61b4451fca4f127924560f28577082a104c099809f028617b42f485ef0baa245402980e10012170248acd411daa31c2376c0a501c10da60888239036a12dc21e84611c3e11f40f8852d0496091c092804b01e203fc83c8f0102c61b743b9855b05ea0dfa11cc43d096e136c254421183ea07420f8c23903e242ec8198a3e83e312dc53d81f1087a29d46a241f1847212dc2968573024245f453d8d6d04da11f40cb825702460f741eb89931e0e044433280750396069c1238211054a1b742ad836906a21bb407c84eb160e24546328cfb19fa33dc67c8051012e0754033812f03e12c1e0298ebb160e352c6aa8d6118ee357c09890d2960f04fc58380a501c217542f682131a8e31d404b8142960f014c6818c6719fe434c6804915842624524fec9e51d5227f248acd2f1a4e34c46368e911a511bb68be855b06d214c408280dd122a417c64b89d7040208742d286ed0afa280e8a589f307ca15ec2648b6c922b13ac6858213122927ce8d98b0716fe2d94162912c922b34446838d151a42349402a81d5026a027403581f0842308e429684b70ae6048453d8d6d04da264c08881cb048e06c403a847d02460f741eb8f0708c2148c214843f042203e468b4211822245f4136819704ae041406e802301d22a6468589150a260be41088af11422157c36686d70c421a14569841314063472108ca9913e62b444b38aa711862d140948d910dca1b041088c6a93e7433c5088e3f14da1b3468e82111ade165c188830f13e5347668e8d111a0e34546358039026a066c7584915880e2a6406e8257097a0ba46b28af115a22b1469189151b86324c6b18d731d2236d2685cd4f1a1535962038dff1422157c366862115a6348c6a78a038422165c10e89fb0626280a6a7cc7b1b0235f46b28e911a9d35b625b825104e614940fa8d45a066118253dc239096e14b42b9812122fa048c1ee83d713263c1c0228eb702ae09540bb85270a4a29d4332845f1a8a04141d58d1914f5351610685250a4e03b46468d1985760a4264bd05f1422394c44f86cd040247da645c915158908e67af8238968b15f474f8915168929ce4c08f6912c908e625b852d13263dc411c8a3f00ea12dc296899308fa3c1c53984610a46149421f84411916325c81a8d191cf6008a68cc5250a46091407f80f921ae092c68bc0c30045325e78f8254991701d47838c8b1d5e0432645cf07048a322c0668022991735b40114a73847228fc53a8075096e14b44c9847d1e0e05cc22d8a730756322c1228eaf06c9283e2be8e3b141d320e722856486cb320c081802306de3d041b2841f0521322e1028b879fda15648cc852894e706fc7838b8714e604325c3c1c3037e3c1c08e8b8704aa159410282452216321c6de8da9033e230a5c3c6cf0c3206fc0b380c5023a09540ff82149647321c6de819f1b5129ce1228105040a088c1274a3f896e14b44c98111087a118402281771e3e055a4b3cb8712cd271e0c98e4a8c0337146bb8db9192e18046a249b993720f944dd48fb81d2030a47ccdc91bba15dc6ef4129825229ca477c12914e62c8a11cc4b70a5a3cf411c48ab822a049a11cc47d0471227e4e389cd0722275a11cc4b70a5a264c11c81111f8a136c3b94285917e473c4584239808e0a9470f8a75096e14b44c98f0708be22ac27f84fb0a060b9c1eb81230242072c51f82850502227c36e8251047208bc081489fa06a22840ff8521040a091c47d88ef1a2e0e241d5838701ba322c68c889f0aee35bc6e38d9f08ce23e26b7c533208a38fa645cdcd191644246b74a3f850a0a0412282051ee6429c36e822f020922ae02388ab0a0a40942b9812104aa094c102826a9207091411290d9080e0bda46cce3f21c21b3c330833d11b2132446d48ab808e0a9414282810042387c4c98f0709fa15cc0c983d70246048417a88ab11f6094436e82390ab2089454c8d6b1bba04d46ec48fb8a4208141be8245147d22ae7b98245047209ac45081ff1a3223bc454c8ab07ca22a2477c90311f6238447791a511fd42fe2ab8b150a5139ee1d580e9019a42fc0614d7f814e39ea450c8a118f235fc6bc50d7a1b20eaa7f6c55922b925ce4b9893e9b973aa44c04b15840e2c526b6c0e7020934666c48d191ada32246e588a12211320e0748102914322846414b158412008a536d163162929ae82f8fec937f29b42648a6a937b26fc26489bc86d30da41bd8104a17f02e408150658d9e19cc7d08a20914306840cd8c7c913f227c1f288a0a0c70f746fb802301a20d2282fcaf1233a2aa26eccdbd1b5235ac6ee8d87190e376404e840f1d81392e2ac8e4a9fe7336c8328dce9fdb3fb42b28af09fdb1b3c3308ac71d522aa27efc0eb04613ede6438e6f19c13dce7db83aa9ee328b458fca1d0722288a507c53b141d2c5658a83ed163d320e6cc8d7f19053cbe2ad85289e3f04842b946238c461b9a751c0b5016e14a273ac4b51e11390e1d581049c730f945624daf8ad237425abc52d13252d3e25a81b314a5) (ReplayFast.packedGroup 6 0x19f62a68241064d166602985988bbf014c863459d88ce167485145bd82621bb2288c02d00b9137676a8e150d5a0044001900a894300fc71e445993260442163c3d3058d0fc6345845686cb388c2b04327875215aa192c04b05490b761d29100858f0fdc211428ba3162a8a0f8c3e51c7505ae7f88263037209ca095cc8d0046033408a832711f5024e04985bc8253177c2d5404f9ebe11f4094804f1459049659984c91671013e02789a480e711041f8404f809e0f6c1eb851103e229d40b5812b05160eac2038a9919c2375c6e98ddd00660b5c039827b14fe16d42b1862d0d9e0b241638673076235ac09a8f49024a0b72145c51114ea04ac0b5828b06ca14440f884b7039a05cc0ba8a7508b611641928d1888b3323401181151c3904ae176812a86cb04a41ed8f71025228bc14584b70a2229d40dc845b009e05cc0ba816b02520f6c81a89031422158436b86850d9e18641eb83650a0a0be45118e5714410ece0118115226d0d9681a890302ce0f6c1eb84bd21c23a2c4dc88a904022c8c10a80c506c90dc61928290851705ac2888a75009e04a41ed83d703e212dc0e781d108c219f481a84290a4a140c7b88903145e28442b086d106e2288c5108a4f07ca13741d986d70d0a104c4da906505a60a2c86543719fe627cc145ca31062228d20b5c511009e0f6c0f884b702d60eac54c845f039e40d472a88f882d7117c09483db1ee204a41ed84b708b210fc027851103e2073c0e8828314ea0f5c5179035120628442b086cf0d4219840d3816b018a27a45258a31148a293416284a082d7395481a850309fa240c14588f9052614b440c837102d600d446c4459825228bc09483db1ee212dc28881f1054a05d40e7903503a20104069802514ea0f5c168804f02520f6c47c83ab08b22066481852d0a0613f440c4903840a392a47ccc871b0e3edc0ce8da89033387c149828b10320f841b8826b11f1206671f86d70d0a438486789bf137a096c20a8f1702063d0467143719c7e0f841b88819048e459240cd0d513e50dc61b88102851731e46bc8cd11b0636146c58e6f05aa26f40c38a3a809f04a40278a2e824b0f941f38aaa809f144453a8129048a081448183db07ae07c425b852d1ee238fc36b8685024a013c21f846112220eac203841f10320c3414589f31446444448690e11bd637b467990cf082604cc0f2805705ae00cc18c4819840a14a4148822505e60b9440c824e922315644d1404f8fd6013a092c115019a0492027c205039e11840d890350a4614740278023022a0334773404f840a034c02780f512220492481c12907b63dc451789031c7d2436888841492071b346fe812907b63dc41eb8a2f05260914288852d040a29d44f989030dba15644868a4b14da297c5264903861a144453a83d703e212dc15282d102ea073c81a84590a2207c425b81d10252091410283db07ae14b42948ec309fa43fc48149f38d9e198419b8a47148a0f9426e49e986720c445104967943a0e3450f491580c604123c5c4b716ad1b662aa915c87e312dc1f845118a22269230bc2571bfd14461ed851104720442288c12903ed0da627e8772825312dc2968993096e14b479e84b70a5a04a42b94239896e136c89e877282530f5c1b4816703e212dc296823914ea05d40fa81732176073413981a704ae098c123824b024a03ec06280cd01e203fc0948a9920be14444eb853f0402008c10a843f064a185c2948dfd0aaa280c71d4511913e080410a861f0db2394a094c26306d2059c0948af108fa28442af86cf0cc2320c2888339040227c2094c1f1096e07d40e6826304ae069c1eb8a7506d2059c3c5825708fa117c48a812905ea13ec71c8cf3192637a47968dee825304a428949159702282410089f282530b94173837f12ce2a9c0948ad10672198c5a2478b8a6638fc36786cd0cc237f42bd847d19061444100833913d213244f5423986d207c448a905f15320e24088843d07ae08e475a8155009200fc23e8125020a043c126824b01ba03ac13984fd20420b0c3c549818ce23e8248ac111087a0f5c1b481f104723ad40aa804d009200fc23e8125021e092c126827104e608f428184fd20420b0c17582ed122a2bc4508855f0d9e19cc4c68f6912e1245611e898115a22b141f28fa12182275c33c86730dd61a04507841504b6027c0a185eb0b6e24546918cf31bd20b64667491595a20eac07c8351158a0f947d089d70cf219cc29f86eb0d0215e448a8a0e930338fc36786d10ce628fc5394369896e14b41b485728cfb0b4421f828308c10da625b81f104220da41388275096e044421e823908c206d412584fd204204940b1804b20f10fc600c802120f10da625b847d03e208441eb8111047240d421e8461052608f41b482731caa140c27e87730586058c152802500960bb4092810f049a0fc408280dd0cfa417c3c5c78b129214cc44f8e5304021b3c36686730c42087c3de8f6915751ef646b818716511e2e4a48e5307221b445278a9a8cfb29ac33e87bd0f1605040998d728f171e2c2bb8cf31926364c6b98db5160e37ba3c5cd95192a35d46db878b19e91ef66738d8d1bc602543de467d9ae219f46498d931ae636d40ce8f468cfb0fac2bb8d95192a35d46db819d1d610fc611e8389075603e41a88a6b14f60fc48ab8b2c87e314cc2b186cf0cc2))) (q (q (ReplayFast.packedGroup 6 0x15b442f807506fa0de4371852d182a31446048b9f038605f409a8c3902a63ac40cf8c2286fb0e2429685150a320df44398c1518122e7c6268eb7038605f404b8c311872054c0e982f51846060462948738a5a14bc151485f8a5a05e48198c148adb0e2467b856f025a14ac08682450ada09cc42f851b0376093a2b6c1670a5609142b6826d10be092c0e5485f8a5a1f441c88d2e8fa3266c4c7459f8b3e3fea2d2c1250b4a0e242cf8b168b4b1ef42d28125066a1f44699885f0a7205b480d47bd818a0e2401a810d020a03ac11e8815018a0e2401a810d047a041407581250a561ef41c88a588f7b03141c48035021a08f408280eb024a0cd410987bc8baf175c47147bd8ade04b40368a550a5a2abc1c4856f084e0be4519869d85c241ec22b45a58712031401a8105021a15bc2d28ffb23fe1ffa2d2c52b071214bc44f859f8ade0fe42104181833e062a092c389018a00d4082810d0a2a14ac29785190b4a04940c0824513c627bc1be83e10b3e095c867826513e1167e297889d0a5a279c0b6852b13de145428d82f50b0e27c472986cf1216093c34581b320a227aa0c0c52f01d6350a092c389018a00d4082852b021a169429781811636146428a838906fa0f84295852f0402085c12280dd024a095c2cf8265167d049628c851507120df4295852f11be085c28b851b0ada0bd412782ed18d6129c8d081251666061c616418184020e240628035020a169406e85390ac21b34310821f043a095c10b810d020a15bc28a852f0a3206041be8d4a830314ac0868217048a060434e87bd0a5e3e34444818712d11ef6296852b09091a7628b851505ea11ea2d2cd030712031401a810501ba14b4295852f055e351c6a780eb10e62cb459389e50a72080415f8b290f7a10ac236821f0b4a1a72439c2e510e5353e295852f1531351e1c480c5006a0414086856f0a5e0de46a38d4b9ff647fc4264d478a5e350e11e8a429a070e242b78fcc9807025c02e4035806a0cd41c480c50ade14b4295856d1e0e3a2c246812d162e109c72a85031a86305258bc52b224e20ba01ac3890a5a1454295852f0a32351c58b8035180a03d41c18f07091a12245d7847717fe300c72a85031812302c16c8a849807059c297856d180607440cd8888962f14b429788d302da2c5a01acd031a8e35042088167018a15bc296852b0ada3c1c246812d006a03d46a58c3e806b03142b78f07025a14b4295848d1a8210440b3856d006a2fa46a5c5031a8500d601a80a50b7a174c2e680ca9a8f351c7458c1301ea2f6405285bd0ba617347838bb1005e032a6a2c6370cd9340e2048d451a06351e7458bfc9a073a2c783806318262ec401280f50122340c5ec4d45871215bc213852d0a563514281848c9a8b059c062856f0a5a15b4783812d1a8707448754d418a5a14bc593816d11ad34fe08b917c9a773b7453d4d398426476a31dc63b08a1303e2db8cce90e70e246078873181534d631b862e90e710342088c5c90a714b4295885310e521a604d851090bf14b442f48498a5a14ac297887d10e621a442c8233109134ce29588629a6310147984d2f8a562522696c52d0a5614bc435cac9224a2a7a429c52d0a5e214c1c8886a9a57484c7ea4d29896a110c2544d278a864802692c433097e404a691c1a71d9134862978f3c9a3b09941374d199b5e379a68bc5691b093456270910e9a270bd41768f5a9a23014404c81d30119343e0a98f649a17156407583829a1314bc85e4d078a6e0f8c3414d05874a0d3a681c0a5026245ea680c3d307b6046a323c27b0592191c14d4233862210b414a8451058a08ca67fc04b068d33f6189904c99f7130424d4cf989ae3d6a67bc56f024d33d627482f50b11049625e81250b0e2cfa673ccab194232b40a58ce184f21672668c03f1c593306015805c8453065c0c982291c9932f605680e099770f6479f4c9782b63b82143c287054d32562ae848c990f42842b94c838432038a0a3c5ef028d31e61ab839298ef09f415a4c75804e01724f9c9f3028d02f605e80ec8c6b01a40338cc08b7f18d42df4c73896a3f4a638c09f1e1d31be88680ec98db20043ea818710d931ae0ad8190949712cc5254c6980a6015410f4c678972072a632c3e308292dfe1c7905896db40e42be4b6587ae3c22377c4c10dde414226dd13d09b6129a5a2c69b0dd125f68958e851fcd11a626085330866394c6ff8ad50d9e1b540a086a10d361684234805712f92ce60508e608c2f130430b827303ce3eb2591c8bd117e12fc4604b078d16198422b82130675167e29f859f1c7529fe0288e82825300a40538097022604a402e46ed827e0d543764a7b84fa0aca539c0a7025e044a536c2d71e5129ae20681352101293e05c83c4949b04fc7824a4b887a12a251fc4d9095128ee1ea90f49463110c4d14a11822e46aa2c1c5210a3e045c2c18f9a86c30f5c08b8f88862b029418a8360941f0f747c84a09a19a0442501c0af014a0ce212fc62704bd27f604b814313e73a6c02e47078e0e13c24f4cda306b636aa4dfc2051f0d26f634586a11fce481c0b381a7039526e64d181b314c925f626285350866126c7c18fad08d605444be49a3896a3e2a4bec0a12061244623c8192921b14ec7f148fb83b2423a47cc3d712f923661ee920880df024403748a987aa3f4240cc3d92131) (ReplayFast.packedGroup 6 0x774034805109fa2f542e185c50c1216b40d78511092a2f340618bce90e7025c00d81f50a560afc12282170056401c357460f83ea14ac15f824501d203e407f8217070e06ec00d802b17ba2f1c60086af012e401a074c1f50a560afc1228217070e06ec00d8059010214bc4398a67020a0aa408e80e917ea2f7461a8c011d4e10442818c3281d30e1c02c852b03ea0afc00d81bb048a21cc53381050a5e0204154811d042e05340748c0717ae167c5f740e9870e016429581f5057e006c0dd824510e6299c082852f01020aa408e821701d22f8c5fb8c491d4e10442818c4681d3006c0a6838700b214ac0fa82bf020a14bc04082a9023a091410b80e917d62fec2cfc59f1cfd03a600d814d14e23c34307865d01d129c6099852b03ea0afc1228217003615bc53890810bda175407185030b4929c6099801b029a07d429582bf048a085c204837d0b3e038a533c21701e2089c5e18bc717962f1404b81dd1cd921ce0fa852b057e091410b83870376006c02c856f018a041411380eb10e623d4618842690e7303461a8c29012e076c73646db80d22c5a369c3fd1e61167e2e986091e190afe602809700360e1c0dd8c2f029a014427e8c45057e077c03486070b8206bc09a849518860bb461e4387803600ac0fa838705f2026c02e85a90ba21aec5da852b048a167c10b8bab0da603e45d786af17591b4e2cf8bab0ade2ef401a85a5884e0df22cfc52b048a085c2b780ff01e22ef45d68427175e0df42b6c13101c50e1e28186bb17750c067658ece8553010c06d40c3808e14b429782a881170b4c06684950caa1914164401b83ea006c04b808f17fa3a945d7401b8116030c180801b0d762eda00dc1b9003614b42978a7086031aec5d842ab8096036a154c2830555030e04581c310e63052045c50303ea13ac016808b0186070c60c805d0b5a16cc32b82a9019a305a154c1c3183213ac32e8e7105da3072061c1f50a06022c01684eb0d762eec02e85b30cba39c40618bbe819b0b4c18040c385da0c041698bb8811700b45fe8c0b1d4a3cac5d740818a5a14ac0fa81e7221a033404080b10166022c122821701862f645f88e7f1c2a16bc2b6852d0a5e3bc45ef40c3819a030c04d80970213140c60540c383ea14ac0458245042e020407f80b301620334061810881d3079c275909d0b3d030e07480c2821307d4295808b048a085c04080ff016602c40668bfb17d61b4c66040e98ade140c213816d1a59030e01580c30a0615bc2978427187222cc1c888b881872fec36d8bea8117033404580971809022e04080b117c203342968c0500b2028c00f80170a5614bc275810b021230fc1548c3b0a2216a42d985d10cba1ab4182835108120eaa040c0810a5a443404580f91826084c5e4408b8a5a443406680810212304400f801709d6022c60c852d0a2a14ac29785190552305428885b30cba0c0418282d30812305c1d582ed05d60e1a045c51b0a32030c051852d019a02040848c1101d2007c00b801d0a5e309c154852d0a56079c27e84890b4a022c15fc5a91981022e295852d0912118c28a85d10c5a190c5f28bed01160bac17882bf08ee30947988c2b18460b4c8788a8707da2a5a045c4630a2e14542758a67042e037c045813f027a134c3708c398a5a14ac56d816d11852fb62318c53185a3d5423b8c5697cb39f42e8819d1e8a42942fc8c4b049630da2d2c46317da2f942d2851108ee16a45ed8e7d033a4292613c0cd01020424608801f002e2fa461c85a900a214b4295852f0552313c27e848918be118c7aa8c5505d60bc423b8c5918ba309c09f81e3205130e666080cc9823026c04b8c0a82131454295852f0a320b94173830922b20eaa040c0e9019a0164296910d014607d460d802b0702085c073810917d6020406f8e150b5e017404d850318b5020610b808b010204f47368c49044230a21c0c52b21c503a628a851907123044074838098233044618c52b0a5e0c2454c4c11871230262b784271a9d2e7e04d8f2696f7304c5e488f586fa00d2066c01700c603321bec52d0a560df46a0838d16f605b447a437d8a5a14ac297838b071e0df2066c0cd0a062e8a066cb9303ea0c1c10b80a309d6302405880b3171e2e4409b80df0bb6197406643078a5609145cd40cd819a2e7c04f830708222e9407f8b9a973f007c00b852d0a5e0aac03b8b9f05b22e2a604cb93013e14b48868b95002e007c29784eb181213f4618865506020aac5cf82d3182130c65d48b8d0c1216dc0378b8b03762e640ef814d035e1254608c2ed174130265c9809f174e39c420786590bde04d40a24be7a06a40bc0e7401b8042006c8234bdf813633042888c14969b3a1c2ef8b3f80220aca599c16720cd198e3318ea8965b0ea41d084069653095c8dd441785f6105a593c30f071a0ce258dc2c5212e0ed258bc1dd0b3129667478edb027527de19183d093cf12e4784449986260b144fb86a30931266e5a69088823304640d891b88233008c08c9136931f0bbc78a496989760a8468d489d836601dc0e7485f8a5a3f2a394d0350e5212a21c0c38105e20e0a3dec0a5027e03822d2c59f17ce2f9404d8f548b3f2fa42818bde8adb30642818c1086fb2cc40b688de824b09cc12581cc806b049419a8389018a00d4082856f0a5a14bc06487bd0b4a04b467b8ffb0b3e)) (q (ReplayFast.packedGroup 6 0x8b465041479caa40541b6809f08223c740a386588b4b395480a809f081e0bfc2d2865683a7074c0ea81d91946328464b8cb68baf075402b80a105ea0bbc65a8caf00d6327409a85c50b4b3a5453d835b06a6326407b8cb2856f32940d088fa84ff09fc182415382b6054c0e7857102ba0954651818f08c60074096811b075a0adc65882e705c632d46578f4f05d203b465b8c99092a0d6c76b42b782b6007464e8ca3031e118c0a4809f0b4a32dc0ef82b68b4b063c876459f84da329a15bc05700d206a430586091d2a170c15b813106a216760768c988adf026c02d43e986ee328405086430ca61aac74a830504fe118c8174373844e329a13fcecf1da20adc13f8caf07d20dca288d1e300c5133e0ef81af2012134224bc1fd03ee06cc236c2ed083d108e1108ca6870f092c73f8c9a83f7091c2ba81b91c3a07ec24784e509d6133c65b438180d243421bec24b19350dee0cd819f193e0de67458c6286ef119c05084ed0302318c65381011966327487c86571d2a0ad415b827d06a60dd6657837385da32d21b6ccb306c7040465341818142078c0c0431983aa015472f4307975615ca13fc2791956003413b81d909da028402b85cb0b923b34315860d04fe1344231846719423be464f8ffd057f40d4651427f84fa09e413f80130142015c16f864b0d3e40c424f4025993a04bc09a8133193632d46548ffb06ea0dec5d580250bca3282012cffb06f2092c6518cad01ea318c1a8802504930bd465b4025804a40ac0038f52804b119c0a8806903c601545d5859d056a067431f8e950c82327c73385b30d86085c11b85c51eaa017464e8cab004a04bc09a8133193632d465480b91ff60dec1ba8e1304921b740114237812e32720d2c0f5194d03fe233910681f7070c81940f98976430a074c36d06c614a2061c37306ee3932040c42b08d900ee1898b1a806b00d468f82d7196100d616c82d3195d00c604d86c90199006e00d8031172600d4018803b02022f0c15f8c0c807700c46024035806203ec6024031803607d40188217060e042428181f50a5600c410b8245179200ec5da801b060e15bc2968c3f01022f8407b8381084e00d45bd835118dd020603785bb0bde16e42ea802f0a5614bc09885bd1e9231c41a8840921c900ee0fa8031042e006c0744031803607d406180f900760c1c5c7803102062e341108f610d5e2e745c585d30376070c3048b9906322e52018c01b007603e45c785031746030c04084b9006211dc0d28be68063145428d80f903ea006c01d8307046e03fc11a8b8f0a062e8c0618081097206945f3818f006201247ae403183ea006c01d830709722e2c2818ba3013e03e45c78237172a073c018837d05da2e8416a824b00e217745c841a58262027c29781bb055204745cc8b9100d202b473f85990baa077c2f68ba9028a0bd42078ba6807708dc07e80c3034a12e401d8c6b1e0e073a01dc0c3034a08dc08080f90a060e242b7852d0a2a146c28c84b9046a095c03180190076064c23b81cf025a092c1be83e105da344c1e7826910921b843ed8a4110e90df62b7852b0a5e14642118f72834b00fc0d240f9846e006c07b80f8846f140c2b7842706fa08dc620852b0a5e474c44f423786fa08dc0848106846f08dc085437d8186006c040856f0a5a1454295851903ea12e4122822704420e1c5c78ba5020a2e746878b95092e2f9c2818427174611dc1be84110706175a24bc52f03760aa45cc811d029a167c5c843878a0603ec06181f50a5609141138387178204c45e98bd118120d4407185d50bda31c21c3c0fb0a5607d406182450442089c15f8beb070e312435781bb0386174c61a8c1b0c120c660a68f0c857f00d41a88503181106962968ee88187006c0618b97184203ec07a8bc517b63d847838bb28187006c06181a5046e03e607c8b9a846f07d400d830701d614ac2978ba5046e2a620d2c0c301de03d45e480c303ea03bc07b823701ea006c0d28c40846f15bc24b41a58ade079c47a8c131d4a06e40968bb5185e0244037802f0dbe214c2dc85fd1cc6069482840c38186006c2b7852b0a5e08dc15f8b8f171601940488f61171a03fc5d28503084e13f45d481e31d120d4454c42bf818608dc07d81010a060e1c2b7812d0a5614bc21382bf08220c645e0803510a20e3443843198ade109c02a81310a222eac27e8e5500c62f545e6802503c60b6418c451191ea3d847458bb0870f2ef45f58f6117a50afe5dd8bd11ec22fa211bc01b0a2a146c0fa8237060e2ed45f08f611792042601e80628187070c00d810901863c1c5ca41098036145428d81f5046e03a67838306818706ec27e85110a06006c783856f171e2e645d180c300d2027c07f8e890b4a2e92061cb8f17322e8c5c6813100d2027c05285988037020429581f500360e1c0dd82bf048a085c0618221044603a404b84fd021239b4288c1db03c630da084c09700a2307c5ed8109185a01a40988e15111904262978bdb0d5e39fc5e28bf3023a0aa2074c2bf03ea14ac12280c30442085c1c381bb003630045ff81db1cda026c08440c3857e14ac0fa80e901f2030c5eb80ff17860294603813d0c1e091410b850318221b6a061c60f00d20afc07480f9003600ac028809701862f8c09981dd1cb9030e04b801b0c1e053415f80e901fe0e1c09888731796) (ReplayFast.packedGroup 6 0x7ec02d8cad0146004c64c8025149a176c320800f194204fc1ad8113193602fc044801d1d32003415c84630446066465b82351f6a154c2bb879c83f7016c65680a3002632640128a4d0bb619042ea800f194204fc1ad8053011207ec74c85dd0c8507ee0898c9b01822eac114846301c9009600783731941003e02d8cad06f632dc233801319320d6c0898c9b01120094034807f1946003c1258ca8804b0c64652805b195a0dec65b8467002632640fd884901ca32c410c802519510dee0098c99027e016c656835b0112028c23c82231d0d0c660098c99027e016c656835b0112028c36d8c9d1d0e01a465181131936016c65680131932028c1258ca904321764526422380d60bbc65741fb80263264044813f00b632b41ad80a31d0d044e0898cb708f2044c65b8013193204dc033805b195a014c04482ef05ea172c6578cb50c8209f41ad82b28227016c65681131942119c0098c99014607ec4248cb105ce0b8c65a8a59195d07ee02d8cad022632840098c99026e019c02980890b92399c0fd8ca506f6088c851844b18c507ee0098c99022632840fd8ca7043232a402d8cad026e022403380530b9219ec18c846704da09ac2ba84d309d607f21beced1195d0c6602d8cad022632842338013193204dc03380890146085c2cc80e580b632b40098c990146212465882e705c632d40728cae8227044c1b981fb802632640338137014602242cc405b8026326402d813f03130bc465a405b8026326402d84231942329c10c8ca907de318c0c48463042e014c044801f002e2eac18c8ca505ca09b4658826b109215d42a78c8d03f6067464f846f08e614a465b80c11936019c2e4867b09aa123c70e41fb8026326402d8219195202240c48463042e329c18c8ca504da0b94658884904d6014c1c08ca30496326c033817f0b92052c33d81fb193d0c6617980890db6062423183ef18c6067c1c08ca30026326402d8219195212bc18c806706f912be65b84ed0709108e23b818887df005c03141898026326404480a305e20bac1728cb5195e32c409f806b10923a1c00f83510581016e1788cb50026326409f82e519622124051808905d632bc0358598800b016c002818886e700742fe4237842e0652111c6db08ce42a47458c9e8027044c009413b85da32ba089c113046e318a089c8491962327404e80558a223292012cf3b194d004e1f78ca90026329c111802480270fbc65483731942015405c8c9b00ce022404685c90b8a178c733867b1d2a108c65b813b05d632b423382b50026428c1bd8ca50226123c26884eb0b3e07f2089c0a3003e044c1d682d0827702e464d806701120dcc6508055011a178c2118cb70b8a3a540518caf027632d41788cad08ce31da211c0a305ea0bbc2118cb488f321241748cb087df02e412b80bb04a10dce1b9801d03210226044801d07de0642211c13b195d0fbe04483ef196e079421143ef8112007477040899942078c65b82ef195e0bcc656827d05ea32d40af8cb103b6328c0ea8ca503c232a404480870146007c00b8c8d0496326c1d8813b0bc2179c32482cb21e2123c6558e1d193e052c2c9802b1caa318a0afc1e302bb0ba465b40e9828200941118ca8818711e45d580c3196a05740af80e91966056c00c8cb71946077c034884905d632bc2578495060a018c63143058816014456686cb1e8643f45758ac1060a0fbc2c7447980420b020d4c1a919450afe0988c9c81bf137c0fe82f52109000e09e80531092000c23c85a90b5a18dc2e880df0012004447a8cb705e632b476785dd08c60afa23cc84900b9000e09e80531092000400380030056037c64f85db0baa40bc32084631d9e32b423c8cb711eb07942e2488d995204cc64e45e58496328a2d2ce5519cd14461748cb71caa32ac7458c9f0a2232840a5860b193a0b9c65a813519c2069464c835b0bc9144628181fd0a220c0611e8ca68593183c424805703be01a404685c10b9638542d486410b4a0c042338ca1205e065c64f82170056016c1648c9906b62cfc526430180d2077c02b88490b9619042e085a90601169602b88490b9619042e085a908c60c020d6c1f903fa0bb41248caf1da218e430485a51946077c24a81ac8b4b0bb46578ed10c8216cc42481b918d6327c015826300b632a42d281e5193204f42cd487599460524439c1df2009092623182491942065c0fe81f917ce12ec242823f194d0926233824890a7177c159485186de3262424c09f19391b860dc8ebc8dbf16a403046db813a3272211c42319511b2623b81928d8717742d68cc08ca7177c74480690c87003465182b908c640d22ffc1b903f117f610b819088971704002844a86c70d8c63142c9a05e065c2d28c9e831b09ec164400f827a014c10c85ff0b8a3a642fe800f031917fe004800b0bfd18ae64c822d195116761a8835b0b39183e09a8c9c8c170b9465645e59caa32ac74580f5193e32b40cd80ff194e329431e8f3b1c2a320c65440f5993a03d41c2c2e5196103d607a82eb195d03d6035809f1caa40541798cb70bca328402a81e3194e040407a8cb31932104409883848bcb11dc77245dd80d207742e245a5833a329c1138ca086db089c64c4147813e09f472a90150b4a32d40a38133026204bc6548c99193603dc65982f51e3a32dc32b8e9514f60ad41a884671ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x32d46578cb7006a016e074813f193100d603485c90c1a21ca018c01918c600c4653819d193e003c6588849194a000c02885ff215e0bc417582f309d609b465a8caf196e3274654806b03c604cc7594031801e32c44248ca5000600d4653805f00620bc417582f3193e32d46578cb7029601ac85281e31cce016c0bf405f994e003c6588849194a000c01a801918c60144651806903b617e473382f10b9232d402dc0e921363262018c00f19623294001801918c617fc0bd82eb09d632ac657802d0061003e65282e5000732b401a801918c6016c2b88003001e3ae476181fd196e32c4275805f19422f9c23e8089195e0bb465a82c9092e328a044c01918c621247688e950cae033465582a3067e32cc87c8c9c80bf006463181e3017e067464f81b919460b240a8805e801f000c01a801918c602246508c9d012e003c65880df196e0bd4177808b196a32bc74a806b204e167c65440df8032318c0f180bf033a327c65381b904da328c44682c90187166c1ba400f8032318c64e809700a2003c17482e705c6057c65b8cb5195e04d403585c51d2a40b4180859c817f006463188490315022e00c8c6305de0df2044c00303ea15c45f38475196e0224658808b18d6396c0e7408b801e0c2c680917c8113006463181ad196a0b24651808918d5000e01a8eef03f232dc00c8c630a0632c442484eb03ee014405f8ca10116327c653826d193a32a4001813318d61b0c65140bf8032318c0f18ca704da327465481330b3632bc1768cb51ce215dc32d867b09a5022e762902e80b732b45d5805b21ba0064631830721d206f40e28ca3193e06746508ca704da327465480bf032e054c0c8405f899e32d424a813a80b700d4656801918c62eac02d8cb100be3bbc1778caf1da219042d9856f00563c8c64f405f995a0064631803500b632c4424805f1ec62eac65b90a31942022c65782ed196a0b246438ca2811732b401a801918c6016c65888491ec6017c65b90a319422eac16182f7217206b202dc0350032318c174850305ce0b8c65b81f9196a32bc02d802d005632ac64f845f038a3c24246405b8a06016c650808b193e1b8465184950355022e85285f30115016e13e80df057218e431e86091c2a189c07f82170186016c0718c9881ff0644635887480b7030c02d822d03ca32a206fc00f0201022e852814b0bf605c4304844d091a21cc78481bd194500d606f8ca101fe3ae465b8467195a0e1407f8eb9196e037c6508467195a0bac657806b03c600646318051109200d40fb82f1037232d464f819d0056183c7414035909203fc75c8cb701be32842338cad08c60bac657806b03c600646318ca302a2125401a8cab05020b041788cb521d212ac43983050c1a32cc84d8850806b125417c802d006a09ec323808b089a3c4a07fc0df194203fc27e8503196e32c40f18467195a212400c8c6300a20bac1788caf196a01ac2cf8ca90aee050412f808c81ff07e406f8ca101fe32c4231801918c6122c243844d022632b42338249196e051c64f81b90b3e44644c784e8828f06740a5802b0ade05c42fb85b08227118c243848b01be328407f8cb105d60bc408982f3196d044e65a8caf00d6212400c8c6300a212f40f187730926167c6548577028217243148261030e3b7c47f40ff85d232dc233860a81bf118c817903501be32c428181f9039e12ec24340df88c640d465180df196e03fc656801918c60b2465a82490a02044c5f381f68227065c81a8ff081bf065c27e8eef01be2f9c25a84e88203329c1ad836d0b3903fe060838481eb07642e2405582620d5c089800d16990066653810100aa006407a8cac803300646588c9d034a0abc0a3813b06fd01560d28c99020232cc02a835706aa06246564055803232c46598c9d08222ab421282f1195a051c09d401980aa0b940e986db05d232dc0d28c99193a0b9c65a8131195a018c1ad80190082177c65580ff04f2328415c8463046e194a089c13106ae214a002ccad1942001464f8113196e06042d28c62800b075402b8849001e0ddc65b82ef05ea32bc65a806b04fa183c2e485c10b8a399c2d48e950566167410b800506f1044e0ea82ef195e0bd465a806b1092175c631802b0c1e29fa072ccb705ea32d40a480571092056c651860f2061030e09f81410c55030617980c30d9102fe65381dd00d2025c10b8227000632646588e8905ce0b9488e4089994e000e10b8227044232640018ca880c310f4230405b842e08b475f8ca8804b12f402d8ca3004a32b423b819301860e1202dc5d118d6085c11683871931009613e8637004a118c15a4025892a181c0c98149035d004e09a9028801f003c65a802500b6004c64c80890146327409882ed195e01ac743405b801e32d4012801319320afc0608013193202fc65080e5033232a402d8cad06ae32cc0898c9b00a602242e285c30b5a182403081fb0306092c0d441fb817e32840898c9b01120e042f24061830e01841b141998026326405f8ca1043203960098c990112028c2cc80c1801e32d4035813a817f044c64d80c1003e005c00e8bab0322064c23890be804b21241738cb0801f00740078ca10bfa003c65080250026326409f805b195a0d6c0898c9b0112028c05f8e9900d2179205fc01d01c900960078ca1003a009405f80e581ca118c0c940bf9952) (q (ReplayFast.packedGroup 6 0x128a1cec3f70c1109fe50e8647073a289433d880f0a5609fc50d8a21046628a4249891e8c8f0e745128a2d1ee21a3450d449389b206cc323849284ff2d94258827e8b0b13640d9858489b70b4c341439d8cf61b8c512867d073a1b2c26d84d90e2a286a33eca250dc619ec50f830f0cfa12044da88a30c92289a3cbc6971a4d1e4635086968dc719ec5128a2d0dc6287c4b38f9f0d85161632385848dc7137c365467b943a203c3718a23091a286c48f8a2b144a19ec24391210c22471c38aca2904662882371c48d101e0ff47ee46e1822e2d0236fcee3117d1b6e22489a28d930a5441346c3943600d450f46b3a0d204ea346c65b144503a628680e88cf70a547de86810d6a1dbc7f4813a8cb70a5414785070a1229e42284653a3863e72324c16d216d191e1768f248c87265454e4233852a0b141198fe91f91007600e91fc8c7f0bec68c463b8a9e3b4a31ac1b314ca009203ec07d20de0114030462b942223e2314c52711f11856553888b15b518462708a308c1f0fdc2c2460d852a2872305c2ed094d18268bb851f04ca162c1e982ef079117fe3d28f9b036215ba2fec4e1212117ee73286e68bf30f847ed45f78ede04ec1f091f28be70e3c683450f830e143a2f3cfcf022106866bd8d9b034231fa2f2c2651f19177e1e98fce8bbb12ec69045d98a6a12fc38345d785260c3431d45cb89763f4a21ac4e1231d097e21a825e8b93068464045c5896a3e9c7d745c1880628ea1a7c3dd069d16fe34d8d268b630b143cb45a584d203fa2cfc39f084916761e983d90659166e16c803304f23bcc69a829a8b332d3400688528b2b01940358cc68b1f174c318829a8b13130458843b98a6e0ee22bfc37d069506ae29b81aa8afb14a42b7c32b0652008a288c38d0722238a26dc3d307e6108226ad10305561182269c5351a49133e022817c895f079c59944ad96922df224bc3e507c62ae224ac265049d11e67248f77228d10de21b8e0e88ef0bac23d44718366292a104c2091dcd11be29d83e50af9119e2a580f088970a4c02f41d583aa0284434819f1d1910de17890c4809b013422f86e28847387c155440186363f5a1f7cdfd204502ee05d80ec87d30c4c1f6835e877314e429989fa870f10b431d43858a6e14cc5a3438199162de21bec0cf01ae008a15fc12f057d078e29d81e286f70f7441d4129825e04a202ac09f00a90de629e91de86ef01a468841398962136a049c13901250636169818c86eb023c63a437383ea319a1b6c3531e350d8e2588a3e842312e4108434d8aa234c219fc4b119f10cc6032863485130a2438a4319896e41e2183c3a51fd50c165558ac707ce2aea180c2f3094d05560bc817d02aa415a164c0491c790afe0488144857304dc65e42b785a6103c87883310d8d03660238283054d034606c80d108890a3e14a839123a10a1e8a6856481e30e640788e4e84ff0f5c504426f89723482136c5270a3e45dc1e18e1884c345fc1e4425f885610dc8f8424984e6079c3834237897a04ea11ac3e52165063e102824f206a43620b2c18f02c908b61d28a0e8453461c128422787b6109a111c3111c6a0edc110c0c512a908662158d2683f70e7c1bf41f3852a46bc8c8845083df061c6d641e38866132423541b5836a05920eec5470f2103c618d8fb3068e012c153828101e20e0a0edc23d0313098c0c44061896601820e9c40122ed073e35b868d1a4d06f601982990b7e01c20d7c4290a0e416c25441ad848240da0d5c38f241506a67998aa4834b15fc359906c833b04c40a241998a9e0ff40c5c4e70b0906261028fb0830322ec87d88b282ff1304903417b881a0d4c1598d450725057e2a7858882bb31c47358f0282b702dc8cc41538166046a0a8c04300ed052e6458b84828f12e483f413f896a06cc0e7413b85f613ba089c28f05a1040634586192116114a07fc4d90b0d03d626b8a3081d30a5422840e584c64722071c3d9084d037e1fd91b68187147c2938234818307d413740bf858a3fd41dc408b89621dcc14384a681130c742998fbf069a0e24149899a80bf12ec230405b862625ea01ac38d235d00c617688f8804b12d40d984ac803305042e0400f813a03d2003cb4309d100161c783911485000e00186db000a32b400382f1001e32d2003c01918c6014400186db000e32840ea8005195a0bac657819f205218440128cb105e607cc65b40258c1600160028cb102ba00646318003000e32840ea819f0db6062a002c2af0006001c650801918c6067c002400780061b6c00c8c6300a2001c65882e3195e01ac0188cad004a09f40d082e9193e329c65b902f1d02396c11381d908c632a464c813d1d2d00c60038384804b001c658802505ce32d2012c06b000e32c400186db0032318c1748cb703b200942ca8a7f08c600ac8178c9e804b006463181411952009436f400f80b6329a003c0030032318c01a8cad001e118c23a8cb703b213b401880070342327c65383e91d02396c11384d3195232642bb813d0185001e36d801918c615bc0038ecf0c7e18540f7403189da006463186db0b5216cc31b865d04fd003e01a8cad0006079c00c8c63205e327c01581a10ade16c430a82b701ca064a001cca50006003c6588031194200d623b80c0806300c4651815103b600646318ca7001e32c44248ca50006014417882eb05e6) (ReplayFast.packedGroup 6 0x28442c244198832041246ac04512e9234e46988db118e33f446a47d786221b023eac7d70faa1f3c32d87cc8f230b143c84a0d8d7a2134189884e93d728344f58a050cb6276a3c8d0730f22480a4ded05523ba480a3cbc42d137a1e5a35ec311061e217227ac4130d7a13d2508c51d06c528267548af688f70bb423d49fb9d522542364cae9152a0b14562458984d6093a1e7c58916190ca641486c910610b3e08b83d706520b3c1e746038a3e1474148447b89ca162a1e5c55109ca47ba1c0c6030795052e645814b07020f8c5ae44458aaa111423d4301887a12cc1804935926a22e24facaed152a0bec568493587ce2312498cc6b21da292a254c9351261001e00384a893e3112425445c98b92321463d819f1b0117266ce85c91af911de0dc8e1a860b11dc182849715a526be83a9050926b43f449a4977919e0b144764935a2d62bba498cadf15d5073e0e7813a922b45d4552490fa002111485f40d181a2363a453ca37052a291a306c4c10c1a456a109ce370425001600289b48fe70eac6d440e981d22c1a20bc2fb0276105c3b784f703b204d473b4747871a194a002c00514510e5e10091a4825b3c1c63e4005825a1f7c0028747025a0e5c1ed87f3073e14e449a8931114e15821cbc12d0fbe1d1c09680050aba0f6c3f9804f1c6e14e44908397125522ee21984c91a4d16fe8498433099216fc36a412d901e1d1c1ed80050a7204b44d28561073e0f6c8208a2b145e229e3668dfd0daa168426085a70c1b22ec277412d943604b429c8a25072f183451e412d8e8e00141cb82931c6e243c096881a8e8f203c3a380051c6e2c7a3a4c55d09111d1e40780050e92288c29c855f0dae1a1436a85a10aba1d1c1a6804e914b12ec4d647498e9214e450e89f114491d260028e37101d1b0e25d8b5688f3069c23c408981aa0222096c4bb07b23ee2002c005101d02261ed812d00ea08b41d2908d069d001600285390ac21b3c04486c30e920f6c093812d0426259c48f8ffb0aba12ec03a88a7143e198471088a52301229e7459144914b04547cb47498a7215843678661018a2c9c50f46c3842614b4446892284270f6c06a83a5024e0d3c7fd82a11229022629c85610d9e19cc345800501121b0c512408987b608b406a83a520e20c34093834f021e0a4c8448a5d1c0628e2002ca23011200141098a1d143e0c3c29c855f0dae1a1436a85a10e8e11f410090c9144d084e04482130e911b0e33086c314391d2629c8005148e29a43298a368427229404480050a72157c36786730426295c51c90b10e91084e29c855f0d9e1a2c21690510426432c4538a43062642c452248a5818a14e404480050abe1b3c330868b12ee229482848a78abe1b3c3308653164e28ca044cdf101111d2682e8a5c8113288c2ae88a70112013c3a44089914e14e42af86cf0ce60f7406a8a1f144a286c51783e7011233f451048a787ba03c44d287498a72157c36b86850daa16843a3c7470e9228ac50d89af082e04ec3b784f7026a130c73b48a582da084c4528b27114d27c63298a1a93cb03c455449e3811e278a32dc3910cb50fa629e83e889bb025c26e459581e22b72115c0670b2902ee11580ba849b093453e40f988fa03e24f1c03314d9227625a889c8a9725cc4a442898a960a224cdccbf0661263e02d8a60930b2ae41c68aa892f738d47e08efb207d25de52b8b27149125d60e1807882bf09940af48fb92ea23ec4f2497587220e3c4f14955940e0e444f6491385863eaa47fc913066d12b653784ac91f70e344fa488b91160e447504875897221d41b943cd883e0f3247ac3112099238e505839113e1236608887e091af38ac5b448bb87c20be42124049808a012409641fb81d607ea1bec29f06f9219e296898510ce223625d89928fdb04443f6467b8ac61b3c330861923060852288c5110cf50df621d82a10dc50b766fb837d05b9222e597838f163900160028a55071a291a43acf790399214e220837c90a30f6429780d5074a0d3c8668974895b12b45af4849874a038a38ac04702591b8e2978df7217d1ac67dd86e48cf7234c1c788d681a30f7429180d10691133e0e584cf0399190e557838d153d182e67f8348847714cc1f28682845308a411d45f984ce42522f3c6431509138e17d8a8e8947138c518440181e228ba1cbc397080111de18283e507da2ab214bc5f9219d09fe2518828838f11dc7ad40ff89b212c407f8ef70a3a182a078c1c701e209fc2f3829703ba1f8214bc265052d179e07885e5038d175e33a8e0283bb09bc29783dd0bcd071e407827f01e209bc48f40f184fe071c0ee85d7038e03c441c82650fc219ec419861104e220d411e842d0f961fe429c8eec8d1b33d42c3467d8d121a7c903467b885614d477687ca8baf03c441841c7901e03c6078881701e209fc1ee852f0ae6447c0e390ac884310842eb82d505a6336a2ebcdcf05b23372210ccdf1baa0b5c6e8418b8aa210140c540f18842247c2a3827f07ba03c450f8647136a15145128d21096a28a4216820111b2175c6dd464784d238c22e0c0d507ba0e944bb442184fe108471b8a230d6228b450f8a1b0b8226bc6838a208b83045c2e0442187ba0e941fe84208c1307f40e5427f84fe46c413f848d04ca3944244429789be0a5a130c26d04c1128e41c838d1055124e7a6811b041a))) (q (q (ReplayFast.packedGroup 6 0x65404980610526062c2ae807305b624641108e52832b238c50589e103421592049c073032a12ec6908093047606540da8005042614e4111828504ca42b40f38707097a161c28e844b0ac21b542d086cf0ce6198427b8707054212f425f858b1e96161c1f085110a9e23a44694285812608ec0da821305090a8647882fb11950a1645988c511720a1445b42238a72024c0ca81b5000a084c2b086cf0ce6088c2f288dd11fa233447583112309088e0398093047606d4109855d009e237447e8901119a23ac8e788f28427088c0ca41b594ea065611d80730222084c17085390aba01cc0ca823b0ac20184149843d012606d4150897306750a861ee82a1053e418c011834311550cee3678661118e22540d0888e85c301cc29684b3215508ee039852d07b63f2c13f818b000a205c0c5827f0126001444a88930c2e2262109c0931105062e2598b5700e5024e04980730316084c2ee8110842701cc10980928317024c29c807300c20a4c22c818b0ac22644110c93f034224da0c5c07306ca024c4c889468127080429c80730a5a088425d847b09b2001411d855f0ac21b3c4c9809300be10a428e843b05c23df40c542e18a720e443eb8490812701cc11084bb0a5a14e42af856113261b3c3268365012616fa0c5c36509b211ec0398221097614b429c855f0ac2264c367864d04761574145905f05c2130456a8af507ca2bca049c47b00e6136411084bb0a5a157c4c9823b07120d94100855d07220e34049833b03162a6219dc2930a72158436686210d9e198424883110676031472a810501ba087410f8257030e2d2c2a8868c812708ec1c8829308f601cc26c8221097614b429c855f0ac2264c36786a10ce619342ae828b20be2aec54582c5098237fc7d682df23ce024c7d5455f86ca08ec1c4807312ba245211dc221047612ec2ae8365218512465b189bd16c108ee11d8073044212ec29685390abe264c367864d06ca16fc26c8491052608ec23d85390abe1b3c3308e211d5217dc57d8b01137a062c57f45f7852614e42af86cf0cc23aa4248823b08f601cc11084bb0a5a264c36b86850daa1684362854f0bee2aea362c3651339124611d847b00e6136411084bb0a5a14e44c983650abe1b3c32684bb092216fe54282e18bce0b82248c2930abe1b3c350866109760cdc754850d09222c0458288971a4633ea248c2930abe1b3c3308ea90c9a12ec1709153157508ee03984d9000a088425d852d08f6264c1b285390abe1b3c10084910526017c214851d08761b047be85390abe1b5434d85bf06222cf411d8af68b7f2ddc5b788bb16d5124629c855f0d9e1a8433986610b7e124413286c5166e2cac59082c51bca37cc28691c116311b1647f85c9880a3dba2dfca091605124629c855f0d9e1984248823b1d522b0a11dcb2b1642265411d44d994ea0882248cb771d522cf223dc22104472294039422188f601cc088822107122572110c52d00e60d9423d80050222205c4c984d907b614e42af86cf0daa198433985a1044216fc2e4807307b60c4471a8223219603141f08127210e043c17c8f6909de12444a242219352256c4b68221131117264b8861712d516fe4c386171319136608883db022e41f4824447b80e60d9422c8061052612cc2968973215614e42af86cf0cc211ec26c81a113f6253226cc96d1d52262223dcdcb12c911662598b5686cb01cc2ae836514ea082c002439da15a013a1b2c52d00e6157416d84b708b10b6e0ca88c9009d09fe3c580728443479c1108e348417179402741a18daa1684367864d05b5065621e84b3009e136423d84a680e70d9413f87fd04fe0d943e7889d073a17241088f5103ea082c2df827f08fa0d9403981950aba17940d08e530daa1a6c42b88bb10a9068657c847d096e14b459a8b3b20be061c8df8b250cca0b140d045c986ca09fc3f2420b86ca09fc030820b0fc909fe3fc8a15073a227413f85e50fc109fe1b2827f0a720e74039847d096e2274296855d0d8a157c36a86cd0d3637f441d87cb032a1f1c0fa821106e63c1c2e483ab1f1a15cc12b824b07be38ec1f0841f13ed1f1e3f788bb0fd91b161c8882e84ff285413f447b84ca11ea13fc39d06ca09fc2dfc89d073a14e42af86cd0c4211f43f087cb1066061c5948f8c84ff11f444e855d10661f2c41a827f0e4a16fc41d43b58d9e19cc6f2439d906e1fe41b28829104e14e42b086cf113a28fc3398a1506ca14b41ce87d90f8e185c25d87db237e1c943e98a0d23090e7650a88350a7215843678a3f0daa1a6c339889d06ca480c30b83b510f21c941ce8a0d230a219a1dac43b0a7228fc3f0805f0526158436786730cc2193429684bb237e0b8417c882d06223aa416283890d8a0ed251fc8270a721f842b086cf0c9a12ec17082fb105d2856030820b0fc10d963f0889d0f960d9423e81f504e6095c3fc85390ac21b3431091bb030e20ca1b2c7f9104e14e42b086cf0c9a1f8425d8307105e20dc17d82e18aba0d940f381d100da28541704a1184ca03fa4bac3d91349074e2a881d2913b001403087df04172274023813e836b082c0da48c989b225d2463c8c71d52232216dc2db02760b0c5084609a06a182251dc47305d61dca508c4bd0ee506d649881b492eb12cc4ba81f70a0925d627d82e30ee5071e22181c68cfb19f482845858366) (ReplayFast.packedGroup 6 0x28c2036c4d7146205e201ac2bb036a059c01a8005104a476c40e86110fbd00d615d8035036a059c03680e90a72476c13f85611c0e1b5421685a110fe21dc437854f04ca39442c3823710f503a60da8167101a20048ed88050fba153c13286111ca2161c4038809097a1acc828406d836a059c0368539052e089c0da406d82ce203440c87ff0a6e01b480f880680db096c3ee4035836a059c036800501d200d419d40e98a72158470386cf085a0d92036c1b502ce03a414287f7104a14e40c891db00da2072074c1b502ce0cec29c91db0ac21b3c07488550fca184442d433b8ffa196c4004285806a14e48ed82850ac21b3c074816510a90a16142885a806b20343fe829508ae1a443928667006a1ffa15dc533036a059c13f82979c0e10b441a427f836a059c8ed87e1106603d464a422784b605e201dc3ed0075082e29b8746836b005440741ab81e22a5a0c8c8130e8e20520c5c25713710596132863a8257113413f4127888e0592068c1f510e9005602f80f1002901b61fd85fc802b017c095818b002a01b40938191036a23445848b0f02da10b40d591db1dda258457e8b0b0a720e2406889e0836b07740da870f0e1a23dc480820b071e38dc473420b8aca1b5436b85a10d0a105a0dac1dd07ba05b40da842d20a2258470386910d260e2428585370ca2187c10a80c5069e3efc7d98293070a2d6c80e8b50836b07740b68b8317120bec30e80c51c6e2d6485885f316e506465be80d51c6e3bfc8588b55021e235a093c015031604ac0c88089836a05b40448b0915f22c3c1c88e04811305b4044842d12c2381c445853903b6238a044cb830cb62cea036c12b10750056105806d00be022400a406d825623141058191031604ac0b6806d161e10b4703853923d62782036c3db00da2cec21690510c3a381c34480c50a1219c4858812720322c92036c29501d20a1c22b86cf07121a4c2b082270c3e142c17c82150d3a03140368f56841706440c5812b04161f6c0b6887f085a187470380c50a6e414c432420b832204ac3ed816d1096216c14a901b0a7247ac40641918256017c2ca418b802a419c0fa8296830304fc03a8b4f0a4a112408a8fae8257017c64a812b002a0dcc19d820b00be06c40ee84b9031607d472986cf0d1614cc2ae80e51f1a064412b90cf1bfe12f428282e50912060421491a106090606776818108a104ae19d8015042201d4105837300be06c425c818b03ea15740728f8d0322095c8678dff095a12f4095801f05761114244433b852e00541b981a703ea0cec72986cf0d16419c2028a5106fa0d24422916f0f990d2672986cf0d4214cc41a842d1ed63bb41a444059ca61b3c345805f06fa1f540b6905108ae211414a885686fb017c41840e98d1603a21b2c8570fb20a540b683f086770a5c19d801486930b143e9433b83ea12e47c682571bfe12f4184850484b714bc12d42e191e2232c32d88da85b718d4166c2ef13710a8625e89b8852f017c64a428f83ea039212dc4b51fb1082e1ed83731f1a42ec12b824b1f120a5a00ad1eb00be082c00a87e103ba32520dac8e111ee196c468401580be0a84105805f002a26844cc895f0cb625c200ac05f0416250402f81b51ca61b3c36b86850ce61984345853304b60a3c4a987190e2e05b47768391020210bc21880c50192031c858801512a2178c4bd425b9ca61b346fe86cf0ce61a2c299896512161c7438d816d1dda040422b850d085e10c406280372162258c1f281f1076e096c8f6428f851e0a543e88456836b394c367868b0369082e105805f060e0a8644c8e530d9e22443458887111203a614a80e88417082c15083a512ba1fd2150c20b00be26840b6891d12be25c429c8285852a406a13fc29513c9082e183805f1282394c367868b127224dc14a816d08ad06d687590f708ad062e08b913521560f8428d915080e70b3420f405f80e6082c13f82850876017c14f8969031606d2142c20b087609fc02f84bb00e6155c23e808d0a5a081479c804703fa074213fc08d123d07ee1fd86cb08e607ea105c0730416097613491b705ea427a11dc5530b49034e06987148417082c2ae804f0915088e134868c844314b429488530691084e18d839b0afd082e046880e831f09a40c7420795a60e3c55c41b582ca0df2086cea309a9024e0758093073e04240854103821a040c07583aa831706c43714165840e059207cc2e705ea1412049c39f01d6041a046c07323ca08f4039c073011a177403980f9000a02347af8093102e084c00240f980e602342598d20811b024c039818b0442082c111808d000a22942ae8265215a079c0eb91770b0e1a3420284bd01f223ec1498565202206d20ebc54f0915023604982210aba227c049818b0442082c0398223114a08ec25d85650d9e1b5436686d70d4216846fe868504fe0a144ac915b1cb213040f381d702823e5427781cb04ba02840d386271f56023439982c50e6d0a1650589e10e8a1d0c20b427f8e7a1cfc4ed8417140908ee4f68a1313ba281c50b91cf13fd082e039818b000a15741058223831601cc088822180e614b41ed8fcb0316001413f8817031609fc00280930427246448b86171239062e53a818a836b27b44aa85a313fd062e0c580730aba0b6c498848b032b10f451d84348317024c03082930316157403982db1232)) (q (ReplayFast.packedGroup 6 0xfb409d414182822bbc0d48acf05b607bc56c8837070e04ec74f86e50cc22a4c9078aa51a7a28aa1c3c705145506a641b8a2b07b610544ea81a91cea251a0d4c1ef15b22b9c21683db02822bbc29f82010746119c37d8aa503522b0c1888386874707bc56c813b12ba0e241d18aa50352403a16dc94704ae105c16d8ae6882f0504577841713aa20dc12b843104a6045c561810f03de2b6454982010a7e10b416284350276110c1888aa5088b0f7423344439cca175a21ac31307da3cd2218c1ef15b20504577841713aa28ac41b8a9304ae23040b682010a7e069c0d98ae7086234f45524431885a405c344869f0b2e3dac18882c30c562b0a20bca2b082b08fc8f241ef882a07bc8f28a2a83df251c4ea8415028211fc570841714ea13a40cb81ef118110be29f821b0c4638ea20bc4bd08e212a220ac24314550bbe25d8946828346c4515413b943e0bbc8d68a1f027608f44e4413b943e0bbc0a08aaf04ca105449d8a75082e347409d8243156d04ee0a08aaf127629d45598415156a04ec55889bd1169105e5598ab505de04ec55881e70d1a17642a38ab6882b24ec17785e5143d0bbe41582ef02822abc1d7c483009d0bbe49d82ef1056050455785cb02822abc41588a515562ae455a8aad150e455453a8ab285df04ec24541e9800a2a0c2694141827611340788ab9156210ac0a08ab3116a05b422986890d2a22ec4e48035840a00d20a0ca1f02822ad4226893b02b312c40d981f506e6133c0ac8b4e82831134789813b927604ec2518ab28277287c09d8aaf01e22ae40a08ab5116a20ac543816d05de12f420a89af0dde272416182c505a614fc1008aab070e0c3447c4141827603c455c8aaf05de12f426b8ab309022adc29983fb1bfe158412b86cf0d42481c0d38fee82770bbc25e813b08fe2adc0a086b50d6e1a8436885611ca6141c55c84e115662a0c24d414185de12f409d88b508fe2adc23e8ab505e611d42ab821708761d9c3b284f103d207ac1d78ab9028238021d7c13b0bf2287a09dc93b08fa2ad44e4852d05de12f425d847f156e415436a85a11056264c543813b15590bbe1778a3112750bbe45a8ab305de105c55780f1085a05b455c9123075d105e23e82ee875f120455b42ef943e2ad455982ef03ce07ac0f48417139208042178aaf01e210b40b6916f15721a2434784c10a7e20ac6fe86bf0af226bc18683af07c23e6c555442f88fe2adc2178f6d157110be26091bd1bfd105e50f87670eca085c8878ab909821054557847f156e37fc0a0cad502823d6220ac16d232a19f2177ca1f15662ad47b68ab9098225642788ab70d6a1a2c8b7847f155d08c60ba811881830304171823105de12dc282823d03ed08c620a8483009e08c48c390a681831054241804f0fc2120c21a8431085e1054241804f018200147bc8416888313f40dc8a4a886b3e341224431882a120c0278838885f1054241804f00be120c41c4417896e11c40d984fd0399105623682ed1ded101625b8e8b1caa11821fdc06d00090fc60b6888486f3099416d435f9f5e149401242b1861e14ec1f3838b06f2089c1ff86e50dce1bac33086690d0a3f941af8415006e1abc158858e87df035468243eb85a61b1a1d2c5d10c6e0d6c59f90de870b00b402e8869012e35a200ec01d1c25071e27081c6825703c42ca812b152d0df62a6856a86cb0bd42e3434f880e13a425483051bc100ee219803a824f06c40934349916a0f8c45b433f897611040b984608677148c4b48df685fb0bec54642dd87c62c6a14fc3d9074a0b746fb829f068d0b8621e800685770f9c14c4221863a22a4305829f162a088214cc4131fc245c214bc3e516250a162ca83e5157909fe260867c84cf0e2c45a4035899200d47fb867c846f1ae481141e19fce13144be890d0d121a2c0f08dfd0d6a45c427784f107d62ce210ec30b05460eac10e42278d620de2111c1830445087630a8a9913ea379a080c5530201061654782951541060e10282691f0d030e075910f04ce18947ef80c31222342a080c2692229031e17882f30b150086010914280db11340368c9481131b5c34286d50b421b3c3268f81082d01b6226806d0bca031a036c019089a01b413780c680db13ac08081f500da0054139816704ae089c044844d0a66394c6ff90cf0d9e1b3434586190c42414417089eb040246ec8cd91db1c0e115c634821d030a060c01b80a5085e134435585d50b261bb43c786530f05089e080801903230c2428982f5210d01b6226855d002a01b42444101889a031e0bc8014814306cc2c44019889a006201acfe707de1a2200cc0a1006a06d40b381010ff614e48ed88430ac2381c367842f08620fc43f18847108209fc0da81670a721584367861904021bd410a80370d9a37f436a85a1208631a425a8a310c2206cc25e884b035e2b5427783eb04b20bf400c8e790c5e031c14c4101806a06d40b381010a72476c421806d046d040601a87fa814300d4408803504fe089c01a81910ff614e410081b502ce410c63484431c0e158421784310d9e1b5437a87e3108e04041f885a104b6268c3088037107a12f442580c71bfe2b547d684ef0b22050412c80a10b85089e113803504ff1fec29c8237836a059c703842d1089089e0da8191067e135c0bc82e30a25064601a81b502ce476c42140e9897a) (ReplayFast.packedGroup 6 0xa0c2334079806601e46d08343084501e60158d67083a36ac07e8c7d012e368c016805d088616a201cc0330056102404c88691d8e1b1a019c02b081200cc66a811d1ace354409780fb1b4200e46d3809f028a17b42d6886918fa01e407e8da880f300ac01c83db0712109a01cc0fb1b4200cc66a8d67023a3544097802b081200e463e802d0087025c4f9403985ca368c07d8da104f203f46d48057006633546b3811d1aa204bc03380430056308403c809d1e6e070c8128e0b1af2365c6d58039029a0db431c847b0b2102762048d99013a05142f68e9506da02ba07dc03319aa359c08e8d51025e00ac0918409012e05142f685ef0b5a03ec6608d7881f740cc07d81bf1b320ddc6cb41239caa31f2019c03302131aec63e40f3826206741ab81090bd100ce01982591b4102b66d681d91b3100ce01980911acd00ce01580331b5202b469b80fd081231f46b3819d08ae17b2056c03301e5022e6a8802b08120dd42d785ef00e30afc6b3403380e234dc01982d905ae02b46d340338066048c045407182b60d5c6d1802b006610240bd8071028e16ea0adc03302b618f42dd8f1b00e2368c0bdc2d708a5056e0158409028f17bc0ce8d6682470dd40478eac81e703cc6d4410b85aa3352084c6370ba20acc00880e080b30164085400f801e02d617a8dac81330b6402ac15119a900ae6b3809900aa0e840798d3700560b946d1813b06b602be1738daa8057026405780fd18fa00ac0a88da10212369a057c09901fa31f40158da1015e369c05a81099e5a335205ac11d1aa204bc07e849a815f015404c80fd18fa025c05a80af02460c2c0a38f08815f00ac6d0809901fa31f401680ae816b00ac6d0809901fa31f4016811d015f335479482d7015b0b8c6d24055813200ac6d08055075603f46b38c7d015a13ac016809706a201742d485b30c6e19740578da705ca3c6c6d140af88e239c46d540ad8056368404c805501fa31f40168d67012e03cc69b83ab06a20e24062805d0b5216ac2e886310ada1ab400880af091a113414e83390616199c6d386d71bf227d204ccda900aa02b47b8802b1b4236a404c8055015a21ac54c818900da185204ccda900aa02b404c8f712176152a04cc055005602b40848da11b5231f40168a9906a230842a586bb067e12ec66a90c30086070c0ad8d99013201742d486370916118c2aa80b5220e0b2415e8da2815b00ac6d08e0d015a40ec1738da70212101c1d68c7d10d216a431690f108e502b66d5903b1c1a15746d48d670056368420681ef1b460bac6d280ad18fa0c141d682b7029f0b946d340ad81de34dc1aa813a805700ac02a82211b522a640bd8da3027612441be9104805703f463e80550442359c04b80f31a6e0eac1c4817b1b46015c0258293018a308419282a304ee0a0c6d2806b055e369c26e835b06ba0d6424185e7067a197c338824d0ace35e479c802b198207fc2d485ab20c218dc316814f1d9e164421980ad076e0b2a157c48306150886110817b1b4601541a882af01fa31f415183a101e6359c69b84dd1b4e0c2c1a6804f05550abe1a88da904b231f40bd8da300aa0c941418da5095a29ec66a863d1ece04742f78d671aa229ac0978dab18e209ee1738da684b3012c031422180aa387a05ac0b500aa308421d86d91d46152454c87f282f7015406ac04b1e15015602a80d5105d04061aa80d680ab01546d1817b1b4e09ec6d4840b01af0bc46d540cf90d216cc32e83eb08a5022e0778c7c80ab09ec6d4817b1b4e033c045831b04f636a40bd8da7055e34dc1bf838307c215642a88d670822015456989cd04b2080421740cf868a022c1a8827b1b5205ec6d3832f072603bc3378ed518f9022e13d8da902f6369c610813b06a60d5c6d58d3701ae033c78c8d6708220404454831d040a243c565822115a60bb417a8dad09921314566808b011908861ea80f10aa60882080c101080d0d162088d6684f70d0c6d0817b1b4e0cbc21a8da301fa0bac63e8da5005a21a4169827b068910d61a18da102f6369c197827901aa03f40a88c7d19aa00b443482d9068b42d42d5417b868a36841718da504f60b941738da31b5605ec1cd813b06b610d20bdcdab1b460cbc6d4817b1acd0d161a28c2109fe0c2a25fc2b91aa112b669d8374837b0b640de449b98fa00b44fe40bb826604c46cf80bb1a6d11c61b384711b4511ee056847a89230d5c23dc0ef1a6d11ce1768da488e30d441b584dd1a6d119e6d282d505fe195c22bc5ad06e9114e1758da488a3170c098844b81ee34da223c3c51aa1110e1d2843581e634da218c24b1b2d105e08b85c486c7069c48940ff8a4a03fc1238362800f12d47c381b30a4a001a1f6c66303e10e8e42f848485df120c07842dd8a8614ec50c42db9b6637040cf8c90849b117c15141ef86a60db431e866f072901be2dd806e82ef0c4c16e414180d23c82024c04902ed023651581ef15de03c40a0883715da2a4c04682db13aa14e413285610d9e19cc4a38a75114a09cc57384771586125412982c504990b6e0f785f915dd07be0a08aed192a20dc29681ef05de264a0f7c2db159e2a4c0a08aed03de20dc573811102e605d41f683a315850fb672986cf0d4219cc1f282c5219e41dc7d082570a1a043c7498252874720dc1c3c56f24090b6e53a894683df050402f8aec8353)))) (q (q (ReplayFast.packedGroup 6 0x4c6d0805901063d541748dad098e010c04640238106009c68680131b4200dc0158da5004631f4172900d1b45008e0138d0d0046029c0148d508047008c69b80131b42003c0138d0d05ca368c01c80f71b51008e0138d0d0b7a015463e804b0045015670a85af0106009c68680131b4200dc02e40438a0613ec056402985d236b40f281df0862367a009c0431b520154037802b1b4a003c09a80271a1a0144014809700ba16a42d786370c5a004c2f7814505d20b946d68da304fa29ec63b83e309960b2a02ac0571aa2010c6d4804d19aa3d9c090805502760e6c1cf82a3134a0c2a02bc0431b52003c0158da5004e343405383b1025229cc63e85e10baa03dc69b90df00b1010e0078135004e343420681230052010a017cc0f0b85003e6d582e7001e36a46d5802b1b4a009c6868da70022104466a82f51b5a00bc63e8029005a300c5cf8da10b5213b402386071b32409446a8d971af20534439402f8022008e7838cd4801f36ac17380271a1a36ac03c8c7d0052025c02e85ad00e20bc46d1801119aa011c0118d370262003a011cdab00e2004466a8047005e04ec1788da30056369413e80271a1a01e463e8029012e01742d48637056a15042d68057071201ac610800f025e02ec0998d511b3e02e47fd82f5045e36b436e8465004605242c680a901563a7418a400f8056369402b806b001e366417a8dad0282022e8128d9680f33954038c2e7005636941788da304fa00bc6d0808b00e219542d58079056a015c0358da7070a027c0668c7d08a2131c05a408b9b4200ac6d28409083a369c04f82d3005a0bfc63e86590bde03dc0ce8d3680f300bc0158da505e2368c13e86391d2a195c0388409083a369c04f82d305fd01c60138d0d006e00ac6d2827b0c62191416990f105360eb422680f1080d00be1788da3005636940138d0d06a20dac53d802f1a6d014e02980511a6e01be07b8c7c8057359c1718da7013e0bb4015402f9c2e16f2015cdab026a103c0a2802b005e36842f685ad10d231f474a8dab00663c6a020d0df06b6176c3208f1a805f01040178cd48083011c03b903305060a942ee80d8805f0b8c008402b85d6368a008c1091caa369c6d08f110b6a18b47968c7d05b2009c686802f00de36a4008832f066601c403c8da3008200ac175813b1b4a43c454583e301ad01e678885b90c663a542da82d900ca015c13c8f1b1de60a6c2c6854102d2080c7344071804e3434052844a80233c442dc85cf012a00bc0de8011019501be78885b90b9e025419a8f03002206f2020c0271a1a00bc1b3836f1b5634dc03780a50ba616dc2e68f110196368419780411e1501be0138d0d06a20dbc3de8d36809b34dc026804a80ab34dc026c2e505ce27a2025c0271a1a16f470a806e80730db44ab8f0280670d4c1ad844b1b5100ae0158e551b4e00ac14082eb1b4a00cc63e809b0812012c18186550b6e013401c8cd4809b009c6868ccf1acd012e015804d1b4e0a041758da500660bcc6d6892f03320a8c180805f08fe0f3a01cc281008e0a92019c2d5054a011c66a402b805636842048da71ace00cc0678c7c80670bac2258da11b4e3694169806b013e10240298131033a39cc2f585f10c8a19740c6830305e6130c6d6402d90d23b1c1f5402b9b42369c6d480271a1a0cd41758da505a62a12013c02b0066009c0258da1007234dc058802d1b4e026407180ef18fa01e402a402d805a01661728da28073016401680391b45016606e802d1b4600cc015805918fa00f406d82e510910166013805880ab0aa466a402d8096009c6d4803300561024038832f07b20d1c05b802d1a6e0d5c63c866d0c6e17441d28a7b057236ac2238da4805b00ac038804b004e22a46d080330812461c6b38d5101de31f4016809700ba16bc2f782bf00a901c60258da10066054466a808b1b4a01c469b80ef13c631f2045c03302a2335404580711a6d022e0138da90096368401980ef18fa0dd42d4863706da36ac527808a80e300cc0138da900963684015840906ae3c6c31e8e150cde0ae41ca8d51036a02cc881404b804e00ac0478da30096369417182ed0849012e0198f6719aa00ac0138da90812012c0388c7c809700cc0258f6719aa009c6d4802b06ea12b42d983530cba36ac04e841b1b4d012e0138da90066023c6d180a31b4e3d9c66a804b1b4a035463e84ad06a602ba06ac08f1b4600cc7b38cd5004e36a4015840900e303bc69b8d67012203ca025c0271caa31f40198f6719aa023c6d1804b1b520dd42d485af0ba217bc3378071065e036c05880b31a6e35441ab82b880e3009c6d480330056102463c83931a6e0d4c05880711b55028e01382f9084e00aa04ec02b0812026c04e810b05fd023e0138da9006600ac2048039011e31f415580ef065e34dc08082e5084a0e4c09d866d07e617440a984be811f053c04e8cd500f20b54229407986ea16cc32e808f0056102417f4071878a01c46a840398072027466a4039816234dc0598d51026e028c0138da90056102408080e10baa17b4038402780f2009c6d0834301a9009e01580fd18fa027466a84090072369c20e8d671b5604d407d8da52102009c16b85eb0b6e436a01cc0fd007231f207dc2eb00f10276019815080f303f463e80791b4e00e46d083430072368404d8033005610247b3832519aa) (q (ReplayFast.packedGroup 6 0x1e6c7b787c4816f02cc03c849d1a421bf203cc76900f2090c8d680670ef638a48b340b3816614ac24e90ab0de502ce05d87bf0dfa0f5c3d880b300ce01ac088811701861f0486680b70799030e3e280b50f0d02ee37e82cf022e1cac0d981811f5e0cc40228c8c8173045c1eb806700d615cc89a80b785da2fe205ac06b00ca01a47d28f74816746c4132826d0dfa160c7bd8f9a81631d4c3b080530ea902be00c83fb015a14bc1ee82ad00da247a056c06d015a2874036865b143502b6036855d1ee2229c1438a9c8157008c51a8e2b1be6043c161835e815308f40614091879602a404880a90732009c40740a9815202942e48004815338dc2e48822814b08147cc80eb073610da050c43f06e1027e6478db1033e36fa013c243004d02060c382010a8610ac0b691130d121a4c31086950c0a086c10f846b0102068c09e81e503d6166201fc1d1007e0552013d03b1c82009c882408b814a0c1c05040138142001400983fd236d004e05280a107b204ec009809f104a08b4045831f0146034c153409f814a028404f805f02e605d414f409f814a02841c4880f045a21441fa808b0526149c29b8561131e14dc2b08a3d013e016c5b340a592ce029432191eb07f5029629680a5015202ac05787e709760284430883f102a47ac8df86170ffe217435e8865015a4152057c0ab014a2132055c0a101520294055838d0a5a20f440987e523d612ec30b87fd237e216c82a884f141a02b616283b481570e34052885681530284053c0390119029605083db10be262a050c0a10aba2a62050c0a107f604ec1c78ac902760e3c1c4882f0222283c051c321063e1fac02f40a1a3d637c204fce530daa1b342d08dfd0c1902762b488a0813715c452d402f822e00ba04cc3db2081025e34a808081272844088407385da01ca045c3dd07dd01463e5808301160144462809702761f2c04188b9126a024c74f86eb0d0a228c44282431a7a42ec45988b1011a099c3b740938106095c8b388a280a3020c02886471135014604988bf01061f2c45880f1012e04ec23f88bd08660264028878b116e2c8c24c409981e2020c23f88bd012622fc21980970276151410087cb116222e408885dd114a22cc45b86df06920c3c79a4093812603c204bc0830e0a228a04aca7500c502461ee8f8f1a42117422240839146230c04180630a5a22c404888c5012a221425d87cb1a42264c45288b3117222dc36f8311072245e46f240958106018c049ca751109024646185750106018c29688b11ca61b542d088850f9612ec53a804f132622fc04687e91171020e01588c280772bc45748ae3152a00ec562407193b2018c038808d138a1fe404189d71ca61b542d080908107020c04640918a5a241c25d8a751326274c3f489cc8107241c3fc8a75114a172c4e989cb22aa2732038c0630906013c3fc4063928228940318adb0486020a031c063097216540488ad71ca61b3c33988311a422a7c049851b012a0f840388ac90612421a04ac6cd1bfa16547238e2704ae269c55e409380c612e46908a9f2156024c55e88f51519024e4c980711591024607a8748811f146c0504083a176018e0418063139d020e04183e1192a2b6c41880711fba2b22038c0710b29020e41880831592325456d808b87522572041ca25192a2b6c04682fd0116020c69e8a9e8117165429f808d2166104c12b867f128237f42d3857905422b5a041c38b00f31c1409d407187ce04ec1f087750509018e8f58a2480bb018c241805d10e101be22f8f670421018e23e80630a6a3e3412b805d100231b482191ba80c721b402ec1f504e609941d740598866413a02bc5470445015610f86210d11014e1638053058e0fdc1e9851f05c60f22029c2e90c1d01461e983f72369013627286da807b31ac72d81ca807314b425b91bf00721e2c41a804d12ea11f4028878b105200f44168833072e1fe201ec78b007a421440740518906013c026847d104e20ec41685b11065013624184b70a5a264c41c404b82420722023cac503522bc201ec4b7007a03e2021c205045100f6296803d21ce07d4407403d8a5a12dc4c987e0807308e41b48039087a12dc296803d03ea058c241847d09fa1ca40218a4b002e47ac2b985df0b3a030413282471e5d010e1b481f502c610f425b852d00863f6418c404389fa292c2208eb4807b10f427e89a303ed00e618483f90b3d00de0fb81388067297c5a281e2805f18a412a402d847a024a015d1eb00d900a60c3800e804f40ec0318017007a03b4083402387ae105a009c5c10fbd004629a82dc801f359c009801119aa003c028812c801f003c0098da7081e027c0158da5026a01ac7398029004e0bcc6d681d900463662013cda30056369413e85ad1d2a004c6d3809f004e34341598033200631f2014c013001e369c207809f026a17b40a240238026004466a80231b42011c0ef808a8047004c0088cd5001e369c207802b1b4a00b409640138046009c68680131b4200dc0158da5001e04d4035802919aa00bc01c8c7d00a23972017c097025900a60148023002636840158da5001e04d403580271a1a024416b8053005d00e60148f0719aa03dc02640299b5200a433680271a1a003c0098da1066a10341c9835300b100a60098da1001e18dc1b680588047008c0148c7d00b200ce019800e8053) (ReplayFast.packedGroup 6 0x1a6c35086e91ff1000e54a8ac515d205dc56840018002002c2b080010a6a1dc429985370a721424006800300ce01ac03480410e721cd43a2815f04ca0f847a583bd097a138476c873e801b000c0008041001a14e429b85330e6a074c3a2400d80161584000400b8006003403280790016006c37c849d0171002e36786730002019c035807d23d601b400587a080fb1b3c33986a100020214043807d00d9021e03380690f421ed43c08e030a1a412a03ec07d0d423dfc0b58726810b12c469091eb000201b437c407d802a000203cc00100561eda032d1eb011a019403c86f280f70efc20f4079800207d42ae839c80cb01e421e84b714a601ec000855d009a01f429684b70ae61294635847d05d6019412583c1018101960338065198a266c665407b80021574026807d087a12dc2538f150456092c27e827280f300042ae804d08da01e470d805e80f301ac032806900f63362026c0390126013a006c6cf00060004020806d009a01e4042808714ea19cc326806b00ca02643d1805300190266033806b1ed20eec189878f01221e62043c3790f690216367804d00f2000403686cd1bfa19340358065010a1cec3da87bb0a7206cc37c808704ae02cc3d58f750f01021e2bd912b097a34a43b840858a5a0004036804d0d9e01e437b864d00d60194379899314ea003600687ac80ff06cc1704079800201b4350806b00d23eac24f91471f2a14343b884bd1eda1eec25d852d0ce6019c03583bb0f5242ac37f404d8d9e01343508f95097a01a48a3877100d63eac7b6872c809b000403687230dee14b4026871f0e3201ac03386cf0ce63da438e864d1f023f64390404d8a5a1b3c32687191f0246fc3904041a3d6000a00dc02b000100367ba878280071c44378801b001a1d74000806b00d2010436786cd0d4237f402687611f561d6c4df82571bfe44ac001404d80821b3c3508673003600343ae800100ce01ac102818315021b843ad81e903621d4c7bf87711ed21d643a6833b1ffd0106000801b0aca394c2b083890ec214dc3a88099014a1d541c8874c80371c440008005003629d43ac401b80021cc429c800500ce01ac00c85610d9e19cc01187531ed20eec3a683131c6e1d42006c00d0de20f6c0208711055a145c00d81388083003401c875908121bc4000806700d61d6c7bf87110d461a9c13786d10cf21d347298f6901610036020804d001a1d62026c16700be0002020c7550de201043ad804d0eb201e4367867300021bc4033806b02223d7c3a6805f1ed205cc0ba83870ea501e600085650722022c71b874c809b41447e38f7e80831d54378800100821d640578711040a08ec0118f870ec21d4c12b9148808329d4388400d82da1c0a004c1b3096a3ebc7c383c104ae416c255400180020034378400381d21dc2000c00d0ebe003405b871100020194035804100d233640d9822b0496013403c83e11c22000c00480bf05ce030c67582fb0eb90026346847f01e1000e032806b00d23364115824b13ce077408f8003199a38c4004808500d6019459682e7090633b467582a302ba33a203cc04100d601940008cef00d23364115824b223233943b080791999010602680010012019c03282eb00fe06cc176811313860b4420f801f051a26dc14480ed010e33146648cc3008232e2043c04d234e02d203fc04d00020cc403f8087059a469c17682d1083e0a2405ac7550196030a043d1a704d501fe03280690482335a03cc06b00ca15dc67882e919d6103c3aa404d80020f5c897400b9ed21e32000c0b500f201fc0058001010e019c03580691682469c6ab81bf037601346a6847f1aba11346fa8d53033605c42fa861303d9013603c80b5019a01343ac40cd80ea100c2ff404d80ea0134033806b00d2469c6ab81c11a420332026cfaf041a0132066c74b0ea61d34119875a816b02d425c826f16ca1d84241874b0eb2019c0358065019a1e7c54e8f69052a3f0a066c75300ce01ac0328fa10cee193c16f82950e9902d605a875d019e019c03587b30f521e240668f811c6e192c89f8794819f01e405a875d00ea1d540338069019e3ebc25a835f0366083417189f11ab20bd46a4840f1ab5033e03580cf0efa3ea43c140b58eaa0234011874b0eb602d43b040cf80ce01ac0328f75016a192c4c087a2817f019c3bf87ad0f5e1ecc05f879e81970334065875c819b019c03580650f861ea43ce8f751f0a3aaa065c06b00ca3dd405a864b0ce21d8a061c06b0f0a1e243c18fa9022e1df203cc1210a5612742b9400d801a01e405dc3a9004d02de24e8fd280f31bf4006872b00f21efc4cb8517169d01e6395807904ae0034035806904ca098c3e287410a7e44cc0c887c080f300341ed806900f21f143958f8d10be1f0438587b902da02cc13f87be8167265c28d8f8680f300341ed849d1f263df2006c0b300f2003413280c30e550036035806701661db403c87a7016e1e4c7b486790dd61f1405d800d0f36076c3a0853f0af212f40f882570e5626e47c687bf1fea1f02061c0b30eda01e403580670f4e02dc3c98f690cee193c0328f8d0f0e3dd43e0400d8eda02cc03c80bb00d6019c3d380b70f263da433986810cea19a4188807f001a02141c583170a7a38bc63283e9115e050c2f68e950baa0ad435784651cc902ee059876d00f21e9c1f083e307ca))) (q (q (ReplayFast.packedGroup 6 0x153c571842b002e154c2a889ef13f207cc4ef40178aa2151c54c4015803600540058f7d0a9e267200ac01b00be007c00a811102ca1574026848a802b006c00b82650b0e45dc29680150aba124c70c91a301fe0594245401f802e09942c39177003614b42fc801500921c942498e192346055c293820d09661aa466880ed083215ca00bc01b003e12cc01b85530aba005a00fc01b00be148470d849480371d2464a82651ca100560e9855d04ca005400d40179262122c2a781c68027012c245401182760f9c5784003890629d4001825d002e11f4885800b0025000e00b845f08b605cc0ba84bb0a5a000c00882050afa01cc00f82250232093c30181b905ca0bcc282401f8072005c001801102ea05cc03984bb0ade3a2c1d784830016117c50d801f05ce34241e891170205007e7bc84208023005c53a800b08fa05cc0c98483000a11f412280108007005c23e8173032629d4241800b0006004e12280050021000e00b83af000629d422d817302ea11f400580390a5a08145c38407083e004c0dc8503078e0bdc00f82c08027005c53a803908b605d42968173040a2e1c203841f075e117c02782f905ca13fc1ef833b01321fac2bf852d002e116c102817300720ebc1ef833b02ea2e1c20382171d16000c23e81930016120c53a838906f60d040738209021e004c571814b0c02132403c8b711f462e02009c03b0025013e25d850500070ebc53a80390a5a13e400183de80771b346fe86cf0d4220744128ff9103d005e241803b002e0974027403b8906002c122847d032e017c241847d00a2003c571818713ad005e0da84830016208a001c00b090611f40018005048a43b4008cae3001e22b40c389c0800712ec68480a508fa00e41d78483097a00440da800315c500460058eb902e605d401c852d0906116c22f8eeb1d16004427d84eb040a0bd45c383ab1532014418282db013e324c6da81d51b850046241845f08b611f425e8173007212ec29680a506760bcc866820514ea14a489e86030afe0e241bd813b060a438401d400b851e3e3404381b3010e01ec2f283af097614b42b980930a26002c22d806f067e11f42418039048e19941ef833b0a52156c17280990425002e049851300de0be42f283af090611f401c805d00f612ec296821100c2118429185250ae61c0403b83df036a005c1a58ae302360e241bd801104a2095c11a8a0111da002c5b8406f8bca0ebc03740939f1a1794241847d0142156c04384bd075e01ec2968093048e06c4051845b0a520cec04b40a38276017c01d40a1897607d42f28087227a0ebc03d80390a5a0bcc2b981b100de028410983de812706cc043c5e503ea12ec1b981cd075e3de203dc8a501a242ec11e807b0976229452880390486028c10880931e0e148c191832b08c203b404340a380f605d40b9856f01273e3412584bb03ea0bd489e83d080f712ec29685731f1a144c53a809300f6092c17389f681271794296803903ea12ec07c8a5109060eac23e88a50ae63e34147807b0496156c1e88523017a10140498104812f00e41ef89a4810329d4002400d8402150c0c3808102da45b4734800d0d120d6404b400382762ba4219800281330c7c77e4037942210f401b404b8a5a10ec2ab82050a52012c05480990675012e054847d009502660b981268097155c21d8205169e026425d80a30a5a14a4186844d08c6157402f8f3902e615f402581b91d6e04ec05883ab061602d42ba8f7d168201944d98a22816b04ec18284071bd237bc679859b0cd502c601686cf0ce602c4407903d021e286c5108a2923ce2872058c12522f9012e2ab843b040a14b404c805f02e615f425d85291fe209546fd81fd00960732051c43b0116028c5a7898a814714b421d8557040a14a405180a9a3d6247a016c0a90aca00b404585610a6e02d468a80b0816b02a42b2802d0116158429a8537030625e2058c183124902a62b28e53005a26140168e530ac214dc4bf85650116096c103402d814a1594054802d163d02a605881fb015102c60c780a9805a394c517409982ea017a016c02d0aca0e24729855d0152417a049c52d0219021e1558e42800300040f040858002097a03ec16d00a101e67af886280db0e9c013403f9e0e00fa034c1870ad2003a032cac700ca01a40368b752362298a036cac700ca01a41778ac480d31574034808d00da11f455f8535127a07d404190930d9a188414789cb0402061c8de821a80db17e403685e51305012613286c3009101a603489268027004c2b24069811a161412e800480cb2b1c49e806900ca2882035c0890ac9019603280f110be0f6c416406589d609941bc806501e22b0455d808300d645dc2c383e1097a20b42ee827316262a6c0f3839109e901ae2a9854f139626f455f4069958e019456240678d6a13cc0f390ac8093116413983db08ee47140244065a362288202ac4eb00a901062a38838802b019c0348041002a1474290851f04a208c41e080c708be0a42020c065008101a603380650a8e153c1d1406780ca019c29089a70fe1019e0338069011601a4029854f0a421fb42c1824f08f21fba034c01502f2145425985730a62148412883c10ee612f412440678a8e160c41c40658806137c2c540558a8e075a020c5472275006e2c384df09ce122a006cfe7030e0152005c8bb0d2e) (ReplayFast.packedGroup 6 0x1b3c350817f051e0232005c00100060fec01686cf0d1611340788aeb00364142002c0030002001421685331dda020a002c00100060fec0168a291a7e0814560805b03b604ea001c00100c6003c46c8003159a28a441a801500162bac0468a911ca60bec36a86d70b421a1427780050aee104c266828a800b2dfc867813b07c20f943ba8ac080070004001880f002a20ec0318001001e2364001880f1ca61b542d0800b011a20bc3f488268007000400788d900c6000c00c8005005a1b542d0800d0022004a00cc001002a004400986b70da200b482a80708027000400788d900c6000c0468ad3152e0bec3bc805f02ea13bc25480130276022c02583b90be61a0c03283e10bfd004e71b905f00d50046000800f11b2018c001808d00be05d40b9816700a214b47298959098211a436786d503d637fc56a86190ce61a842d0825707c244c41d985ff060a38dc2f382970ed62a2c5658abb136238248f381ff1afe0852007c063007202342968001001e004c25d8011009e00144c986171075004e000891f002a185c4a54011800200b436786a1001e00e4046852d09761b0c4078015237e3fc441d8827105a069c2608e08801f14b441a888d128900360078091002500065168839005200040888ae9002203c45788ad1003e023454a9155158a006466987750439000600880f115e2018c00f808d00522b443bb91eb13ae25240c0816709462b8c0068000802300445748a75129100460148ad1003e0234247811109762a544fa8011006e2b14364803122aa41cc3398af115c609942a78587097a019a01bc029091e044400f808d00320f5c13087a51c4a0d8c57840118052123c0888ad1003e023435386a50cf21ba401880191a7e0f5c130877513ae2bc400885a6806300a45688a95091e007c0468ac50d9245545788d211bca0c445534029a3d6275c014826515e214fc12b801f011a2524361805100c6143c0b68d2b15c6128c574402987b6007c139802901e2217c0fc402984e201448f589d707b6007c0468af10a7e252436180b300c63f34574816d073e0d840239214803f007c8f58a2c803f252425c801f154e348441c401f805203c4578801f158a00c456883e500a2252451681f513ae080429f80630622192457180f515d210b48de8b6c806300a4031805102da275c1008949097203c4578853f003e2b1465d8aa70622192457180f515d210b48fd4029800600a402687e08053000c499401f929228b425c8019226a20e200cc0190a4e00c441c4019803e20e408b83d71c323ebc00c8380803f28b425c81f501f100661868af107c2023400f83230031007e5788ae9011a13041f0813b0a7a15e437286a10dce0c34246801f15c610cc8a38e65034e275c7f88a2c803f12ec5788ae9011a13041f0813b0a7a15e437485a10a4e148c28f851906ca13c40f38a2d003e09447a683c31326101a00fc2630079006e0b6808280332b143648ef515d1005e03180af13260062007c01504ba005c00d855d091a09140278931001e0654482892d030e220a00dc04f0aba29d43088484802f09740278585002a005c056804f003e24aa00bc017003600a42ae83db10be123200dc0171102012400d8015124a082c490401b802e006c0278459002a24aa00dc053005a1b3c33980df236e2d041f0810f0aea01940b083b6802f00543ef801b030600a400d8053002e09a42c38cf508ea010a014c0170da5006e00d8019002a206a00dc015009e1844498855d048a1fdc40e80290f91005e020801b0aa2005c1c6813a802f00dc01d80170082005400d85530a9e15442988055002a24ac3298287129e24242278c6080ab19ec4958d391259005e01b80170a2a12cc4c98041002a00dc53a87de8083005c01b80f1096614544c98040806f154c02780370a9e151c244404f802a001201bc037014e005a01bc0170a8e00dc4d586c310f900de2a3801700a61544477854f15c6154c298843300a600dc48d86c31015006e2a3801b12de006c024c0151245006e00d8553009200540404049802e006c361854710b1006e00b80530a8e154c2a7855100362b8c47789ef1662192446f401b8036005c2a98015000a00641ed8515055a248a00dc0151491005e00d8015143a006c00a8553015a015453480170036154c0568055002a14c42b186cf0ce619842a88049009e3aa2024c01b0aa602b402a80490a62005c2b1805d0aea01940308583100501863668621040231a4044405d802a28e202ac01b0a62005c00a80490ac61b3431086cf0ce619842a980050aa2015419c805d041e01bc0308c69011229d4494406f946e2044055892080c31cbc04489ba80bb2954519874f0111015602f8167061e19ec1998a55034228ca024c0170036154c0568049002a015452e8583103501562a98015000a007c5318583104101262a98015000a012400f808c80930c4400a85510a62158c36786610ce60cdc024804f9472295c1f184db1be5012600a8a68807714742908f870b02268a01bc2010d321b04351869720e6480c4bb401b80aa006c046401f800600da00dc01b000600dc08880408037151c00d8551043a151c00f85e514ed007e2a3899e8037006c00f854711be15444728201002e233c2a3854f15c610ac298816e803f151c2a78ae30aa21924477858310b20c3c431401b8a8e)) (q (ReplayFast.packedGroup 6 0x47ac51040038012000420a8003000a0234005801e800b00142408000800700140008481001200040018415101d000e1f28013000a03a4004808d000606cc4df8011039a095c0d24013801e002c004806301e205e41f88012800b003c00480051286001451380e503ea121a007c005001e250c00080090482002c00784830006005c00c841500fe1824481834e803309740044017801209740b98001001209040078017040a271a00bc00f0002120c005800300fe0d3a006d1eb0011002e00491eb0036203a004c003000214ac005800d004e0e24036848108fe023400490ab105e0a8c4138329061618fa004c00100160034121847f00c60024028806d02da1c142a4852b060a101c6c4910d0042007419684a102fa322402286bb19c50036407800d143a0f7400ac0031e120002006c9b514460024517800b002a018c48f82010a7e003430d8018801b005c33a86a300362884006915f207e095c161810f04a618d40d38a292096286a00cc53f123e005c3438e6500fa11548cd4017885210b451480231462009451084bd0586465a00ac00b001f11fc000400d87ca0052005c005144e002c031800513a200240068005106600145658ae5000214ac00190ab157e2a84013838922ce095c0c283ec801b01b4000400b800a274400480010906002c0028ae50a7e20cc0008027071202340028acb15ca000c29590ab22ce2afc12b84e30469002e0028a2680130004078847f000a002c5134007800210544e6400580a200140038001082a1fe40138463032e01a2003c80f000b0004002848300c6005c028816d001e001c1478009006a28a2002c0170002118c0038009001a13a4254808d000a08fc0018fd30a5642ac00f40058002000c7e9808d0616376c20a8004802f00040018fd30032001c00b808d0012006c00f8d2100522a445448a8b150a10cc1f283110bf645c2014c001004e0e24006800708c612a4046800900522b0456683e522720a62014c08d086600a455d81cf00a100a6219915500b22a7435183111cc9007e5148a211446455450d401b80062d940004019800e005c04680090006000429589d3138a3f4c4e691552156272a00bc009000600045b280191396005c1f083e51fba273200bc00100062d9400c89cb0012005c264848300c610ac29d9083058a271200cc009002e1324000800f00a2120c031800316ca061c3cb803303ea28847e983e51445005e000800f000e0144241806300062d944e98ac104de2a8c1888648801300345178009001a001c57584330006000429590ab00ca10546908fd313b22aa454b8ad30a86080418882c51e6a1c1424b4009801a20ea003c007001a28bc003800d0002009c1c4800900c610ac001852b107642ac6908065155204ac1888ea90cbe10548ec89d88013003c006846300060004241807e800f002404684c5001e001c89586e50d1629d40318fe7095e08da003c009001e00342318257000d002600780010906056400080030a56003c2b9848300c6014400b81670a763f9c3448dfd003226fc102875704ae0024511846f1441006634a86210002120c031800f136a086425e818b1c65005e02880010906018c0078463000614ac00b916d101e1a247848c73215606cc6fe8a231442026c5a9846e802f00042418003004e3c240fa8373007e40d404e401586222db2009c0010a9a06b41208327080e0c146c4400f923e0004036800f12720004241808d001a252c2628713089a009c1c48705075204ec49f830f07ce06dc15d822707fe1b9437382fb0cc20ac47f28a031cca0324042400f8002009c1c48063085624e4382813b03e624da006c00101e20034241800b08c6015c48f400d8016247c005800101e2120c046857500a20034452806514ea26d450d879114510036407800ba3620002002ca1b05f6288a001c571000a018c001885f123d0016001891f089a000c20084b5000628a4000857113ce02342608005000601440b6867d135e069c40782c3058a00bc51040059436000e0008027075200042b8800513ce023425d8063000612d4028816d15220c2c56682fb048636140e28274800b0144001800500c612cc4a24005889a05e40b680030002009c4a2893709620014185893f0872345a002c3a90001000e0008003011a090c2808274800700040018005236215c442f894a800b000c02891eb0002009c1c480f100c627640b6916f0d26187c41d919b018a06ac858806523ea01b455440038006018c2b8885f091e000401383a911b1000e26091eb00a2000c0b6867d135e069c16189c5058a272c01787f88007014429f800304ae05b4695400380a213048b7868b0d6a1c2427840018002000c00284b109663252002c001001e004c01686cd1bfa1b3c345800d0016001400181b314ea018c00989bf0022095c09f81af20d5004e001800d14ea002c2ba8001011e005a008c075040a3ebc5a781150891003e0068003012a00ac000400d8002002c29980050006247c0158063009a1164046893f001a24f41f2800f0d060bec49b400f800a000c48f80010056018c22c893f071e25cc71b813a801b001448f8001005626b4031400b8006002c48f8a750801002e0018001002a00ac04a894a800b0004001880f0fc200ac04a40038016001441a8001001600143f0800307f6203c7f881a7005a) (ReplayFast.packedGroup 1 0x6000405d80030eae0052001c009042e000c0038a228007003c001800d0801000e00580090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27632 : (runProg 6 (evenMask 217) (s27632,get4 s27632 0) p27632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h103 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4959 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5486,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2439,(R Z6302 u80 80),Z2439,Z2439⟩,Z3505⟩,⟨⟨(R u7 Z304 7),(R (R Z5058 u22 22) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1689 65),(R Z5649 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2697 116),Z6814,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3759⟩,⟨⟨(R u76 Z592 76),(R Z5191 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z5728 u102 102),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u116 Z2917 116),Z7057,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨Z917,(R Z5285 u22 22),Z917,Z917⟩,⟨Z2238,Z5848,Z2238,Z2238⟩,⟨Z3255,Z7518,Z3255,Z3255⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4988 u14 14) u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1372,(R (R (R Z5590 u32 32) u36 36) u100 100),Z1372,Z1372⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6410 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3572⟩,⟨⟨(R u7 Z344 7),(R Z5095 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1758,(R (R Z5667 u36 36) u100 100),Z1758,Z1758⟩,⟨(R Z2745 u61 61),Z6888,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3803⟩,⟨⟨Z687,(R (R (R Z5236 u22 22) u32 32) u102 102),Z687,Z687⟩,⟨(R u121 Z2119 121),Z5765,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7159,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4227 u22 22)⟩,⟨⟨Z982,(R Z5302 u22 22),Z982,Z982⟩,⟨(R u76 Z2278 76),Z6006,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3335,(R Z7589 u28 28),Z3335,Z3335⟩,Z4627⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5005 u14 14) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1430 76),(R (R Z5607 u32 32) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),(R Z6554 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5683 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2827,Z6920,Z2827,Z2827⟩,Z3835⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5252 u22 22) u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2175,Z5790,Z2175,Z2175⟩,⟨(R u57 Z3032 57),Z7275,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4363⟩,⟨⟨Z1112,(R Z5441 u32 32),Z1112,Z1112⟩,⟨Z2330,Z6102,Z2330,Z2330⟩,⟨Z3382,Z7723,Z3382,Z3382⟩,Z4723⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5025 u14 14),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1578 u32 32),(R Z5628 u32 32),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2611,Z6690,Z2611,Z2611⟩,Z3708⟩,⟨⟨(R Z515 u12 12),(R Z5156 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5699 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2862,(R Z6997 u28 28),Z2862,Z2862⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R Z5268 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2212,Z5818,Z2212,Z2212⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7385,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4467 u32 32)⟩,⟨⟨(R u7 Z1146 7),(R Z5463 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z3445,(R Z7767 u28 28),Z3445,Z3445⟩,(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4963 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R Z6318 u80 80),Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u7 Z312 7),(R (R Z5063 u22 22) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5655 u36 36) u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6845 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3775⟩,⟨⟨(R u76 Z596 76),(R (R Z5211 u22 22) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u103 Z2064 103),(R Z5737 u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2940 57),Z7086,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4163 u84 84)⟩,⟨⟨Z938,(R Z5289 u22 22),Z938,Z938⟩,⟨Z2242,Z5870,Z2242,Z2242⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7528 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4992 u14 14) u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R (R (R Z5594 u32 32) u36 36) u100 100),Z1376,Z1376⟩,⟨Z2507,Z6434,Z2507,Z2507⟩,Z3611⟩,⟨⟨(R u1 Z395 1),(R (R Z5119 u32 32) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1762 u100 100),(R (R Z5671 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2767 u125 125),Z6892,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3818⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5240 u22 22) u32 32),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u121 Z2126 121),Z5769,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7188 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4243 u22 22)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5307 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u76 Z2287 76),Z6026,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩,Z4647⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5010 u14 14) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1485 93),(R Z5611 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2550 121),Z6586,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩,⟨⟨(R u26 Z460 26),(R (R Z5140 u84 84) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1894 u39 39),(R (R Z5687 u36 36) u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2836,Z6929,Z2836,Z2836⟩,Z3841⟩,⟨⟨Z811,(R (R (R Z5256 u22 22) u36 36) u100 100),Z811,Z811⟩,⟨Z2185,Z5796,Z2185,Z2185⟩,⟨(R u121 Z3046 121),(R Z7295 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4423 u32 32) u36 36) u100 100)⟩,⟨⟨Z1121,(R (R Z5445 u36 36) u100 100),Z1121,Z1121⟩,⟨(R Z2342 u125 125),(R Z6130 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7737 u28 28),Z3388,Z3388⟩,(R (R (R Z4908 u14 14) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5034 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1592 93),(R Z5632 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2634 u52 52),Z6739,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3719⟩,⟨⟨(R u76 Z523 76),(R Z5167 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R Z5703 u36 36) u100 100),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R Z2873 u87 87),Z7010,(R Z2873 u87 87),(R Z2873 u87 87)⟩,Z3884⟩,⟨⟨(R u26 Z873 26),(R Z5272 u22 22),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2221,Z5827,Z2221,Z2221⟩,⟨(R u116 Z3117 116),(R Z7418 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4483 u36 36) u100 100)⟩,⟨⟨Z1189,Z5468,Z1189,Z1189⟩,⟨Z2408,Z6214,Z2408,Z2408⟩,⟨Z3469,Z7812,Z3469,Z3469⟩,(R (R Z4929 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z1296 26),Z5502,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,Z3545⟩,⟨⟨(R u7 Z336 7),(R (R Z5067 u22 22) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1706,(R (R (R Z5659 u36 36) u100 100) u102 102),Z1706,Z1706⟩,⟨Z2731,Z6874,Z2731,Z2731⟩,Z3782⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5215 u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u57 Z2089 57),(R Z5752 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z7103,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5293 u22 22),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2254,Z5966,Z2254,Z2254⟩,⟨Z3319,Z7557,Z3319,Z3319⟩,Z4579⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4996 u14 14) u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R (R Z5598 u32 32) u102 102),Z1388,Z1388⟩,⟨(R u57 Z2516 57),Z6462,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3633⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1779,(R (R Z5675 u36 36) u100 100),Z1779,Z1779⟩,⟨(R u126 Z2800 126),Z6896,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3825⟩,⟨⟨(R u7 Z710 7),(R (R Z5244 u22 22) u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨Z3018,Z7204,Z3018,Z3018⟩,(R Z4319 u32 32)⟩,⟨⟨(R u93 Z1054 93),(R Z5311 u22 22),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2310,Z6046,Z2310,Z2310⟩,⟨Z3357,Z7609,Z3357,Z3357⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5014 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5616 u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6618,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3677⟩,⟨⟨Z473,(R (R Z5147 u84 84) u102 102),Z473,Z473⟩,⟨(R (R Z1922 u69 69) u102 102),(R (R Z5691 u36 36) u100 100),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R Z2848 u39 39),(R Z6949 u28 28),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R (R Z5260 u22 22) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨(R u121 Z3056 121),(R Z7322 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4435 u32 32)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5449 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2347 u125 125),Z6150,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,(R Z7743 u28 28),Z3422,Z3422⟩,(R (R Z4912 u14 14) u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5040 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5637 u32 32),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z6761,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3733⟩,⟨⟨(R u76 Z575 76),(R Z5174 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5707 u36 36) u100 100),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7026,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4071 u14 14) u32 32)⟩,⟨⟨(R Z887 u22 22),(R Z5276 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2225,Z5833,Z2225,Z2225⟩,⟨(R u126 Z3207 126),(R Z7457 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4495 u36 36) u100 100)⟩,⟨⟨(R (R Z1206 u22 22) u32 32),Z5472,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2423 u39 39),Z6238,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3475,(R (R Z4934 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4984 u14 14) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,Z5508,Z1358,Z1358⟩,⟨Z2481,Z6382,Z2481,Z2481⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R (R Z5072 u22 22) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1734 u36 36),(R (R Z5663 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6884,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3787⟩,⟨⟨(R u93 Z644 93),(R Z5219 u22 22),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u57 Z2102 57),Z5758,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2952 121),(R Z7134 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4211 u22 22) u102 102)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5297 u22 22),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2271,Z5982,Z2271,Z2271⟩,⟨Z3324,(R Z7578 u28 28),Z3324,Z3324⟩,Z4607⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5000 u14 14) u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1392,(R (R Z5602 u32 32) u102 102),Z1392,Z1392⟩,⟨(R u57 Z2525 57),Z6502,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3644⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1791 u39 39),(R (R Z5679 u36 36) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 Z2813 126),Z6901,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3829⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5248 u22 22) u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5784,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7218,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4339⟩,⟨⟨Z1103,(R Z5435 u32 32),Z1103,Z1103⟩,⟨(R (R Z2319 u46 46) u61 61),Z6078,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,Z7631,Z3375,Z3375⟩,Z4687⟩⟩,⟨⟨⟨Z141,(R Z5019 u14 14),Z141,Z141⟩,⟨Z1571,(R Z5623 u32 32),Z1571,Z1571⟩,⟨(R u116 Z2589 116),Z6654,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3692⟩,⟨⟨Z484,(R Z5152 u84 84),Z484,Z484⟩,⟨Z1937,(R (R Z5695 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2853,Z6976,Z2853,Z2853⟩,Z3864⟩,⟨⟨(R u65 Z847 65),(R (R Z5264 u22 22) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2204,Z5813,Z2204,Z2204⟩,⟨(R u121 Z3060 121),Z7338,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4447 u32 32)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5453 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2386 126),Z6178,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z7759 u28 28),Z3428,Z3428⟩,(R (R Z4917 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5050 u14 14),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u1 Z1663 1),(R Z5642 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6796 u28 28),Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u76 Z582 76),(R Z5185 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z2030,(R Z5716 u102 102),Z2030,Z2030⟩,⟨(R u116 Z2905 116),(R Z7038 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4099 u14 14)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5280 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2233,Z5837,Z2233,Z2233⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7491 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4509 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5479,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u103 Z2432 103),Z6270,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3498,(R (R (R Z4954 u14 14) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4960 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5487,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u103 Z2441 103),(R Z6306 u80 80),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3509⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1692 65),(R Z5652 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2703 116),(R Z6829 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3760⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5192 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z2054 u39 39),(R Z5729 u102 102),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u116 Z2923 116),Z7062,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4139 u32 32) u84 84)⟩,⟨⟨Z919,(R Z5286 u22 22),Z919,Z919⟩,⟨Z2239,Z5849,Z2239,Z2239⟩,⟨Z3256,(R Z7525 u28 28),Z3256,Z3256⟩,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4989 u14 14) u32 32),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1373,(R (R (R Z5591 u32 32) u36 36) u100 100),Z1373,Z1373⟩,⟨(R (R Z2504 u80 80) u128 128),Z6418,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3575⟩,⟨⟨Z387,(R (R (R (R Z5115 u32 32) u36 36) u84 84) u100 100),Z387,Z387⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5668 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2758,Z6889,Z2758,Z2758⟩,Z3805⟩,⟨⟨Z696,(R (R Z5237 u22 22) u32 32),Z696,Z696⟩,⟨(R u121 Z2121 121),Z5766,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z7163,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4231 u22 22)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5303 u22 22),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2280,Z6010,Z2280,Z2280⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩,Z4635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5007 u14 14) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1439 76),(R Z5608 u32 32),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2544 121),(R Z6558 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨Z436,(R (R (R Z5136 u36 36) u84 84) u100 100),Z436,Z436⟩,⟨Z1871,(R (R Z5684 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2829,Z6924,Z2829,Z2829⟩,Z3837⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z5253 u22 22) u36 36) u100 100),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z2177,Z5793,Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z7286,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4365⟩,⟨⟨Z1114,(R Z5442 u32 32),Z1114,Z1114⟩,⟨Z2334,(R Z6110 u80 80),Z2334,Z2334⟩,⟨Z3384,Z7727,Z3384,Z3384⟩,Z4727⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5027 u14 14),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1580 93),(R Z5629 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,Z3710⟩,⟨⟨(R Z518 u12 12),(R Z5158 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5700 u36 36) u100 100),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u103 Z2863 103),(R Z6998 u28 28),(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R Z5269 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2217,Z5819,Z2217,Z2217⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7392,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R u7 Z1148 7),Z5464,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2402,Z6198,Z2402,Z2402⟩,⟨Z3446,Z7787,Z3446,Z3446⟩,(R (R (R Z4926 u14 14) u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4964 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5493,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2459,(R Z6330 u80 80),Z2459,Z2459⟩,Z3521⟩,⟨⟨(R u7 Z314 7),(R (R Z5064 u22 22) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5656 u36 36) u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6847 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3776⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5212 u22 22),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5746 u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u57 Z2941 57),Z7091,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4183 u84 84)⟩,⟨⟨Z940,(R Z5290 u22 22),Z940,Z940⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7530 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4563⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4993 u14 14) u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1379,(R (R (R Z5595 u32 32) u36 36) u100 100),Z1379,Z1379⟩,⟨(R u57 Z2509 57),Z6438,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R u1 Z396 1),(R (R Z5120 u32 32) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1763 u102 102),(R (R Z5672 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2769 u125 125),Z6893,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3821⟩,⟨⟨(R Z703 u94 94),(R (R Z5241 u22 22) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u121 Z2128 121),Z5771,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7193 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4247 u22 22)⟩,⟨⟨(R Z1046 u22 22),(R Z5308 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2289 u100 100),Z6030,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩,Z4651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5011 u14 14) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1487 93),(R Z5612 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2551 121),Z6598,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3671⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5144 u84 84) u102 102),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1897 u39 39),(R (R Z5688 u36 36) u100 100),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2838,Z6931,Z2838,Z2838⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5257 u22 22) u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2186,Z5797,Z2186,Z2186⟩,⟨(R u121 Z3047 121),(R Z7304 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4427 u32 32) u102 102)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5446 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2344 u125 125),Z6134,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7738 u28 28),Z3390,Z3390⟩,(R (R (R (R Z4909 u14 14) u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5036 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5633 u32 32),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R Z2635 u52 52),Z6744,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3722⟩,⟨⟨(R u76 Z529 76),(R Z5169 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R (R Z5704 u36 36) u100 100),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2878,Z7022,Z2878,Z2878⟩,Z3885⟩,⟨⟨(R u26 Z878 26),(R Z5273 u22 22),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2222,Z5829,Z2222,Z2222⟩,⟨(R Z3120 u128 128),(R (R Z7449 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4485 u36 36) u100 100)⟩,⟨⟨Z1201,Z5469,Z1201,Z1201⟩,⟨Z2411,Z6218,Z2411,Z2411⟩,⟨Z3470,Z7827,Z3470,Z3470⟩,(R (R Z4931 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4981 u14 14) u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5503,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3547⟩,⟨⟨(R u7 Z337 7),(R (R Z5069 u22 22) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1712,(R (R (R Z5660 u36 36) u100 100) u102 102),Z1712,Z1712⟩,⟨Z2732,Z6878,Z2732,Z2732⟩,Z3783⟩,⟨⟨(R Z625 u29 29),(R Z5216 u22 22),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u57 Z2095 57),Z5753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7106,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4205 u22 22) u36 36) u100 100)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5294 u22 22),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5970 u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3321,Z7561,Z3321,Z3321⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4997 u14 14) u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,(R (R Z5599 u32 32) u102 102),Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z6474,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3635⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5128 u36 36) u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5676 u36 36) u100 100),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u126 Z2803 126),Z6897,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3826⟩,⟨⟨(R u7 Z713 7),(R (R Z5245 u22 22) u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2145,Z5781,Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z7206,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4325 u102 102)⟩,⟨⟨(R u93 Z1058 93),(R Z5312 u22 22),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2313,Z6050,Z2313,Z2313⟩,⟨Z3359,Z7623,Z3359,Z3359⟩,Z4671⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5015 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5617 u32 32),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6626,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u76 Z477 76),(R Z5148 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1925,(R (R Z5692 u36 36) u100 100),Z1925,Z1925⟩,⟨(R Z2850 u39 39),Z6953,(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R (R Z5261 u22 22) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2194,Z5805,Z2194,Z2194⟩,⟨(R u121 Z3057 121),Z7326,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4439 u32 32)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5450 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2377 126),Z6154,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R Z7744 u28 28),Z3424,Z3424⟩,(R (R Z4913 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5045 u14 14),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5638 u32 32),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2645 116),Z6763,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3735⟩,⟨⟨(R u76 Z576 76),(R Z5175 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5709 u102 102),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7031,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R (R Z4075 u14 14) u36 36) u100 100)⟩,⟨⟨Z897,(R Z5277 u22 22),Z897,Z897⟩,⟨Z2226,Z5834,Z2226,Z2226⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7483 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R (R Z4499 u36 36) u100 100)⟩,⟨⟨(R Z1207 u32 32),Z5473,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2428,Z6242,Z2428,Z2428⟩,Z3489,(R (R Z4935 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4985 u14 14) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5587 u32 32) u36 36) u100 100) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,Z6386,Z2482,Z2482⟩,Z3566⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1735 u36 36),(R (R Z5664 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6885,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3789⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5220 u22 22),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),(R Z7136 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4213 u22 22)⟩,⟨⟨Z971,(R Z5298 u22 22),Z971,Z971⟩,⟨(R u76 Z2272 76),(R Z5990 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3326,Z7582,Z3326,Z3326⟩,Z4615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5001 u14 14) u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1393,(R (R Z5603 u32 32) u102 102),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5132 u36 36) u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u103 Z1802 103),(R (R Z5680 u36 36) u100 100),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u126 Z2816 126),Z6908,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5249 u22 22) u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5785,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7226,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4347⟩,⟨⟨Z1105,(R Z5436 u32 32),Z1105,Z1105⟩,⟨(R (R Z2320 u46 46) u61 61),Z6082,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R Z7649 u28 28),Z3376,Z3376⟩,Z4691⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5020 u14 14),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1572,(R Z5625 u32 32),Z1572,Z1572⟩,⟨(R u116 Z2590 116),Z6674,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3694⟩,⟨⟨(R Z491 u90 90),(R Z5153 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5696 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u103 Z2854 103),(R Z6993 u28 28),(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R (R Z5265 u22 22) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2207,Z5815,Z2207,Z2207⟩,⟨Z3069,Z7340,Z3069,Z3069⟩,(R Z4455 u32 32)⟩,⟨⟨(R u7 Z1141 7),(R Z5460 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2390 126),Z6182,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,(R Z7762 u28 28),Z3430,Z3430⟩,(R (R Z4920 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5051 u14 14),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u1 Z1666 1),(R Z5643 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6802,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u76 Z586 76),(R Z5186 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z2044,(R Z5717 u102 102),Z2044,Z2044⟩,⟨(R u116 Z2910 116),Z7040,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4111 u14 14)⟩,⟨⟨(R Z913 u84 84),(R Z5281 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2234,Z5841,Z2234,Z2234⟩,⟨(R (R Z3233 u61 61) u64 64),Z7495,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4511 u36 36) u100 100)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5480,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2433,Z6278,Z2433,Z2433⟩,Z3500,(R (R Z4955 u14 14) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4961 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5490,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u103 Z2444 103),(R (R Z6310 u28 28) u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3515⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z5061 u22 22) u36 36) u84 84) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6835,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3762⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5209 u22 22) u32 32),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z2055 u36 36) u39 39),(R Z5731 u102 102),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2928 u128 128),(R Z7073 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4147 u84 84) u102 102)⟩,⟨⟨Z922,(R Z5287 u22 22),Z922,Z922⟩,⟨Z2240,Z5852,Z2240,Z2240⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7526 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z4990 u14 14) u32 32),Z35,Z35⟩,⟨Z1374,(R (R (R Z5592 u32 32) u36 36) u100 100),Z1374,Z1374⟩,⟨(R (R Z2505 u80 80) u128 128),Z6426,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3579⟩,⟨⟨(R u1 Z389 1),(R (R Z5117 u32 32) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5669 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2761,Z6890,Z2761,Z2761⟩,Z3806⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5238 u22 22) u32 32),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u121 Z2123 121),Z5767,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z7167,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4237 u22 22)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5304 u22 22),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u76 Z2281 76),Z6014,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩,Z4639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5008 u14 14) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5609 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z6566 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨Z440,(R (R (R Z5137 u36 36) u84 84) u100 100),Z440,Z440⟩,⟨Z1879,(R (R Z5685 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2830,Z6925,Z2830,Z2830⟩,Z3839⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R Z5254 u22 22) u36 36) u100 100),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z2180,Z5794,Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z7291,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4367⟩,⟨⟨Z1115,(R (R (R Z5443 u36 36) u100 100) u102 102),Z1115,Z1115⟩,⟨Z2336,Z6118,Z2336,Z2336⟩,⟨Z3385,Z7731,Z3385,Z3385⟩,Z4731⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5028 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1583 93),(R Z5630 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2625,Z6731,Z2625,Z2625⟩,Z3712⟩,⟨⟨Z519,(R Z5163 u84 84),Z519,Z519⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R Z5701 u36 36) u100 100),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u103 Z2865 103),Z7003,(R u103 Z2865 103),(R u103 Z2865 103)⟩,Z3882⟩,⟨⟨Z859,(R Z5270 u22 22),Z859,Z859⟩,⟨Z2219,Z5821,Z2219,Z2219⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7407 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4477 u36 36) u100 100)⟩,⟨⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2404,Z6202,Z2404,Z2404⟩,⟨Z3447,Z7791,Z3447,Z3447⟩,(R (R Z4927 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4965 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5495,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2461,(R Z6334 u80 80),Z2461,Z2461⟩,Z3524⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5065 u22 22) u84 84),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u65 Z1703 65),(R (R (R Z5657 u36 36) u100 100) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6852,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3778⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5213 u22 22),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z2083,(R Z5748 u102 102),Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R Z7097 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4185 u84 84)⟩,⟨⟨Z943,(R Z5291 u22 22),Z943,Z943⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨Z3317,Z7535,Z3317,Z3317⟩,Z4567⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4994 u14 14) u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1384,(R (R (R Z5596 u32 32) u36 36) u100 100),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z6446,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R u1 Z398 1),(R (R Z5125 u32 32) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5673 u36 36) u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2770 u125 125),Z6894,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3823⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5242 u22 22) u32 32),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z2131,Z5772,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7201 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4251 u22 22)⟩,⟨⟨(R (R Z1047 u22 22) u29 29),(R Z5309 u22 22),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩,Z4659⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5012 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1490 93),(R Z5613 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,Z3672⟩,⟨⟨(R u76 Z467 76),(R (R Z5145 u84 84) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u103 Z1911 103),(R (R Z5689 u36 36) u100 100),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2840,(R Z6940 u80 80),Z2840,Z2840⟩,Z3858⟩,⟨⟨(R u1 Z817 1),(R (R Z5258 u22 22) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2187,Z5798,Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z7314,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4431 u32 32)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5447 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2345 u125 125),Z6138,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,(R Z7740 u28 28),Z3413,Z3413⟩,(R (R (R Z4910 u14 14) u84 84) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5037 u14 14),Z247,Z247⟩,⟨Z1637,(R Z5634 u32 32),Z1637,Z1637⟩,⟨(R Z2637 u52 52),Z6750,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3725⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5170 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z5705 u36 36) u100 100),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2888,Z7023,Z2888,Z2888⟩,Z3886⟩,⟨⟨(R u26 Z879 26),(R Z5274 u22 22),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2223,Z5830,Z2223,Z2223⟩,⟨(R u126 Z3204 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4487 u36 36) u100 100)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),Z5470,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2413,Z6230,Z2413,Z2413⟩,⟨Z3471,Z7837,Z3471,Z3471⟩,(R (R Z4932 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4982 u14 14) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5505,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6370,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u7 Z338 7),(R (R Z5070 u22 22) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1729,(R (R (R Z5661 u36 36) u100 100) u102 102),Z1729,Z1729⟩,⟨Z2735,Z6880,Z2735,Z2735⟩,Z3784⟩,⟨⟨(R u93 Z631 93),(R Z5217 u22 22),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u57 Z2099 57),Z5754,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2949 121),Z7124,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4207 u22 22) u36 36) u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5295 u22 22),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5974,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3322,Z7563,Z3322,Z3322⟩,Z4587⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4998 u14 14) u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1390,(R (R Z5600 u32 32) u102 102),Z1390,Z1390⟩,⟨(R u57 Z2521 57),Z6478,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3641⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5129 u36 36) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5677 u36 36) u100 100),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u126 Z2807 126),Z6898,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3827⟩,⟨⟨(R u7 Z714 7),(R (R Z5246 u22 22) u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2151,Z5782,Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z7214,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4335⟩,⟨⟨(R u93 Z1067 93),(R (R (R Z5431 u32 32) u36 36) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,Z7627,Z3372,Z3372⟩,Z4679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5016 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5618 u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6634,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R u76 Z479 76),(R Z5149 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1928,(R (R Z5693 u36 36) u100 100),Z1928,Z1928⟩,⟨(R Z2851 u39 39),(R Z6961 u28 28),(R Z2851 u39 39),(R Z2851 u39 39)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R (R Z5262 u22 22) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2196,Z5806,Z2196,Z2196⟩,⟨(R u121 Z3058 121),Z7329,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4443 u32 32)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2380 126),Z6166,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R Z7754 u28 28),Z3425,Z3425⟩,(R (R Z4914 u14 14) u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5046 u14 14),Z290,Z290⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5639 u32 32),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2646 116),Z6765,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3737⟩,⟨⟨(R u76 Z580 76),(R Z5176 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5710 u102 102),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7033,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z4079 u14 14) u102 102)⟩,⟨⟨Z909,(R Z5278 u22 22),Z909,Z909⟩,⟨Z2228,Z5835,Z2228,Z2228⟩,⟨Z3211,(R Z7485 u80 80),Z3211,Z3211⟩,(R (R Z4503 u36 36) u100 100)⟩,⟨⟨Z1223,Z5474,Z1223,Z1223⟩,⟨(R u103 Z2429 103),Z6246,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3491,(R (R Z4936 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4986 u14 14) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5588 u32 32) u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2485,Z6390,Z2485,Z2485⟩,Z3568⟩,⟨⟨(R u7 Z342 7),(R Z5092 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1736 u36 36),(R (R Z5665 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6886 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3792⟩,⟨⟨Z683,(R Z5221 u22 22),Z683,Z683⟩,⟨(R u121 Z2115 121),Z5760,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z7148,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4215 u22 22)⟩,⟨⟨Z973,(R Z5299 u22 22),Z973,Z973⟩,⟨Z2274,Z5994,Z2274,Z2274⟩,⟨Z3328,Z7584,Z3328,Z3328⟩,Z4619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5002 u14 14) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z1426 76),(R (R Z5604 u32 32) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2538 121),(R Z6546 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5133 u36 36) u84 84) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1805,(R (R Z5681 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2825,Z6916,Z2825,Z2825⟩,Z3831⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5250 u22 22) u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5787,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7254 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4353⟩,⟨⟨Z1106,(R Z5438 u32 32),Z1106,Z1106⟩,⟨(R Z2321 u61 61),Z6086,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,(R Z7693 u28 28),Z3378,Z3378⟩,Z4711⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5021 u14 14),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5626 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u116 Z2598 116),Z6678,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3696⟩,⟨⟨Z493,(R Z5154 u84 84),Z493,Z493⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5697 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2856,(R Z6995 u28 28),Z2856,Z2856⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R (R Z5266 u22 22) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨Z3071,Z7347,Z3071,Z3071⟩,(R Z4459 u32 32)⟩,⟨⟨(R u7 Z1143 7),(R Z5461 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2393 126),Z6186,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,(R Z7763 u28 28),Z3441,Z3441⟩,(R (R Z4922 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5052 u14 14),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u1 Z1672 1),(R Z5645 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R Z6808 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3757⟩,⟨⟨(R u76 Z587 76),(R Z5187 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z2050,(R Z5724 u102 102),Z2050,Z2050⟩,⟨(R u116 Z2911 116),Z7042,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4115 u14 14)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5283 u22 22),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2236,Z5842,Z2236,Z2236⟩,⟨(R (R Z3234 u61 61) u64 64),Z7497,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4523 u102 102)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5481,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R u103 Z2435 103),(R Z6294 u80 80),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3501,(R Z4956 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4962 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1276 121),Z5491,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2450 u79 79),(R Z6314 u80 80),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3517⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5062 u22 22) u84 84) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5654 u36 36) u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6844 u28 28),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3763⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5210 u22 22) u36 36) u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z2056 u36 36),(R Z5736 u102 102),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2939 57),(R Z7078 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4159 u84 84)⟩,⟨⟨Z926,(R Z5288 u22 22),Z926,Z926⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7527 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4991 u14 14) u36 36) u100 100) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,(R (R (R Z5593 u32 32) u36 36) u100 100),Z1375,Z1375⟩,⟨(R (R Z2506 u80 80) u128 128),Z6430,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3610⟩,⟨⟨(R u1 Z392 1),(R (R Z5118 u32 32) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5670 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2766 u125 125),(R Z6891 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3808⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5239 u22 22) u32 32),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u121 Z2125 121),Z5768,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z7174,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4239 u22 22)⟩,⟨⟨Z1023,(R Z5305 u22 22),Z1023,Z1023⟩,⟨(R u76 Z2284 76),Z6018,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5009 u14 14) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1484 93),(R Z5610 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2548 121),Z6582,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨(R u26 Z450 26),(R (R Z5138 u84 84) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1893 u39 39),(R (R Z5686 u36 36) u100 100),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2832,Z6926,Z2832,Z2832⟩,Z3840⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5255 u22 22) u36 36) u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z2183,Z5795,Z2183,Z2183⟩,⟨(R u121 Z3045 121),(R Z7293 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4421 u32 32) u36 36) u100 100)⟩,⟨⟨Z1118,(R (R Z5444 u36 36) u100 100),Z1118,Z1118⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨Z3386,(R Z7734 u28 28),Z3386,Z3386⟩,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5031 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1586,(R Z5631 u32 32),Z1586,Z1586⟩,⟨Z2632,Z6732,Z2632,Z2632⟩,Z3713⟩,⟨⟨(R u76 Z522 76),(R Z5164 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R Z5702 u36 36) u100 100),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u103 Z2868 103),Z7005,(R u103 Z2868 103),(R u103 Z2868 103)⟩,Z3883⟩,⟨⟨Z864,(R Z5271 u22 22),Z864,Z864⟩,⟨Z2220,Z5825,Z2220,Z2220⟩,⟨(R u116 Z3105 116),(R (R Z7413 u28 28) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4479 u36 36) u100 100)⟩,⟨⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2407,Z6206,Z2407,Z2407⟩,⟨Z3449,Z7808,Z3449,Z3449⟩,(R (R Z4928 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4979 u14 14) u32 32) u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5501,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2463,(R Z6338 u80 80),Z2463,Z2463⟩,Z3525⟩,⟨⟨(R u7 Z335 7),(R (R Z5066 u22 22) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5658 u36 36) u100 100) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z6860,Z2719,Z2719⟩,Z3780⟩,⟨⟨Z599,(R Z5214 u22 22),Z599,Z599⟩,⟨(R u57 Z2086 57),(R Z5749 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z7098,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4187 u84 84)⟩,⟨⟨Z958,(R Z5292 u22 22),Z958,Z958⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨Z3318,Z7543,Z3318,Z3318⟩,Z4575⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4995 u14 14) u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1386,(R (R (R Z5597 u32 32) u36 36) u100 100),Z1386,Z1386⟩,⟨(R u57 Z2515 57),(R Z6454 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩,⟨⟨(R u1 Z402 1),(R (R Z5126 u32 32) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1765,(R (R Z5674 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3824⟩,⟨⟨(R u7 Z707 7),(R (R Z5243 u22 22) u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7202,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4317 u32 32)⟩,⟨⟨(R Z1049 u29 29),(R Z5310 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2306,(R Z6042 u80 80),Z2306,Z2306⟩,⟨Z3355,Z7601,Z3355,Z3355⟩,Z4663⟩⟩,⟨⟨⟨Z87,(R Z5013 u14 14),Z87,Z87⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5615 u32 32),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2570,Z6610,Z2570,Z2570⟩,Z3675⟩,⟨⟨(R u76 Z470 76),(R (R Z5146 u84 84) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1914,(R (R Z5690 u36 36) u100 100),Z1914,Z1914⟩,⟨Z2847,Z6947,Z2847,Z2847⟩,Z3859⟩,⟨⟨(R u1 Z821 1),(R (R Z5259 u22 22) u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2188,Z5800,Z2188,Z2188⟩,⟨(R u121 Z3055 121),Z7316,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4433 u32 32)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5448 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2346 u125 125),Z6146,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z7742 u28 28),Z3415,Z3415⟩,(R (R Z4911 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5038 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5636 u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z6755,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3729⟩,⟨⟨(R u76 Z574 76),(R Z5171 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R (R Z5706 u36 36) u100 100),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7024,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4055 u14 14) u22 22)⟩,⟨⟨(R u26 Z884 26),(R Z5275 u22 22),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2224,Z5832,Z2224,Z2224⟩,⟨(R u126 Z3205 126),(R (R Z7452 u28 28) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4491 u36 36) u100 100)⟩,⟨⟨(R Z1205 u22 22),Z5471,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2417,(R Z6234 u80 80),Z2417,Z2417⟩,⟨Z3472,Z7843,Z3472,Z3472⟩,(R (R Z4933 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4983 u14 14) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨(R (R Z2480 u46 46) u64 64),Z6378,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3563⟩,⟨⟨(R u7 Z339 7),(R (R Z5071 u22 22) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1732,(R (R (R Z5662 u36 36) u100 100) u102 102),Z1732,Z1732⟩,⟨Z2738,Z6882,Z2738,Z2738⟩,Z3786⟩,⟨⟨(R u93 Z635 93),(R Z5218 u22 22),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u57 Z2100 57),Z5755,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2951 121),(R Z7128 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4209 u22 22) u102 102)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5296 u22 22),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2269,Z5978,Z2269,Z2269⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩,Z4595⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4999 u14 14) u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1391,(R (R Z5601 u32 32) u102 102),Z1391,Z1391⟩,⟨(R u57 Z2522 57),Z6490,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3642⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5130 u36 36) u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1790 u36 36) u39 39),(R (R Z5678 u36 36) u100 100),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u126 Z2809 126),Z6900,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3828⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5247 u22 22) u36 36) u100 100) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5783,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4337⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5433 u32 32),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6070,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z7629,Z3373,Z3373⟩,Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5017 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,(R Z5619 u32 32),Z1553,Z1553⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6650,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u76 Z481 76),(R Z5150 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1931,(R (R Z5694 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2852,(R Z6972 u28 28),Z2852,Z2852⟩,Z3863⟩,⟨⟨(R u65 Z845 65),(R (R Z5263 u22 22) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4445 u32 32)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5452 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2384 126),(R Z6174 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7755 u28 28),Z3427,Z3427⟩,(R (R Z4915 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5047 u14 14),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1659,(R Z5641 u32 32),Z1659,Z1659⟩,⟨(R u116 Z2649 116),Z6776,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3738⟩,⟨⟨(R u76 Z581 76),(R Z5177 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u103 Z2024 103),(R Z5714 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7037,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4095 u14 14)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5279 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2232,Z5836,Z2232,Z2232⟩,⟨Z3231,(R Z7487 u80 80),Z3231,Z3231⟩,(R (R Z4505 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5475,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2430,Z6258,Z2430,Z2430⟩,Z3495,(R (R Z4953 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4987 u14 14) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5589 u32 32) u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2501 u128 128),Z6402,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3570⟩,⟨⟨(R u7 Z343 7),(R Z5094 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1746,(R (R Z5666 u36 36) u100 100),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z6887,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩,⟨⟨Z685,(R (R (R (R Z5235 u22 22) u32 32) u36 36) u100 100),Z685,Z685⟩,⟨(R u121 Z2117 121),Z5761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7158,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4223 u22 22)⟩,⟨⟨Z976,(R Z5301 u22 22),Z976,Z976⟩,⟨(R u76 Z2275 76),Z5998,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩,Z4623⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5003 u14 14) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1427,(R (R Z5606 u32 32) u102 102),Z1427,Z1427⟩,⟨(R u121 Z2541 121),(R Z6550 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5134 u36 36) u84 84) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u103 Z1808 103),(R (R Z5682 u36 36) u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2826,Z6919,Z2826,Z2826⟩,Z3833⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5251 u22 22) u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2173,Z5788,Z2173,Z2173⟩,⟨(R u57 Z3031 57),Z7260,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4355⟩,⟨⟨Z1108,(R Z5439 u32 32),Z1108,Z1108⟩,⟨Z2323,Z6090,Z2323,Z2323⟩,⟨Z3380,Z7709,Z3380,Z3380⟩,Z4715⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5023 u14 14),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5627 u32 32),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u116 Z2602 116),Z6686,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3707⟩,⟨⟨(R Z514 u12 12),(R Z5155 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5698 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u103 Z2859 103),(R Z6996 u28 28),(R u103 Z2859 103),(R u103 Z2859 103)⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R (R Z5267 u22 22) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2210,Z5817,Z2210,Z2210⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7350,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4463 u32 32)⟩,⟨⟨(R u7 Z1145 7),(R Z5462 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2396 u102 102),Z6190,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3443,(R Z7765 u28 28),Z3443,Z3443⟩,(R (R (R Z4924 u14 14) u22 22) u32 32)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5053 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u1 Z1675 1),(R Z5648 u32 32),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2694 116),Z6812,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3758⟩,⟨⟨(R u76 Z588 76),(R Z5189 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z5727 u102 102),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u116 Z2916 116),Z7055,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4119 u14 14)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5284 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2237,Z5845,Z2237,Z2237⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4527 u102 102)⟩,⟨⟨Z1235,Z5485,Z1235,Z1235⟩,⟨(R u103 Z2438 103),(R Z6298 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3503,(R Z4957 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27632 ok27632)
